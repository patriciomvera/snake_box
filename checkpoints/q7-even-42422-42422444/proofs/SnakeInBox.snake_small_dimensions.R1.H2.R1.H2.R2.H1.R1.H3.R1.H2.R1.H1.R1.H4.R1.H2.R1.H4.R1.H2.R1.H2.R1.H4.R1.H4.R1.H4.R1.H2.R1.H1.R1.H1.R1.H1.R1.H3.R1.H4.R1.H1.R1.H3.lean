import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1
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
private def s35814 : Store4 := (node (node (node (node (node (node (lf 1138823) (lf 3522841) (lf 134150754304026) (lf 1138823)) (node (lf 97318524510351) (lf 8043744265628499492880) (lf 1126007670391652394) (lf 97318524510351)) (node (lf 59928820162635) (lf 9371900847131911159852) (lf 59928820162635) (lf 59928820162635)) (node (lf 66528037642281) (lf 1157540562485264398) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 1187857) (lf 3457357) (lf 137454792163436) (lf 1187857)) (node (lf 16577454263) (lf 7822131141761518780444) (lf 16577454263) (lf 16577454263)) (node (lf 185823505580115) (lf 8855364996966898057270) (lf 185823505580115) (lf 185823505580115)) (node (lf 16175128783) (lf 945847192018108454) (lf 16175128783) (lf 16175128783))) (node (node (lf 837756402579759242) (lf 3391869) (lf 9076545764274534137878) (lf 837756402579759242)) (node (lf 12685058221) (lf 8855401011470265925660) (lf 12685058221) (lf 12685058221)) (node (lf 14564384969) (lf 8043735291414593568844) (lf 14564384969) (lf 14564384969)) (node (lf 140204310192311) (lf 1126010968322555978) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 1384489) (lf 5756068777307456864272) (lf 1044928583045021738) (lf 1384489)) (node (lf 112163609419970) (lf 8855256902879259574312) (lf 112163609419970) (lf 112163609419970)) (node (lf 6376087631) (lf 93469294002218) (lf 6376087631) (lf 6376087631)) (node (lf 114852675792886373586534460) (lf 945847190340386854) (lf 114852675792886373586534460) (lf 114852675792886373586534460)))) (node (node (node (lf 92918464454791) (lf 3408169) (lf 108862791794726) (lf 92918464454791)) (node (lf 3288719401) (lf 8855139800492854706200) (lf 9224471008630530801706) (lf 3288719401)) (node (lf 1062970472097464516) (lf 7896026214343152943150) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 1080992019110232232) (lf 107762206908438) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 5704687641) (lf 3375457) (lf 1044925283033743374) (lf 5704687641)) (node (lf 8120639513) (lf 6862963500321660567580) (lf 8120639513) (lf 8120639513)) (node (lf 9003002018649834406084) (lf 7896107285733515526202) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1144046262184165550) (lf 1157540564364312618) (lf 1144046262184165550) (lf 1144046262184165550))) (node (node (lf 34636696870935) (lf 1135014318145765392) (lf 891802896508174362) (lf 34636696870935)) (node (lf 8523341871) (lf 8043555122140730982430) (lf 8523341871) (lf 8523341871)) (node (lf 67626072694859) (lf 9150548944137946316878) (lf 67626072694859) (lf 67626072694859)) (node (lf 113643749955257345633878072) (lf 1157560360003092588) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 128104447385737) (lf 5829873768000938803216) (lf 1107994370991112262) (lf 128104447385737)) (node (lf 118211393151111) (lf 9371846801737359360040) (lf 118211393151111) (lf 118211393151111)) (node (lf 17114587343) (lf 10805690382) (lf 17114587343) (lf 17114587343)) (node (lf 115457138711704186634616894) (lf 945864782526431302) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 13624270987) (lf 3522863) (lf 137450362978346) (lf 13624270987)) (node (lf 11879653521) (lf 9150296712871999160344) (lf 9003074066341757288518) (lf 11879653521)) (node (lf 14966972619) (lf 9150666020136072118318) (lf 14966972619) (lf 14966972619)) (node (lf 1925291) (lf 1157518573057687578) (lf 1925291) (lf 1925291))) (node (node (lf 118208171532423) (lf 3309929) (lf 9076689875064563744782) (lf 118208171532423)) (node (lf 11585104751533025091626) (lf 8043600157037493141532) (lf 11585104751533025091626) (lf 11585104751533025091626)) (node (lf 65427317907479) (lf 9150566947541339553850) (lf 65427317907479) (lf 65427317907479)) (node (lf 68727597867093) (lf 141303083466860) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 8191210140627843104918) (lf 963877533110681628) (lf 8560054946807259938842) (lf 8191210140627843104918)) (node (lf 516129) (lf 8043618172535514284062) (lf 516129) (lf 516129)) (node (lf 138003407855819) (lf 9150566962934502342742) (lf 138003407855819) (lf 138003407855819)) (node (lf 68727732002875) (lf 15570370664) (lf 68727732002875) (lf 68727732002875))) (node (node (lf 129204227498123) (lf 6641539514444890226704) (lf 9224137740059081523238) (lf 129204227498123)) (node (lf 114912455614601) (lf 9298239969427482083368) (lf 114912455614601) (lf 114912455614601)) (node (lf 1827037) (lf 2105540) (lf 1827037) (lf 1827037)) (node (lf 2105599) (lf 11007016974) (lf 2105599) (lf 2105599)))) (node (node (node (lf 96217938927759) (lf 3547567) (lf 115462277578826) (lf 96217938927759)) (node (lf 134702591025317) (lf 7896134288639582126104) (lf 134702591025317) (lf 134702591025317)) (node (lf 5436416017) (lf 9371873829932193398836) (lf 5436416017) (lf 5436416017)) (node (lf 132507057873069) (lf 108862657576993) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 32437673631771) (lf 3252619) (lf 9224480000436622770190) (lf 32437673631771)) (node (lf 16845856923) (lf 8855337961075482624028) (lf 16845856923) (lf 16845856923)) (node (lf 9076798002144061571222) (lf 8855392028460266979400) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1135043461982617780) (lf 1157559257941311558) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 12081004709) (lf 1080971125167358006) (lf 9224416956638909235226) (lf 12081004709)) (node (lf 1548465) (lf 9371927861033094037534) (lf 1548465) (lf 1548465)) (node (lf 8389369941) (lf 9372063014101892137072) (lf 8389369941) (lf 8389369941)) (node (lf 1144052860663316666) (lf 1062934183582466074) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 103915460059301) (lf 7895981161854204739600) (lf 9002920926362240368678) (lf 103915460059301)) (node (lf 1486246157188956235) (lf 6863008545114027376684) (lf 1486246157188956235) (lf 1486246157188956235)) (node (lf 1925351) (lf 16375619700) (lf 1925351) (lf 1925351)) (node (lf 3293455) (lf 108861718052886) (lf 3293455) (lf 3293455))))) (node (node (node (node (lf 9597689991) (lf 3391773) (lf 11409850410) (lf 9597689991)) (node (lf 105015105904807) (lf 9372080975723843518480) (lf 8707755008982864412714) (lf 105015105904807)) (node (lf 1495254456089575501) (lf 9371909854331165917228) (lf 1495254456089575501) (lf 1495254456089575501)) (node (lf 1621361844068098088) (lf 1157559254183215118) (lf 1621361844068098088) (lf 1621361844068098088))) (node (node (lf 1225023082331373585) (lf 3457359) (lf 738672811790483470) (lf 1225023082331373585)) (node (lf 105015642742935) (lf 9150296715071022415900) (lf 105015642742935) (lf 105015642742935)) (node (lf 117661972979906) (lf 8043744286519220420662) (lf 117661972979906) (lf 117661972979906)) (node (lf 16174932143) (lf 1157554857747251238) (lf 16174932143) (lf 16174932143))) (node (node (lf 981886983952621706) (lf 3506557) (lf 9076563778673043652630) (lf 981886983952621706)) (node (lf 16980091053) (lf 9371927859933582409756) (lf 16980091053) (lf 16980091053)) (node (lf 16711885013) (lf 8855419052257054507084) (lf 16711885013) (lf 16711885013)) (node (lf 1144050661371592886) (lf 1098993765584617505) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 97318121824421) (lf 6420151563962208682000) (lf 1125993376337838122) (lf 97318121824421)) (node (lf 47834058006599) (lf 7822257249148155150376) (lf 47834058006599) (lf 47834058006599)) (node (lf 8523604055) (lf 141300532838470) (lf 8523604055) (lf 8523604055)) (node (lf 139105067180253) (lf 107763549143082) (lf 139105067180253) (lf 139105067180253)))) (node (node (node (lf 110512261111943) (lf 3522857) (lf 129753513033766) (lf 110512261111943)) (node (lf 3288702993) (lf 6198817661073102192664) (lf 1062960575888064586) (lf 3288702993)) (node (lf 52232104534087) (lf 9297996778346138517550) (lf 52232104534087) (lf 52232104534087)) (node (lf 8255283307) (lf 1157540563022135318) (lf 8255283307) (lf 8255283307))) (node (node (lf 1237015) (lf 3490145) (lf 1125990076326559758) (lf 1237015)) (node (lf 16711622839) (lf 9371720694350722990108) (lf 16711622839) (lf 16711622839)) (node (lf 1098999269653364932) (lf 8043699252721969889338) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 13577380161132188991536) (lf 1157559256062263338) (lf 13577380161132188991536) (lf 13577380161132188991536))) (node (node (lf 52231030431771) (lf 878297595049787416) (lf 1062939682348564506) (lf 52231030431771)) (node (lf 12819325087) (lf 8043564129339985739806) (lf 12819325087) (lf 12819325087)) (node (lf 104576584825608357357961242) (lf 9372026966613175435342) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 136905641238745) (lf 1126034055449444385) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 8560118009301034107016) (lf 6862891436130552741904) (lf 1062960573740580938) (lf 8560118009301034107016)) (node (lf 8486466154191170060422) (lf 8855364989270316662824) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 778333) (lf 10805788698) (lf 778333) (lf 778333)) (node (lf 140204578889919) (lf 1126008767621578822) (lf 140204578889919) (lf 140204578889919)))) (node (node (node (lf 909820593553129611) (lf 3359035) (lf 15570862184) (lf 909820593553129611)) (node (lf 12483739828) (lf 7895963151853741735960) (lf 8707809069770579001418) (lf 12483739828)) (node (lf 122609439662223) (lf 9372080992216517935150) (lf 122609439662223) (lf 122609439662223)) (node (lf 1941613) (lf 891801247240732698) (lf 1941613) (lf 1941613))) (node (node (lf 963857191877664902) (lf 3375473) (lf 8707773007988211138574) (lf 963857191877664902)) (node (lf 12685107355) (lf 7600896313666168111132) (lf 12685107355) (lf 12685107355)) (node (lf 119311441748167) (lf 9298239979323086733370) (lf 119311441748167) (lf 119311441748167)) (node (lf 1675407239156768852) (lf 909835981346619425) (lf 1675407239156768852) (lf 1675407239156768852))) (node (node (lf 270367) (lf 878304192522305566) (lf 9224137733462011756570) (lf 270367)) (node (lf 499745) (lf 9371783745845017919518) (lf 499745) (lf 499745)) (node (lf 9224371956933029675210) (lf 9298239994716249522262) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 69827243499579) (lf 16778330234) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 1053937981860438154) (lf 7822131135164449013776) (lf 1062957275339915302) (lf 1053937981860438154)) (node (lf 128107132035269) (lf 6862972516317008347180) (lf 128107132035269) (lf 128107132035269)) (node (lf 1826977) (lf 13557309514) (lf 1826977) (lf 1826977)) (node (lf 3187075) (lf 108861181181966) (lf 3187075) (lf 3187075)))) (node (node (node (lf 113810124955787) (lf 3293511) (lf 135253487173706) (lf 113810124955787)) (node (lf 65424767508519) (lf 9298239960631389061144) (lf 65424767508519) (lf 65424767508519)) (node (lf 16174948559) (lf 9298140896832749518900) (lf 16174948559) (lf 16174948559)) (node (lf 139104396091565) (lf 141302814769256) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 1270064576834273307) (lf 3375481) (lf 107763146604566) (lf 1270064576834273307)) (node (lf 4094124077) (lf 7896125283639350624284) (lf 4094124077) (lf 4094124077)) (node (lf 1777753) (lf 9150548940839411433544) (lf 1777753) (lf 1777753)) (node (lf 66528440148023) (lf 1157562556476244038) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 161631296618535) (lf 1144024269602144328) (lf 765703207124287526) (lf 161631296618535)) (node (lf 1515681) (lf 6862963506918730334248) (lf 1515681) (lf 1515681)) (node (lf 8389369885) (lf 17248583713) (lf 8389369885) (lf 8389369885)) (node (lf 68727732084845) (lf 91270472073254) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 130304812884133) (lf 9371756716550672252944) (lf 8707809049979369701414) (lf 130304812884133)) (node (lf 129207314784459) (lf 7600896322462261133356) (lf 129207314784459) (lf 129207314784459)) (node (lf 1908967) (lf 16778535034) (lf 1908967) (lf 1908967)) (node (lf 3457297) (lf 134150485868566) (lf 3457297) (lf 3457297))))) (node (node (node (node (lf 10134610055) (lf 3490079) (lf 14094205010) (lf 10134610055)) (node (lf 11745452175) (lf 6420169582758764707864) (lf 7748542331546732412970) (lf 11745452175)) (node (lf 130305886871749) (lf 9371927868729675431980) (lf 130305886871749) (lf 130305886871749)) (node (lf 132506789404873) (lf 1125988427059118094) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 936836693155233928) (lf 3277139) (lf 7748326143371455447054) (lf 936836693155233928)) (node (lf 3825655849) (lf 6862945485923151052828) (lf 3825655849) (lf 3825655849)) (node (lf 7852433491) (lf 8855419040162426601526) (lf 7852433491) (lf 7852433491)) (node (lf 17114652879) (lf 1157560355305472038) (lf 17114652879) (lf 17114652879))) (node (node (lf 10478164998020239958042) (lf 3408255) (lf 8560181045397803286550) (lf 10478164998020239958042)) (node (lf 4228341815) (lf 6715371534432717832222) (lf 4228341815) (lf 4228341815)) (node (lf 16711884953) (lf 9372026965513663807564) (lf 16711884953) (lf 16711884953)) (node (lf 66528440393833) (lf 1157562557281550418) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 97318121824393) (lf 7526956208386795044880) (lf 129755526758508) (lf 97318121824393)) (node (lf 179226167279687) (lf 9297996775047603634216) (lf 179226167279687) (lf 179226167279687)) (node (lf 8523603999) (lf 141302814539880) (lf 8523603999) (lf 8523603999)) (node (lf 9445872513900345131228) (lf 1098971776694517802) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 110512261243017) (lf 3309867) (lf 13154730026) (lf 110512261243017)) (node (lf 7583703057) (lf 6862900447727854010392) (lf 1126015368717877330) (lf 7583703057)) (node (lf 12322848423588720590862) (lf 7822338317239982850094) (lf 12322848423588720590862) (lf 12322848423588720590862)) (node (lf 8255266859) (lf 1098966829831716886) (lf 8255266859) (lf 8255266859))) (node (node (lf 47832447049751) (lf 3195235) (lf 9224137726864941989902) (lf 47832447049751)) (node (lf 12416524441) (lf 8043564128240474112028) (lf 12416524441) (lf 12416524441)) (node (lf 48934106587159) (lf 8043708259921224646714) (lf 48934106587159) (lf 48934106587159)) (node (lf 16175177961) (lf 1157562554597195818) (lf 16175177961) (lf 16175177961))) (node (node (lf 86441664369572614550798358) (lf 954870333587488792) (lf 7305658335394219212826) (lf 86441664369572614550798358)) (node (lf 17114325175) (lf 7896026205547059920926) (lf 17114325175) (lf 17114325175)) (node (lf 121510733439131) (lf 8855401042256591503444) (lf 121510733439131) (lf 121510733439131)) (node (lf 9445854497302812229816) (lf 10335879194) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 10994736881380318609451) (lf 7822122127965194256400) (lf 1108000968060878930) (lf 10994736881380318609451)) (node (lf 57730333745223) (lf 8855401018067335692328) (lf 57730333745223) (lf 57730333745223)) (node (lf 761945) (lf 2105508) (lf 761945) (lf 761945)) (node (lf 17114783935) (lf 1107996568135319626) (lf 17114783935) (lf 17114783935)))) (node (node (node (lf 43433863553039) (lf 3522875) (lf 16778821754) (lf 43433863553039)) (node (lf 1523894) (lf 7600842268271616311320) (lf 9076861044835752968266) (lf 1523894)) (node (lf 5436465229) (lf 9371783757939645825076) (lf 5436465229) (lf 5436465229)) (node (lf 62129722466349) (lf 1157552657918656538) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 10330573028833030774806) (lf 3482023) (lf 8560235084195285319694) (lf 10330573028833030774806)) (node (lf 138001394393243) (lf 8855274910680699322396) (lf 138001394393243) (lf 138001394393243)) (node (lf 135804653068499) (lf 9372080998813587701818) (lf 135804653068499) (lf 135804653068499)) (node (lf 139104933028053) (lf 945864784204152902) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 1319071) (lf 963877533244899358) (lf 1062957274534608922) (lf 1319071)) (node (lf 1056817) (lf 8043708244528061857822) (lf 1056817) (lf 1056817)) (node (lf 9224362949183415074970) (lf 9372081014206750490710) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 140204713140459) (lf 747680010642702358) (lf 140204713140459) (lf 140204713140459))) (node (node (lf 59926672416811) (lf 7379454313390888255504) (lf 7453376409769309945894) (lf 59926672416811)) (node (lf 8560262142083443769540) (lf 8855220876281263800364) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1810593) (lf 14093918290) (lf 1810593) (lf 1810593)) (node (lf 3350935) (lf 129751902421006) (lf 3350935) (lf 3350935)))) (node (node (node (lf 113811198697607) (lf 3490121) (lf 134154512400466) (lf 113811198697607)) (node (lf 11437512784544570728486) (lf 6346391615862070296604) (lf 11437512784544570728486) (lf 11437512784544570728486)) (node (lf 14027432081) (lf 8043618185729653817398) (lf 14027432081) (lf 14027432081)) (node (lf 1135039063399415980) (lf 141304022728826) (lf 1135039063399415980) (lf 1135039063399415980))) (node (node (lf 120407194837147) (lf 3473785) (lf 1044925283570614294) (lf 120407194837147)) (node (lf 8389107765) (lf 7896134290838605381660) (lf 8389107765) (lf 8389107765)) (node (lf 5973401625) (lf 9150566955237920948296) (lf 5973401625) (lf 5973401625)) (node (lf 1684412239320891446) (lf 1157540566511796298) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 96218610196615) (lf 1144030866671910996) (lf 945847192219435046) (lf 96218610196615)) (node (lf 2105505) (lf 7379481348182792060968) (lf 2105505) (lf 2105505)) (node (lf 14832853149) (lf 1319048) (lf 14832853149) (lf 14832853149)) (node (lf 68727732019261) (lf 111061681373258) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 1062952877965025444) (lf 8043618164838932889616) (lf 9224416963235979001894) (lf 1062952877965025444)) (node (lf 120410416439435) (lf 9371783753541599313964) (lf 120410416439435) (lf 120410416439435)) (node (lf 2023655) (lf 1157509776159227918) (lf 2023655) (lf 2023655)) (node (lf 3277079) (lf 91269800181786) (lf 3277079) (lf 3277079))))) (node (node (node (node (lf 13355901063) (lf 3227943) (lf 16510124150) (lf 13355901063)) (node (lf 12819226767) (lf 7526974227183351070744) (lf 9224281857446180896810) (lf 12819226767)) (node (lf 8707854109071898132676) (lf 9372080991117006307372) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 132506789159081) (lf 747686058896179222) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 237593) (lf 3473751) (lf 107763146539022) (lf 237593)) (node (lf 3825639449) (lf 7895963154052764991516) (lf 3825639449) (lf 3825639449)) (node (lf 134705007206611) (lf 9372026953419035902006) (lf 134705007206611) (lf 134705007206611)) (node (lf 1144046262452797646) (lf 891806195512819754) (lf 1144046262452797646) (lf 1144046262452797646))) (node (node (lf 990895282853224602) (lf 3539327) (lf 9076707893861119770646) (lf 990895282853224602)) (node (lf 4228309039) (lf 9150341752166807830558) (lf 4228309039) (lf 4228309039)) (node (lf 51133398212635) (lf 8043735292514105196622) (lf 51133398212635) (lf 51133398212635)) (node (lf 66528306077785) (lf 1126027460996972648) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 97318121808009) (lf 8043465042451602014224) (lf 909835987386449990) (lf 97318121808009)) (node (lf 113812943986823) (lf 7896107275837910876200) (lf 113812943986823) (lf 113812943986823)) (node (lf 14967070879) (lf 135250735857782) (lf 14967070879) (lf 14967070879)) (node (lf 9445872510601273245884) (lf 115461875368018) (lf 9445872510601273245884) (lf 9445872510601273245884)))) (node (node (node (lf 900812294652502150) (lf 3457325) (lf 127554758180906) (lf 900812294652502150)) (node (lf 16174686383) (lf 7822131139562495524888) (lf 9002920943954426413126) (lf 16174686383)) (node (lf 114912858267791) (lf 9371909855430677545006) (lf 114912858267791) (lf 114912858267791)) (node (lf 15906726091) (lf 1157562553255018518) (lf 15906726091) (lf 15906726091))) (node (node (lf 118208171548823) (lf 3342691) (lf 7453376396575170412558) (lf 118208171548823)) (node (lf 67624059232283) (lf 8043591149838238384156) (lf 67624059232283) (lf 67624059232283)) (node (lf 65426781003847) (lf 8855401027962940342330) (lf 65426781003847) (lf 65426781003847)) (node (lf 16175145137) (lf 141300533329990) (lf 16175145137) (lf 16175145137))) (node (node (lf 105014032031887) (lf 878304192388087836) (lf 8707610884998695272474) (lf 105014032031887)) (node (lf 9371806279240076607646) (lf 7527109338470707314718) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 122610245066907) (lf 9298239993616737894484) (lf 122610245066907) (lf 122610245066907)) (node (lf 69827377979499) (lf 1605768) (lf 69827377979499) (lf 69827377979499))) (node (node (lf 102816082665643) (lf 9297861653864642740240) (lf 882798996593393702) (lf 102816082665643)) (node (lf 114912455614661) (lf 8855419032465845207080) (lf 114912455614661) (lf 114912455614661)) (node (lf 1056857) (lf 11409825834) (lf 1056857) (lf 1056857)) (node (lf 1056895) (lf 1126027459319251048) (lf 1056895) (lf 1056895)))) (node (node (node (lf 87420906365067) (lf 3440961) (lf 129755660517446) (lf 87420906365067)) (node (lf 16443187381) (lf 8043618169236979400728) (lf 9224480052113669275756) (lf 16443187381)) (node (lf 5436448841) (lf 7896125296833490157620) (lf 5436448841) (lf 5436448841)) (node (lf 13429734148749316948012) (lf 141298385584166) (lf 13429734148749316948012) (lf 13429734148749316948012))) (node (node (lf 972878685320454294) (lf 3195253) (lf 8707908115977032499214) (lf 972878685320454294)) (node (lf 138001528610987) (lf 7600959364060951412764) (lf 138001528610987) (lf 138001528610987)) (node (lf 135804116164759) (lf 9371864833728054919240) (lf 135804116164759) (lf 135804116164759)) (node (lf 138555110105300) (lf 1157552660871446598) (lf 138555110105300) (lf 138555110105300))) (node (node (lf 99517413531813) (lf 1080971124227833896) (lf 7748524308352129875994) (lf 99517413531813)) (node (lf 1564849) (lf 9150548917749667250206) (lf 1564849) (lf 1564849)) (node (lf 6241869901) (lf 9298276025712291807322) (lf 6241869901) (lf 6241869901)) (node (lf 140204578660539) (lf 1107967980832997398) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 11068532865974057410602) (lf 8043537100045640073232) (lf 9076689888258703278118) (lf 11068532865974057410602)) (node (lf 1663051) (lf 7527082324569524437036) (lf 1663051) (lf 1663051)) (node (lf 2105553) (lf 15838576673) (lf 2105553) (lf 2105553)) (node (lf 3514795) (lf 11007082518) (lf 3514795) (lf 3514795)))) (node (node (node (lf 7600842263877932630150) (lf 3260747) (lf 134155988795496) (lf 7600842263877932630150)) (node (lf 101717107859607) (lf 6862900449926877265948) (lf 101717107859607) (lf 101717107859607)) (node (lf 1728595) (lf 9298077847537477845046) (lf 1728595) (lf 1728595)) (node (lf 17114734827) (lf 891803996489564198) (lf 17114734827) (lf 17114734827))) (node (node (lf 102815008776331) (lf 3219847) (lf 1125990076863430678) (lf 102815008776331)) (node (lf 12685107381) (lf 7896161312436369653788) (lf 12685107381) (lf 12685107381)) (node (lf 8120901705) (lf 9372026963314640552008) (lf 8120901705) (lf 8120901705)) (node (lf 140204444672183) (lf 1098989367538040865) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 1035927981531660455) (lf 1135039060579942512) (lf 107763549372458) (lf 1035927981531660455)) (node (lf 1663171) (lf 9150368779262130241576) (lf 1663171) (lf 1663171)) (node (lf 16980353229) (lf 88520753479702) (lf 16980353229) (lf 16980353229)) (node (lf 114852675792889672658419804) (lf 137449960439930) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 25841409253391) (lf 7822347307946563190800) (lf 9076897053841562697766) (lf 25841409253391)) (node (lf 8634004080183119200394) (lf 9371864818334892130348) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16577781927) (lf 891801246435426318) (lf 16577781927) (lf 16577781927)) (node (lf 3408153) (lf 111061009776666) (lf 3408153) (lf 3408153)))))) (node (node (node (node (node (lf 1597575) (lf 3244315) (lf 135250265948186) (lf 1597575)) (node (lf 11879702699) (lf 9150548910053085855760) (lf 7453376411968333201450) (lf 11879702699)) (node (lf 59929625469003) (lf 8855401020266358947884) (lf 59929625469003) (lf 59929625469003)) (node (lf 62129453998121) (lf 1044923633766301710) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 1225023081257508878) (lf 3490125) (lf 135256305746036) (lf 1225023081257508878)) (node (lf 12282290327) (lf 7895918118056491204636) (lf 12282290327) (lf 12282290327)) (node (lf 185823505596499) (lf 9150512902146787754038) (lf 185823505596499) (lf 185823505596499)) (node (lf 16175128751) (lf 1157540564095877158) (lf 16175128751) (lf 16175128751))) (node (node (lf 981871590655615114) (lf 3416479) (lf 9224119716864478986262) (lf 981871590655615114)) (node (lf 12685058205) (lf 8855419025868775440412) (lf 12685058205) (lf 12685058205)) (node (lf 16711885015) (lf 9298113888429124780108) (lf 16711885015) (lf 16711885015)) (node (lf 135805189939383) (lf 1157562556744679498) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 57728185999399) (lf 5829855753602429288464) (lf 1062942981554536490) (lf 57728185999399)) (node (lf 116561655931074) (lf 9150404808059149271080) (lf 116561655931074) (lf 116561655931074)) (node (lf 8523604059) (lf 13154656392) (lf 8523604059) (lf 8523604059)) (node (lf 139105067245805) (lf 1062940780652232742) (lf 139105067245805) (lf 139105067245805)))) (node (node (node (lf 110510650499207) (lf 3424553) (lf 111061815083046) (lf 110510650499207)) (node (lf 3288719377) (lf 9150287705672744402968) (lf 1098987173883838534) (lf 3288719377)) (node (lf 1062970472298815684) (lf 9150404811357684154414) (lf 1062970472298815684) (lf 1062970472298815684)) (node (lf 1117020816129196200) (lf 1157533965952270358) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 696349) (lf 3408225) (lf 1062939681543258126) (lf 696349)) (node (lf 12416639157) (lf 7527046286976412385308) (lf 12416639157) (lf 12416639157)) (node (lf 990910679573217476) (lf 8043681238323460374586) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 1144042963649282222) (lf 1157552658992398378) (lf 1144042963649282222) (lf 1144042963649282222))) (node (node (lf 52228882915351) (lf 878287699444989976) (lf 909817295017689114) (lf 52228882915351)) (node (lf 8523341855) (lf 9371720695450234617886) (lf 8523341855) (lf 8523341855)) (node (lf 50033349713947) (lf 9298122896727891165262) (lf 50033349713947) (lf 50033349713947)) (node (lf 136905775554793) (lf 1126029660020228204) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 6789194545579406164104) (lf 6198808649475800924176) (lf 1126008769500627014) (lf 6789194545579406164104)) (node (lf 8486466157489772093634) (lf 7822338313941447966760) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 14966972575) (lf 17248141326) (lf 14966972575) (lf 14966972575)) (node (lf 14093889002893577273406) (lf 1044943974328762438) (lf 14093889002893577273406) (lf 14093889002893577273406)))) (node (node (node (lf 11476885643) (lf 3391797) (lf 13289160774) (lf 11476885643)) (node (lf 16174686377) (lf 9297870665461944008728) (lf 9224434995226674561094) (lf 16174686377)) (node (lf 122609439694991) (lf 9298239972726016966702) (lf 122609439694991) (lf 122609439694991)) (node (lf 16846250187) (lf 107762945310746) (lf 16846250187) (lf 16846250187))) (node (node (lf 118209782210711) (lf 3178861) (lf 9224263827654508593166) (lf 118209782210711)) (node (lf 11585104751533025091610) (lf 9371765730346996776988) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 65426780905495) (lf 9298140900131284402234) (lf 65426780905495) (lf 65426780905495)) (node (lf 68727597867061) (lf 141303620337780) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 8191210140627843104910) (lf 981891931620196380) (lf 8707628899397204787226) (lf 8191210140627843104910)) (node (lf 1056831) (lf 8855274911780210950174) (lf 1056831) (lf 1056831)) (node (lf 120410684874907) (lf 9298140915524447191126) (lf 120410684874907) (lf 120410684874907)) (node (lf 68727731871803) (lf 15838806124) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 102816082649227) (lf 6862900443329807499280) (lf 891820489499525158) (lf 102816082649227)) (node (lf 128107668906183) (lf 9372026945722454507560) (lf 128107668906183) (lf 128107668906183)) (node (lf 1827033) (lf 13288128545) (lf 1827033) (lf 1827033)) (node (lf 2105597) (lf 91268994875406) (lf 2105597) (lf 2105597)))) (node (node (node (lf 113810124972175) (lf 3211591) (lf 127556905664586) (lf 113810124972175)) (node (lf 134702859460773) (lf 8855364980474223640600) (lf 134702859460773) (lf 134702859460773)) (node (lf 7583965201) (lf 9371900851529957670964) (lf 7583965201) (lf 7583965201)) (node (lf 139104127639757) (lf 141300533067846) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 50029859676187) (lf 3277175) (lf 738675011350642710) (lf 50029859676187)) (node (lf 138001260044443) (lf 9298059818845317169180) (lf 138001260044443) (lf 138001260044443)) (node (lf 9076770979996205891734) (lf 9298113886230101524552) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 2023543) (lf 1157560357452955718) (lf 2023543) (lf 2023543))) (node (node (lf 1368103) (lf 1144021519950659638) (lf 9076861018447473901594) (lf 1368103)) (node (lf 1548449) (lf 9298239963929923944478) (lf 1548449) (lf 1548449)) (node (lf 6241820701) (lf 9372081028500401651824) (lf 6241820701) (lf 6241820701)) (node (lf 1135045110511911098) (lf 1098962980601495578) (lf 1135045110511911098) (lf 1135045110511911098))) (node (node (lf 130303739125925) (lf 7895990169053459496976) (lf 9076707902657212792870) (lf 130303739125925)) (node (lf 1486246157188972619) (lf 7600878308063751618604) (lf 1486246157188972619) (lf 1486246157188972619)) (node (lf 1892547) (lf 17248977012) (lf 1892547) (lf 1892547)) (node (lf 3375377) (lf 111060741341206) (lf 3375377) (lf 3375377))))) (node (node (node (node (lf 10134560903) (lf 3359007) (lf 1605796) (lf 10134560903)) (node (lf 96218744414351) (lf 5829873772398985314328) (lf 9002902914162754109482) (lf 96218744414351)) (node (lf 114912724082885) (lf 8855419034664868462636) (lf 114912724082885) (lf 114912724082885)) (node (lf 1621357445551554600) (lf 1107974028549603342) (lf 1621357445551554600) (lf 1621357445551554600))) (node (node (lf 97316511015049) (lf 3162451) (lf 882787999866339342) (lf 97316511015049)) (node (lf 135802505322663) (lf 9297870667660967264284) (lf 135802505322663) (lf 135802505322663)) (node (lf 119860996235458) (lf 8855401025763917086774) (lf 119860996235458) (lf 119860996235458)) (node (lf 17114685647) (lf 1098969579348983846) (lf 17114685647) (lf 17114685647))) (node (node (lf 4093878299) (lf 3539325) (lf 891820488425783318) (lf 4093878299)) (node (lf 16980091037) (lf 9298239962830412316700) (lf 16980091037) (lf 16980091037)) (node (lf 14564368537) (lf 9298140910026889052236) (lf 14564368537) (lf 14564368537)) (node (lf 1117028512710705334) (lf 1108000967859552338) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 101716168335525) (lf 6641512492847125954576) (lf 108864805830726) (lf 101716168335525)) (node (lf 1468220762757857351) (lf 8043618178033072422952) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 6376054815) (lf 111061480046666) (lf 6376054815) (lf 6376054815)) (node (lf 139105067180221) (lf 909820592344612906) (lf 139105067180221) (lf 139105067180221)))) (node (node (node (lf 92919001391241) (lf 3195179) (lf 134151559610406) (lf 92919001391241)) (node (lf 7583703085) (lf 6346391613663047041048) (lf 1098989372907094090) (lf 7583703085)) (node (lf 43435743043599) (lf 9371783754641110941742) (lf 43435743043599) (lf 43435743043599)) (node (lf 7315742795) (lf 1044923634303172630) (lf 7315742795) (lf 7315742795))) (node (node (lf 30238650343447) (lf 3514795) (lf 7748398200965493506062) (lf 30238650343447)) (node (lf 12416622761) (lf 6715398554930970476572) (lf 12416622761) (lf 12416622761)) (node (lf 1098999269854716100) (lf 9298077849736501100602) (lf 1098999269854716100) (lf 1098999269854716100)) (node (lf 13577380161132188794928) (lf 1107978977626996778) (lf 13577380161132188794928) (lf 13577380161132188794928))) (node (node (lf 34636696838159) (lf 878304192119652376) (lf 1098968479367594010) (lf 34636696838159)) (node (lf 17114325179) (lf 6862999530218191224862) (lf 17114325179) (lf 17114325179)) (node (lf 104576584825608357357895706) (lf 9298276019115222040654) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 136905641107641) (lf 1157562559697469558) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 1400875) (lf 7379400270195359711248) (lf 1098989370759610442) (lf 1400875)) (node (lf 8486466157489704943750) (lf 9150512894450206359592) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 778329) (lf 17248239642) (lf 778329) (lf 778329)) (node (lf 17114816735) (lf 1044946173352017994) (lf 17114816735) (lf 17114816735)))) (node (node (node (lf 1171471) (lf 3391803) (lf 15839297644) (lf 1171471)) (node (lf 12483739828) (lf 8855193843688383250456) (lf 9002956974950468698186) (lf 12483739828)) (node (lf 13893165199) (lf 9371765743541136310324) (lf 13893165199) (lf 13893165199)) (node (lf 68727060930667) (lf 1157533966220705818) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 963870386419859607) (lf 3408241) (lf 9002920913168100835342) (lf 963870386419859607)) (node (lf 16845873339) (lf 7822257242551085383708) (lf 16845873339) (lf 16845873339)) (node (lf 135804250415303) (lf 9372026955618059157562) (lf 135804250415303) (lf 135804250415303)) (node (lf 1675407239156768820) (lf 909835987185123398) (lf 1675407239156768820) (lf 1675407239156768820))) (node (node (lf 270365) (lf 900827138461597726) (lf 891820488694218778) (lf 270365)) (node (lf 466993) (lf 8043681222930297585694) (lf 466993) (lf 466993)) (node (lf 8191345281055680184474) (lf 9372026971011221946454) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 67627146502203) (lf 90169484050446) (lf 67627146502203) (lf 67627146502203))) (node (node (lf 1053944578930204810) (lf 7895918111459421437968) (lf 1098986072358944806) (lf 1053944578930204810)) (node (lf 114912455598217) (lf 7527055302971760164908) (lf 114912455598217) (lf 114912455598217)) (node (lf 1810649) (lf 17248632906) (lf 1810649) (lf 1810649)) (node (lf 3219847) (lf 111060204470286) (lf 3219847) (lf 3219847)))) (node (node (node (lf 113811198697611) (lf 3342663) (lf 137452510462026) (lf 113811198697611)) (node (lf 65425170161703) (lf 9372026936926361485336) (lf 65425170161703) (lf 65425170161703)) (node (lf 14027448465) (lf 9371927873127721943092) (lf 14027448465) (lf 14027448465)) (node (lf 132507057627309) (lf 141303083204716) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 1270064576834289691) (lf 3408249) (lf 891802896239738902) (lf 1270064576834289691)) (node (lf 4094124061) (lf 8043699236229295472668) (lf 4094124061) (lf 4094124061)) (node (lf 5973401685) (lf 9298122893429356281928) (lf 5973401685) (lf 5973401685)) (node (lf 69826975031351) (lf 945866977925742625) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 161631833489447) (lf 963882483530252364) (lf 107763280936998) (lf 161631833489447)) (node (lf 2105529) (lf 7527046293573482151976) (lf 2105529) (lf 2105529)) (node (lf 14832853205) (lf 141302814277665) (lf 14832853205) (lf 14832853205)) (node (lf 68727732084829) (lf 93469495328810) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 846773498580123812) (lf 7896026197850478526480) (lf 9076743931454231822374) (lf 846773498580123812)) (node (lf 120410282221707) (lf 7822257251347178405932) (lf 120410282221707) (lf 120410282221707)) (node (lf 16577798375) (lf 17249026170) (lf 16577798375) (lf 16577798375)) (node (lf 3490065) (lf 135249997512726) (lf 3490065) (lf 3490065))))) (node (node (node (node (lf 11208351879) (lf 3522847) (lf 15570600040) (lf 11208351879)) (node (lf 105015105872015) (lf 6715317487938654404632) (lf 8707773023381373927466) (lf 105015105872015)) (node (lf 130306960629963) (lf 9150666019036560490540) (lf 130306960629963) (lf 130306960629963)) (node (lf 128108608430249) (lf 1157509776696098838) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 936845490254913678) (lf 3293523) (lf 8559982882616152113166) (lf 936845490254913678)) (node (lf 3825655833) (lf 7379454319987958022172) (lf 3825655833) (lf 3825655833)) (node (lf 119311307530437) (lf 9371927874227233570870) (lf 119311307530437) (lf 119311307530437)) (node (lf 17114652847) (lf 1157562554328760358) (lf 17114652847) (lf 17114652847))) (node (node (lf 103364831715482) (lf 3441023) (lf 8560199059796312801302) (lf 103364831715482)) (node (lf 4228341807) (lf 6862945487022662680606) (lf 4228341807) (lf 4228341807)) (node (lf 1794139) (lf 9298276018015710412876) (lf 1794139) (lf 1794139)) (node (lf 66528440393817) (lf 1157554862176436328) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 128104984289447) (lf 7600743184681767469072) (lf 134153573269620) (lf 128104984289447)) (node (lf 179226167328839) (lf 9371783751342576058408) (lf 179226167328839) (lf 179226167328839)) (node (lf 14967070935) (lf 141303082975340) (lf 14967070935) (lf 14967070935)) (node (lf 9445872513900345131196) (lf 1125993374458789930) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 756688309946753158) (lf 3326251) (lf 108863060230186) (lf 756688309946753158)) (node (lf 11879702701) (lf 7379409281792660979736) (lf 1126029662369038444) (lf 11879702701)) (node (lf 14027448523) (lf 9298077843139431333934) (lf 14027448523) (lf 14027448523)) (node (lf 7181262891) (lf 1107974029086474262) (lf 7181262891) (lf 7181262891))) (node (node (lf 1252047979033067543) (lf 3228003) (lf 891820487888912398) (lf 1252047979033067543)) (node (lf 16711622825) (lf 9371729701549977747484) (lf 16711622825) (lf 16711622825)) (node (lf 65426915254343) (lf 7896161328929044070458) (lf 65426915254343) (lf 65426915254343)) (node (lf 16175177937) (lf 108864805060641) (lf 16175177937) (lf 16175177937))) (node (node (lf 86441664369572614550798350) (lf 963877532842246168) (lf 7453232287984164061210) (lf 86441664369572614550798350)) (node (lf 12819226783) (lf 8043600158137004769310) (lf 12819226783) (lf 12819226783)) (node (lf 138003542139083) (lf 9150548947436481200212) (lf 138003542139083) (lf 138003542139083)) (node (lf 9445854497302006923448) (lf 1343624) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 1342130966160048171) (lf 7895909104260166680592) (lf 1126015366570393682) (lf 1342130966160048171)) (node (lf 1477229061658452038) (lf 9150548923247225389096) (lf 1477229061658452038) (lf 1477229061658452038)) (node (lf 761937) (lf 11141390374) (lf 761937) (lf 761937)) (node (lf 17114587327) (lf 1044950571398529106) (lf 17114587327) (lf 17114587327)))) (node (node (node (lf 43433863667727) (lf 3350935) (lf 111063962566726) (lf 43433863667727)) (node (lf 1482805) (lf 7896026202248525037592) (lf 9224434997425697816650) (lf 1482805)) (node (lf 5436465225) (lf 7527172400960118521908) (lf 5436465225) (lf 5436465225)) (node (lf 68726792233005) (lf 1157554856941944858) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 119307280507017) (lf 3506545) (lf 8707809036785230168078) (lf 119307280507017)) (node (lf 12819325099) (lf 9150422815860589019164) (lf 12819325099) (lf 12819325099)) (node (lf 122609976631447) (lf 8855355999663247949896) (lf 122609976631447) (lf 122609976631447)) (node (lf 139104933028021) (lf 1157540566243360838) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 1319069) (lf 981891931754414110) (lf 1098986071553638426) (lf 1319069)) (node (lf 96718788214909369626001440) (lf 7896161313535881281566) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 9224371956382669815962) (lf 9150666044325327929434) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 140204713140443) (lf 891795198718820374) (lf 140204713140443) (lf 140204713140443))) (node (node (lf 59927477723179) (lf 7600815242275805528080) (lf 7748524314949199642662) (lf 59927477723179)) (node (lf 7969930299079227113608) (lf 9297942734051098345516) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1777873) (lf 17248698450) (lf 1777873) (lf 1777873)) (node (lf 3416479) (lf 134149948997646) (lf 3416479) (lf 3416479)))) (node (node (node (lf 113811198828687) (lf 3539273) (lf 135254024044626) (lf 113811198828687)) (node (lf 11437512784544570728470) (lf 6420178592157042720796) (lf 11437512784544570728470) (lf 11437512784544570728470)) (node (lf 16174948553) (lf 8855337975369133785142) (lf 16174948553) (lf 16174948553)) (node (lf 1080994218401956012) (lf 765703206922960934) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 102814874558603) (lf 3506553) (lf 1062939682080129046) (lf 102814874558603)) (node (lf 4094009373) (lf 8043708243428550230044) (lf 4094009373) (lf 4094009373)) (node (lf 5973385289) (lf 9298140907827865796680) (lf 5973385289) (lf 5973385289)) (node (lf 1684415537855774774) (lf 1157552661139882058) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 127005875314855) (lf 1117010368419266646) (lf 1062940782531280934) (lf 127005875314855)) (node (lf 9445588753034933305504) (lf 7822203205952626606120) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 14832804045) (lf 2105480) (lf 14832804045) (lf 14832804045)) (node (lf 68727731888189) (lf 115459727884370) (lf 68727731888189) (lf 68727731888189))) (node (node (lf 1433647) (lf 7822320286348798918672) (lf 9003074048749571244070) (lf 1433647)) (node (lf 129207314768011) (lf 7527172396562072010796) (lf 129207314768011) (lf 129207314768011)) (node (lf 1892551) (lf 747686058359308302) (lf 1892551) (lf 1892551)) (node (lf 3293463) (lf 93468823470106) (lf 3293463) (lf 3293463))))) (node (node (node (node (lf 13356032135) (lf 3260711) (lf 16778559610) (lf 13356032135)) (node (lf 7010555477762724118670) (lf 7600761203478323494936) (lf 8707809052178392956970) (lf 7010555477762724118670)) (node (lf 990906280989769924) (lf 7527082325669036064814) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 136904835670185) (lf 1157516373765963798) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 3557007385) (lf 3539287) (lf 891802895702867982) (lf 3557007385)) (node (lf 8120639541) (lf 8043537106642709839900) (lf 8120639541) (lf 8120639541)) (node (lf 134704470319301) (lf 9298276005921082507318) (lf 134704470319301) (lf 134704470319301)) (node (lf 1144046262452797614) (lf 1157533967294447658) (lf 1144046262452797614) (lf 1144046262452797614))) (node (node (lf 120958896832669) (lf 878285499884830736) (lf 9224281846451064619030) (lf 120958896832669)) (node (lf 4228309023) (lf 6420241643651337650206) (lf 4228309023) (lf 4228309023)) (node (lf 67626206978075) (lf 9371900865823608832078) (lf 67626206978075) (lf 67626206978075)) (node (lf 113643749955258445950943288) (lf 1157562558757945448) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 128104984289445) (lf 9150269686876188377104) (lf 945864784405479494) (lf 128104984289445)) (node (lf 127008023060679) (lf 8043681228427855724584) (lf 127008023060679) (lf 127008023060679)) (node (lf 14967038159) (lf 141303754063990) (lf 14967038159) (lf 14967038159)) (node (lf 2089087) (lf 134153573040244) (lf 2089087) (lf 2089087)))) (node (node (node (lf 900812294652559497) (lf 3506477) (lf 129753781469226) (lf 900812294652559497)) (node (lf 11879686313) (lf 7895918115857467949080) (lf 9224281872839343685702) (lf 11879686313)) (node (lf 14027448463) (lf 8855419035764380090414) (lf 14027448463) (lf 14027448463)) (node (lf 15906726059) (lf 90170288513050) (lf 15906726059) (lf 15906726059))) (node (node (lf 118207768879239) (lf 3178857) (lf 7748524301755060109326) (lf 118207768879239)) (node (lf 34638576050203) (lf 9371756723147742019612) (lf 34638576050203) (lf 34638576050203)) (node (lf 47834326425623) (lf 9298122885732774887482) (lf 47834326425623) (lf 47834326425623)) (node (lf 16174948529) (lf 141300801765450) (lf 16174948529) (lf 16174948529))) (node (node (lf 122606218043535) (lf 900827138327379996) (lf 9002758790178584969242) (lf 122606218043535)) (node (lf 516157) (lf 7600896314765679738910) (lf 516157) (lf 516157)) (node (lf 138003676356811) (lf 9372026969911710318676) (lf 138003676356811) (lf 138003676356811)) (node (lf 69827377979483) (lf 13288669254) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 96218878664843) (lf 9371648630159615164432) (lf 7748398214159633039398) (lf 96218878664843)) (node (lf 119310502125765) (lf 9150566937645734903848) (lf 119310502125765) (lf 119310502125765)) (node (lf 729121) (lf 17248370730) (lf 729121) (lf 729121)) (node (lf 1056893) (lf 1108015259832991852) (lf 1056893) (lf 1056893)))) (node (node (node (lf 96216999387275) (lf 3473729) (lf 134153707094086) (lf 96216999387275)) (node (lf 12685058213) (lf 8855337958876459368472) (lf 12685058213) (lf 12685058213)) (node (lf 7583965261) (lf 8043699249423435006004) (lf 7583965261) (lf 7583965261)) (node (lf 13429788191944845393964) (lf 141298654019626) (lf 13429788191944845393964) (lf 13429788191944845393964))) (node (node (lf 7969822190145161576584) (lf 3277173) (lf 9224416950041839468558) (lf 7969822190145161576584)) (node (lf 138001528610971) (lf 7822320292945868685340) (lf 138001528610971) (lf 138001528610971)) (node (lf 135804116066455) (lf 7896134315027861192776) (lf 135804116066455) (lf 135804116066455)) (node (lf 138555110105268) (lf 1062958370958917665) (lf 138555110105268) (lf 138555110105268))) (node (node (lf 98967590600869) (lf 954870335063883822) (lf 8560181047596826542106) (lf 98967590600869)) (node (lf 1564833) (lf 8855419026968287068190) (lf 1564833) (lf 1564833)) (node (lf 8389369947) (lf 9372063002007264231514) (lf 8389369947) (lf 8389369947)) (node (lf 138004481663163) (lf 90170289356826) (lf 138004481663163) (lf 138004481663163))) (node (node (lf 1351139265865973805) (lf 9150341744470226436112) (lf 7748542329347709157414) (lf 1351139265865973805)) (node (lf 50033081294923) (lf 7600869300864496861228) (lf 50033081294923) (lf 50033081294923)) (node (lf 1712289) (lf 17248911468) (lf 1712289) (lf 1712289)) (node (lf 3547567) (lf 91269531746326) (lf 3547567) (lf 3547567)))) (node (node (node (lf 7600842271574581174410) (lf 3293515) (lf 137454523727976) (lf 7600842271574581174410)) (node (lf 135802102669479) (lf 7379409283991684235292) (lf 135802102669479) (lf 135802102669479)) (node (lf 50033618231379) (lf 9371864823832450269238) (lf 50033618231379) (lf 50033618231379)) (node (lf 16175161551) (lf 1157533967026012198) (lf 16175161551) (lf 16175161551))) (node (node (lf 120407194820747) (lf 3244411) (lf 7305658333195195957270) (lf 120407194820747)) (node (lf 12685107373) (lf 8043735265026314502172) (lf 12685107373) (lf 12685107373)) (node (lf 5973286937) (lf 9298276015816687157320) (lf 5973286937) (lf 5973286937)) (node (lf 136905775440055) (lf 1157559258209747018) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 1035923583082487942) (lf 1144046259834699888) (lf 891806195714146346) (lf 1035923583082487942)) (node (lf 1728707) (lf 7379517376979811090472) (lf 1728707) (lf 1728707)) (node (lf 14832738461) (lf 141297311612950) (lf 14832738461) (lf 14832738461)) (node (lf 114852675792889672658419772) (lf 107763280707622) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 11142112670088899674126) (lf 7896161305839299887120) (lf 9224471006431507546150) (lf 11142112670088899674126)) (node (lf 8634058123378647646346) (lf 7822347323339725979692) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 15503777959) (lf 1157533965415399438) (lf 15503777959) (lf 15503777959)) (node (lf 3424537) (lf 115459056353306) (lf 3424537) (lf 3424537)))))) (node (node (node (node (node (lf 1597579) (lf 3277083) (lf 137449289236506) (lf 1597579)) (node (lf 11879702695) (lf 9298239956233342550032) (lf 7748524317148222898218) (lf 11879702695)) (node (lf 12249124504285802504266) (lf 9150548925446248644652) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 66527500509225) (lf 1157552657113350158) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 10035389090458612408334) (lf 3359055) (lf 137455329034356) (lf 10035389090458612408334)) (node (lf 16577388711) (lf 8043492070646436053020) (lf 16577388711) (lf 16577388711)) (node (lf 120410953392339) (lf 9298086854736732602422) (lf 120410953392339) (lf 120410953392339)) (node (lf 17114734799) (lf 1044926383820439590) (lf 17114734799) (lf 17114734799))) (node (node (lf 981886983952629915) (lf 3441021) (lf 7453250300183650320406) (lf 981886983952629915)) (node (lf 16980091061) (lf 9150566931048665137180) (lf 16980091061) (lf 16980091061)) (node (lf 14564384921) (lf 9371900864724097204300) (lf 14564384921) (lf 14564384921)) (node (lf 1144050661371723990) (lf 1157552661676752978) (lf 1144050661371723990) (lf 1144050661371723990))) (node (node (lf 1333096279248805926) (lf 6198790635077291409424) (lf 1098971778573565994) (lf 1333096279248805926)) (node (lf 116561924366530) (lf 9371765736944066543656) (lf 116561924366530) (lf 116561924366530)) (node (lf 6376087583) (lf 17248583816) (lf 6376087583) (lf 6376087583)) (node (lf 139105067245789) (lf 1107976776926019622) (lf 139105067245789) (lf 139105067245789)))) (node (node (node (lf 92919001325703) (lf 3457321) (lf 115459861659686) (lf 92919001325703)) (node (lf 7583703087) (lf 9297861658262689251352) (lf 945866985576218698) (lf 7583703087)) (node (lf 1695823) (lf 8043618181331607306286) (lf 1695823) (lf 1695823)) (node (lf 1117024664621220008) (lf 909815645481811990) (lf 1117024664621220008) (lf 1117024664621220008))) (node (node (lf 5704687645) (lf 3440993) (lf 1098968478562287630) (lf 5704687645)) (node (lf 12416639145) (lf 8043555121041219354652) (lf 12416639145) (lf 12416639145)) (node (lf 1098999269854716114) (lf 8855337977568157040698) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 1974385) (lf 1062942981353209898) (lf 1974385) (lf 1974385))) (node (node (lf 34636696870927) (lf 878288798956634136) (lf 945846092036718618) (lf 34636696870927)) (node (lf 12819325111) (lf 6862972508620426952734) (lf 12819325111) (lf 12819325111)) (node (lf 67626072694811) (lf 9371909873022863589454) (lf 67626072694811) (lf 67626072694811)) (node (lf 136905775554745) (lf 1157562559026380908) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 8560118009301034123428) (lf 6346382602065745772560) (lf 945866983428735050) (lf 8560118009301034123428)) (node (lf 7896134315035445444742) (lf 9298077839840896450600) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 17114587295) (lf 10805755926) (lf 17114587295) (lf 17114587295)) (node (lf 14093889002893308837950) (lf 1098987169857306694) (lf 14093889002893308837950) (lf 14093889002893308837950)))) (node (node (node (lf 13624369291) (lf 3359031) (lf 13557596234) (lf 13624369291)) (node (lf 16174686353) (lf 9371657641756916432920) (lf 9224471024023693590598) (lf 16174686353)) (node (lf 13893197967) (lf 9372026949020989390894) (lf 13893197967) (lf 13893197967)) (node (lf 16846250155) (lf 141300398768154) (lf 16846250155) (lf 16846250155))) (node (node (lf 118209782145159) (lf 3244397) (lf 7748542316153569624078) (lf 118209782145159)) (node (lf 94905178124558541550600218) (lf 7379535384781250838556) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 103366625961301253300994070) (lf 9371927876426256826426) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 66528305913909) (lf 141303754555510) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 8191210140627843072142) (lf 1144021518205829148) (lf 9002776804577094483994) (lf 8191210140627843072142)) (node (lf 499769) (lf 9150422816960100646942) (lf 499769) (lf 499769)) (node (lf 138003407855771) (lf 9371927891819419615318) (lf 138003407855771) (lf 138003407855771)) (node (lf 69827243630683) (lf 16375677044) (lf 69827243630683) (lf 69827243630683))) (node (node (lf 837765199746654346) (lf 7526983229984559317008) (lf 909834888009039910) (lf 837765199746654346)) (node (lf 119310502125705) (lf 9372062974519473537064) (lf 119310502125705) (lf 119310502125705)) (node (lf 1827025) (lf 13288874054) (lf 1827025) (lf 1827025)) (node (lf 2105593) (lf 93468018163726) (lf 2105593) (lf 2105593)))) (node (node (node (lf 113811198713999) (lf 3227975) (lf 129755928952906) (lf 113811198713999)) (node (lf 1098981675520925860) (lf 8855392002071987912728) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 14027448525) (lf 9371909858729212428340) (lf 14027448525) (lf 14027448525)) (node (lf 139104127639725) (lf 141300801503306) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 50031738724379) (lf 3309943) (lf 6125012669280108625942) (lf 50031738724379)) (node (lf 9224227824150619963546) (lf 7600977378459460927516) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 9076798002144061472918) (lf 8043744296414825070664) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 69827109511255) (lf 1126008766681628705) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 30239724216359) (lf 981891933633462330) (lf 9224434971037418749978) (lf 30239724216359)) (node (lf 2105533) (lf 9372026940224896368670) (lf 2105533) (lf 2105533)) (node (lf 8389369933) (lf 9372081032898448162936) (lf 8389369933) (lf 8389369933)) (node (lf 1144052309766652090) (lf 1107970179856252954) (lf 1144052309766652090) (lf 1144052309766652090))) (node (node (lf 130304812884139) (lf 7527082309176361648144) (lf 9224281855247157641254) (lf 130304812884139)) (node (lf 120410416455883) (lf 7896026213243641315372) (lf 120410416455883) (lf 120410416455883)) (node (lf 1925315) (lf 16510099574) (lf 1925315) (lf 1925315)) (node (lf 3408145) (lf 115458787917846) (lf 3408145) (lf 3408145))))) (node (node (node (node (lf 11208302727) (lf 3408159) (lf 13288898630) (lf 11208302727)) (node (lf 11745452199) (lf 6198808653873847435288) (lf 9076689890457726533674) (lf 11745452199)) (node (lf 130306155323595) (lf 9150566939844758159404) (lf 130306155323595) (lf 130306155323595)) (node (lf 1621361843598065704) (lf 1157560353694859278) (lf 1621361843598065704) (lf 1621361843598065704))) (node (node (lf 114908697059465) (lf 3195219) (lf 738675010813771790) (lf 114908697059465)) (node (lf 135802505322647) (lf 9371657643955939688476) (lf 135802505322647) (lf 135802505322647)) (node (lf 119861130453186) (lf 9150548930943806783542) (lf 119861130453186) (lf 119861130453186)) (node (lf 17114685615) (lf 1157559255793827878) (lf 17114685615) (lf 17114685615))) (node (node (lf 6241361947) (lf 3359103) (lf 909834886935298070) (lf 6241361947)) (node (lf 9298010295745849426076) (lf 9372026939125384740892) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 16711885001) (lf 9150666036628746534988) (lf 16711885001) (lf 16711885001)) (node (lf 1144050110474928310) (lf 1157560358258262098) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 92919941079177) (lf 6862873421732043227152) (lf 111063829086282) (lf 92919941079177)) (node (lf 1468220762757857351) (lf 8855274917277769089064) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 8523604047) (lf 141300801273930) (lf 8523604047) (lf 8523604047)) (node (lf 139104664527069) (lf 945849389363642410) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 110511187435657) (lf 3244331) (lf 135251071254566) (lf 110511187435657)) (node (lf 3288670225) (lf 6420178589958019465240) (lf 1107996572161851466) (lf 3288670225)) (node (lf 52232104534031) (lf 8855337970971087274030) (lf 52232104534031) (lf 52232104534031)) (node (lf 7315742763) (lf 1157552657650221078) (lf 7315742763) (lf 7315742763))) (node (node (lf 47830836387863) (lf 3539297) (lf 8707628892800135020558) (lf 47830836387863)) (node (lf 12416622745) (lf 6862972507520915324956) (lf 12416622745) (lf 12416622745)) (node (lf 1761367) (lf 7822347331036307374138) (lf 1761367) (lf 1761367)) (node (lf 13577380161131920359472) (lf 1157560355573907498) (lf 13577380161131920359472) (lf 13577380161131920359472))) (node (node (lf 52228882882575) (lf 900827138058944536) (lf 1125990077131866138) (lf 52228882882575)) (node (lf 12819292335) (lf 8043591150937750011934) (lf 12819292335) (lf 12819292335)) (node (lf 121510733439179) (lf 9372062995410194464846) (lf 121510733439179) (lf 121510733439179)) (node (lf 9445854497302812360920) (lf 9530572814) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 32438747504683) (lf 7526974222785304559632) (lf 1107996570014367818) (lf 32438747504683)) (node (lf 1646665) (lf 9298086847040151207976) (lf 1646665) (lf 1646665)) (node (lf 778321) (lf 1343521) (lf 778321) (lf 778321)) (node (lf 17114816703) (lf 1062960571861532746) (lf 17114816703) (lf 17114816703)))) (node (node (node (lf 25840603766799) (lf 3473723) (lf 16376168564) (lf 25840603766799)) (node (lf 1491124) (lf 7895981166252251250712) (lf 9076743951245441122378) (lf 1491124)) (node (lf 14966972559) (lf 7600896326860307644468) (lf 14966972559) (lf 14966972559)) (node (lf 68727060930637) (lf 1157536165243994138) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 963870386017198214) (lf 3441009) (lf 9076707889463073259534) (lf 963870386017198214)) (node (lf 103916399583387) (lf 7896044218846057807900) (lf 103916399583387) (lf 103916399583387)) (node (lf 119311441649815) (lf 9298276008120105762874) (lf 119311441649815) (lf 119311441649815)) (node (lf 1675405039931916340) (lf 1157536168196784198) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 270361) (lf 918841536971112478) (lf 909834887203733530) (lf 270361)) (node (lf 466977) (lf 9150485867354883948574) (lf 466977) (lf 466977)) (node (lf 9224371956933029675162) (lf 9298276023513268551766) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 13946297033705294348346) (lf 909805199181824014) (lf 13946297033705294348346) (lf 13946297033705294348346))) (node (node (lf 1053944579064422538) (lf 8043492064049366286352) (lf 1107993271613702182) (lf 1053944579064422538)) (node (lf 119310502109321) (lf 7600842279266732589100) (lf 119310502109321) (lf 119310502109321)) (node (lf 1810641) (lf 14093533217) (lf 1810641) (lf 1810641)) (node (lf 3252619) (lf 115458251046926) (lf 3252619) (lf 3252619)))) (node (node (node (lf 96217938911367) (lf 3424585) (lf 127557442535506) (lf 96217938911367)) (node (lf 65424633159703) (lf 9372080980121890029592) (lf 65424633159703) (lf 65424633159703)) (node (lf 14027432137) (lf 9372026952319524274228) (lf 14027432137) (lf 14027432137)) (node (lf 139104127393965) (lf 134151425392673) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 87421711769739) (lf 3424633) (lf 909817294749253654) (lf 87421711769739)) (node (lf 8389107771) (lf 9298077833243826683932) (lf 8389107771) (lf 8389107771)) (node (lf 5973401673) (lf 9371909869724328706120) (lf 5973401673) (lf 5973401673)) (node (lf 1684415537923154006) (lf 945866983227408458) (lf 1684415537923154006) (lf 1684415537923154006))) (node (node (lf 161631833538599) (lf 1144026468625399884) (lf 891803996690890790) (lf 161631833538599)) (node (lf 1450145) (lf 7600833269868454576168) (lf 1450145) (lf 1450145)) (node (lf 14832853197) (lf 134151224172660) (lf 14832853197) (lf 14832853197)) (node (lf 68727732084797) (lf 13154680968) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 8707709976289488486564) (lf 9150404794865009737744) (lf 9224317884044176670758) (lf 8707709976289488486564)) (node (lf 129206375243915) (lf 8043618180232095678508) (lf 129206375243915) (lf 129206375243915)) (node (lf 15638257863) (lf 725162012908371982) (lf 15638257863) (lf 15638257863)) (node (lf 3522833) (lf 137449020801046) (lf 3522833) (lf 3522833))))) (node (node (node (node (lf 13355835527) (lf 3162407) (lf 15839035500) (lf 13355835527)) (node (lf 12819226791) (lf 6862891440528599253016) (lf 9002920928561263624234) (lf 12819226791)) (node (lf 130306155323589) (lf 9372026947921477763116) (lf 130306155323589) (lf 130306155323589)) (node (lf 136905372803273) (lf 90170759233558) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 7674638256168252850312) (lf 3342675) (lf 9076491716680959082510) (lf 7674638256168252850312)) (node (lf 8120639543) (lf 7600815248872875294748) (lf 8120639543) (lf 8120639543)) (node (lf 134704738771155) (lf 9150666024534118629430) (lf 134704738771155) (lf 134704738771155)) (node (lf 15503843503) (lf 107763549347882) (lf 15503843503) (lf 15503843503))) (node (node (lf 120957017759898) (lf 3473791) (lf 8707773012386257649686) (lf 120957017759898)) (node (lf 4228341791) (lf 7895963155152276619294) (lf 4228341791) (lf 4228341791)) (node (lf 51133398278219) (lf 9372062994310682837068) (lf 51133398278219) (lf 51133398278219)) (node (lf 66528440295513) (lf 1157559260223012968) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 101716168335497) (lf 7822104113566684741648) (lf 135253084897398) (lf 101716168335497)) (node (lf 118211393167559) (lf 7527172394363048755240) (lf 118211393167559) (lf 118211393167559)) (node (lf 14967070927) (lf 134151224230004) (lf 14967070927) (lf 14967070927)) (node (lf 9445872513900345000124) (lf 108864805601350) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 900803498022609030) (lf 3391789) (lf 111062083518506) (lf 900803498022609030)) (node (lf 11879702697) (lf 7526983234382605828120) (lf 7748542346939895201862) (lf 11879702697)) (node (lf 114912858300559) (lf 8855401021365870575662) (lf 114912858300559) (lf 114912858300559)) (node (lf 1941739) (lf 1157560354231730198) (lf 1941739) (lf 1941739))) (node (node (lf 1252047979033116695) (lf 3260771) (lf 909834886398427150) (lf 1252047979033116695)) (node (lf 16711622809) (lf 6862999529118679597084) (lf 16711622809) (lf 16711622809)) (node (lf 65427317907539) (lf 8043735281518988918842) (lf 65427317907539) (lf 65427317907539)) (node (lf 16175177905) (lf 108864805806150) (lf 16175177905) (lf 16175177905))) (node (node (lf 86441664369572614550765582) (lf 1144021517937393688) (lf 7748380193164053757978) (lf 86441664369572614550765582)) (node (lf 17114325167) (lf 9150404802561591132190) (lf 17114325167) (lf 17114325167)) (node (lf 122610245066955) (lf 9298140914424935563348) (lf 122610245066955) (lf 122610245066955)) (node (lf 9445854496202495295672) (lf 11141185574) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 1342130966965354539) (lf 8043483056850111528976) (lf 1126029660221554796) (lf 1342130966965354539)) (node (lf 12101532535098593321030) (lf 9298122875837170237480) (lf 12101532535098593321030) (lf 12101532535098593321030)) (node (lf 761889) (lf 17248337958) (lf 761889) (lf 761889)) (node (lf 9445881521099733975230) (lf 1098993766927073362) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 1215997190170869775) (lf 3375425) (lf 115462009143366) (lf 1215997190170869775)) (node (lf 1387172460931514421) (lf 9371765728147973521432) (lf 9224471026222716846154) (lf 1387172460931514421)) (node (lf 7583965263) (lf 7600977391653600460852) (lf 7583965263) (lf 7583965263)) (node (lf 13429788193594314408012) (lf 1157560354500165658) (lf 13429788193594314408012) (lf 13429788193594314408012))) (node (node (lf 828750302635278472) (lf 3539313) (lf 9002956941965119864846) (lf 828750302635278472)) (node (lf 12819325083) (lf 9297996768450533867548) (lf 12819325083) (lf 12819325083)) (node (lf 135804116164807) (lf 9150503904843137646664) (lf 135804116164807) (lf 135804116164807)) (node (lf 136905641074869) (lf 1044943972181000225) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 1319065) (lf 1144021518340046878) (lf 1126007669317910554) (lf 1319065)) (node (lf 1564861) (lf 8043735266125826129950) (lf 1564861) (lf 1564861)) (node (lf 1810525) (lf 9298239996915272777818) (lf 1810525) (lf 1810525)) (node (lf 139105067032763) (lf 945838394247364630) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 1351112876781576234) (lf 7822176171160722800656) (lf 8707755006783841157158) (lf 1351112876781576234)) (node (lf 8560262142083443769480) (lf 9371729710346070769708) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 2105561) (lf 15570108449) (lf 2105561) (lf 2105561)) (node (lf 3449251) (lf 135249460641806) (lf 3449251) (lf 3449251)))) (node (node (node (lf 6420178585566483398790) (lf 3195211) (lf 137453047332946) (lf 6420178585566483398790)) (node (lf 12416639143) (lf 6641539521041959993372) (lf 12416639143) (lf 12416639143)) (node (lf 14027399313) (lf 9150485880549023481910) (lf 14027399313) (lf 14027399313)) (node (lf 1135037413930401964) (lf 1157518573862993958) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 120407060603019) (lf 3539321) (lf 1098968479099158550) (lf 120407060603019)) (node (lf 8389107757) (lf 8855364982673246896156) (lf 8389107757) (lf 8389107757)) (node (lf 8120901717) (lf 9371927884122838220872) (lf 8120901717) (lf 8120901717)) (node (lf 140204444672231) (lf 1062960569982205985) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 100617059360903) (lf 1144031966183538774) (lf 1107976778805067814) (lf 100617059360903)) (node (lf 1614019) (lf 8043564134837543878696) (lf 1614019) (lf 1614019)) (node (lf 16980353237) (lf 88520216608782) (lf 16980353237) (lf 16980353237)) (node (lf 68727329366109) (lf 127554355789928) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 26941189349415) (lf 7896107262643771342864) (lf 9076861025044543668262) (lf 26941189349415)) (node (lf 8634058124478226456770) (lf 7600977387255553949740) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 1892519) (lf 1157516373229092878) (lf 1892519) (lf 1892519)) (node (lf 3326231) (lf 13154598938) (lf 3326231) (lf 3326231))))) (node (node (node (node (lf 7305658333200028598407) (lf 3309863) (lf 93469628776486) (lf 7305658333200028598407)) (node (lf 1450033) (lf 7895909108658213191704) (lf 9224317886243199926314) (lf 1450033)) (node (lf 1062963875027697860) (lf 8043591159733843034158) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 1117024664621465800) (lf 765700457405693974) (lf 1117024664621465800) (lf 1117024664621465800))) (node (node (lf 5704491033) (lf 3391835) (lf 909817294212382734) (lf 5704491033)) (node (lf 3825541145) (lf 9297915703657241051164) (lf 3825541145) (lf 3825541145)) (node (lf 134704738771141) (lf 9372062982216054931510) (lf 134704738771141) (lf 134704738771141)) (node (lf 1080992568866095278) (lf 909820594022334506) (lf 1080992568866095278) (lf 1080992568866095278))) (node (node (lf 1302559) (lf 878287698908119056) (lf 9224434968838395494422) (lf 1302559)) (node (lf 8523341879) (lf 6862963501421172195358) (lf 8523341879) (lf 8523341879)) (node (lf 52232909905995) (lf 8043744299713359953998) (lf 52232909905995) (lf 52232909905995)) (node (lf 113643749955258445950812216) (lf 1157559260491448428) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 101716168319113) (lf 9297843639466133225488) (lf 1044943976207810630) (lf 101716168319113)) (node (lf 118210990497927) (lf 8855337967672552390696) (lf 118210990497927) (lf 118210990497927)) (node (lf 17114587351) (lf 137449759113338) (lf 17114587351) (lf 17114587351)) (node (lf 69827243728959) (lf 135253084668022) (lf 69827243728959) (lf 69827243728959)))) (node (node (node (lf 10403045515) (lf 3522861) (lf 134151828045866) (lf 10403045515)) (node (lf 11879686289) (lf 8043492068447412797464) (lf 9224317901636362715206) (lf 11879686289)) (node (lf 122609439695047) (lf 9298140893534214635566) (lf 122609439695047) (lf 122609439695047)) (node (lf 2056427) (lf 141298251284506) (lf 2056427) (lf 2056427))) (node (node (lf 118209782161559) (lf 3211625) (lf 8560181040999756775438) (lf 118209782161559)) (node (lf 67624193450011) (lf 6863008536317934354460) (lf 67624193450011) (lf 67624193450011)) (node (lf 65426781003799) (lf 9371909862027747311674) (lf 65426781003799) (lf 65426781003799)) (node (lf 9445818463007429755056) (lf 141301338636370) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 7010483411371519295630) (lf 918841536836894748) (lf 9076545766473557393434) (lf 7010483411371519295630)) (node (lf 516153) (lf 7822257243650597011486) (lf 516153) (lf 516153)) (node (lf 122610245001371) (lf 9372081013107238862932) (lf 122610245001371) (lf 122610245001371)) (node (lf 69827377979451) (lf 13557104714) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 102815948431499) (lf 6346391609265000529936) (lf 8707628905994274553894) (lf 102815948431499)) (node (lf 128106595147973) (lf 9298140890235679752232) (lf 128106595147973) (lf 128106595147973)) (node (lf 663585) (lf 1605665) (lf 663585) (lf 663585)) (node (lf 1056889) (lf 1126035155900645494) (lf 1056889) (lf 1056889)))) (node (node (node (lf 113809185431691) (lf 3506497) (lf 135253218738246) (lf 113809185431691)) (node (lf 16443220149) (lf 9298059816646293913624) (lf 16443220149) (lf 16443220149)) (node (lf 5436448785) (lf 9371864822732938641460) (lf 5436448785) (lf 5436448785)) (node (lf 139104396091627) (lf 13154680865) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 972878685320454280) (lf 3309941) (lf 9076861011850404134926) (lf 972878685320454280)) (node (lf 12550758555) (lf 7896107269240841109532) (lf 12550758555) (lf 12550758555)) (node (lf 9076798002144061571270) (lf 8855365006862502707272) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 136355885252788) (lf 1062958374515998790) (lf 136355885252788) (lf 136355885252788))) (node (node (lf 11544101029) (lf 1080971124630487086) (lf 9224263834251578359834) (lf 11544101029)) (node (lf 2105535) (lf 9150566932148176764958) (lf 2105535) (lf 2105535)) (node (lf 6241869853) (lf 9372081016405773746266) (lf 6241869853) (lf 6241869853)) (node (lf 1144052860663447770) (lf 747682209665957914) (lf 1144052860663447770) (lf 1144052860663447770))) (node (node (lf 97318390292645) (lf 9297915697060171284496) (lf 8560199068592405823526) (lf 97318390292645)) (node (lf 1486237360290627659) (lf 8043591158634331406380) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 9445732885817342951584) (lf 16375513121) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3383707) (lf 93468555034646) (lf 3383707) (lf 3383707)))) (node (node (node (lf 7600842271574581174406) (lf 3342667) (lf 134156257230956) (lf 7600842271574581174406)) (node (lf 12819292327) (lf 7526983236581629083676) (lf 12819292327) (lf 12819292327)) (node (lf 1522266157846528083) (lf 7896134305132256542774) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 16175161519) (lf 909818394999078950) (lf 16175161519) (lf 16175161519))) (node (node (lf 120409073901723) (lf 3277179) (lf 7748380190965030502422) (lf 120409073901723)) (node (lf 12685107357) (lf 9298113862040845713436) (lf 12685107357) (lf 12685107357)) (node (lf 8120901657) (lf 9372062992111659581512) (lf 8120901657) (lf 8120901657)) (node (lf 136905775308983) (lf 1157560357721391178) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 1035927981128999046) (lf 1135043458626453624) (lf 909820594223661098) (lf 1035927981128999046)) (node (lf 117111747322053) (lf 7600878305864728363048) (lf 117111747322053) (lf 117111747322053)) (node (lf 16980353181) (lf 17248321672) (lf 16980353181) (lf 16980353181)) (node (lf 114852675792889672658288700) (lf 891803994811842598) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 11142112670088899641358) (lf 8855391997673941401616) (lf 9224480013630762303526) (lf 11142112670088899641358)) (node (lf 8634058124478159274122) (lf 7896134299634698403884) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1908841) (lf 909815644944941070) (lf 1908841) (lf 1908841)) (node (lf 3473689) (lf 127553684439066) (lf 3473689) (lf 3473689)))))) (node (node (node (node (node (lf 13020250246) (lf 3293467) (lf 11141414950) (lf 13020250246)) (node (lf 11879702671) (lf 9372026932528314974224) (lf 8560181056392919564330) (lf 11879702671)) (node (lf 12249124504285802504266) (lf 9298122878036193493036) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 1621361844068098120) (lf 1062927584633036814) (lf 1621361844068098120) (lf 1621361844068098120))) (node (node (lf 10035389090458612408334) (lf 3440975) (lf 137455463252086) (lf 10035389090458612408334)) (node (lf 16577388695) (lf 8855148809891132719132) (lf 16577388695) (lf 16577388695)) (node (lf 981902380739748034) (lf 9371900852629469298742) (lf 981902380739748034) (lf 981902380739748034)) (node (lf 17114734767) (lf 1157552658723962918) (lf 17114734767) (lf 17114734767))) (node (node (lf 981886983818403978) (lf 3473789) (lf 9002776802378071228438) (lf 981886983818403978)) (node (lf 12684992669) (lf 9298140883638609985564) (lf 12684992669) (lf 12684992669)) (node (lf 14564368585) (lf 8855401037858544992332) (lf 14564368585) (lf 14564368585)) (node (lf 1144050661371723958) (lf 1157554860700041298) (lf 1144050661371723958) (lf 1144050661371723958))) (node (node (lf 1333122668064800809) (lf 6346364587667236257808) (lf 1107978977828323370) (lf 1333122668064800809)) (node (lf 1630279) (lf 7379535391378320605224) (lf 1630279) (lf 1630279)) (node (lf 6376054863) (lf 108862456791110) (lf 6376054863) (lf 6376054863)) (node (lf 139105067245757) (lf 1125991175435534374) (lf 139105067245757) (lf 139105067245757)))) (node (node (node (lf 110511187370119) (lf 3506473) (lf 127554489745446) (lf 110511187370119)) (node (lf 3288703017) (lf 9371648634557661675544) (lf 1044946177378549834) (lf 3288703017)) (node (lf 44535523139655) (lf 8855274920576303972398) (lf 44535523139655) (lf 44535523139655)) (node (lf 1925227) (lf 945844442500841494) (lf 1925227) (lf 1925227))) (node (node (lf 696373) (lf 3473761) (lf 1107975677817045006) (lf 696373)) (node (lf 12416639129) (lf 9297933718055750565916) (lf 12416639129) (lf 12416639129)) (node (lf 1098997070630109380) (lf 9150485882748046737466) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 13577380161132188991568) (lf 1157554858015686698) (lf 13577380161132188991568) (lf 13577380161132188991568))) (node (node (lf 52228882915343) (lf 878296495538143256) (lf 1044925283839049754) (lf 52228882915343)) (node (lf 12819325103) (lf 7895990176750040891422) (lf 12819325103) (lf 12819325103)) (node (lf 67626072629275) (lf 9150666037728258162766) (lf 67626072629275) (lf 67626072629275)) (node (lf 136905775456473) (lf 1157560360539963508) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 8560118009301034123400) (lf 6420169578360718196752) (lf 1044946175231066186) (lf 8560118009301034123400)) (node (lf 8486430125394151096454) (lf 9371864816135868874792) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 9371950412022486253726) (lf 17248206870) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 17114816759) (lf 1107994369112064070) (lf 17114816759) (lf 17114816759)))) (node (node (node (lf 13624500363) (lf 3424567) (lf 14094467154) (lf 13624500363)) (node (lf 12550856885) (lf 6715371531134182948888) (lf 8560235117180634153034) (lf 12550856885)) (node (lf 14966972615) (lf 9372062977818008420398) (lf 14966972615) (lf 14966972615)) (node (lf 15772246187) (lf 891797393312587802) (lf 15772246187) (lf 15772246187))) (node (node (lf 819742003801809030) (lf 3285391) (lf 8560199055398266290190) (lf 819742003801809030)) (node (lf 12685107371) (lf 7527109337371195686940) (lf 12685107371) (lf 12685107371)) (node (lf 103367511432038939215151126) (lf 9150666026733141884986) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 68727329169461) (lf 141304022990970) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1318945) (lf 878296495940796446) (lf 9076563780872066908186) (lf 1318945)) (node (lf 499761) (lf 9297996769550045495326) (lf 499761) (lf 499761)) (node (lf 138003407790235) (lf 9150666042126304673878) (lf 138003407790235) (lf 138003407790235)) (node (lf 69827243630651) (lf 16509894774) (lf 69827243630651) (lf 69827243630651))) (node (node (lf 1053944579064430763) (lf 7600770206279531741200) (lf 945863685028069414) (lf 1053944579064430763)) (node (lf 128106595147913) (lf 9372080988917983051816) (lf 128106595147913) (lf 128106595147913)) (node (lf 2105567) (lf 17248600134) (lf 2105567) (lf 2105567)) (node (lf 2105585) (lf 13154500622) (lf 2105585) (lf 2105585)))) (node (node (node (lf 96217938911371) (lf 3260743) (lf 134153975529546) (lf 96217938911371)) (node (lf 1499191) (lf 8855401009271242670104) (lf 1499191) (lf 1499191)) (node (lf 14027448521) (lf 8855419039062914973748) (lf 14027448521) (lf 14027448521)) (node (lf 139104396091597) (lf 141301338374226) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 50031738740763) (lf 3342711) (lf 765702106673135638) (lf 50031738740763)) (node (lf 4094124085) (lf 7822338307344378200092) (lf 4094124085) (lf 4094124085)) (node (lf 9076798001593970114710) (lf 8855401035659521736776) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 69827109511223) (lf 1126008769299300422) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 1324087980348211239) (lf 963880284506996808) (lf 9224480007033692536858) (lf 1324087980348211239)) (node (lf 1515697) (lf 9372080983420424912926) (lf 1515697) (lf 1515697)) (node (lf 6241755165) (lf 88520216551438) (lf 6241755165) (lf 6241755165)) (node (lf 2072701) (lf 1125984578365767706) (lf 2072701) (lf 2072701))) (node (node (lf 130304007577765) (lf 8043591143241168617488) (lf 8560235097389424853030) (lf 130304007577765)) (node (lf 113813212455051) (lf 9371765739143089799212) (lf 113813212455051) (lf 113813212455051)) (node (lf 15705358530) (lf 17248993398) (lf 15705358530) (lf 15705358530)) (node (lf 3440913) (lf 127553416003606) (lf 3440913) (lf 3440913))))) (node (node (node (node (lf 13355786375) (lf 3473695) (lf 13557334090) (lf 13355786375)) (node (lf 12819226795) (lf 6346382606463792283672) (lf 9224263843047671382058) (lf 12819226795)) (node (lf 121509793849541) (lf 9298140892434703007788) (lf 121509793849541) (lf 121509793849541)) (node (lf 136905372803303) (lf 1125977980355747854) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 792721505079378056) (lf 3227987) (lf 882790198889627662) (lf 792721505079378056)) (node (lf 9076653869361651826838) (lf 6346436651858344083484) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1744981) (lf 9298122883533751631926) (lf 1744981) (lf 1744981)) (node (lf 15772278959) (lf 1107976778603741222) (lf 15772278959) (lf 15772278959))) (node (node (lf 6241624093) (lf 3383707) (lf 1107993270539960342) (lf 6241624093)) (node (lf 1564735) (lf 9372080982320913285148) (lf 1564735) (lf 1564735)) (node (lf 14564270233) (lf 9298239989218691383372) (lf 14564270233) (lf 14564270233)) (node (lf 2039929) (lf 1126015363751493665) (lf 2039929) (lf 2039929))) (node (node (lf 128104447402149) (lf 7379382255796850196496) (lf 115461875597394) (lf 128104447402149)) (node (lf 179225630408775) (lf 9150422822457658785832) (lf 179225630408775) (lf 179225630408775)) (node (lf 6375989279) (lf 115459526557778) (lf 6375989279) (lf 6375989279)) (node (lf 139104664527037) (lf 1062942979675488298) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 110512261177481) (lf 3260715) (lf 137450094542886) (lf 110512261177481)) (node (lf 7583703081) (lf 6641539518842936737816) (lf 1126010970671366218) (lf 7583703081)) (node (lf 12322848423588720623686) (lf 9150485876150976970798) (lf 12322848423588720623686) (lf 12322848423588720623686)) (node (lf 8255266891) (lf 1062938032812687382) (lf 8255266891) (lf 8255266891))) (node (node (lf 47832447000599) (lf 3162467) (lf 9002776797980024717326) (lf 47832447000599)) (node (lf 16711622837) (lf 7527055294175667142684) (lf 16711622837) (lf 16711622837)) (node (lf 65426915254355) (lf 7896134307331279798330) (lf 65426915254355) (lf 65426915254355)) (node (lf 111225898279994892218925104) (lf 1125993376136511530) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 86441664234464075638292494) (lf 918841536568459288) (lf 882796796764799002) (lf 86441664234464075638292494)) (node (lf 12819292319) (lf 6863008537417445982238) (lf 12819292319) (lf 12819292319)) (node (lf 138003542139091) (lf 9372081009808703979598) (lf 138003542139091) (lf 138003542139091)) (node (lf 9445854497302812360888) (lf 10067443734) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 1342104577880981547) (lf 7600761199080276983824) (lf 1126010968523882570) (lf 1342104577880981547)) (node (lf 57729796874311) (lf 9298113868637915480104) (lf 57729796874311) (lf 57729796874311)) (node (lf 778273) (lf 1343649) (lf 778273) (lf 778273)) (node (lf 17114783967) (lf 1098989368880562250) (lf 17114783967) (lf 17114783967)))) (node (node (node (lf 43432789811215) (lf 3506491) (lf 16510386294) (lf 43432789811215)) (node (lf 1523892) (lf 7379481339386699038744) (lf 9224317903835385970762) (lf 1523892)) (node (lf 8191291231262545068174) (lf 8043618184630142189620) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 68727060930605) (lf 1157540563290570778) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 963870386419851398) (lf 3457393) (lf 9224281842053018107918) (lf 963870386419851398)) (node (lf 138001394393259) (lf 8043618171436002656284) (lf 138001394393259) (lf 138001394393259)) (node (lf 122609976631495) (lf 9372062984415078187066) (lf 122609976631495) (lf 122609976631495)) (node (lf 1675407238955171892) (lf 945864778902454305) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 270353) (lf 954870333990141982) (lf 945863684222763034) (lf 270353)) (node (lf 401441) (lf 8043699237328807100446) (lf 401441) (lf 401441)) (node (lf 9224371956933029609626) (lf 9372062999808240975958) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 13946306040904549089338) (lf 90170020921366) (lf 13946306040904549089338) (lf 13946306040904549089338))) (node (node (lf 1417261) (lf 9297870661063897497616) (lf 1126007670123216934) (lf 1417261)) (node (lf 128106595131529) (lf 8043564137036567134252) (lf 128106595131529) (lf 128106595131529)) (node (lf 2105565) (lf 14094180434) (lf 2105565) (lf 2105565)) (node (lf 3318163) (lf 127552879132686) (lf 3318163) (lf 3318163)))) (node (node (node (lf 113810124955783) (lf 3457353) (lf 129756465823826) (lf 113810124955783)) (node (lf 11437260579666835849238) (lf 6198817663272125448220) (lf 11437260579666835849238) (lf 11437260579666835849238)) (node (lf 16174948557) (lf 9372080995515052818484) (lf 16174948557) (lf 16174948557)) (node (lf 1135039063399416012) (lf 141303754293366) (lf 1135039063399416012) (lf 1135039063399416012))) (node (node (lf 102815008792731) (lf 3449251) (lf 945846091768283158) (lf 102815008792731)) (node (lf 4094074909) (lf 9371864809538799108124) (lf 4094074909) (lf 4094074909)) (node (lf 8120901719) (lf 8855419050058031251528) (lf 8120901719) (lf 8120901719)) (node (lf 1684415537923153974) (lf 945866981079924810) (lf 1684415537923153974) (lf 1684415537923153974))) (node (node (lf 100617059377319) (lf 963886881576763476) (lf 909818395200405542) (lf 100617059377319)) (node (lf 2105521) (lf 8043555127638289121320) (lf 2105521) (lf 2105521)) (node (lf 16980353243) (lf 137449759055994) (lf 16980353243) (lf 16980353243)) (node (lf 68727732019293) (lf 108862658117702) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 1062952877965025450) (lf 9371765723749927010320) (lf 8707908129171172032550) (lf 1062952877965025450)) (node (lf 129207314800843) (lf 9297996777246626889772) (lf 129207314800843) (lf 129207314800843)) (node (lf 15638257831) (lf 1157507577135939598) (lf 15638257831) (lf 15638257831)) (node (lf 3211543) (lf 11007115290) (lf 3211543) (lf 3211543))))) (node (node (node (node (lf 11208417415) (lf 3211559) (lf 16375906420) (lf 11208417415)) (node (lf 11745419407) (lf 7379400274593406222360) (lf 9076707904856236048426) (lf 11745419407)) (node (lf 130306960629957) (lf 9372062976718496792620) (lf 130306960629957) (lf 130306960629957)) (node (lf 136905372803241) (lf 141298251251734) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 936845490254913672) (lf 3424599) (lf 765702106136264718) (lf 936845490254913672)) (node (lf 3825639465) (lf 7822176177757792567324) (lf 3825639465) (lf 3825639465)) (node (lf 121510330785989) (lf 9298239977124063477814) (lf 121510330785989) (lf 121510330785989)) (node (lf 17114456239) (lf 141300398899242) (lf 17114456239) (lf 17114456239))) (node (node (lf 990895282853224602) (lf 3506559) (lf 9002920917566147346454) (lf 990895282853224602)) (node (lf 8523341883) (lf 8043537107742221467678) (lf 8523341883) (lf 8523341883)) (node (lf 51133398278171) (lf 9372081008709192351820) (lf 51133398278171) (lf 51133398278171)) (node (lf 66528440295481) (lf 1157560359734657128) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 128104447402121) (lf 7895891089861657165840) (lf 137452108152954) (lf 128104447402121)) (node (lf 127007486189767) (lf 7600959370658021179432) (lf 127007486189767) (lf 127007486189767)) (node (lf 17114587355) (lf 141303619846260) (lf 17114587355) (lf 17114587355)) (node (lf 9445872513899808129212) (lf 111063828856906) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 900812294115631238) (lf 3440941) (lf 115460130095146) (lf 900812294115631238)) (node (lf 11879702673) (lf 7600770210677578252312) (lf 8707773038774536716358) (lf 11879702673)) (node (lf 14027448519) (lf 9150548926545760272430) (lf 14027448519) (lf 14027448519)) (node (lf 16846266603) (lf 1125988427595989014) (lf 16846266603) (lf 16846266603))) (node (node (lf 100615985504407) (lf 3309923) (lf 1098986070748332046) (lf 100615985504407)) (node (lf 1531963) (lf 7600869292068403839004) (lf 1531963) (lf 1531963)) (node (lf 52232641470487) (lf 8043744288718243676218) (lf 52232641470487) (lf 52232641470487)) (node (lf 16175145169) (lf 108864805544006) (lf 16175145169) (lf 16175145169))) (node (node (lf 87421577519247) (lf 878288799225069596) (lf 8560036932408750424090) (lf 87421577519247)) (node (lf 17114325151) (lf 7379535385880762466334) (lf 17114325151) (lf 17114325151)) (node (lf 138003676356819) (lf 9371927890719907987540) (lf 138003676356819) (lf 138003676356819)) (node (lf 2056315) (lf 11409621034) (lf 2056315) (lf 2056315))) (node (node (lf 1342130966965370923) (lf 8855139796094808195088) (lf 1126035157779693686) (lf 1342130966965370923)) (node (lf 1477237858288402505) (lf 9371909852132142661672) (lf 1477237858288402505) (lf 1477237858288402505)) (node (lf 729169) (lf 11408850977) (lf 729169) (lf 729169)) (node (lf 2105473) (lf 1108000966181830738) (lf 2105473) (lf 2105473)))) (node (node (node (lf 1216014783430770703) (lf 3408193) (lf 127556637229126) (lf 1216014783430770703)) (node (lf 12416622757) (lf 7379535382582227583000) (lf 9224480033421971603530) (lf 12416622757)) (node (lf 5436465169) (lf 7822338320538517733428) (lf 5436465169) (lf 5436465169)) (node (lf 13429788193594314407980) (lf 1157562553523453978) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 972865490711134344) (lf 3178869) (lf 9076743918260092289038) (lf 972865490711134344)) (node (lf 16845889723) (lf 9371783744745506291740) (lf 16845889723) (lf 16845889723)) (node (lf 118211661586583) (lf 9298077857433082495048) (lf 118211661586583) (lf 118211661586583)) (node (lf 139104664330421) (lf 1044943976006484038) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 1319057) (lf 954870334661230632) (lf 7453376403172240179226) (lf 1319057)) (node (lf 1564857) (lf 8043744273325080887326) (lf 1564857) (lf 1564857)) (node (lf 6241869909) (lf 9372026973210245202010) (lf 6241869909) (lf 6241869909)) (node (lf 140204578791643) (lf 1044917586049695766) (lf 140204578791643) (lf 140204578791643))) (node (node (lf 11068532865974057410602) (lf 7895963147455695224848) (lf 9002902911963730853926) (lf 11068532865974057410602)) (node (lf 8560262142083443753096) (lf 6862999537914772619308) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 1777825) (lf 17248878696) (lf 1777825) (lf 1777825)) (node (lf 3482023) (lf 137448483930126) (lf 3482023) (lf 3482023)))) (node (node (node (lf 7600770206283894702214) (lf 3244363) (lf 129757942218856) (lf 7600770206283894702214)) (node (lf 12416639127) (lf 6715326497336932417564) (lf 12416639127) (lf 12416639127)) (node (lf 16174948497) (lf 9371846809433940754486) (lf 16174948497) (lf 16174948497)) (node (lf 1135039063399170220) (lf 141300398866470) (lf 1135039063399170220) (lf 1135039063399170220))) (node (node (lf 120409073885339) (lf 3187075) (lf 1107975678353915926) (lf 120409073885339)) (node (lf 8389107741) (lf 9371873816738053865500) (lf 8389107741) (lf 8389107741)) (node (lf 5973385241) (lf 9298239987019668127816) (lf 5973385241) (lf 5973385241)) (node (lf 140204444672215) (lf 1157554860163170378) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 819750800968704134) (lf 1117024662070427760) (lf 1125991177314582566) (lf 819750800968704134)) (node (lf 1630403) (lf 8855220874082240544808) (lf 1630403) (lf 1630403)) (node (lf 14832803997) (lf 141296774742030) (lf 14832803997) (lf 14832803997)) (node (lf 68727329366077) (lf 135250937184374) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 34637770743847) (lf 9150485859658302554128) (lf 9224434977634488516646) (lf 34637770743847)) (node (lf 8043708269824413548682) (lf 9150503889449974857772) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16577781959) (lf 1157518572252381198) (lf 16577781959) (lf 16577781959)) (node (lf 3375385) (lf 108861986488346) (lf 3375385) (lf 3375385))))) (node (node (node (node (lf 84122371432583) (lf 3326247) (lf 13154697254) (lf 84122371432583)) (node (lf 3288719405) (lf 8043483061248158040088) (lf 9224434979833511772202) (lf 3288719405)) (node (lf 1062970472298815690) (lf 9371756733043346669614) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 1117024664621465768) (lf 1157518572789252118) (lf 1117024664621465768) (lf 1117024664621465768))) (node (node (lf 434201) (lf 3318163) (lf 945846091231412238) (lf 434201)) (node (lf 8120639529) (lf 6641602571436743295004) (lf 8120639529) (lf 8120639529)) (node (lf 134705007206597) (lf 9372080996614564446262) (lf 134705007206597) (lf 134705007206597)) (node (lf 1144046262452601006) (lf 1157536166317735978) (lf 1144046262452601006) (lf 1144046262452601006))) (node (node (lf 17044242358287) (lf 878288798419763216) (lf 107763146637338) (lf 17044242358287)) (node (lf 4228243487) (lf 7895981169550786134046) (lf 4228243487) (lf 4228243487)) (node (lf 67626341195803) (lf 8855401038958056620110) (lf 67626341195803) (lf 67626341195803)) (node (lf 113643749955258445145505848) (lf 1108015258624950305) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 128105521160357) (lf 9371630615761105649680) (lf 1098987171736354886) (lf 128105521160357)) (node (lf 127007083520135) (lf 9298059825442386935848) (lf 127007083520135) (lf 127007083520135)) (node (lf 14967038111) (lf 141304022499450) (lf 14967038111) (lf 14967038111)) (node (lf 14093889002893577470014) (lf 909835985507401798) (lf 14093889002893577470014) (lf 14093889002893577470014)))) (node (node (node (lf 11476787339) (lf 3359023) (lf 135251339690026) (lf 11476787339)) (node (lf 16174686381) (lf 8855148807692109463576) (lf 8707908146763358076998) (lf 16174686381)) (node (lf 113813078204559) (lf 9371927869829187059758) (lf 113813078204559) (lf 113813078204559)) (node (lf 1925323) (lf 1157516374034399258) (lf 1925323) (lf 1925323))) (node (node (lf 100615985488007) (lf 3260777) (lf 9002902898769591320590) (lf 100615985488007)) (node (lf 67623924883483) (lf 7896026204447548293148) (lf 67623924883483) (lf 67623924883483)) (node (lf 65427317907527) (lf 8855419042361449857082) (lf 65427317907527) (lf 65427317907527)) (node (lf 2007157) (lf 141302815031400) (lf 2007157) (lf 2007157))) (node (node (lf 8191075032088930599054) (lf 927848736091652124) (lf 9224119719063502241818) (lf 8191075032088930599054)) (node (lf 516145) (lf 7896044219945569435678) (lf 516145) (lf 516145)) (node (lf 138003676356763) (lf 8855419057754612645974) (lf 138003676356763) (lf 138003676356763)) (node (lf 68727732002907) (lf 14093975634) (lf 68727732002907) (lf 68727732002907))) (node (node (lf 129205167038635) (lf 6420178585559972954128) (lf 9076563787469136674854) (lf 129205167038635)) (node (lf 110514274869385) (lf 9371927866530652176424) (lf 110514274869385) (lf 110514274869385)) (node (lf 106390194915959185433296928) (lf 1605793) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 1056881) (lf 82472901722126) (lf 1056881) (lf 1056881)))) (node (node (node (lf 113809185431687) (lf 3522881) (lf 137452242026566) (lf 113809185431687)) (node (lf 16443154597) (lf 9371864807339775852568) (lf 16443154597) (lf 16443154597)) (node (lf 7583965257) (lf 8043708256622689763380) (lf 7583965257) (lf 7583965257)) (node (lf 132507057873101) (lf 17248583844) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 1269787) (lf 3211639) (lf 9224434964440348983310) (lf 1269787)) (node (lf 16845856939) (lf 8043681221830785957916) (lf 16845856939) (lf 16845856939)) (node (lf 8191327264458147414166) (lf 9150512912042392404040) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 138554908508340) (lf 1157554859894734918) (lf 138554908508340) (lf 138554908508340))) (node (node (lf 12080971941) (lf 954870335600754742) (lf 8707908122574102265882) (lf 12080971941)) (node (lf 1548473) (lf 9298140884738121613342) (lf 1548473) (lf 1548473)) (node (lf 6241820749) (lf 9298276037806919712880) (lf 6241820749) (lf 6241820749)) (node (lf 1144052860663447738) (lf 891797397742075930) (lf 1144052860663447738) (lf 1144052860663447738))) (node (node (lf 130304007577771) (lf 6862963493724590800912) (lf 8707773021182350671910) (lf 130304007577771)) (node (lf 1486246156383649867) (lf 9371756731943835041836) (lf 1486246156383649867) (lf 1486246156383649867)) (node (lf 2900074) (lf 16375881844) (lf 2900074) (lf 2900074)) (node (lf 3211535) (lf 13154566166) (lf 3211535) (lf 3211535)))) (node (node (node (lf 7600842271574514024582) (lf 3391821) (lf 135255768875116) (lf 7600842271574514024582)) (node (lf 12819292311) (lf 7600770212876601507868) (lf 12819292311) (lf 12819292311)) (node (lf 185823237144659) (lf 8043708257722201391158) (lf 185823237144659) (lf 185823237144659)) (node (lf 17114734823) (lf 1157536166049300518) (lf 17114734823) (lf 17114734823))) (node (node (lf 120409073868939) (lf 3375485) (lf 8707610882799672016918) (lf 120409073868939)) (node (lf 16980091067) (lf 8043744272225569259548) (lf 16980091067) (lf 16980091067)) (node (lf 14564384981) (lf 9372081006510169096264) (lf 14564384981) (lf 14564384981)) (node (lf 140204310323383) (lf 1126010965704917025) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 1035927981531652230) (lf 1144052856904466556) (lf 945849391242690602) (lf 1035927981531652230)) (node (lf 954875284611965122) (lf 7896026211044618059816) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 6376087639) (lf 141298385354790) (lf 6376087639) (lf 6376087639)) (node (lf 114852675792889672121417788) (lf 909818393321357350) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 97318524510375) (lf 9298113855443775946768) (lf 909834888277475370) (lf 97318524510375)) (node (lf 1679437) (lf 8043708252224643252268) (lf 1679437) (lf 1679437)) (node (lf 66528037642313) (lf 945844441963970574) (lf 66528037642313) (lf 66528037642313)) (node (lf 3490073) (lf 129752707727386) (lf 3490073) (lf 3490073)))))))
set_option maxRecDepth 524288 in
private def p35814 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x113a9b5c6410d35294651b804d14a14da642b8352a4d7177c93581b2a6c3119c9b085dca6cf096c1b9536586ea0e0a9a6d34d06a54d8e0ac81a8a6c30eec227535f86ee0e64003535d889e18fc34d535b8606046a9acc7db11594d5e3ea88ec901316fc404890311454d5648188349153054c2bd81188fb31f6445485bea6a716fc45087dd8fba243497c488385ea220a9a8c5c3089d4d3e1cc801c9107159432981db081220ec4558882a69b21549a5c90f12191fbe47c87eea69346cc29191aea68f240c4215345834e006c1ea53438a1a1cca9a0c25b02c1200e075888f11c2200a99fc20903994cf631b8674a6770b5c99cc27d04a14cde30d8734a66b290c3618a40a66718dc33953319b6236bc1b9532f84760c040ac81eaa65b19142f3532b860208ec1b940d582aa035209ec15102794ca631b85e6a64f15e43cc4e759ce639d41b953258036001a991c63d26214c8631983df25334a640da531f8c5a06d298ec63d0bea179a98dc15501b54c6631691a8a62f0544194813ca62b0dd42f35313a57e223a962c4bb258a0e42988c5f30bcd4c3e32385e6a61b19042f3530b8c8238f2984d087260f18fc1bc8e3ca60b0dd471e44b786f2191c1fe44b1896e12c42df53038f4e17c4386530186ea4bea97fc63f0bcd21264878848a5fb190416f81cca5f718f42f343a386ee0e8a3d2c7b90b1a1e9297cc7b90f494bde4818808a5eb1efc35692f386a6233c468885aa5db1eec3df8656a5d3223c967c8e111f54a861ba83bd0745221648788848f9f120444986cf0f9e237271ec5f10bcd230e47b88c29c03097c12547c98f92230c32a4d5da55a05a2668c8b10bbd30ce2f8870a971f206c3f8c8c70fe12e363e18bd118652e1e29292c88e9717641b8836f01251cfe3e187c10e7e1d043a3874b1ab91d163e387c5171e2e1c2ff8b8c8e7f1f0c3e08745198a1cfc66847458e8a1ce466147cb82c61f1c3e187c10b9e171c1b7835d0c7a1d743af82df0f961a6434d821b00d601c4222854b10ef0dec0034869913e21a23e5c63d0f861f043af82df056e21dc7208e010f96060471e92a102b949e63e692789c031f0c3e0875f05be3904319862d1c9a394c9558e448f9717c443b8e5525d218f43e187c10eba1f1c9678e4d0a82393c25c92ed10561f2c40b886302d238041c952ed8be221dc72a863d0f861f043ae92cf1c9a150472792e909721d7c16f8e41056e144c3e392eb1be2111434f81f302d21f4640f84830fa22252975c1f9036d4b3e43b863d0f861f043af82df1c820adc3ae85130f8e4b3c3e387c1105620c43e587cf102e21ec0b483e31c0307cc212869e90ef18f43e187c10ebe0adc70087c710ee1a7c0f992ed25e620b43e688b325d6177a979c7c70f8606dc0d786330c5a073c3388ef6a5db18f43e187c10ebe0b7c6dd48778c7a1f0c3e0875f05be36ec70084250c7a1f0c3e0875d0a264bb43e6887725d60f8c6e552f1800e00240d352eb9c024baa977c36f06ca07aa976c8b30bbe4bae3198dcaa59f06dc0f9869f084a4a1a700d2e90bd217cc2f885e30c7a1f0c3e0875f05be0adc3ae851302c61f1c2ea85c706de0d742a084dd1c024bac97684b92592120c212888d111e1a7c3e587cd0436205c431880302da05a41c8826704da4b2c9678e2ca5971f1c3e292caa5db144c97582b702c61f1c3e0836f06ba3ab4976869f043601049408d9aa5db1f1c3e1842507ca19bc9688f21071e18b443581b710671f4441952eb8f8e1f040f9869f084a11149648ead03f23832700c63d0f861f043ae85410ebe0b7c15b87c71d424bac0f981f90d3e111470052eb9d424bac3168f0725563af2975d2771d414ba631e87c30f821d7c16f85f31d360adc3ae851325d249dc319862d1d9a3b7c9558eb8a5d317cc3e387c103e607e434f8dfb084a111476692e78c664a1a972c3e3253206da971d28b071d4b863e8881ea5bf207c1c992dd8fa221aa3efc8f90fbd4b6e26b8019019d4b660c0815d1cdd4b0621592c0a5af1f1c3e2861d0c3e0eb40c0838f25ab05a4434889f10394b4e2f4861ca5a30eb41c08ec4a59f0044075811d019d32563e387c50c06181464a52cda5860e4a965c6030c0a351a964c4b9258f0e4c962c4832587218c47c888ca58318ac94352bf91c221da955c7c70f864aaa958c7c70f864ac295ec4ad09054aee1ea92b98016001a95bc89f112522d645a85dea56b177c24088b5916a4ace4638890a563078c33852af877a1872956c5df102e23e445852ab882219ba954c007037a0582953c8b50bbd4a963159294a4d349a443b52a380460252950c1cf24db49b40da529f87fe4a52623c6eb188d34b63748d2ca53b1f143e1825f0db54a1e94783e297a31f1c3e1928717a14a6e1bd85e6a53320c494bc89f10f54a5694783e0a52720ac3e5881702d14a4600a8006a51f49cc43b528d84ce05b2945d27b10e94a263e287c109aa1c12943c7c70f8619443298c4297a32f4c3268bd0a50b09b40b552838022001a940c009000d49fe2ef839324fb22c493dc8f910c549e641681b4a4ef177c93581b6a4eb23844165267a4ce06da939c7cd24e322cc2ef526f8e0a0a1c26f526d8bbe49ae416926991c222ca933c16d24cb20ac931c8f9102d49863e387c1041a1a6a92fc6711d1149762fc8706a4b7117c11786030d59) (ReplayFast.packedGroup 6 0x34563e387c30f8234549ee8d62a7d7011c0f753e98c0a2f0a9f3c60117414f9667f93e38bfe36429f0c7c50f861f046b286e91aa14f763288c189a2b1f1c3e0864d0ca63052688c4630d5933661e7838097f31f1c3e285ef032e187a52fc7c127721f1c68887c31a2e0d941b78a5f03e22fe264cc7db0fd90e2e1c58ba7a4fa177a52fd3b90f8a1f0468a87c71a2217642ea85cf06e20dbc1b58365193217f42ff860119b22e9c9ee81ef02b2317408d8aef14be0f540d385fb24c1297e018809b14bd49863209260a68b17642ea836f06d600a49a253df8036069a9eec7c10f8e34449dc87c317f2345a9eac5d906e20dbc0178096a5e31f1c3e292689933375c3e287c7193249a62f4861e99331f0464c8c5d27721f0c68b87c71a2205645fccb8517f132763e387c50bde063c30f4c99a53a1f143e08d150f86345c3618de2992722bc2ef4c778bbe49a41ef4c4b8fae233a5f3c36f06ca07c25c2c64f1bb52956004803890df234443749ef90da23bc46647d58026001a2dbc36f06d64bc207ac7c70f8a1f0c3e087b7193e326464e882518ee117c27c85ff01ea2f9c115864f0d5e23343ea886d076d03d63e087c5193a1f0c64f89ef0d86312c07a8a5505421f1c64c882518ee17fc27c845f0b6e0dbc1b281f102b20edc5c28873045e2b0e0c387db105127be3e087c5193a03d452a82a10f8e32644128c7712c717fc27c845f0f6e232e39082f591e21f5c43783b681eb03d42db87c112c60dbc1b293db04a206f40f740f581ea1f043e38c990f8a32744128c770bfe16dc3e18c9f0baa0dc41b5836517ce193c7898f1d0d86312c13280dd022f06840ae40f58f821f1c64c87c5193a209463b85ff09f2117c3e18c9f12c61edc2ea85cf06e20dac1b286bf13de2f9c115864f05ea1abc46588cd0fa61f5448088ed0f021c842b4855b05422b0c6498a55022e037406c80f5257127be9ea87c50f861f1c41286db0c4a16dc1b7836513dd4f6e9e18006a7ab1f043e38c990f8a32744128c77190f17fc6eb4c7b86fa12aa412c7c1104a31ec3e087c719321f0c64f864d0b6e376a412c7c10f8e32643e28c9d104a18045c285b70bb2173c211837d190d365e0228006990f1f0c3e08c9f0f8a327464386c10b6e1f1c64c836f06ca376c6f1864f0dc22f9c4f7c15903e120962db87c10f8e32643e18c9f0bb2173c9ef864d18f627bc41293db084527be3e087c5193a17541b8836b05424f749ea48258f821f1464e8c870f86327c36088250db2365a412c7c10f8a327464384f50f86327c36087b70e4223c43eb88250f8e32649ef864d18f6193c5f385b70bb2173c1b7836513de108c0f883cf1e2a061c370815917094f7e2db8d931e260f3c76053dd853e0a845c2803114a927be1178231170a00bc4f753db8b6e1f043e38c990f86327c1be8c7b0c9a364c1e78f12a7af149c77853d38462118c35753cd85e21e029e4c903120116de9eb87c10f8e32649e68b85045e1f1464e829f279219243db93d30e4216dc35793d9919a1f544118186a7af4f3431a87c70f8619c40e7866f27921f043e28c9d193e17542e7836b06ca1afc36086c3190e312c255826508220df412892b10c4a0adc7518ef30c6649b29eac0dd14a94f4e3e087c7193208bc3e28c9d053e4f2447887d7104a061a9e6c7c70f8618d433893c90f82258c3e293cd0db6179c0ac85e91cd14f363e093cd0f8e1f0c31a867106d60d949e993d118954f4e3e087c5193a1f1c3e193c9193e1b0c9698f14a79b18d43e08963279a184e30985e6a79b1f0431a896304a209343e387c306de0dac3388159035200a400381bd265d4f263e087c719321f1464e85ff18ee18d43e193c90ce219bc9e6837d0f861f0464f87c5193a321c3608de2a79b1f043e38c990f8a32743008b8506d60d949e693d182b209929e7c7db10014f363e087c5193a1f0c64f8c4b0d863b0a9e4c7c10f8e32643e28c9d0bfe31dc3008b850bfa18d44b187c30bb2175433893c907a21f143e1836f06d6179c36d85fb279705640d253c98f8e1f0c31a866f0f8232643e28c9d0bfe31dc9e3c37d0db14f1607286a18e86395a34fc6a10bc21a7a9e1c5d506e20dac06c800b01b94f062e7837106ca046a9dfc2e104a14ef601e8108a777376c9dcc7c70f8618d433740ff81fe001a9dbc5f10d314ed63e187c10c7a1d7a9d9c2e102014ec62f983aaa75f1f143e085f10e094eb6956816ca7571f0c3e0875d0a8a1f2a96ec81f25ba0e429d4c36f06ba006c00a821aa74f0dbc1ae80170022086a9d2c4d707551f360d9882d0f9a22cc9d053a3807a001a9d0c6330bbd49ae0e7926aa73f1f1c3e1863b0cdd4e763e085a10bb903e619480f902854e6e30b8734a73308ec0ac81a2954f4e6417682e9154d4e6655082f515a94e5e3de84ef0afe16fa1d5c37707554dfe236937ea6bb171c3e0935ca6bf119c003935f06ea0f4a9cac35d0b8e050a9c9c0f3000d4e460a9811aa71f16fc3d0934b11414e360a98118a7170c0c9c4c1530aee046a9c3d34d0f494e160a982fd064a0dca9c1c051009e28b29c0c23303dd4dfe1be83d2a6fb218c1c8537b8a0e12929bcc37508ce16549b793610bba0f9428383848d7b1f1c23986bca6ef36fc6e08372a6eb171c2e48372a6e70df42b9841aa6e31f1c35e536f8ad615b41c2536d87ca)) (q (ReplayFast.packedGroup 6 0x1f1c3e285d90b8e113c2f483990c392ace26b80c892f70ddc1df838092031f0c3e093e11aa202bc71a481390262c2456b80e71519204e5b08b4901c633123edc37726210a5614a8377000d0fb61be8422852b0dbc1b283ed007e240414a47d783e61a7a350c7db10250a561f68041007e173c1b28371052a046435f83770f8e1f143e187c10bb2171c1ae8ab30bc21b6458686770c6e106c9b9854f05ca50441d3805d00d201ac4bd87d70d42372c6dd8dab1ba606b42918cc48d431f0c3e08c19164630443508bf08faf1f0455487d7035a2b5a586c0410bb2173c0e04ab38082173c2ec81c113771f1c3e1867087db0a5455989bb11d60f9c1f68b0c91d71f1c3e188eb14bd26ee2ec85cf009226ec0e0c41f0382297a4ddc7c70f8618ec33847d781721f0c3e08b0f13762aa455382310c9e305448387d71072075a60ac7c30f822c3c3db85cf0b8e1e043bd855b0e6e153c5844bc3a5e61aba559cab303764daa5c9c0b90f8a1f04667860117252d8607280e116c12ace14a87c70f860dbc1b2804903de18e433783e7161925ee3e0897b15652d9615f81b4961b1f1c3e08a6b8be61a624bdc7c30f82312461f93c518550a5614a897b2775281e0b28e8692f70d942e78045008617641b787c70f86107c31a867112034a740f540b98f8e1f042e7837106ca02e408d8b0c91d719dc0e040b98f821f1c05c809914d5215e0f58670817302e405493fa90871c0c2f347d38bd6179a05cc0b906de0dac1b2835d2661070668a8dda8177002441a40b983824ee43e387c10f86358c3e28d6105ee02e43e989010ad21edc0e086490f021b0469d86bf017617542e78c7a838302ec6b987c10f8e25ec2ec85d50b9e0dc41b7836b06ca0704211841f06fa34ec04e8a6b01b200c495c93eb02b920360238006838335cc52f87c70f821f0c6b1897b06de0d944068da71bb6002c3b48d15000e37ac0f781c1037a1d7a41ac03f000d203694e8de283ab0dbc1b5836506ba4dda05dc0b90fa624043e187c10f8e358c17b856912f61f146b087b70bb2173c05d8d3b0d821e0432483830846297c68a8ec30dc205640ea42958c9217642e7836f06ca010c02281ef083e345452f40bb81721f4c42187c30f821f1c6b182f70f8a35840ea80bb18da1b0c14d825483ab1f1c3e087c51ac24f9ca0b40bb9ae602e43e98901106a1f043e38159031a068460a81d5253a1f1c3e0897b0baa173c2558381017616da0eac7c30f821f1c6b182f70bb20dc41b78093140e08a46da81d51b4606aca0540bb8f861f043e38d6305ee15a43db85d90b9e171c1b2835d007e00f4020841f0c9219c43bf86370a9e0b94a0640b98f821f1c0a587c51ac21fe405c8a6b09fa0a8406840b98baa0dc41b580d90f821f143e38d610bb20dc41b780b9140e025ca0a802b005a505a05cc7c10f8a1f1c6b080b91a96203463680bb10ae0a7c14a8bc290af1f043e3880d18da02e46a5885702961f0c3e087c71ac60bdc3db80bb06a6228c14a93c306e20dac2ea80dd01021f043e3897b006e4f6c3e087c50f8e358427787c31ac615a40a587b70bb2171c4758b650b160c7c2df8c4508ba115c52f8d291be201ac1f383bf089d23ae3e387c10b8e0dc405b80f506220c646658c4500ce03e214ac37106d6175406e93c30f821f143e38d6109de228c3f287c31ac615a40a5897b0f6e00c467c84610b7e4e5c043858b1aae012c5b2939501f6001a05dc7c70f8225ec116822904462f0c60a8c45265e06ec9ed40b98f821f1c42b87c31ac60bdc0a587c51ac21edc05c80bd01762d9407a829506360d4c3e087c7101a31b43e28d610baa0dc41b580dd11d64fb4503802b282a505e3128dd6a7db1f1c3e0897b045a08a41118bc3182a311499781bb000d23ae3e387c1005a00c4503822d1785203640687c10f8e052c3e28d610bb20dc41b7809b14d623ac2d584ef1a964fec05c80bd16ca03d418d81350096024c50387c10f8e1f146b088eb09f233e42778d4b013629ac14d88570f86358c17b814b0f6e369c05c80bd16ca03d418d8353045a2f0c0188d7291d71f043e387c51ac2026c535829b0f86358c361825311d61f940a5897b0f6e17541b8836b0e42029406e93c31a76001ca0a8a07282e4fb404454178f8e1f0422e846114be33e41be8df0a7db1f1c3e0836f06ca0d74116822904462f0c60a8c45006206ec67c81eb08c24fb4041804b04355056015802d27cd1a8607186a0a8271f143e085f9050a1c1aa08c7c50f86126c36c485986a6034442c87fb91de1feaa07c85906a5503666587431aad4dae3e387c10be64daaa05c7c70f820dbc1ae804b03f2086c62254098bd24b5aa03c7c70f8217649ae869ea5a71f1c3e292d2a80b1f1c3e0836f06ba05c410d94038c821a62a00c7fb11de1f9a9ffc04f1aed4ff612386da908b243c42253fb86e20dac2ea80d8901320240884df18f8e1f042ec85cf06e20dbc1b2841b07d6010402283e71aae024c08c93951a52281c5868b65009e038c6f853f9844a1aba3eac0410fa94f3636193cca7d31874014861ea7cf1f1c3e093e70bfe4fa29f3c7c70f824f9c67c536386de0dac9b153f78c0236429fac80b11414fce2df87fb11de22929f8c7d70fd1202e487880a91bf23e446f53ef84ce1bca9f6c18d02bd2f9e5f38d14a7bb3b7c78384b91e41) (ReplayFast.packedGroup 6 0x18ec958401f8f861f041b885d906de007c48040818bda187200fc025052a35cc00f83bf078e04ac6f1401f8f861f046b980b90102007c3e28d6519fe00dc2ff81a11bad04ae3e187c10f8a359414a85d50b9e12ac69e84911d7a3afc3888ec5021f17dc9444025803e1f0c3e0897f06e217642ea85cf06d60d9401280dd023629b4587809d1a7a043c9bf83d5000e23ac2f49407277206ec9c0410f8f821f0c01287c51aca02e467f85ff25a63642012c7c30f821f146b280b9004a17fc3008cff178e2004018802f14da28240a682a109fa118c04487eb0fda1fa4455886111a2217445687fd01a21f0c3e085c706ba0dc4054814516ce1edc2e783651b46046c095812d161e0d4c08785be85eb0a543e187c106e2173c1b5836502360994587809b18dd00963e187c10f8a359401284c1004a200441483cf16461f043e18b61119e234447887c51aca1edc5a48bc70062068453684fd05ea1c825b0c0b90f6e1ab25a4c18125e12c8e3e187c101720dc42ec836f164520a6012880101721f0c3e087b706e217641b788290d5a2c8e231890181262822414c02510021f0c3e087c51aca233c46a88d110c220a44808a6d00622f1c586c29f030d24063fe88f11ad63b643e187c10f8a35943db85d50b8e0a8427e871f01a21b8c26180a91201200605c87c30f8208bc1188bc7005e2822012c7c30f821f146b280b90f6e33fc22f84f9004a29b41db88711156234c356925b04622f1c0158a08804b009405487c30f821f146b28cff09f202e422f814d05420344400886110e60eda17ac2950f861f043e28d650baa173c1b5836504ca12ac63786c51a7900963e187c119fe0dc42e3835d028a2d9c9fd8a6d004a0bd471640258f8e1f1431281a10f821f0c9fd8a6d0b8e0d741b8814516ce33fc17a8e16803f1f0c3e087c51aca02e43db83710baa171c1ae8b0d19fe117c2ff84f91646003c005814516ce2d2476c8e2d05ea29b400f802514122f1c118829f0d5a233c46888f116c21c7a17ac7c30f821f146b284f9017217fc22f87b70baa171c15080ad1aa2139437182f50e3d2d8637184c312012c8e5918b49961a4b4a591c7c10f8602e43e28d6527ca2c363e385d90baa2c34212839916460f542f48b4926b92c8e586839901721f043e184b11412118c118814f0f8a35943db83710baa171c1ae800b0052009c0a28bc714da2d9c300829f09fa1ab446788d111e21ff438f80d10dc62c8a5a4c1f30f8e1f142ec85d507aa187c0b88d8925ae35fa586c7c10f861f1c2ec85d51a5e2c345a4801907aa2d849d385e928052d863e087c70d3d2d263e187c11a5e2c342588a0906e2171c1ae814527fe2d9a586c0b908aa1f043e184b1141208c40a787c51aca1edc1b885c706ba002c0148145178e2d9c300804f0d5a23b604387ff91a61c6e45587ea89630dc42ec836f25450216118846301090a5605c87c10f860a5438d8a0904621edc3e28d650d7e4f0c53682a1096217f427e872111da23bc4668d108e370dc42ec836f012e00240494295896217f435f87c30f821f146b287c70f6e0dc42ea85cf0b8e0dac1b2835d052a2fe438d83c702362c3c0a58b4914da0a8427e872111da23cc47788ab0fce1ffc06880a916c24f5430f85eb09ca0a3c5864b61829602e43e187c1141208c4231808896931f0c3e083650b9e0dc408d8b0f029612c414a871b0bfa1f146b2802d006228245e3829f0172118c11880890fd622ac4138186964702b4480c4e51aa11c6e96984b0852b1f0c3e087c51aca0dc41b585d501ba29b427e82a10d7e12c42fe87b70e4223cc45587ff029a0a5405480d088b734f404e811b161d0a5614a871b0f861f043e28d650d7e0dc41b585d501ba29b415084b10bfa1edc27e872111da23bc46680b90f8e17642e3835d07a6504426f929d0db20df468b845b12c6240464f828f0bde187c0b78c4927f219245f349638f8a1f042f587048e371f141b584b10f8e0dbc312861d0bde4a740d144b186ca173c1b8811b0f861f043e28d6501721c6c258896319fe4d149fb8bc689631f0c3e087c51aca1c6c9e18a6d05422c3c35f80b90f6e003c25888cb19fd12c62ec85d509620f424b1c7c10f864f0c53687c51aca0a8435f896301711c6e38d85d90baa2c8c14a83d096471f043e1871b0f8a359405c8cff0bfe3afa38dc7c10f862c3c0a586bf0f8a359405c87b70e3633fc22f85ff09f22c8c46583b706960a7c150886d178e29b4477802b0fce02245044b2381721f0c3e087c527c6359238dc7c10f862c3c2ec85d509620a541ea44b18f861f043e28d650962130614f82a1178e00c453644b1877e504435f87c30f821f146b280b90f6e17542e3871b14da13f42588601178e00bc504823108c62c8c38e86e309ba35442608d1706fa027469e44c18296159c04487ed0fd2218446888ad0ffa16fc26080d0964702e4231823102962d22258c7c30f821f146b2871b14da13f41df941102961afc05c87b70baa171c7828721013a23b44798d3d11de22ac1be88a50ffe345c068845b0ace02a425884df1aa11c6e1df941102961afc3e187c10f8a359405c87b7005a00c45048bc70462118c3008f051db22c8c38d8b4991da23bc3f3808896471f0c3e085d50b8e1b8c25c84dd1aa1232e22f85ff09f2232a384c70912012c364808c9e95af))) (q (q (ReplayFast.packedGroup 6 0x35ce0088c389ad717d42f985f10bd23a8c1f385e30b6e4a0c74d8ead06de0d741b583651cea1f1c3e285d50b8e387c272828f04da130c6b2cc8b1ac72dfc3008c8c9ac31cf439d92e497572ea45d585ff172d2f163e287c127ce2f1261cc3e70bc6001a610c7c50f822fc461c86e70dca308261cc7c10f8a2fc407a86e91871355e008813700fd354621283e29a974b7c0b64c27988a309c6654d438bfe2eca69ecf271e1a50447624d3b9a861cf46a24c27988a309c0f985f50be218cc69782b724ed34be1f385e306d60d746434d179172177a613cc45184e332a68ac5e3095a12e42468ef099970f9c2f192811b19321e1288c3da5060a3a613c7c70f821a7c21285f3188a17d42f483e70bc618cc6f58c3d184e321c2db8ccb274222c445b88b311f2227c470886310f620b41f183df036a148417a8d151dbe3c1c24684ad072534563e387c50f86194c3288d119abe2f043028cf685eb0f9c2f185d90baa0bd2665cbef24d9321e2f087c70f8619bc33883ff039e4c82613c633184e30fe3a48743003d30f63198513184f332c1f14bef839e05747344bcfa4d619c25c2c3ff07c12c6e2f183808fc318cc63b473f8f86297c655873b19510f9e39f804b187e36ec2f087c70f861f041b7836506ba17d46228c230d2a01141f383f10cde1d740f782e511d62c6c6da81f90fc2309c5c28c288fc31cfc61f8dbb0bea012c62287c70f86178461183e70cde1a5402283f10f821d741b7836503de0d7417288eb163636d40fc842504a2099c0b6881d113e1f8402b8bcf01ce1d2472b4bcf8f8e1f0c61d8b8518792c6e1b8804b272a2fbc0fc8bcb179e2c6c5e48bd101ce394a5f7c7c31d262fbc71f473f8e7e321c6d180411b9533fe15f926c97df0afc67c873b17dd321e2128c3f07b2311401e8c3f1b7617843e387c30bea321c3388d1107b2173c1b281c10b8e0d74172854f1a2e345467f8d299b56149c6f54cff8f8e1f0c67f4d1787b2173c2e3854f0f8636ac6f5852719f134566d582bf1bd5321e61f8dbb0c6617843e387c306de0d940f7866f0f9b0ffc63b473f8f9a321c020803d1c9a30fc6dd87c70f82173c2e3836506ba17d434f8e7f03e61f2c172854f1e061cfc15f81b71056333e47c8251102e4a32643cc3f0bc2308a3e6cc87199e00f42f087c70f8619c461f8dbb0f8217d434f81f30f9a34463e58db48f9b0d941ae82e507b2173c2e3854f0f8e1f0c6f587cd1b560afc2938cff997e2e1466147cd8c661f3267ccbed0e7a303a667c3d9187e3112665c633251d321e0e78c3f1b7618cc3e387c10d3e07cc3e64c3f8bb2171c01f8047187e321c3e085e10f861d7c3e381c30d3d327e3148d5c990f00fc02180470f8e1f042ec85c70be6113c34f81bb0bc21f0c3388da31b8e376c6d58dcb1bd6149c9604c6f809e01445944c6d8a4e31263179294988f177c93e838e988b17842ec85c7184630fe2f9844e98471f1c3e0836f06ba1a7c34c85f5043530663dc87f7121e24343d14c158bae172c9ad4c11847a024a5fcc59d09b92fc66118c47186d2f9e93281b0978f09fc1288329018d2d9e185879696c311949b64b4988da15b42ee46ad8f7e1ab2591c47501252c3e11286aa94db1b5c2ba879494131f0c15786d30e6125fe0dc938092c708f40f7490186e6095c0f548ed819e032c00582ad01b9233e17b877e90af02f415380da905317042e2841e900314042cd84670bb91fb631a86a288131164204445b802201d214ac5bf27ea04d208cc7bb0ac21b1c3c040db8a0a0362040c0090116066401b401f8f821f0c4bf801f01b600fc08c8081052a1f0c3e083710baa173c1b284ab08b5036e2e785d90102036c20d801f00821f0c3e093c1161e020414a87c30f8225fc2ea85cf095634f404e8119a7b629b206dc36f06ca4ee40f788ea8103007c02587c30f8225fc05c87c70f8a1edc1b885d90b9e0dbc1b280810bfa036c01e803f00820464587814b0fda025c504823108c6070432488ed27a507062ec85cf06de0d940f781c08fdb0f3c31283810c3a068420f85e110ad036e3e187c112fe001c1b5801f002200240098081004a1f1c3e2835d01b6099c14785eb0c3e18744b18181075a1fae25687e99b1235fc384d2dd02d5036e3e087c306e20dac00f80110baa002406d8a6d010200943e28c9f0e121f143e085d50b8e13942f5870685eb001c00483d481030bd400f87c30f8225fc040800700123642040c2f501021f0c3e087c51aca25fc05c85d90baa17fc3008cff178e0f54014800685eb020400f87c30f821f146b280b906e217642ea85cf06ca00f408c8b0f1bae17fc3008cff178e0f540188a6d013a026c17a8d3d18de0df40ac88ea81031f0c3e087c51aca02e40408c8719fd04b610581cc81030efc1b587c10f861f146b280b9010218045e3801f002a25fc1b885d50b9e0d94003803d02322c3c06e8a6d013a026c69e812d18dd02061df8d90804b1f1c3e285ed255d007e00f802501021fac1e383bd052a1f0c3e083710baa173c1b5836504ca037425587e918dd1fae040801f004a0a543e187c10f8a359405c85d50b9e0dbc1b5836504ca39a46378601178e06a41df803109561fa653680a11a79020600f87c30f821f146b280b919fe17fc73487c5004a1f1c04044c19c1238143888e0c825b0df49b188ea8257) (ReplayFast.packedGroup 6 0x12c1f385e1039a0b749ca836f0bb202fc04992fd253a4ac42ea85c709ba30845c1837105ea012c9ca85d50b8e13743e287c3170e03d422a86e511224f7464d8ee90ed23b825c3ce5113ea38fc1368e29170e384a4face7b04da388a22ac9eb009a2cc205fc5d50b8e13741f385e10b9e0dbc1b5835d1a8607cc2f48695034a02fc0e582df05ba153425b845504ce0a3c7048d1505ea328443d8ed91d0e27d47794ca18b8e173c2a68cbd1996339222ac37105ea012c9ca85c706de0dac2f481a50baa137422a8b8381964f0c06744559ca60bd422a8e871c5a3bcc1368ed913eb10ac6a544558f8a2e047938d63045f171c2e7854d0f8a39443738d5b1a8102fe1b582f500960d746a185e90d2a07cc2ea85c709ba06e49da825104ce0a3c70480bf0a261d2c117829f06de0dac0d2887b1d0e2e0c782422f86de0dac0d2822f053f399c25c8e62845f1f1c3e287c30f82336c6768ce719d633a45cc8ca113ea1154300829f045e0c5c176814f25e902fe1f385e3096e32ec08480bf000d32ee1b7836b034a39fc68a8cbb10f63c6a73fc36f06d6069417a8e7f1a2b398c68a92a389723c4273fccbb19b63ba42158f029ca33a4c1368e389a870f9c2f081c91ca20dac1ae828f05ea012c2e387c70f82176434f8e7f089d21ee3e2887b2596350a73fc3e70bc64a8c95c8d84985f2d34617804d13ed39461f392fd0bc2073416e81c90bd217542e384dd18420bd402587c70f82176434f8425089e0f9c2f192bb06de0dac0d28007254639345bd8ed91e3639445c38f049c9b281c6c2800b1c9a2e863e28bc50dce1bac73f4a078f8a1f049558bc5140e2e8295dc5d90baa4a8c1e852ab8dce1bac67442f58bea0bd2951c5e106de0d9495581f09c9f21ec674860117310bd62f982f49c9b3a1c1368e2c9ab7356c9eb8e4e9ab714942908e4c977f1f143e080b91ab618045df4e578f8e1f0c05c8d550e7a32fa665ce571e22148c78142f585ea332c947c7c10bc21f0c946c2df0ebd36263888c8c99970bd46c485f119954a26289848291671d3496788b29da7109493f4dab8bc235ce9588e689a7718a42ef4c678f8e1f143e18d551772319c6a986c31e2934763e187c11a46349439d8d1c997b1f0c3e08ced19ca1cec6754cbb8f861f0469d8c3f197a1cec65d4ccb842236ac1f385e1039a0b743e387c10d3e10942228ccb1dd23b4c7258ecd0a4a18bc9434ccba51235cc6654d158f8a345425c8f051c9e2f1429386e519e32ee467886031775332e6b58cca9c7f3a0c5c38e3ea5133cac7888e571e06148c9644dab8bc636ac24683e70bc21f1c3e085cf0b8e084434f81cd088a49f616e854e9b570f9c2f185d50b8e4a0c2724ccb8726218c47c88b10bbe18bc6654da78c5e177a6d1c62f0a4e0f8a6c4c5f11b1134ee3e187c11a7632da6c4cd891bea0bd41b8836b06ba17a47028da705ba4e546d183710baa36ac476824c9b4f0dac1ae8da69b1317542e38d8909c949ce3a788fba4e623ea677c52518792ee63e387c519de354c3028bb896ef1f1c3e28b76a4cf18046534bb780222eda64acd6b192a3b8a6b5c8911ad520b60f993ac85eb0bd441685f50f8217843e1875f06de0d741b583651cea0b843e5482d8be217d44164d4f8f8a1f0405c8d4f0bfe33b292fcc7d0dce3482793c7c70f8a351c3738c8a9a6712443888d329cff4b2c5d94e539122325676984bd1c45224625c84c31c5121ee3e38c94905b0bd472987c10bc21f0c3ae85130ebe0adc3e385f305c21f2c7488e7b105a15042228e830d3e12e40f984831122231c41781b7035e18b40e7925e905b1f042f087c30ebe0b843e5875d0a260adc73f86330bbe18cc3e387c1116e22cc44f88e110f620b41f181b70faf10943eb4e538f8217843e182f50eba37d43e585471889385e5e287c70f8a344439e8745198e18146524d118f8e1f143e18d109ad73c3425d8e349a5f21a41c94c9597624b2c6734bc58f8a1f0405c93e7178a180c67e4c878e9e4ba42414c418c02180c6174bef9db20e4c43188f910562fbc0d84b7798822ddc3028c2c98eb178c2a1848c984f130c93f4bb7826e033a5c0c7c50f8202e46a78601176d1d1e133825085eb0bd46b547418e821d1c00f42f58bea17cc2f885e9184e0f9c2f185e10f8e1f045c084450d3e0ff40f98513190e150c69780fd05ea3a4c7488e7b1d0618c4639c4b9187b22d424142f58baa171c26e82f50bc60f9c2db85e107fa144c7298c731dc630f4133826d1c2e388a639c5e10bc60f9c1fe8513187a099c70b87c70f8a31cc1368e2909721f440b492cb19ce18046744c739c6a3c3425d87d1090605a444692cb11f24df261ec3e70bc60dac1ae8c3d16f71f1c3e28b7b192a31cc3008c749ca717542e384dd1e2e3b6478284b90fa205b4133826d1c5a385e00880ce9127227c4498482990f178c1f385f50be20dac1b2835d05ca321a706cf1b1ca218c415f926697071f440b64b818bea17c41b5835d1b4617cc2f885f51bea17a47028d891b552dee3e387c517022e0c2ff8b7a9c1317cc2f48dfb87ce178c2ec85d5257537de2fa85e91be30f9c2f1836f06d64ae40d34dab9bf638343e387c50baa171c6f784e504da130c6468c8b0c0217fc3844da784a2368e6c4828e9b1b4ab40b54d8987ce178c95c8d76984f309c6b5cd6b1bed)) (q (ReplayFast.packedGroup 6 0x3ba4725852719e1226605f85e127563c0c77b86290bbe22bc47b88d70d9a1316732929d1df510be17a804b09621a5405f85e12756218c5e28b9b0b1a17c42f988ed01520dc49ca84790bc61f142e785c710f61234372854f07b21d2c4fb838908a613b421784c51112234444c49f7969a013c4fb4b9b8f8e2e6c5f886050c0233725f8c7c70f8a349c3018cde91db2f142ea85c706d60d74272828f104b209443d4863817e17cc2f885e907ce178c2f085d90baa173c2e383d11c12139424684890a9e0df41fc44b18be612c443185f11d21218e25880bf0bc24eac3e387c10be21a7c7718f2b084a23b4256839310c623e44588bb38bc2177c737862925623c82476cee3084a02fc2f093ab1e560bd402585e30b8e12345b0939f25a23c841c78629174d12c62f985e911da12c437183e7017e178c3e287c10bb217542e3836b06ba3a1c22a83d107aa504474692b90e2213941478bf09703150c1fe48ed8bd202fc2f093ab05ea12c4371804b0bc61f1c3e187c10b8e0dac1ae869f11da099c147816d1c12207c22a88531e362e0445c84ad163212345b0866e91db1f1c3e0869f06e20bd402583e70bc2073416e93950dc617542e38c2111da13947048454896317a42584b1ba5720252258c5f3096122ce05f85e10f861f042a0875c89631f1c3e086e30d3e10941f385e1039a02fc17a804b0bc61f143e183710b8e0dac1ae82dd272a12c473d8e871166099c14782471c121b6c7468711176612b42468b61163639da5d9c3930de2219c471c8c711c522ce7438e7b017e0bd402585c7084a178c45984ad0986123470d8b611c12033c58d8e4d16f522ce9478e931cf60e4c43188f9116222cc69d8e88916717849588e5889630dc417a804b07ce17840e682dd272a02fc94787c70f821a7c15b85e30f8a1f0c2e384b11e3623b412386db1e2a2e04256848d0a262d849cf8f13163218a43b488b291fb231c47e4b81a51e3c6c76c84250726218c47c88b11b562c62476ced9251e3c6c21283710baa09346d58b19116223e44318393095a130c4768e2c963334ec78944b186e20bd402583e70bc2073416e9395017e1f1c3e086e30d3e178c3e287c30baa173c2e3836b06ba2e042568489091a2d84258828f048e382436d8b1b095512c62588bc5104b1bac5bd44b18bc60bd402583e70f8a001c2588b190dca1ba44124b1993b6059459a804d13d9276e58c804d13b52e062e386e307ce178c2ea8b8109ca38245d98bbb818a001a5d9cbc505ea012c3e283710bb20dbc5bd81650dce2c6402689db012a002c61c4b818dc61f141b5835d10f62e04704828f16ee05943738bb2817f17cc2fa80be9773497c69247418f8a1f046928d2118fa1d043738f209757014402989ca88ab1f1422a4b9b8f8e1f145d54b7999163ab25bbc7c70f8a35923a2c7c524ce1d125b8c1811ab9280677492a31e551d063e387c31a3e348c3278bfc853f3b6478b84b91e0902fe2f880be845f0d941ae87cb05c902fe2ea85c709ba02fc771822f05ea3a4475681f906de0d74025821b0bc21f142f48c231e2e109414f8d6b1c1237c422acb7718822de42ff8b70853f1f1c3e28c35186e0e4c30092d4845f02fc9478f2b1d223b8c2ea85c709ba1f143e185e91e2e08bc6b58e091be22f1450081f308aa099c0b6881f10a622e414f8e170bbe1d0439c87450c02333214fcf17251e3cac78687c50f86173c2e382dd0372091c2a68e5525b21b6c292829f18cd28062f48f17251e3cac78682f500960f9c2f087c506e2173c2e381cd05ba15349ca8e550a4a1d2c5dc829f0c02180c617429f977617fc5cd422f817e17a478b8ee30baa171c26e822f053e38246f8887a853f4a3c79582f507ce178c2f085cf0b8e0dac1ae828f053e1a54500842b1dfa0ff42a68a0785ba0942500c7c30f82173c2e38d251a46347439e854d05ba32ba14fce3505ea012c2e3837106ba05141f385e1039a2c9c16e811f1ca908be9478f2b1e1a17542e384dd05ea012c1f385e106e2173c0f981cd05ba15349ca8e550a4a1d2c5ab804d140102fe05f82f5009617542e384dd0bc21f0c3e085e9184610941178e09140e099c6f88c89191632340fc816d102e23e4415829f19361d7c0ae82f503f20f9c2f181cf03664ae43188d9e99370adc12381af039e056a646ce7b09723a0a645cea109723a6a644c87b17430bd476c8e87170e352a43dc7c510f6393a503ce090bd20dbc1ae82f50096086c6108df7170e2dec5d08a06970f3a8c0fc8e86845f02fc2ea85c709ba0dac1ae828f06de0d7417a804b0436308472985e90f8a2e1c94e8c8903f208bc7518d891d5132262ea85cf094a1f147438e831a663a325c3c36f06ba0bd4025821b184217842f487c70f8a1f0c1b581a525de19c45c38be51916323c6468b7f0c9e18047894b8785ea3964117c1f904da387a05fc0bf253a17541f385e30b9e08bc70492b9094a2e0e1c18d849123091c0b0445585ea012c1b885d5049a094416e939511d908be22a8695251e02fc2ea85c709ba0dac1ae828f1ca6178495883e704a21f1c3e185cf0b8e0b740dc854d096e08bc5f28c8b191e32243278d5b1e4908be2e385cf0a9a1f04728822f1ab6351222ac5e90bc202fc1f385e30f8e1f041b7836b06ba073434f842508aa0a3c12392b9034e057a22ac37105ea) (q (ReplayFast.packedGroup 6 0x4e0c52848db85ea2de246bc7bf161d234679380b88813157c20448cf8f76233a463c7bd279923163df93f891570084a02489f8f8a4e6a438c2ab265521863e293368e431ef4390471f8f7a1c7a088c14b02211e863dc87a08f471ee43d1479f8f721e7a041c14f01051c763de871c8ef71eec3bd4089829e0222354c7bf0d511a9e3df86a68d5f1efc35740d1829a03423bec7bb0ef91e063dd87808ef31eec3bc477f8f761dfa355c7bf0d552146430885090832184420483d90c220f2429c8ab10e1204645588108feb214c3fa4807913e201a3f9c89f0fe52226468888891032344440483991a220e244bc8ef112d21b6477886c908f23bc423489d9206227243fc90310fd212e481884a917b231c46d4805918e201245dc8e1118922de47c88bc915b23dc46b48a791ee22ea2efc8b70bbd16fe45685be914b229c2df48a3914a16fa450c8a30b7d217645085be86a721741a9485b90b60d4a61cc7c700421f0434c412f829204ba098c149026104ce0a48132810f053c0434135829204d2536c7c314d930de3e2934296cf1f0c5b34c1182ae3042591c1571645036e0aa80da92ff0bec4bf411985e20462042c14f010930d63df93d2985f00649d24c238042501a610c37526dd2fc6283937e81f3054407c4bef85564e625ddc7c3264d025e0ab80968123055c048408f82ae023a04ac15701290e061ba83808127055c049411582a60452089c15302250fe61bc83f8828b05440a2414182a205021c2c375070912261bd8488890f0dec2434bb98c660f825d9c7bf24b50dfe1ba837e87530ddc1d443a586ee0e921d3c377074d122e1bd848a891b0dec24643f586f20fd21fec37907f903760aa80dc81af055406b40d982aa03621fbc37907ed0fee1bc83fa8f331f0c3cc47358f8a1cd2399c7c50e651cc63e287308e5f1f14397472d8f8a1cb209fc151027d050e0a881428f6b1f043da47978f861e5a3cac7c30f291e4e3e187928f231f0c3c84ba186ea336242bc15510ad2e1e9b582f497070c1c45444b7808e12da5c0c2f51d352d862fa9260904723bc4114b598ece1d8a59ac6a5084a1a7242fc3530b7e4d6442f4b318de6120c3cd85131405243e1d6838e921b1e6c289851d0eca1e8c15b890d036a243c0e9885590aa0d4a58dc35310c2217a58cc5f3089600541d54a038c7a1d924f6c137277927ae31786310c52484a4edc03d1aad22ce25c88b291db1f0c07a8c850e7631fa41fc90f107d22e677e84b91de104b601f812c9167148496348b1897649fa40bc0210f8a1f042ea85c7102d0f9e32283e6885f10bc3e287c1177122be94583e290c700fc03f482589860e4a40bd26f0e0d1d061bc86e98042179a22ac82517890f9e3e187c125190dc6292848285eb00843e087c70c821a6434d82110b8e176422783790bcd046e598804f13d502fe0078006804302fc08d82f500960f9c2f185e10f8e1f0c3e085d50b9e171c1b7836b06ba17a42fa85f10be637c40d281a7051e139494e824d04a21234244800702b20084014867109560e045b08c230d3e11546f38371102e3a1a1b8c5c70baa1394025837106ba05141b5828f0f8a1f043a080f51a9e27d4374838919f91d063e2874111321c446f147418dce1bac5ac804f140511562e385d509ca0dac1ae828f0e82379c217c7c50f8210bc69680f4885f1b943758c82823717d42f980bf023610bc1b7835d05ea012c10d87c70f8217a434f8c451d0e3a8c5c3842511663c6c318845518ea12b45d08bef103f099c3a2c2b704a11156751822f0e8e383208dc5f30e8a046c2fe836f06ba10bc17a804b043602fc2ea85c70be231147568e9118ea07e42728dfb08a91d1621782f5009617c462288b30e89046e21782f5009631142f988b30dc61d1405f85c70dc6175463a84e507ce178c05f854318ea0dc42e78365000e030408d81028e8b17f41b7835d085e0bd4025821b07ce178c1b885d906d60d949ca82e504a20a3c6fd8455103e2c6c3a2481f9d6207e4749474588aa1f1470b87450bfe180c4ed47459c2e2f143e287c30e8a30ba217c5f5085d12c60068006885f12c42f4842f1d0e17c474885f30d2a4a3c43188ed07ce178c95c8d7e885f02fc2f093ab096217c42178f2b03e622bc0dc825104ce05b440f885311722eca3a2c7450c021cf45cf48af817e17849d58f2b0f8e1f0c33892d9193e3c8244ccb35009e27b2217c0bf0bc24eac25885e903e610bc78d881704a2099c0b6881f10a622e46b98b18902f02fc2f093ab1e3607cc1f385e30f8e1f0c0dc8671163222c447c881702da09b471692b91b21218e2f8836b06ba3824431828f140d10be05f835d096217cc2f885e90d2a07cc1f385e30bc20dac21782dd17020944133828f02da37ec40f8b9b10a622e444c8bbb10f522665e280bf0bc24eac17a86e511323ba46d38ecc91331f143e1842b07123c0c653873d19f510be05f85e1275612c42f985f10d2a0f9c2f1886311da10bc44c8bbb04a1226621784b10d2a02fc2f093ab10c62e6c2f885f311da07cc1f385e30f8e1f0c0dc867111320ff495c8485115d2d3638886f0915f178c5c14899817e17849d582f51132099c0b6881f10a622e4457842b1b4e3ba2457cf031a763bda44cc0bf0bc6173c2f093ab0b8e153c245848f178a0bd43e2824d16f6094c37388990856) (ReplayFast.packedGroup 6 0x1bc4481814d0542164409987b91c9f20441a94e3f8bd238fc0f98e4f0c7a33442ef851d256e39461338903277e3fba727d18b1c9b17a46b14e3f83f212b425c900d2762112c84c4d279c12311228ed27b11be349c1c9405799a2177c3ef9263252e015c0b683e3063609b428e82c3026220444274e2983f205b2711c26b04d2217a528d14b2166442c4f68a5113b52cc61368b30910b42cc759910b10ba221421883e30a26148c4f6914a9c3710c444488a49c1317a49804d41a2d63504704916d1c2f2e9c4869365091e35126fdcba7072135067048c4522d617a46fd83a7084a35042ef4e13a6ca0e0427f85730bb9350694b92b707be0ffc6a0837e9c13311425c8e0922d938362898b589c1312b42f483a91bf70f1c7b44c458c9231143ed4df78032003c7a74dab875a123c9b24c4198820942622c63d202633442ef88df256e36ac6fb8903188a447a6fbc4b9194240326d5ccd124c618f42ef92b711be49ec6fb8903262a17cc6fd8dab224137ee9df900d04ce0e44378860502d537de25c900d1be318f42f993149b570e441d68d4126c9369e0fc81b29b131bc437687b9063a33643d14bbb860a2eea5acc1b50cb60adc5ac4d23875a347e6a0838299e34adc94b85231772120464dc3ff091e0e12305c1cf0c160a7e0c0815c84c70a7c93892750bbe4a5c66888df116e49ec28a85f50c7a2de468f8d2d03e6085410b81b31a46326c388931504c633c264dc5f50de2326c133818102f933c69118901216d098e0e78cf102c2098c9bb4d6386ee4bea305c3ff0ca20e041d6860a9a3f17d425c84bd1942347c6b193011b113646291914a9b13177c95b9223229635ce2918d6b892212026b2c3ff070a0e0424783ad193d358e31e85f5262a442c12f8d578506093268fc5f516f2328425c93011a3d35460c6815a9a3f3ae475a8d1e9a9f1c443664d459916177a6a1c3811a2b0e141d68c89891e0e4416dd2c308fd0a7e28a863d16f2348c16d829f19a2177c93d88df256e34b448182171a2a456a14fc4790dc612e414f8ed719110b6e28a8d230c7a0b6c668927111be49d469681f30366073c0ae816f277d3506247847e9a770b2c12742db8972415a168c2d105b533f631e87650ec61eb43c3837299e309840c5815e99bb109463b4c898bea12b46788cfd0506322410a80cd049a0b2c66e4d1fa77e323413a827d26cd0b6e16d837299f720cc657c2b703692de62fa8205031205ea412c42b104924361d683908a2b2de466885df24f64adc28a80130036005c587890319f624340ba93be921b32bc0e88b0f24e249d42ef92b719a2237c31e85f51a3e34ec48681b69a3f334493d8b0f0bbe4adc4818cbd19f5243693892750bbe4a5c66888df24f618f439b86f30de21e6c3dc83210e2e1a8c212839307c639844864caf99a249ec58785df256e240c67d927124ea06d415b8cae99f742344809120995f2c3c2ef92b719a2237c67d4b0f897212f4875451596f249c493a85df256e4a5c66888df116e49ec31e85f5195e2c3c68f8d2d03e6085c0db8d3b04ce0c440be818119361c5c38a81d303a24c5424187bd0a3a14548c58e5d2132217c21583af0719326e37686090f361a943288c9b0d3134ee15b88f69a5b17d40bf817b04ce1bcc3cd86a30d3634962348d249a3f32bc68f4d27884a1bcc3cd86a2961f2de42ef92b7195e240c9389275252e334446f863d0bea2c3c69381f3036e34b498a911e9a5b074c0e889030e6e32f437986f10f720c5c38b82c31092212c42a89110b5e1e8a693c5f502fe05ec13386f30f361a8c34d84371a4b090c9b84b0f836a06cc15b81f3161d32be9389275097212f469190eb195e07cc0db82b7191132be25c8d23097a43ac2fa8cae9a4718f42fa83770bcd2c3e2fa801b161e05fc3cd93ee96f3177c94b92b716f2449c291890307c612b425c8425233a348600d93b09a3f17d466885df24e2237c95b9275036a06cc15b81f316623476133817e96f318f466885df11be4adc5bc93bf05c212f46204d15872610ac8494cfd99e2005c6574cfb997a2cc2678c4b9097a4442676c90307c612b421283aa99d70f8c989890299d3148c48193131771339e10b817a966b06cc1ef865903e62cd2672c3090f31337e3c2876299bb0ab41b94caf850605fa644c28304a12de68788283277d1f6e81387db22e62de46578c89227132be9df8c8d04ce097c8f98ca78e22334446f86f08fb7409c80387db0bbe4adc94b8cd124f618f46538cdd195e11fa66dc2fb03dd32be2ef92b7120649c445d848f19b6097c36f8767195e196a66ec90307fe44bc1ba83850bce123c2f9847d22620f6c63f4ca78bbe4adc94b84b9194244c42918ca699b7124489d4cd98fb2245a3edc7db199718f42ef92b719a2237c6224cbd84ce4efa65dc25f19191f6e25c8c93115a18f43ed8c8d04a6097c8eb871109221b32657c1cf02c1329e1f0848107fe123c1c291c2994318f43ed4c9f8e221b243268606993710941ef4c8d85c2093a645d2b708fd322645a8902990b00f49414c7f871a31f61ef83ad18eb0ffc1c04c67877e003c01a4c4585c24efc620c26711ed2de631e84b90fb64752587c63d0be6280c3518a518a263542481c52309052406215839291f31aac62588a491ef1bcc241879b0a261d92477c3011201232e3de88ca91c3))))) (q (q (q (ReplayFast.packedGroup 6 0x5720c1c5f3074d04e602a8183027214720c1ccaf0306015432c83b1238d196609c8658997b1d943af856f1d7132be0c1930118ff17d48124c419ba6373c1b94b718e221832528c6d70ec5060e0c1813924e2177c6689275256e237c0db82b7097218f462048858e221b2a28ecb710a39060e0c181390fb51fce7ba8243070211bc9b847db96e2196602a851da4d605720c1c0550c9206ac0c1851d1c1219640c7815f02ba0c049c046599c9a470a28ec5e900aa100c7048d632385098e12d8d3a8307192413187da8273060c09c851c8c47142c06c451d9c12411a28cc25302bd12fe93885df257e21a46f844b58342057a259c8e3103512be25c8e16880717bc850440184be32ba09cc05503e6060c2f490a10c7a177c6688869256e237c70481390972240c20091110a3a0e4c1d68267084a30e434e86a30d721e6c3d686ed0e1e188c0cf93bf1c860dcc16582508803177c95b84b9120644bc2ef88690972334446f85e90c7a07cc1c984250d461e6c65e86f2827332840c18e0924e24afc2ef92b703e6100c2598139097e3fdc291890307c212bc25a8400897f36441f141398bbe1fcc02a85e9214242cc01e8139084a276c03f811d110a442a09cd271257e42cc01e80550dc60f8c2898c8d05c24efc084825713da04e414744b380aa17a48508f2a8807382402a81f30bd242840fc91c2830732842018183208d0ec60c68f98830729441ba8ca108061cdc93885df257e21a482a931d030631fc214842707220eb41c083ff20da0ec493892bf1772334446f88bb1ff637346e885191b121f6438885ff121219620c1d271257e177c43484b3097e40940fb81f518fa109c1c4906d192622b466888b724e24afc93a8055195e37346e8825304be41c43888d650c1a1b2c5dc81830eee156c42f4b59839e06d2528cca1080618f402a81f30c9249c42ef8cd124ea4afc45d886924c6237c82a8a5109860e4469683ad07020ffc5dc8513204a09b40b5818116b2073c0ae4a518bbe21a493892bf03e636bc81281f918fa10947e689db1fc9100e674864904c61f6c0fc81f30bbe4adc528840312063fd2201d271257e12e425784b51fee148c1f083e30803100c2008eb31d6e386a528cccb01be49c495f84b9097a0b845284ce98c92098c68f87da921b33a448183ff111a0e0493d890c9a3f01541ba81f903e6192493885df24ea4afc43487f3256e33c498090e921e2348c7f08d1f075a44447fb4fe189723fda691c375007a321403f811d110a3f8425c8d230721221625e8884a1e3177c95b886906ea452c1c1848f21e1452e1d691111f91449e13686f2a22312e41c850f188fe12e47e450e98c7a109434883df07c60ffc28983850eca1d7415b82ff0aea06d43cc81cf0dae058285bc469074d42860c7817aa1334d343d14caf82c2093c0e78caea11b0aac0d3508b84be0932676c52324e2177c95f92b719d93dd635e8243047e0572795c63d262a470a793c26102bd3c6e2388c109e2b06841e38620909f213c43e4f0d895a1bca613c42b184d3c162ba87989de717d472a4ee383e606da64fc4370fbd015602a837b263a327a770c7650eba0bfc3cc4eb9860a1e62749c2a90e6137c62158c7c9b5f18f42fa931498fb31f41c74c9f80aa402c8038df1193e334446f92630bbe21a49389275260217a46d78e931d7209b4770801100123d3a75cc86902d63b8c00880091eea3ae47a74ee3a1423d2c00590891d73130c75c83909dc342240058f4a9b5f36bc13690eb0022015c84d4daf82da07e47b780092135327e8038c93115a334445b92630bbe21a493892bf1dc24c042f4863d275619241ec8e93193e3f048098daf02d6099c12682531dc6123c24d8d4f202d3b8e245837f0a260ffc5dc4daf9b5e06047998039006e0e049b2850b011a15cc41485dc993f36bc1d68391095a1224246848f0926126c2898e5d202e2ee41e48c9f20251476931851d02d93b866f8900c80af07e402b92ea80ab0154808451d83e6147276bc4ad07213ae630286f09be33a6c6f84eb5892e0e126f8c0551be2463a74dc63d0be64a6a749c42b25820e4c741c513095a123273fc2b30e6139ee1ff83849cc317a472a4e538c7a394c3af4e5d8a5e14dc2ee4e558c7a4a6a729c7670d3e1a9432b4e3f89361b7a6fbc3bd070135064618c929a5f126c1c24d27a05607e47e94ceb885634ba02ac0552015333e1f19313090131d63cd86f2988b124423f4b358a4633aa28ac3cf26c9015602a86490a2a17bc9804b31891e1202442c26d0169196632c865503a61df2427c8330365212e1df936490230a8442f47df87720e9a135cc7507bd0746232838081671c4430340558e6e31142f4826b1a4e1f7c668881124c607440e9884b00aa09b40b681f903ee02ca02ac05521d2004484c4055a4e249d40fc805525d5212e25c84bd1bee462a408c63d19a2177c93888df252e4adc93a88bb036a06cc9768b35056e07e42018401213220440088b3121d1204625c84af097a12d444280150032422a3efcd2722d510b6136816c84d731146a08d27199d015e15b8e5280ab177c95b890319a2237c93187df00ae05b4216826b04d20b0c427884b1022244409887a300aa1bb40a787bd26d1333e71f927124ea06dc15b8ccf19a1394e3a3816c816733442ef87ef11be4adc05980b50de6) (ReplayFast.packedGroup 6 0x2e4c790810f05ea3a9c60683ff07bd2e4e3e187c50f8e357c05c812b0e221b9c78e93fd192d2e163e187c50f8e13145b08d5f01721cdc0958b851e421c443728f1d1a920f9c36c4b85875a04ac01087c50f821c141f393651d812d860958ef70c5e131405c873d0e7625f47538b850c0a2d825c2c7370f8e1f142e785c71aa649f4663497d8e7a18bc3e387c11ba6345c2128833179d131626283ad0c0625f45c2812b177a3a9c5fb83ff172530361d6812b17252fde31785df252e345c41983de977b17fc32787690c9a305c39d8bbd0e6e04ac3e285d90b9e171c1b78365253a07b46068bf7083250442a44c1782561f143e0836f06ca305c0f6929d177b2cc47544b85970a1934317864119ba30e25c2c62f16c304ac5c38b6103e63574744497d898a18bc2ff86030e6e0eb409580210f8a1f0c2ec85cf0b8e25f45c28bbd0ca2344c20c9365199a15246ac85211a2e49c441992bf07be4c347504ccd891e17642e7812b0f861f1468984190c5e504468b8c9324e222b441992bf0d920f7c7548b8716c207cc6ae8e8c87bf18bc3e387c107be2ee42128c3f179f3b8c34f4bbd8256376a5c9c3811d812e160958ddb0c5e2e1432dcd410cb52e161ff83811b812cc63178d1724e220cc95f8e430faf1f1c3e081b30fae0f8a4ddc4250d3d213e4568c92901f05640f644c59d7604ac77b83ad0bb2173c262864d101e107c52f44c582563bdc31485ff075a4a9c45e9365091e1b24262480f82563bdc314873b0ed23beca088ef1254e4acc59893648e834a6c2a541338266021c9f8880e87cf173c2e384850a9104ae3a087c30f82173c2e383e708f204ac31b8bbe82572e4c5c28d9103e61f1c3e18635177a10944dd866f039e0ffc0958eb10dd318cc427412b825639c21f3cb8507ce2e4c6c881f30f8e1f0c3748eb10c6649c493a81b3039e19dc1ff8c77084a2ef601087c70f823622374cb8507ce3c441bd8cf487cf2e4c3748bbd07ce3a825decd9103e618cc5e746e98c6e0dec3744b938e822e4c5c28bbd1e052efe3af875d05c2152a5dec6371ba12e4e3a08b851e060dd431b86e88a33060428c484f909e0f7a5c8cb91172630fc5df4b918f8e1f143e18bbd187e1cec6648ccd0c022e425dec7c31cae41e43008bbd0e7a2e2a83cc7c50f86356439e8cc09ba31d043e387c30bb2374267ac0211e092e160108b8506ee3fda679c7c30f82328c67a873d19e52e165c2837500423fde31a85e6917322e47664b8585ea3a5c31887410bbe345c94b88331d7618c46c881f30f8e1f0c0d981b7039e30fc5c286769c47388c3554fe785b60e4a7f0c7110dd93e6647e882e8e8318e43a04f2b801e0ea2782c63b0bcd33166628dd319853ade00a87149d674f244504e4d9c9a1bca729c5211879393647192a69c8730fc0da4e3f80860b8c0e648d785ba07323b9c01b0345089611288d71192234c46a934b16361f643b987a29c5b334445b860c9c574b8c1ef4e239896245270dc3d50701385e28982b70ec138360c68dcc9ba71cec9434bcf8f8e1f0c31b8bce9ba3173c20d866e9b9b00340bd45b7802616da6c8c0210f8e1f0431a869a9b1318d434c4d658c720fe2696c2a90e65349e11b8092812300040498091048200e2691c5771a3f0bf49c64ce98ad6153a665c041000d32be18381ee98fb006c0bf48cb8666050a45dc031056203723edc50709fe0e8a3c3c54509151d4e93c88648e2f38b471583728e27141406e46efa7924da228ec1f90a39074e0288086827304e41bd863d03a60a7e2f485e683a70a7c09c80550a3a074c72a86098bea407a200c54509190a7e09c871303e649c495f927519a2237c45b81d30c7a0154324826308024134388829f0f361bbc3768267095a09443ac848c853f1c5c289852f07c61e64212875f0d3e0adc35281b50c12073c14f47178eba3c142454713827241240e9c71303a61f6a389c1d300aa0dec31e85e70c921b8c38992710ea649d434981b3036e073c15b8cbd02c11c4e12f87128e2b0dec9d1471386f6126c1c1815f0dba0acc61b41d383e601541bd863d0bce17cc32481ab0dc649c42ef8cd1192649d495f88bb10d2498c45b88df115a43a43a981f51996073c0e9815d02c206043f982530d3e1e6c65787130c160f7c5dc85130b02123425686ed0de61ef438b87150e221e1c1c88427119619542ad8ddd1c451c4e82b874720f21d6463e816b0916109c214848f0d9a1b3c3de87130eea37547114ccb83e61d4c324805506f618f42f39271257e49d487488bb19a2498c2fa85f3036a0adc7298ccb03021d1a3c3c787195e416a3c3c161047607bc82d87871c7d1d1e3a3816a99971e6c02a927124ea06d415b81f919a2237c0f9864903561b8c0ae815f060232bc68f8ccb1a4e258c82d807d19d23fa412880b700663d1268fc15d02be0c040d5905719d23f9c7e7896300fa094405b80331e8133a626191268ea7192402a837b0c7a179c93892bf24ea43a464988ad19a222dc2fa86e30ea6073c0ae816103021fcc129869f195e409c8158711110a193c30447538c9201541bd863d0bce49c495f927521d222ec2fa86e3036a0adc7299027199640ac24d8caf0dbe1d4c2454ccb992622b466888b724e222ec93a8d651c1a4a92657c37b093609841c1848b186e1d4c36c4659860208cc1b943b1831a)) (q (ReplayFast.packedGroup 6 0x17f41e882f503621f5c74b862b0f861f04938813124ea144c0da82b7187e1d8476347d78f8e1f0c40741b182561f1c3e287c306de0d946698cd719aa1f5c361860117e606c462946cb88fa02e4079812b1e3a0bd4753863300421f143e086cb095a236c3828f210e22122466892a7091e22dc45e860d0d9a0604129815f1cd51b2e17a812b1d4e18cc6fd8ede88fb04ac23e8edf0d96504440b88b911b704ac01087c50f8212b438293dc917304aca088f070f8a1f0c9e38d42902f04ac23e86cb282202e417a8ea70c664d94247812b1e0e205c2ef93dd19151b2e0958ec108fb0bd4079847d1d2e2e0417a87c50f86504475088170db2236c644447d81e617f409587c70f8617642ea85cf08fa1b2ca08841907a21f5c407c6510ca633da3ebc7c70f86334c3278cd68d97205c05c87c50f861b64247862b253a398c7378e670c0f12e46a2447d8172008423e837b2822179c31e8b311d8d11f63e180b90c5603cc3e387c124e233445989275257e49ec0d981b50fae07cc15b85130d3e1d842128ee9071a3b1c23e8a008363203c5ca40b981e60bd474f812b1dee18b4502842516163bf466892a7116e22f461c863d1e0602e477d87690e221b2c30682530302057c73240b981e63b345858efd02563bdc17a8e9f0c5a334493d88b7140a10943e387c10d3e02e461c863d1e0607cc93892750f8a1f0c2e785c70db2181c00f864d0c9e297c0d88ebb06fa0adc61f94110a9233ca303c1f31dfa3b345b082f51d3e04ac77b862d1d9a1f143e185d90b9e0e440db81b311721cf432894110832344a05cc0b90c0e2d86372839096173b340798b0b00421f143e08ed70e092c2e17a8e9f02563bdc3168ba6940b03cc502438b8dca0e2a502c2f51d3e04ac77b862d188e3b32079c0f300423954079863d0f861f042e785c7177d25de00d83a8918700843e287c10e0d1f260108d628f3b17f407b8b9a8e9707cc32bc6330f861f0468b85df10664a5c0db8e1707c519561bb8021261913e619187a2898b1b8c3d043df801a0f7a079c0f3075a04ac2ec85cf1d8e130620f838088fb504440b43df831a00e2099cf1d0e223c8207bc02106de0dac07b41319a2e177c41992970fad03de1d3800f27bd03ce1d687c50f861cdc26280b907be18a4099873b0ed203cc07b813108fa4a5436c8efa88fb1f1c2ec85cf0256106468480b900421f143e083e70e0a341c37292951df904c69b284c102624a9c959848f282213e4256847d252a3bc227cc0b900421f1c3e287c11a7e1b9438284811a79130639b85cf0b8e1524a088131a52a3bea07bc12b0f8e1f142ec85cf083e3432079c3df02661da426280b90e7a0eb43e387c507fe194c0798cc718260e043e287c712ee04ac010836f06ca179c0df81ed253a3b0a079c13307be194c26280b90e761cdc3e385cf0b8e0d941ae80f301be153c72b8c0b05ca06e45c340f3875a13141ff813307be0e0431480b901e6163405c8dd31d7503ce1ef83ad07fe04cc1c08e451ad213e422c876f0f6e228407992f70e6e13141ef80b902661cec3b7877101ee1da405c80210f8e1f143e187c11d861b6408883e70e0a2c043728ec481ef1f1c0888b0281e70f7c099876f09f21edc22c885d10161f641ff8769098a02e439d8737075a1f1c2ea85cf0b8e130407985491cae0e040778ec516b61e7437281311a7e02a427040f382660ffc26280b90e760eb43e385d50b8e0dac1ae837b0caa03cc07780f716b60c8c098838101523b1437386e5192234fc147932509c919561ff83df02661da426280b90e761cf439b83ad0f8e1f143e18e5707023b143728cb907ce1b6476144c191e6245c05c86e30e3a0cf497c413387be18a426280b90e6e0eb43e387c50f861edc2e785c71abe13e409985491aaa30fc2c18d5b1926332406f88c30caa195c1ff84590ab20e0426086e30f922c2c077874b16c51f260a582f310111d2e3db814906464d4a260c7c70f86173c39b85c70a9235542ac8d5b01be02e42c187c51abe1edc2ea8ec50f3a1b9c3728c971a92138405480bd018629a45b1814d02621a842df41338f861f1c26289790042179c32087c30f8e13144bc80210bce17f41ef83ad1a222d8439b836506ba2e3466482e502662e4c31483ad1b0a0e041ff87c9192504ce3e187c50f8e357c1d680210b8e0dbc1b5835d0266069c0d4801b253a0ea41d384d708961a3c0a2874b09823034621413381be1f1c3e180b9075a00842e3835d001e0ea41d384d708961a3c0a2874b18862d8c50283210b221184026822302652e363e187c7098a25e401085e70e6e17f41ef83ad1a221f146af8b610c52173c2e3835d187e33446498d55116e230c2a786550cae0ffc0e78bcf17ee003c1d483a707ce135c225868f0db205143a58b8d098230365b1804d14092fde0e783ff075a17f4010836f06d6069c0d4801b0c160e9c74b868f035a2e325e7c3ad1a2217f41b7836b1726361430581a897272e4c5dec0090e292e4e3e187c50f8e357c05c836f06ba308c10d816f192e1b9c6f34b859846113c4554b618f861f1c39b83ad00421f143e0870516c2332461f8d5507ce4d940ea4b618f8a00843e08707021e0bd4095836f06d60d94a098247034a07bc0b043df898a04ac3e387c31dee18bc5b08b851aaa148461f8d170bbe3c1c6648833252e) (q (ReplayFast.packedGroup 6 0x1b403780711b6203dc3e380210f8a18741d681670b9e171c2a7817110ca18cc17a822f0f861f040ba82bf0a4e33120bac38f1c9505c66e5806f00e236c407b87c700421f1430e83ad02ce18cc95f8d2907c5059e17a812b17023a9c7588e41071e18ac29388ae80e301b40b182f50f8e1f042ec85c706de0d74227821b0d3d01be03680b91b9600843e387c102ce01c4037863d0d3607cc21281712812398a0b8c2f50cae3a8a0b3c5d90b8e113c037407180da1f2c03880f7807a017c01087c70f8a17642ea861f0c3a06841e980f586ea001a036c06d00e302e46eb406f8c7a30e2036c06d0f8a1f1c010861f1cb206846bf406d993a36c202fc0210f8e1f141b7836b06ca0d7402f806f00da0bd405c8e751d46004c038406d80de017c1b7836b06ca0d7400d8e7500da4ebc1d0816680db01bc00d80151bea17641b7800f012a171c1ae8019028a00843e387c506d60a3c748806d07420e7430e80f71d0e03cc3ce8bc516f61b9c4fb406d80de006c1b5835d00320a3c02f836506de39d401087c70f8a03d430f806d0732059a07ac01b06d6005400787c70f820dbc0d38ad702e101be01087c70f8a1f04037861f0c3a03d400a839902e322ac34f40f58f8e00843e2806f0c3a0eb430f818100be0bd45c080f50022387c08d8ead275e230c25682670e11046e261826d0e1103d63e287c7004201bc30f85d90b8e2e12037c05f00de0bd405c8ea280df058c02f85d90b8e0dbc1b5835d0032003c00a8145012a069c0378399073a046c6bb836b06ba058c9d7828f01ea05c45bb40f586d60d740b1828f01ea05c66bd826d1b3503d63e387c501ea32045be8601190503d607a87c511321b9475681678c8230e208dc36b06ba058c9d7828f0b8e05143e2836f06ca381438b8f17085e09b407a811b0dca2262037c16300de4ebc1d0836f002a000c01087c70f820d742f3869f0c82086a037c36f06d6058c00781a70bb2005404a801900be000c6e5802106ba0a3c03783a102ce03cc3ce8bc516f6179c0b886411d5905c62e3835d028a1f1413686e713ee37ba0b3c12b06de0dac1b2835d1d463c4c38b8f170c5609b4598406f86de0dac0b1800f034e0d7400c805f1b9604ac0108365074610940378ea31e261c5c78b8b870c5609b40f9816d103a4a5c1358ebe80df0dac1ae8163051e11546cd406d9d0e1154748405f83560dbc1b2812b03de017c036801b02ce01bc0ae416780da006c05c805f00421f1c3e28e6900e3187c037c171184501b602f81ab00421f1c3e287c106de0dac1ae821b00de12b403680710c3e39a405c8019275e0a3c737845507321a7a038c0210f8e1f141b7836b0346059c0d2406f80da017c01087c70f8a01c405c806f27d239a20b3c0290c3901c60d5836f06ba086c3e387c10032003c3b9806f0d3e0e849a7887a80db06ac02f836f06ba086c3e387c106d605745c681ab00be0dbc1ae821b1845017e02f8dcb0c66000c00080210f8e1f143e085d50b8e004c00a8011001202e4037815d030216dc036861d075a01c4272870704ce1fa2038d3af1b3637ec1b5835d275e0a3c468812b0f863b7c4fa864f191d01be01087c70f8a0dbc1b5882480db01b400a87c70022004c25693af192a372c31981ab02561f0434f8425091a144c1f18db510ea07049318de70dd605aa036c011002612b49d7836b06ba0a3c6e5863303e636d412882b7252606da02fcdcb0c66000c00080210f8e1f142ec85d506d60d745b1815d030205d40098015002200242db861d07a6017c0f9807100da06cc61c882b105e18f493188fd00de12b49d7828f192a1224246941117e2144c1288deb056e1d349dd87691bc501be2ea836b263600843e287c10b8e01bc38384e5163e30246028a4d17ca02ac3738e3480df099c0b38d7e80bf05d400480150baa1f1c01087c5000600045b1815d0b6e18741d6836b00224c6c05c80130302372c3e086e90d361a7c31e842500de017c11287070e0a099c3f542258c6617542e3836b06ba13941478225192a123428983e304a233ec43e42258f8e1f143e187c10f6e2c7c4f08c09180e30146018a4d17ca0524191859108c608c427e82a125ea02ac11287711c711ba66e587c117aa1f0c5e98633025600843e3869b0d3e18f421286e91ac22f44792417596c605740d587c70f820dbc1b5817500364ea45c6c00f034e2b5c34f4b6396c605d40078d7c96c700843e387c506de0dac0098015001202e4412c1a30c3e39a20bacdcb0c6606ac01087c70f8a1f041b7836b06ca0d7405c8c2303e6086c0b893a702ea06cc30f87170e0e20ac7028ed91e2e49ec4124b618c8a38fa598c0210f8e1f04320882d0d352c2e66180e1160d23ee3b488fb0e99281602181089403135c24648db8ca233e245cc283018d205e9ab88a2901f006c0be47d78f8e1f143e18d0f174a1804689477386de0dac00787728e9712f461e46cb967e2cbc0578a308c17011c0e5447d808e07320d8c6510c9e32aa098c42b1c5502e609886cb01720bd407981b1084a371c3158e2b00421f1c3e08dbb08fa37ac31e874b0d3511f66dd862b08f906c631582f500421f1c3e0869f0d3207cc31e81b11bd636ec23eccd1166222dc3058db0836318ac17a8dbb1bd649c494a9275187e06da098c0b90d9611f40798ec30bb2173c09584190baa) (ReplayFast.packedGroup 6 0x2f9611e815c87bf17d4006818d076238345bc815f042a0f7c00f4bd582fa0cb4151801e87bf00341ef82ad02bd0f7e0198b2307bd2f4e19b85a502852f462b787968ee317d43b84bcf8f2e1b7a5dfc1dd177d08260e581cd03c2077410481c0978b063c000815d0376100a5dfc1e10bde063c0dc8179064a057c15181c0974b11a434481c903ba078c9b84065846e01940494b9b8b2e1d643da4b958c8e0cd4195847c9727143428483829723191c196832508f92e36023864715ae05840ae81cb05f22c822d0c5a106621ed25c3c0470c8e2df44f04b858b26075428084ff07052e061b2859b070613fc0ea4b7d870a0fec1c085070b2a15ac23381d49173164c45c4b7b83c619d25bbc59f11952d8e3b486ce969f14846674b499d661df258fc001039607240ae816115ae0be458f4b318c820722590c6470c16072458fc327046a070258ec57b27212b5e0b082ab02b929860ce815e94bf0044526c48d091613fc27247c580361f1251dc18d13ed284e00985f5042e05fa4fbc15d0602057a26dc4db019927d60c7815c93c3011c1fc442185f2058220ec4210b9a10724ddc7070e1a22ee2818734915717ec63e420b8a1e22ea096c03f0416004c32085f5115604b24bec541091923be0e682fb039123b60ff8243047e05ec00081c891d708340e448db8c82072a468c5f5032e3732461c6410bea1a8a45cc50106d522de9898482915705ec0e483250f870a9444c40c3865e030c2cf814484f3190410685f5116e1f0c19480f9028a072400b817f02f609e444c47c38c8208342fa88b70f86073419788aa916f168c2d286a29157010c0a1460b8c8e182a44cc23b05f6070243dc8290a9121c623983d490c30e5422748259c2a35e43f4c15702aa00343f4480182a2055445c47eb82a2054c16e81008fd3063401947d782ae054410580748f9712ec96347c982ae05440aa8a61132e013c51d47c78ce219cc18285790f291f162fd83a68f8708342fa81cd000205fa3e0c0b507261fd443547b789fe1e762cd81d48ee717c43d387048ee31a6c3518d2502f51d1e2a083fa8e7f0ca42cc80fd02811bee74986fb26511c5e37e8e928457193c11546eb8a061cca374c4ff090a1382373c63d053d196626c84888caf0acc4304655816e036214dc29b0d861c72115c22b0d5517762ce85dc8c2301f403c859f01860cbc01e81408bbb0cc438087b48bb308f40f845d5882235922e7c3090cda1e5a2e3c511056a03722dbc67d08ab1a0c2f3442fa6e21e5c30892fa8833144439a43e7860a179c31e8796874317a4358869c873315b42b9848a803f007c32c438d803e33f21b9c01f1c250dbe00f8e5c85a3007c168436b803e2d221b2c01f10010d7600f88ee85eb007c9bc426b803e21c2117c01f2709089600f936083ab007c2ee41c1803e0dca0dbc4b9071906c60ef81c88347123c95a412b96162d7a010c0e315a9007e00f837900424bfa02fcc2918561cec612401f825617642e7841f00be007a0bac491256905c62c88323271d059e54180ab143904e653b80ad142504ce9a587a2821f2bac5a780e1195102e6315813880db29c459080e51639017e3e4806c804b12142a5401f803e01b46cf897b1d8d007e02f806d003e009472f401f8172017c64e929d021e1f143e3802100be187c0c0861d00da00946e5862f0f861f047618e770ed2007c6688d5d24c607cc0b5869f0dd61b9c099410fa53a017c64e80b90bb2173c095806d004a10643e380210f8a18741e3861f0e6e372c3e185d50b8e3b14761810f0ed215242508ebd0a42342c6aa8d591a6a19443628c0f17de31a2079cc4b11e102e602f806d02561f1c01087c50c3a0f1c6c9405f80da0ddc095802100be02e49868ea6817303cc02f80b902ce3aa4a088e9681e7017c03680b9021e375c0798dcb0c5e1da40b38ead0e22334495388b7117a1834442818104a6057c72d41678caa01b2099c3951a9902e66e5862f0172059c1b7836b06ca0d7462040b99b960dbc1b5836506ba1484620405f9b9602e461f862f03aa49c493a81b51bae02e409585d90b9e107c036897b02660dbc0d5836503de0dac6d8815d034e23ac0d5836f06ca04ac0f78db102c2372c1ed85d90b9e107c61f851300da0ddc02f80210f8a1f0c39d8175048e05c40bf85e70d1e34aa0bac12b0f8e1f0c66481b11bb505c60d5836f06ca04ac0f78db102c201b41bb805f0042091ca09817f0bce379c34786e711d904ce0d5836f06ca04ac0f78c3f0a261f143e1836b14be1cfc39d87d71a2606a40d381612826091c6f386e718f102e60ea80b90e6e01b402f80211b9618bc0999271257e0f8c21283ab07ce39ea0b3cdcb00da017c01092710bbe4afc95b83e3084a4af41d540b983aa06ac0368dcb02560dbc1b2813307fe25ec0f78167056e05c405c88ea82e318bc038416786de01b409983ff12f606ac1b2812b03de1f0c72b88eb11b602e2099cc491b9502e66eb8dcb02560dbc1b580b9056e2e4483c81a9034e4a74a098132817318bc938897d259e1d32038d27100df4b3c93a81b50ca61d32036c0b91bae01b401087c70f8a1f0430f818100e207cc03784250d32189c6ae40f7857e06da038c7c70f8226ec037c16700da01bc0388db101ee1f1c01087c50c3a0eb417a822f0c3e0604774838f10d64b843a341679b96)))) (q (q (ReplayFast.packedGroup 6 0xd6c3da86e302ae054c555827307160d0c07189a908c6115c568868515910e2e15e84fd054217441b187370f2e00843dd851f0a36055c0a381530bb60db41c587d90bfa23cc9b8871d0eda217c3b780e3135208c4568476f82ae05444e18231168509ce2e883630e6e1e5c01082bd0b920d6c3da86e30ede09ca555c15102a62d140718ad2804305440a980208edf055c0a9834301c60c7c4d48aad08c61a1c568434382ae05444e1846308ae2d0c3428b3a857b05440a98155142a038c5184273867e0cf41a1851f0a3605440a381530bb60db427e838b0fb217f447988d326e21c743b486ab1686038c56840838e6e17241ad805f0f6a1b8c2e883630f2e055c0a881470bb60db40aa808326e22aac15e8b4113e2330c52c8cc1197e1eec17b82a109fa08c4231827319322c6c0928084857b055c0a8814705720af439c80e116ba2d7c4e6876f16b52aae0ab814702a605545678b07160a26d450f8b0305720af43b7c7bb054213f41188463163609ce47a88d50e3a1da435540838e6e17241ad805f0f6a1b8c2e883630f2e05440a985fd01060ae415e876f04e623c658280e116b909ce39c86e302ae051c0a987bd054213f438f88e911e223d44228c4b163635dc1c58d7901c2163c2c58123136a2bcc57f827304461a5c3808aaa9af3055c0a889cd1872088c5ad8687165135de0ab81511aee03844e68c3908ae2d6c3428b509aef055c0a989b51872115c581868515e51dbe15f85d106c61cdc3cb815102a6205c4a18b070ede3a9432087d2902f03842b48b5e8e7305440a98155147a038450f438b8f7a0a8427e88170e3d020e0ab8151028e054c0aa8b4113e2330c5678a5919821eec2b482a109fa1c7c47888f3189630e465f86851962163c22b87d880bf17441b187370f2e055c0a8814702a6176c1b6815510261ee46b18d61168227c46618acf14b216442b4838b046208b41118cbf1716017c9b886170c321a246608ca3196213f4230804f114a4fc4041438b82a62b3c2e883630e6e1e5c661856905ee05445a085910646055452c815713e21ee40a385db06da35dc1a98b1b123223d497c86e31af232fc9b885fd0716330430a8ca308c213ec42f438b82a62b3c2e883630e6e1e5c66185690e7205445a0859102aa29640ab89f10f72051c37284fd196e1f64390846108ae1da4651838b19620e5476e4d79828e2c6c46a815514b2055c4f885d706d2118c61c885f0bfa13f43998cc09aef05445a085910646055452c815713e21ee42eb8369028e0a7414982a105322e2c6388cc1189e35a465f84631aee1ccc69486e30dfa32d497c8cb709d633626bbc5fd0c361ab465188d309f61f626b4c5db06da185c9b84d65810e4fc442d413581560a4c72781349ac705440a987490e7a04aa6b0c15102a61cec010c021168d064e142824d050a18f43d38d610bea1c1c9df9303055e064c6b1875d05ae164c2f3837900060dec2a5817f0ba208140e041938bea18f43d382851ac60b5c6b087070da6064c0be81790006081499481c10ba23ae20c9c5f5050a1e9c38393030a061cd431e8d6305ae3584509889f0326179c9db81c126ea0de41bb85db089d358e14282509ac30b2c63c83050495357e128824f0662356e151828e9ab312e46224d55846607c266fc56d19bd354e24891929a930b241274d438296053c0a489a1005a29ea6a0c59309bd34fe1568d3d8a16037227ac4f50d821c72078c0f11a6b15c49c64d2b8dce1ed204ac0390129278632389e09a530abc36a87349a4b08f404b449f893a127c0ea4d1388220fea66bc64119ad34461d484670755343e608846b08ee1a7a686c6370ec9200e1b885251005342e1fd846507f9342631b87830ec5341e2b6841e99fb0efc7954cfb85ba182a67cc5a50f6933de2b6936508da2e1267ac25f0dbd33ce2a1848c99cf093c66ec2a304a12c7e31d8b1e87df190c77043e587de0f941f88b7c8f870c940b087c302bd335e10881cc8f6f11941cc848d0f6e122a66ac63f07f9334e16b8ccf85020942240c62f0a421204974874c999b17844f0869508f933262ea859507f5331e2f59314998b17b41de86209973097c0af469d8bea083434e4cab801e4ec264ec0c70196006426e4c97802201da64ac4b9097638ca3e7c7690f9d322e6458ed09923055c0aa8032991f0eb401a4c8b8a863922620c36906c60db41ad8c410a8636a2644c3c703492ace0a881551565196e3b4865a97732ee4319929899070bdc3be4c818bae17242fc85fb09c931f60ab8155030200ec6b84c7985961d7a634c2a702f90196235806488430aac151817c80fb17840ce81c103c210840e540258ad6164c012407b80f6000403e4c53859207024f6c03d026e27b4624c1010ae24e42623c3c7001e0e9a621c033007211d46084c3f8546057a61cc23108c61ab2273c2a109fa0344a00808689c7139c2e184e29857140426e4c29809a0c7c09a4c2386ee0de4233844e982f0dd41bb85c50b860f42609c2a10e39303e2d28144981b002c0674c0b981a094498b83290286134c6054c0d865e030c0a18c0b8b321232604c50709fe0ea2603c1e903ce0702602c30514d90e0e1bb839517020e042b9838298070eac34e869f0c7a177235ec6bd216e4dc25fbc0130bea339a5f9c63f088a0fe2144c017051205fa5f8c4bb08fd) (ReplayFast.packedGroup 6 0x32fc40984630b221db43cc87310cae2c2c3718ca30ad213ec0b8476d82aa29640a98acf02a22d040a386bf0daa1b4c65a8b0b0ac613dc5a441fb810625940a88b4100be054c3df87b90f7635bc65f881316161d4433f85e683db020c41f880b03da055452c8153159e05445a0805f0bae0da40a39369281e4f24411876d1716027465a81fb0e6a17f40c3476d810620fc40581ed00be1db241fc96502a22d040a983230636204c3ba8c709017054c0418acf02a22d041b185d105de0bdc627880b16151db60aa8a5902a62b3c0ab89f102a22d042eb814706a64da49e485ab1946195c0fd85b9813a32d22d5c71b0a3d07ee35f86d1161615a43be41ed82ae27c41168231171635a465f408380be055c0a8814702a61ce404180e105d6254c4e681ed0b5616e42d884f709e213ec27e8b5516ae2d2c5ae81fb067a204c3b6883f163608b41188b170d962d6a41fc5d702a20a7414c8b17165a1b5432b476d8bae0da40a8891912161e8437187310d7e1b443b6433d8bae17241b4835b0dee19f20fdc15112a6054c188831716661dd440941ed82a2020c0708157139a254c175873900be051c0a981ed162e08b414e81fb10260cf45ad87bf08c620fc1888b330eea2d7430080890fce208c586483f853a08b440bc3530f3f1c6c044433d82ae05444e681470d0a1a1c5a8807b1652115c63783131ace35920fdc739053a055c0a880e1139a08b417581470f720c5c58d835312321c6c04485ad0f4507b60a8808301c2055c4e689530e72017c0a3815306c617440fd81ed067a0a4c150829916662d745968d6916b6118c3ba88130f3e1b8c37e8b570b121e8448b87d9102e202e36987988f3f05440708157139a0bac2eb836914121ccc749881716be17f435f877d120e312c61c47758bae17241b4835b0df219f6695873283db020c070815112a6017c0a981ed06260c5c15d8b2910261a1c5ad867d16be1a5c34687750b920d6c3b187b48eeb1e9c7918eaf0c96193425b92951e0119f61b185d10f2e1d4438e42c18c8a1d8a0f6c08301c207ec0ab8151139a017c0a3815306c617440f6822304622ca45ad867d0d961a243438b4b16a2204c3b284610b1a1e5c3d1881719b107b604180e103f6055c0a889cd05d6017c2eb814716360d4c485871b0a3e2d2c1608b2d03da2d7432b86bf0da6205c3b6c77d16bd07b604180e102a20b04596873902ae27340a381fb05d60d4c38d851f16961b2c5ad885510922c6c48583630ba207b43cc86d7013a2d52160c08301361ce20f6c08305d6038402f815102a60d8c1b6881716be233c3be86c30c9e2cb4036815903da06ac16046cb8bb60db430c93708a3f118404441fb82a21efc3de8b5b1ad22d72041c73902a60d8c2e88083160e1e640fd84f58da61b4455c80a115f507ee2e8836302a6020c58387970f32054454283150e72176c1b68b0509ea4dc4581851f0ea207ec17482e7154a2ae412f81f083f7054c0ab89b508c608c427e82a10f7a1afc0a88a85028e2c6c42a835311ea2354405883f0e361c8460986010d561db436581fb009a013c558869715e507ee0a9894303f61c74558476d82a6055c4da8151150a049c04346cb8c5a1b2c68b471d8d26179a365c15302ae26d41188151150a4b843658ab10d2e2bcc02780848d9730a4026928503f9147e0a98083160e17441b18a030f2d13d60a985d106c61e5c4a186e6894317241ad87510fa634aa041c15102a62a1418a873905da020c58282a109fa12843b3827289431eec0a98157136a0544542805f0b92051c2ed836d06b63c8c25087b51026164427a85fd26e22c0c118909889eb05440a98a850b221eec0ab89b5028e13d4581823108c62c6c42f88f50eea1c8227ac15102a62a142c887bb02ae26d40a387a31226245c48c935716361c84111877515621f64344845715e512863dd815302ae26d402f8151028e1b8c25085fd0e3e23a447a934b1636088c1188ab116061a1c3cf881289431b8c02f8f230f76054c0ab89b50bae05440a385db0ba20db49b88f19160608c42ff864d16362b7c087891911ea1e7c38e84f510261afc57d837d0942131e12887010919020e17687bb0ece05440a98a85062a055c4da873900be175c1b481470bb60db404187611026131c9b887330e6a2c0c37186bf04621e7c488891927922c6c3be82990ac22ae428dc6d515f5131e02f815302a22a146ce815702aa131c28d861b0065146e0ab81550069131e004800b1c22047c71b438b80763672041c7670b920d6c04187b504e718f43b1408382a2054c542873900be055437c86f71582032c05587a71c6d017e2e4815102a60d6c0aa873700be1ed42f880830df21bdc065827307160afc39c851b01c2250c57f8ac10162131a28dc15102aa032c4a98b3316ae02bc263d30d1c390e2e0a88155019617441b187370f2e055c0a381530bb60db45a089f119862b3c52c8cb718e21eec2b482f7016213c42c58293063638bc3b48e310e464dc465f823108c6217a139c7370b920d6c3da86e30ba20d8c3cb8151028e055428d85250a3e09cc15e80210f760e2c07183430d962cfc27888a3112e131a1c5c15102a629e455e8acd01560a4c27884c711364f3c068427382a2054c1c5408380be17441b187370f2e05440a9808304e60e2e07380e50e862a2a139c7370b92)) (q (ReplayFast.packedGroup 6 0xda40ab8151028e054c1b185d102aa017c041812501ce039450589a103f62a1c3df823108c60bc414d881314060c5c3cb87a31516244448a934b0ab60bb49e48c4b10ba1df435684fd0d7e17f439a8a8885370bc40a98083024a039c0ab815101ca26840fd8a8708c61efc49b814706c6174419e838b053630e446987d90ab62a2c3cb87510bcd0a6e041812501ce039419e82f102a6055c0a889a103f62a1c23182310f7e0554505805f0bae0da40a383630ba20db42fe83e70dc61e9c3cb8f231516156c176864f1142228c3ec806d27924d5c3be86bf0e6a2a24150860105360d4c5378a750622056453b828503490f9e1c5815302a224dc2e4835b25f61ed21c5c15302ae05444d084630462055450585d706d217a42f985f50be21a4c348873314e601ec53f8a8900a2382c6fc8e031be617fc300811b09cd0cf60a98151126e055450584f109fa2a0c19e8a8885e3054c041812501ca039c0a8858114fe160c40989370ba21a4417882ed05ce2a2c1f38a7485e3049404180e701ca05440a985831026160453f869714e60c4c0aa8a0b126e15fc541833d15120a840ab89a103f62a1c23182310f7e051c40b41fb8106049407280e702a2054c0fd85830b02204c3428a7e83f7020c09280e701ca0e2c0fd815102a624dc2ed836d26e2226c545855b0f7617f40a387d91146209c43682f1076e29ea178c15102a6176c1b693710bfa055c4d082f10d962a24537822d16190e2e0a8815502a6282c27d84fd14f60bc454441fb824a054404180e701ca054c49b85db06da4dc444d8a8b05da1eec0ab89a102aa282c02f81470b5a115c2308a7f14f61a1434482f1102629cc544831704460a8484c41258106017c0ab8151028e054c1b185db0ba20db415e8125129229e44e184a103f62aac150838b0b5a118c22b846116862cec59b86850d1210bc4098b2500420c8411182f721310e2e04182bd03f62aac27e84a102a2054c0928a790aba055c4e1805f028e0e2c40985830fb216fc48b87a3067e0fb21c5c4a101060af40fd8aab09fa05440a9812514f215740a3838b0b7e32640ab89c30c9a2cec28f8687164a088c0e9451f82a204942508083057a07ec55584fd02a629e42ae8147071616fc0ab851f138519362508083057a07ec55584fd02a2054c0928a790aba051c1c585bf02ae270c342851f8ede0fb664c80888717020c0a881251292160459d868b0d22179a0fdc4a102a204944a4808302a60e2c1f681fb0afe160c59f833d102512860a881251292017c0a985db06da1efc3dc87bb1ade2d0c4098b4709424dc21f6c151024a054c53c8083057a175c27b84fb167a2cdc1f68d290a2f026c59543ed85e21dbc0a88b430716055c4e185fd01121c6c46986ac85e3176c1b682f0871705440ab89c30bb60db4231846116862cdc178c61526e107ee041815102a6049453c855d02ae270c0a385db06da1f642df8909104e32640fd8b4326e235a430a8b13166e08b428f41fb810605440a9812514f215740ab89c3057a017c2eb836906c6176c2e8823103f61afc3cc8735004217f4467864d0c9e2ce403682f1167a147c1f68b3685e305441b1836d0d8e2cac0f8815916260a740c341fb82a2054c53c83630ba2320c5a3879903db1b4404e8b3c824b055c0a9808301c626a40fd8ad108c608c40a881ed10261ee40928585057a017c2eb8369028e0d8c2e887a3122a245c62586ad0bfa280c3cb80210ab61f6427e8aab0e6a1afc48893c9122e051c0a9855b0efa1f6417884f7156a1b5456541fb82a2054c0f688130f7204940ab808301c624e42c282bd00be176c1b6815526e217f444d87a300421d8448989171232156c791935703f62aac6b48615071507ee0ab81531352051c15084fd0e421f643bb845716362b241118689155907b60ab81530106038c4d4893900be05442ed836d03da2b449b886870d0a2ab403d804d0dce38420f6c1530106038c49c82bd00be175c2e4836902a20d6c0aa81fb03da2aac3ba833d157a032c0558e370f4e19f20f6c15702a6038c4d48aad009a118c11887bf0b0a0af40a384fd03da0c6e2df8c99010d07b60a989390bae055c0a883630bb617442ad85570a2e2b5456587970f32226c3a881ed0be61a4403d8e031bfe17fc24d83d1158907ee04180e30d1a1a4c0f6c1531272179a092c15702a6020c07189a912720af40a8833f06460494090831f0636204c5568abd0d0e1dd45688aab08c6139a041c15102a6020c5a08897197e07b4191831f10261a1c61241ed82a6020c5678151168225942ed836d112e32fc9b8889b16160bdc2b4815514b207b466084fd054207ec0ab89f100be051c42f88130b221e8c48b89190fb22c6c22b822311d332c43448c2490bf055c4f881511682051c3438685184a32c4111858f08ae217a27cc59109f1226e1b185d10dce1e5a44bc155010629640f68cc109fa0a840fd8153159e055c4f881511682051c1188463112e042c405489782aa29640ab89f102a22d04092812109cd202e40584630462043442f480b8462202a3b6c23105420bdc3b6880b8252049c1a9871b01091db617b856908c608c427e82a110be16fc0928c99010907b60fd808312ca055452c8153159e055c4f881511682017c2eb8369028e0d8c2e8880b03da0a741498299171631c46278d690eea) (q (ReplayFast.packedGroup 6 0x2b41748ac115fe2a9414784e10cca0c42091c15302ae026c4da810f010e1f8c9a5871b159e0544542831502aa287c14d86e305321df427380ab015a048c5608aff0f421c044094299826a054c04d8acf02a22a1418a894300be051c149833d06a60ba41738aa51572199414c81da867b054c04d89430536017c0a887b91ade204c31b82998dea179a149c15502a6026c50f894305260a645608ab90eea076a09ac10f02a6026c567829b02a22a1418a8157136a0cf42d4851b026a204c27c80870fc61b049a584c48d83146c0a9809b159e04ac17687bb02a22a1418a8155143e017c32485d706d2051c3f2871b27920d4c3bd82a10d7e1cc43be44f98136054c0a88a8502ae26d40278af3009a2ac414d81351026146c0878acf00be192434484f91c46217a09ac15302a2026c5428157136a1b045798135009a1a5c55841358136054c095833d02a216a456782ed0f76043c542831502aa287c0ab89b51286051c09a46c182a6026c095833d02a216a456782ed0f76043c542831502aa287c0ab89b51286051c0278135826a2b043ba865f8efa0a846b2451b825605440a9809b159e250c14d805f0b920d6c39b873d10fe204a19ec15301362b3c09582ed0f76043c0a88a85062a055450f8157136a250c14d81470a361cf440985b915e6013c2c78135067a2b043ba877c8b731cdc2e4835b02a2054c14d812b01362b3c39e88130f6a17c44a1868b0bcd146e0a9809b159e0bb43dd810f02a22a1418a8155143e250c14d805f0c92175c1b481470efe23fc484890b26962c6c14982a105322b043be8ab90eea204c2c887a10fb21b8c27b851b0e61043e0a9809b159e05440ab89b512860a6c02f845d08c6115c087885f15e6197c25045b18d0a204a04dc29b0136026439c431f88c613c20edc05f06c6174436981299a1a1e5204dc29b00be055c0a8814702a605544b28b4114b227c447a812903b61df43de84fd063e342444d88130646202c65f8635013632c4250c6810bcd026e0a3829b02a22d040ab89f102aa29640ed877d0f7a13f409488f502a6017c18f89651a12226c4098323101632fc2c8809b0c92115c0278d6504522fb4334812b0ad21f644848780863f026c6ef41f78ad21e020edc129013623d40ab89f102aa0a6c02f86490bae0da40a3883f03b635b439a85fd11e232fc44f8615007636520edc29b107e04a404d88f502ae27c40aa8a5902a22d044b2805f0c92051c0a98d091136204c3dc81db197e08c44058b1b0b6213dc4858cb50f021b4466141db80be2594413412982aa296415082990efa313c09486d50b7104a60aa8a5905421df41498777053a2e2c1a5896500be175c1b483630ba2227c37d8cbf0f2a1db4095409b82aa29644b2805f0bae0d8c2e886bf03ee330c3ca809b05260a843bb86fb0ef9026e02f83630ba21afc0fb8cc30f2a18dc0ab89f101362fb411488f502aa29640a88b4112ca0a6c32485d7028e043404e8cb5094a1c5c3be85e70eca076c3de84fd26aa4da4349867f02520c7c1c58c3a83ef12843be86c1196a07dc0ab89f101362fb411486bf11ea017c32485d70ba212ac1be81db194616ac41d44a18d7e055c4f8809b17da08a43b68cbf0f7623d40aa8a590536175c1b481470e6a20fc44f86151716328c14e85ab06a507de654815713e2117404d8bed0452220a04dc6bf02ae27c42eb836906c61284095809b045a08c45c58cbf113e1df436193d1189d026e250812b02ae27c40a88b4100be1db465f866b1952117404d93f1010e013402788e88137017c250812b0eda32fc33087bb11ea055452c89650bae0da40a383630ba2026c04e8c4f04ca32d40f18159094a36e45c58311053a16dc6d9885b03ee30923b6c7bb02ae27c40aa8a5902a22d0414d805f0c92175c1b481470eda118c3be87350bfa1e7e61a84c78f3e234a250c15713e2055452c805f06c6174433486650f2a32fc1188463013a32d42e885d7094a055c4f8815514b225943b285e70e2e0c4426384a10efa357c05484e691eb042c14d48f38f02117475948f18462118c5e148b782a6055c4da8acf0536017c1148231154a19a442f489b8b920d6c43fc64f0f69205e3338d60880f1174450887f080d07b60a8829b112e028407181ed0579028614d8897057a017c68486bf0c9205440a98939102e204c44d86d10da62b2c0508ab4913705440a98a79064616140108d610ab6226c3bc489780be342435f829b0c9205440a980e501ce24dc40b88130e92160c18b889715160bb43bd889b826623fa44bc15102aa054c50586d10da62a040508a7489eb05440a9829b00be34244a1881710261ce427a8d6290bf05440a98b0301c22d6a413c64f0bae0da439986b100bd205e2e4835b0f6a1bd47fb477d85361df466047178bae123438b825082570a6c0a88153025520460f181c68efb05440a988f08eef0a6c0a8815318e22cbc0718abc8ea3324c365c8ad0d9d1ab62f493148cfb00fc66b465b89aa1232327c6351c79193631a829e8a3f111466a43e782ae05441f344f184621aaa250c1511682013c0268cb10d2a3092217c65d0bcd0f9e002800300ed0e2e118846311f10cf627e881086230dec12885e7091a0a0c64042f1849e29b4245405f80be0a6e0a88153020a36a20fdc8b707c104962909294810718a432d405f8bae) (ReplayFast.packedGroup 6 0x8204fc04d02a2054c14d805f010e342404480e31292226c409858302ae270c2ae809b057a13f43de8649028e027c20385271bd1027e026829b0112038c0a88b37013e2ce2050c15102ae270c0a38b430ede118c093409f82a20a6c026808901c60af41b4836306da0d6c04e8b3d06fa4dda044c15102a60a6c02f80871a1224e444d8813009a29e42c2815713521afc04d82bd054213f43de8649028e022404f8ad101420d1c1148aa10cd619a456388f3004102860a98147057a055c4d4815114f2161404f8ad10646043c22e8129102e2b1a04fc23108c6043a044c1530536021c02682bd0ab6155c0108acb0dae027c55a408780be0a6c02681230142038c0a98559158e155c56581571352048456884630462026c15e82a109fa1924043811f01a21ff49f88088810f055c0a989a908c608c42eb85d1010e1c6c4698c350bfe12ac1be8ac48247055c0a9804d0536028407189a902422b4423182310b0a026c15e82a109fa1ef40a3810e8243054c026829b0142038c2c2809b057a13f43de805f028e07b40908a91024616fc3ec8c991212076c09a8aa083b707b40a9864906d20d8c3348021118e4f4455a413582ae054c4d482290111048e026829b0142038c0a981571352026c15e82a10f7a017c0a8845d08ae2b1c564866b15421a141148813064604d4094412180be0a6c02680e303da055c0a989a90b0a026c15e82a109fa1ef40a8814703b6117422b8ac71592199c01081210e7616c2090c0e302a6055c4d48147057a16140f681db08ba2b1c33380210cd62a9c116864902521dfc0908123120907b60a9855b0ab200843338ac683b708b4087c10f063504a60ab8153135219240a385b308ba2b1c3358667154e008458d890b0efd02860a8815713860a6c02f815301421dbc114822300da2c943358b3908ba1a1c09440a1809a05440a98a790aba055c4e1809b05360af415087bd00be19240a380a1102604d4094845d08c6115c59c8b43167619ac333868900da008459282f30efe0c843774129853601340a88153102604d42c18a790aba026c15e84fd0f7a017c324814706c617443ec8909119e04a4010413586c6174439b87951ac104ae2308126814301340a8815314f2157404d829b057a13f43de80a102a2055c4e181470686049e1f685be81430544026805f0c9216b42c08b3b0d0a2d0c0a881571386131c278409b809a0a6c02f86490bae0da40ab81510136038c07289c3168a028409386570e6a227c59b85fd16861dbc61a85ab11a5049e026829b0136038c0a880e5168a25242ae805f0c92054c35f8d09113607b440980210b06358417b878111fe4d2c093833f0f45049e35f809b0536013407280e302a22d140f6802105ee157402f86490f02242405081511292055c4e185d706d216ac59b861b02550286026829b0136038c0a880e5168a05545188b130142027459e86d50a2d028614d804d013603940a880e302ae270c1168b4500be19242eb83690e6a0284044815102ae270c1b485d70e6a02842fe8155146208b43f3871b10da234c3578b430c2a076c59b40a188c611845a18615166d026e026829b00be049c050809b026a0af40ab815313522a44116829d06d2175c39a85fd0c921ac456893d91869076e27d83b6826b0da42eb804d01421cd42fe829b00be05440a980e714de04d43588a86826b05440a9829b009a039c0ab89a1045a017c324813481370a6c026812706d2175c05087350bfa017c324809b0526055c0a989a903b62b42149c3690bae013405087350bfa0a6c02f864902ae05440a980e713422a1c0edc231026b118c3cf412782a2054c55580e71511026e02685d706d2054c04d8ad30142227a04dc04d0536175c1b4815102a6039c5448897113d013614d805f0bae0da40ab81530136250c56789b5009a08b41188a9b10be049c3be86170257193c399412780be026c026829b02a62b3c0ab89b50462217c1148aa50cc208b454d822315620d2c0a88a8502aa287c4a1836906b613f409380d1015202ac0568ac115fe05bc421828e824f026c02688b70256054c0ab89b504522a9402f829b159e08c442f866b15d6159422e834706a205445428649028e1fe43fd93c911461dfc2c785b915e5043e08f812727e60342026c15102a6026c5428155143e055c4da8acf053604d4087811f009a013c5588af30d2e0a4c1a282e71572076c3be84fd01a2054c04d810f02a22a140ab89b5009a2ac40278af30d2e2b3c14d88130572049c18a8c18852705440a9829b013604d40878a8502ae26d40268ab1009e2bcc34b88130f720ae4093811f159e0c540aa8a1f0bae0da40a382990efa0a4c42a940f26961fec3d080d10dc613dc39886d115f50ae60a9809b02a22a14087829b023e04d4567831502aa287c4a1805f028e0d8c2e8873705721e5444d88130f7213d43be829989fa0a8442c41238ff60342087c135021e054c04d8acf05360544542831502aa287c0ab89b51286017c0a383630ba2048c39b82b90f2a226c40987b909ea197a091c135021e054c04d8acf02a22a1418a8157136a017c2eb8369028e021c38d812305321df439882931412342455c8d6f05ce0d4a14cc15302ae026c4da810f010e1c6c09a8acf02a22a1418a8155143e017c2eb85c906d2051c1ad87bd0542139c1a980a90156)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x23d44f5921e91eb18c4319925291e7148c8f248f18f8e0582449c81d0a26224a477c267019523a632183fc91ab1fa446a46a18d422462391c7230e09239632281cc87c3149c1f041238dba048c36d48d78c86179a46aca3b1c1a06341d8817d02be08cc19684210381233e201818f02be2f540ae48c38842007a45bc44b042e13dc50948af855e1baa455c8dd1a9d228e17e8112913f135458c4449889210e40ea489ba55a38a244bc3090ebd1ede58c844b042e284c5fb88970f6e184244bcb190896085c5098bf70c2200bc1d344cba56e23921e2c4cb078a0ea243fc32d0435218e39f886290bf0aa439a485d885622bc480485b85b2073242cc42b16691f9e08f87e69087168c0a0483f8f4e1d9241ec62d209520ee2bd8114904f044c17e8817860e072a409c62911f520460198b230071202e11f93708ff7099c50947eb834e056a3f3c4c301691f96316863123691f8e8a4862922851f660f9842c8faf05fc152817a8f6f09043db47cf831a2fda3dec4250efd1ede0bd817f054a06a23cfc2df03951e7606a80328eff12ec9668bf08efb148c0ba477b892235123bbc4bb07211dd6106817e81ab035406c850f006d1dbe2e085cb09bd1db60e093750bae137a3a8c59519d11d1e26b83a88e730abc39a471d840a05e238dc2f904a11c5e45e86ce8e0311043da44ab89fe12aa37dc7690c521d4237ac28502f11ba629087ce8d871da43a646c184ca0b7c66e469d850e4efa34bc32d003d1a2619281c08d0b0c9419388aa8ccb0ff4685879c8cc30c9c0bf465f8b82170c25546578f4e1d7232ad0c10e2242f230fc2a701b117fe24485ff0919186e19981448bff15ac25545cf8ade1e422dfc20d11dd16e6106817a8b670a1412645b18ad615cc1fd45ab8a121cb22c7c26d02d612cc5a6458587261606212928907f9156e16f824e868b15041a287b707f9154e00783c7075112a616e824e894f12a42e584a68aa31544317862921911546867862b21bd146e290862f2569145e2e1854c89fb18cc28e406f8c5a01ba1c5c14f071513ee1928c5289f3005452f4171829205c227bc5f3180513d61ba8cf687bf1fa41ef44f1808e2c82273c375170913861ba8b80898f2df41fc438d80420e3202ac62b00a904862f48120821f119408744c5854a30fa23ec4111991106631e8e3c880f18ec40840898da602221f6c6391a250e86320869c86a7078c58f43518c6a0e821a5c2a70ca904b60968a12868f164c37443458c861d1a1a1c03f0fad09e60a88278867f0834461433d85ba281219dc04311ad0cde2f68f14863715a446743158566227a093c647024d0c461838b1c85e3142469442ed80322aca15ec5ed188d0aee19b8cf885730cdc60742a18bf625da14dc0430fd50a66286865685270ad420c423186ea2e4a116c32b173508a62bc85ce8447191c23e41ed8afa2d9a0edc379261d0766888813589720b6a095c1e302c104a62358092824f011c1fd4123861215d43cb41218d62187a087c4670701039e2a985c10aa1038e2fa8017014308140bf409f89860e4204dc2870499022618282af0f2a172c39a40878ade1e52036c2330435017e11a832d02de086a026c5e108160e0423383f8804305440a9829b010e204c026802101ce039402f808900da160453f8691126e4ca444d408982a2054c07280e7126e1cdc44d406d82a2054c14d80871026026c026802101ca05540738a0b09fa055c4d087bd00be19240a3809f06760c4c53980a100da2a2c3bf89090fb2118c3438a8680db017c04d87bd0536013401080e501ce05440aa8153141613f404f833b010e204c1898a730142022441e82bb067e055c4d08649028e0764071806c814305440a989370ab615645458a7d0cc61c7204fc15102a60a6c04d804d004203940aa80e7141613f40ab89a10f7a017c324809f11aa028403682e9045202242d9855b0ab22a2c53e86670d562a1a044c90b0c9205440a381530b7e1dfc0448a8a8143054c0ab81511342051c05085bf08ba118c53e866b150d02860a88153021d027e04d829b009a0084072815102aa054c0738a0b0542055c4d087bd00be051c050806d013e043e2ad8559151619b453e409f8536054c0a8804d0042039c0a3809b0f7a03940ab89a102aa282c15080a100da13f402f8649013e2a2c071c66907162a1a050c2e904522c6a04fc09b0536013401080e502a205540a980e714160a8427e815713421ef402f8649028e0bb43bf8b1b121208c411487d9150e01b422e866b14f9021e04d829b009a0084072815102aa054c0738a0b054213f40ab89a10f7a017c32481470e92160c18b80871516156c176877f1212242c3ec8b1b08ba118c1148a7d150e19ac036408780420c5c02685830e92026c14d80e502a205540a980e714160a840ab89a10f7a017c0a380870ab229f4333866d150e01b411882e92131021e02f829b009a008407280e701120c5c2c187490f36026c0a8815502a6282c15084fd0f7a051c1b1885d0b7e4d2c9e787a10dc61b94541808702a205540a98a0b0bae172427080a901a102260a9815702a2268422e846314fa199c54340879a1a0bc2010c09b0f7a013414d805f0c92055c0a8814702a60af427e80870d7e342404480e30aba270c4a4889b1026160c04f8461025602843ec8347045224243c0806d0cd2) (ReplayFast.packedGroup 6 0x260407781430b82347a079c0271b6e05340a78149130603cc2ec863b14e219240a680270296052450582fd1b6e051c117868905520a945178a4114521c8451581b903c628b40a68149148228bc32485bd0b6a0d3c1a68601030e208441193c9119a231c4628a430cd228fa300c14d029229040a789830296282c49286050c0228cc51f80230cd24e4c59e8d230dc239b2390c14d0296052450582fd029e260c49285b5069e0d341a481d7106e20e44118907030e231c3028a43146615f40119393271917660a680270296052450580f305fa36dc2ec857d03da0b8c9c645d9829a009c0a58149141603cc17e85d9163a28d22ecc02701e605240a6814b14160bf40a78983028e1c84515823d0bb208bc3448a608e43009c0a4814d1486194c6ec40f39b6e19040138149029a03cc0a58a0b1b6e2d4c0a78983028e2d52357c2a502bd03ce079814f004e05240a68983028e36dc0a58a0b16a62d6c324863b039611ac15482a3054a28a40a4814d145e29040a58a0b0b7616d41a686af14862cf4463890526ae1c8430086878d0e28fa357c3070afa4e42079c14f004e05240a68983028e36dc0a58a0b16a628c42de85bb069e0d345228b5d0c9218ec0e5846b060e0aa415182a5148228bc51487610e7a15f43348795147e1afc30086af01e61c8239ec149029a0aa41518a43167a1cf436d8f288ec305340a5814914160c1c3248a310b6a0d241a08737109a290c3b088c71a6a23fc06f89ee909b05340a5814914160c1c32485bd069e0d241a0857d0cd24e3451f80df0c021abc42682c496bb05340a48027028e36dc0a58a0b029e260c5a9864116ab072c235830716aa17625adc1cd038a18ec11e83070bb207045aac2a314c12d4e1968325168b19040e64027804e36da538c23d102f08dc0e4446b839a072c11b83070381009e1538147004e0cbc1a580b70b8605140a0846b0bca02ea235c03f08bf0b7419d824f003e072a013c857054e052c0a480270a160364005880d168a00ac0168817126e2a0c6a18a6f0176001c538864108be070c56a8a870c062d4c2358dc30b8217341c4844f14fd2b5623b8ad496a70d0c6ea446b8292052c0a38dc3071229fc235939d0d3617a46ea4a7d87123b52538c14b02922a0c11e8129074a29fc1c48dc288bf052c0a48a830b7629c40e3823700ca024c53f847108ee0e2453e8a870c06194422f48178aee04549c8804305fa001c2f28816968b052c0a78149123e2684003857716892d4642b81150ae2121a5a5c3610225009e0138dbc969307745a3c19902b9009e1ba9365070a0eb40138d430af6001c5a2c04302292d0618381c104762d025a1c23b195d2d0611e8032967f0c1c0894b3d829a052499a8a2e944f0c0c9c84a258932122a39dc14d0296287c512873b144d1a261518688967718d435a87c68d2f0a8c3cf869725f90a2610a8288967319143b24203841e080a59bcb371672148c292922e967348c42939224966f45548a7852122992cd632085f511da1a6a599cb33225a4494290912296674d24293852523492cbe58784bb23412cb6323804705a64cfa595c017018d12ae24684ab09152ca613e817691e723cc8f691350a4e476a479c8f30a4a148489948f391e644fa332c5b10cc92c9631d8b7a9643011c32381c8963f0a1c38646598cb21364143809b181a34fc065427784ea005c13b824c96370a142fc870c962f09446ad824e909b312c4264b13a2521da489548178086205c08045178ad6145c2524b0d9842153213bc277055a031a070c49101c12c2e351869f160f17a49b84b0582022c0e197825095a307849a0485583122b42421c075108601e2173c2e710a92bfe2be938c90ab0a5c42a4af9802e0a0c0bb4adf85ba010c0e248419082246256ac24501252b4e16982df0f692b460ee815c8f87097c12687c3049d22e645c8488959b1b7c36c850d055e1cca565c6b1158f19cc33783090aea1e52562c49b0911199627f86648caf18f432b4ac18ad613fc2c981d4957b4cbc31048b991724d9255cc4730cdd22e61c288b909152ad62ca81d4956718b444d46cb8ed21b2a03ec19900f91ede2f987b687171efc1c541718f7205c246bc37911ad235600688d4868b190c1a244f589ea0e12558c63116c923d631688f4916f004c45b496586f64cb21e2c5f707891dd62fa87748b7f19042df40f78c6203da3cfc6450f3d11f631c847c8aa7010c4b243438bda154a096c12d00260d0a400c01710012ab61bc8015199520361bc880c9557006c2fd88d4954f08342fa817a952318cc316923695172e9434d420384060702542c2430d792a062ee877094f7170c2a54a798f061d7253bd1ab0c6646123eac3790fa929d63c1933c81c332cc57c80e116a529b6337867f0eb927be42482c48d4f057c0b08181039e2f9c0b4445f88be0ed44f786a694bf0eb43bb447f897211fa52cc62d248528ee31f8e3c919f17bc46746c38c521b0a504c68d02fd281631a86749407280c91d8633241d280e318862f240527c62f881da9353149491d49778b2e0cfa2c7c4bd0b1d259631d81e5059a072a4a9c2811c01200e08f8802929317cc7fb49438d6218823dbc7b70d6222da49cc7830dbd245e2a5802091d718d40f188ea9217469431791b2921323ec908862f243923ee3188633249d03ae08f80ea91f3)) (q (ReplayFast.packedGroup 6 0xf6c50f4023801605340a5802712460524505802300c2001c0a7898100be11d456a8093046e28440d68a1501f21694035405f801605340a5802712460524505802300c2001c0a78981035600e4120805f142206b450a80f90b8a024a030c027029605340a48a0b029e260402c80091246001a013c1d7004e0cbc011814d028e018415183030382091c077823d011603c4076811500160802078c1430b824e32077c1d7004e0c0c078814d029e26640118247065e051c15181c106920d042d780ef046a00cc0058009040103be4c682cd1682002c00482b9027a267c06f87490f46049c1614061845601846a88dac80c3009c03080ef049d01860c282c50456075c0138023029a053c17e806112360b34033800680c30b1411581d7004e01840114185858a08ac0eb8027065e008c0d5814d029e06141b082fd10fe0b3404985c5028603b41834185804e0c2c162822b03ae0cbc011814d028e03bc08981c101da045608a8185046e08d4019430b858a08ac0eb802700460d9c1af82a510220c2c077c0ef02250c2e019806180c201640a68307822a06160c28006858b009c19782c4859b26244c381ad131908ae0eb8027065e008c0d58147060e08ac5a082c58016002412780ef027908be2f0866e84570d9c26281ea83af009c11581d701de093a115cc150695075e013832f016e075c0a04201828a170451341e5816e170c30f4185924e06b449441159256001a035c5a30d3d009e013806b06063522035d391163a36f42bb838480cb08f40f54027804e002403580650292044c1838947000d019603283030225019608a857b0aee019403580270012053c0a48185123e001a0c2c02d030904664a7800681e7252c003406580d6009c011814d029e05244c18a2f0116228c51881ad145a0cb403280f3022a15dc2bd8a39146a05240a6830b1486194c08c8907110204540a4814d146e16f42da8571147a0f6c20240f38292053451b8147115234d49c681c1146a0fdc51e85770afa0aa41ed86e1167a3be2035c027004605340a7814901e601ac4c1805b145a06b44518a3080d701ac016883b022a15dc0c2c37f1b7901ae0a7814900d620ec4e2406b8292053c01380f30046044c17e89c3035a26fc03589c70082215c08a89cb0aee15c44e48b51139a11ec1ed8eea81e7053c0a480f3167e26f2079cb3f004e022c0a6814914560a9c11781130606093a013c027022604541b085cd0125009e01382a7029e052442b8113022a272c1b082fd06160c0c2bb85711386273c4e089c916a22734363847b0e863c3c1c68f08804f05340a781491306009c1838c110b9a4e32013c14f029205344c18023035616f41a7834d068216bc0a38a2b114628c40d68a2d00be0cb411b821b1452058c13a81c106160c0c52181851046354471d8913119a0afc3d1822b0d0e2912011c14d029e05246db80270046011c021803f01e607944c18201169604a2100c149029a053c4c18ad5147e000451b820101221734238938d146a0c1c1858a2b0cee19447038ef50856060c76d4201829205340a7898315aa28fc0178b2318860d845158d35271a28f42bd857d146a19dc1ed86511de907960798db7004600fc021832f0286075e2e0811481e736dc011803f0086009c0a6814b029e05245058981065e2f4c0a18ad50b8a168c04ac09300e708dc34f4023804e36dc0a6814b00e6248c05d80950296053401380731246008c079832f1b6e030c0eb92b90289075e0a6814b0b8216642d285a3020e286c25b82e3059a1e5c39d8e0f1dfe10ac6558ee4812b03cc0a5814d004e01cc4918db70c02052c0a68923017501ce0eb807301e6009c6db8147114602520ebc07301e6009c6db814701de02561978b5b046e01840498b230b8a0514005800700721794152846a80e736dc01380f3065e01cc04a814d029e246c00340958016002409e80ef11b501ce183802301e60cbc0138db7028e03c404a8009001605340a78999065e051c09e8145057201cc07785c10b8a168c4cf899b131a264c25b87490552107c22f89910c8a0f6c77f409580660a945a04073865e0d241a085af029a053c061813d0572265c06f80ef133e26343a486e5058a049c3d0402381e60cbc0138db7028e18ec01181cd039608cc0f281c105520a8c152809503ae0804039412790a22462039c0f1029a053c4cc899b13160c449c88991024e17042bb857d028a1b844ca80730d8a264c1ed8ef88403009c079832f1b6e008c31d81cd03960794119814703820a94154809503ae002c01941d780c230442e69390812b08cc197814d0296053c4c0806118222c8c2e281d700160512011cdb70c7603cc013814d0296053c04a80231301025607788268047052c0a680f3065e36dc0118027124602520ebc14b029a288c5068a170c0a030c56a8129143a189450d83a514f9025600380bb001630442e28144804736dc31d864901e60cbc013834f069a0d240a6814b028e072410085d900c202544918a0f0c02154c0e082a9054a288c50681d7106e208c0c38605142e008c0034601865e4ae409e409580c20cbc077822f027a050c15482a50016171404a8121182e001a2ecc649004e16d41a78349029a052c0a3814f1302261c07782fd045e1a24154898b1336075c41c8907118e2bfc4ce4201829a052c0a782370402) (q (ReplayFast.packedGroup 6 0x422f838d02ae05540d78393006605640d08431023638947658e7d08b63bb208dc45f1b8a117c0368001035e0e340aa8157072600cc0ac8431006a0eb40c084551c4e3a0408d8f0b0be205a222ac393071a01b40aa800102ae00cc0d081af08be0564218824f056e00d41d681cf08aa369422dc4bb076a099c12644559ce6386431987530eed10c62eb85c902a20554064809b09b90e4e1c6845f00da06bc2eb85db0ba21154252843107aa0e4a22ac36906da32e40d384318bd205a21f3c287018d06be6e481af071a17a42f8806d08be10c413383e71b6510c60d7838d0be217a4036800108be073c2eb85c902ae05442ed8155018e093412884e502b2097c15b848d006617fc28983d5070236e41ff8bb887cf0da4000815106b6055414780c91b8a12b42eb81570bb605541da815f0066091c1ea8021090a0e4a1dac36902ae0db40aa8181034e323c384434b9b4e06ce9328e28835f01b40b4c005086101b622f85d70b92055c0a8815500da05a4008845b06961a3c34a80c701920a1c94d84dc82d336cc22f8dc500da06cc0d7800300120ed41f38d8102a2054c08082b70a260e340e7815706c60db43198bb9036a0ffc415883124c64a5c0f783e30c6a109403d81f302d2060426d84550cdd136e1b185d10eaa32e43ca43e7835e0ed40368009000606cc1b4835b080a18f42f385f1051e36043a28633080a144c0e7815702a20d8c1b68bb9036a0ffc418929703de0f8c212807b0d0608bc3aa8250876b01b4004800308be0e342eb85c906d205440a985db0ba20db408184050c7a179c2f485f1034e0f5427c8cb9094a0e4e9b28d82835f117c03681b3071a073c1b4815702a2054c1b1836d06b601d403b81f30d2a109434783b50042040c15b84050bce0dd41bd876d1d2a18cc0d786a710560564123927b19224c0c1c98c951b1d0ed62e485d10e8205440a9810125360ed20d9c06d02ae05440d981f300ea00246c541b380da117c7658e7d0afa3a740d9882b24c605a40c0815702aa362c0048032836738940e7815702a206cc3188f0107ce15c403a800309b50f9e0d986311e020f9c26d4571835e0adc0108513036618c478084250d2a15c42a287cb1dd915f674e81cf02ae054422d834b03e6109434a857b105605440a981b3035e18c415b8f01020215c22bdc15102aa49ec931839302da12b447745718b9217440d782b7004239542a544db86b606bc15b8419162d01b66e48db908be17242ed844f06b601b46d0815702a6055426d842b1cf207e42b889a7013226222b8c1f902a2054c0aa88e1009e026453944db8c66073c6d98dc51b4e07e4415927b24c6136a2a9c00b0069136e0b4890f18f910162e483630ba20d6c20244759fee07ba235c3771291117e1bb85f308633fdc1b1836d03dd1016172854f00410ed62e485d10a960b842a4439f82a205541cd839f01910e361b1836d03d50d3e2e485d1037a010c48b434d801620321a5c15702a2325a1a4c6910eb90b361bc82cc8683055c0a88013042e01d2185c01909b50c1e11d81a6859b002466542c586560b9215cc573094908de3898b2a8463062c12b815e845708c4399417382e60932100c0a102fe0ccc0e041e584be1b720ebc19917ca00ea0c3c3291605035606a80d8830b057c44c816082930a1438d85b2828f17e437a4127891a122c27f859b09c9045657c817902f60a1400d84e481f71e4c3cc852f0aea122a07cc0f90b660bc412f88bb091103e639986eb0a121222078c8bd117d03be00d820502f6090c27b40ed8f262f44512879681b70ab412640d58a0a142c24440bda4ba2c6c2818738812f0e141e840958482025a035c1590dbd019e327937080c70cbc066813e80c305040a180110199017e00580c680b301648ab89a924690166015923d0a4e4562015c5230a424572013c3791b2d008e0a7814b004e008c030800900560cbc05b8059123a018c01880071356019c034803d008218444d7805f028226cc1c485991d92391c24689b50a463b3a031c02b00460a9c05b8061004e016400480d480b300240a5802d00c60164003837706f624ec49f8dc3071225042cf850509bd00ae0a580270292008c0a789a1005629bc0308d43126e002402585bd0b760d3c1a685af01da2a1c06d888700d6025405e8a7f00ba001a04ac3b5158621ca035c2a700d602545418a7f071210c206dc1490296009c0118d43029e26840158a6f01da2a1c2de85bb069a4d5c43680f114fe03bc06d8a8d0dc61be454486050e3d03c60a58149012b24dc04a40ef90da4d5c013814b0292008c0a789a1005629bc0308d4300960a9c2de85bb069a0d042d780db0dc64be448a888908620e24541806b0dfa1c7c54440db817a0ed42fe86051512144469640bd854e0e2454180bd01b5018601180270296053c0a480611342350c0158ad514de2a1c076c60301da208c4668bb281db0d3c1a68186812b1a0433d85e680d717f43028a890dfa1baa030c023065e02dc0f2814480bf008c1538027001e0e941d58d21075a17dc6a1832f016e0a3a011c027029a052c0a48a0b065e01840118145057217142d1814b029a053c4c08ad50129008e0138061029605340a48a0b01862874197814f1302248c00580070046283c11e809302522c8c2e2847114360e9450b814314320e2402280fb1d92) (ReplayFast.packedGroup 6 0x8444c44758042139a22fc02109c1116e0108b8c88ab00845c344318042131a00fc021003d0dce010837286df00841b742d180420b421b5c02106d50d96010836486bb00841ae42f580420bd2211c021273909ae010826a844b008411241d5804207520e0c021038110161dc840b07010fce010801500820e9456083fc83f718bc29081fa87e34efc170826718ea1d921f4c28704a10ed6020851e873f05740af838126ca19ac31086250bd6142436a82af0e610e5e0f3824302b90e56020847c872700842fb856b094613546888ab507550da60498c11102d0d6e06481b3854e03720aac021077e135c1d283a902aa4d94500839908ca124c55a41678bda4a820abc5f70e0905561cb838082a718cc1f140f982ce2afa04cc001006901b620886390cdd00866df815702aa00846e28c671ae100860368d710fd200846df83750be24c2c2f3863f01f100866d98387036600842eb85c906d2054c1ad8155051e379427284c304da2afc04c8a5286db0dd420c43638f8a086a1a7c04117e50c2e31c867485db0834598429b891e3f9a0d9c0211b49013e01f804e82d30114081415183c60572062c2df04a1013e10892fc804303140108dc51ae20064400836902ae0db40aa8393191200ca010c04f053617240a885d102aa37141bb82ed0032031c40680070a960d3c4488020818b05440aa80c504ce017c6b841158c821ab2062c15102aa031425681150191031608a8d71100205a46d9404f809e01b61b4836306da0d6c998404f818a01b4027802102a205546b8889100bd03160628115801635c2062cd71009e00841ad8363018a0114172864303660fd4212815102aa031c13380c9095a045440083790bae17240ab85db072600cc1d683950c2613741e8848b093637141da838f1d1e3a14745886711c62d320d9c04f00420d6c1b180c5008a0b940a88155019204541bc85d70b92176c0d98d7107260c2c26e83d106fa122a185c1570bb617440aa839f18ce4ca421141b38c860de414f40c586f2001a027c15702a210c402780110082111403b404f8862013c22a80c500160c2a062c8010862013c23c82ed0a82150c1ad836305ca094413381b308aa0fa4202804f08aa10c42a0854306b60d8c172825104ce0fc40628d8087e311541f4804f100210c423c82ed0a82150c1ad836305ca0944133816903650fa64008431009e05440aa84ad0192002c1858db283673a646458df91dce0afc0d9430b9b02150c1ad83630a820b9412882671b4203160fc8e29103249d42a08479188203dc6f4404f82aa054402784ad0192002c0628d8e83673b9c31881b2818b05540a884ad0192002c00c80cb050e366425c8d86809f10c40aa85d70b9205440278267260e3272027c43102a2055402782870616017c2eb85db018a0f4c1ea863f198d03166c185f106f2179c1f48380809f20046d9845f02aa175c2e48151193a0db41ad8801043610c41bc8513009e032400384dd07e60fc40628dff0906223446f86f30f3617cc35140c59b9e116c6dc404f86da0d6c400821b003203146dc8da102ae05440fc8b2713c6013c6a58dc488bf20047858eab1d1e382c4498e28886320042e4815102a617440aa84310a9615249d993bf000200f413380c9095a36cc6d08db90a2638a440e92b70906373a22dc7d11c5110c6400815102aa0bb42188ecb1cfa116c00880c9018e12b413381691b15116e0a8880105da10c47658e7d1d3a05546fe845f095a116c06382671c5220744348391075a0e4c6c5445b8862116a22fc15102aa032422dc00b1b1510c66dc82ed1b8a11540a88155086200440638267019212b40b48d7088ab20046d94431900236846d9863305da07e46e2851308560f8c2bd8874880b05a46ba41b39cf206cc97543e788220e021c9c15702aa154a1c6c3bd26c90a663ad85e682d3055c0aa8033006a06041d6870881f301b40ae80f90be205a47fb841902a217242e88153080a040c2a481010bb601b468385d702c2097c1238299090a0e141b4836306da0d6c9bb43418cf2187214cc5ff0e160a641c0416981f201b41b4836306da0d6c1bb800306f6058408a876d02d2116c20241698b9205440a985d127664c0c2a58247004103e62f8806d000200140b0815d0bce097c07c818f050a282405e411582a205541f340f9800a10642f88405007a01b400285e70c4e05740c08db31b4236e40fc8d5c80db01b41a085f9071a175c2e48369086211541c9800302d20a1407c85e70b661c2c38381590d1a04521c9c341072601b20b4c40500da0d042fc85c902a2054c2e8854902d2040a22dc5c902a2054c2e8800506f6152408144558fd210641ba8d82886301b41a085f9071a063c218828502f910c603683410bf20d8c1b6800308e90e4e2fc838d050a05f40ac85b286830e4c036836306da0d040028430872701b41b1836d07260ddc218c1af03dd0e4e0368801104a0e3403688010726175c2e484e50bb6113c3f481531b0e10c46c58d751b1e10ac3e48af1013a3f9a218c4bb09863c2a1c9c06d071a1fa46c3838d0bae01b440085c909ca123428987e9072610c42618d98886301b44008ded1c4a387421592e687270e342eb806d10021724272848d0a260dec3f483930bce189c6ba885d1b150e4e2fa806c835f17d47fb411b831e17bc0bc406d80da)))) (q (q (ReplayFast.packedGroup 6 0x2f4433c930b147619ec0d687b900a201c45e58bd915462dac5fa832102960bbc14b938680e31ee42ab86e300e2160c12686fd014a2abc57389ad15ca2ba4190814f022102960a5813301ca02945d141338f72306c62c8c5713ca3154190811189d6115c9a940e585e6052c3dc829704aa4d1c9b48321014a30c2038caeb18b6029468040518aae056c371807100a2074c80783db01ca313465680a5159103961ed85830f720c5c97c891126964bdc072845d02662ada072c2e901ca04420e9c27103a60c5c1908c2483a71ee43d281d3159e313c0528cb484e32bcc62f80a51a31074e48a93f126961144138813313b2074c5ba427188a2279c0e98c1c826736b417340518f721b8c0288aa517da2f745b78bff02960c5c2c687dd05cd014637185830a521bf4028813304e101464ef8be917c22da45e48051063a05940fe42718b060c5c3a492f91222244c44e88470a560f6c5ed8b6d179a2f8c14b816504e114a62c1857f062e1d2409992f912222274295852907b62ff423d8bfa8aff2f5c55080a517d504ce2c1874901ca2a7c54789a5029e04ca038c15b0c4e0adc245900f2036405480490110a4201c222eca9b07b62a520d6c24d0dfa12242bf845d035915fe57788cf18b906b60d688cd17bd06b64638c5118d6307c63081ad118911762ab82e501be236c5ef8c5d18d6318c63289e915763184275847b0afe053c17983db1dde117246dc8c715de233e0528d04919b2aa40528c00918f231c80783db15ee029468d48c79612029469b48c587b640d2461c8c50e66172c2f3865d26e20d8431e88c2918b0d9c217937082671ee418b813305cd230e7fb87968cc715e433187968f431d545e8432386461e8245fc477048a2c1a1b5c36b0a7620a245dc0170506224a45cc5c50ba6137a454c64307e9228e20581d4913318dc53c48938d1a0932210c49b09150e561ca8041093e10d42ea40a1814205fc210857a868b01041a24891891a122c444c4cf110f125c0ea484f909e353a2e4c3a9074e17243ff45af8c5e16ba312c4470c4921ce238809090db18bc21585ae90af2d3405a87f511cd21463d8828b137521364268f8b0c5a3eb2426c6330c563e3a3b8c2150ee20cc40bf427b8bf2062c13d81788fc310943f048418336057241fc28f0312070241dc35904fa069a41cc839066a08c410281c105f615ec0b04839866a08c410281c104b6092c0b789f6906f095c00f47cd88561f341c248278ba64d420cbc869252e37c202dc19700b520962fb84d510471234410c48910330eac68885950ad630240ea481789aa17fa287c50f0a16174c2e58809a6ca106a0d8c63b036113e617c84f888bb1174404481183ba070419583350399200628687308fff166c1b94343868614544bd82bd09fe15cc2cd85c903a91fa61de85ed09aa0e8c1c681d109191f46192816102be0a9425147238bd61c8a258c10f0772060a02dc5ef1b9a00341ba83cf174200dc23884b100b6349a3e4c0d50a16187c06d47c386aa0d8410d46f58be21bd23d1c2df0c17093c305825085fb150c205840f008a124c0ea82fd0b3e33ca17ec10902060bf458e476d846a086c1ab81a68ec31c44716460b8546088c3058b91003d1d6e01c862326c91d4e02187518c76078c0a881cb039218360b08ad7046a15ea078c711110a03c430647478d1210441a743838f8a0a8423283828e8b232c0674743808e0d123a0c1030d5a041a39ec04320ca18b481a473b8c5e4882366c84f0d991ce61068a810ee915c6246857109151c861278ce7003d12a602193bf0a3e12a238fc6a307561e6c78640b7816e051238dc2a503811c2e0a281430e13002c01346178486185c03346f58f4e18f434d41fda5f221040fe46eb85ae1d9419882508dc314040ea46d5864a128a042cc390ffe02120fbc2f703ed1b1e0a585691d660c6a2aec615186d01ce1228072876f180c1db45598b32050a2abc55d0ab22b9c2ab8aea8ab315642af8afa8abb158c2b3855d1a011b160808105008a1522356c32902891a9e05b85a502811a5e2388d2481571a5c0558a490162291a055c0ab015a2dfa34bcb15145202bc588468f89a21232346c17f01421084128857b85f20c9c0e0417382c2057c12481730cc2128a27bc01b0bf613dc0bf417b803617ec0bd880f02be0574196857a8d1317541f682f507cd1a1e24981d48cef116c0f08855165a08c40e046758bd2250a332c46703a9194e2cd859d0d45194687d9101097243f202fc59f00be138a312c43703a9184e237861c80c7018c0a146119aa6463a302c5fb1a4234442ca81d48c03001499141d18b2a15ac249844903aa0bd40e841b38192033c28581b28bb7196426c83e901fa12322ecc0190e8d175e2cc859f091906560b68b8f016906460c881950381174631e883e8b9311942dec3c9070116ee2448751091916d624d8552878f0f1c007803689bb13fc26e45af8a424a1a2bec8f513d623e43159218804300843e1457b8042230a101c021040515c601086648aa7008445c451f80421a5a27dc021158113e60108688830b00840c242018042080227ac021119d11260108448868b00841a2449f8042127a278c02109f501f6010807c8413008410444e78042301a1a9c02106a50f9601083e489c3008427a438380420e0a26dc021177d131e01084f08947) (ReplayFast.packedGroup 6 0xbac16140b18146012c3489328815b114c04240a38f0618dc44c86d912720abc04487330b86174c2e58acd115e0394337839f014608ec11e803b015a151c40440ad8912152c0368f3881471e0c31b875f12720e7c18086d9055e0b5c0e0408992721e0c36c839f06020abc31b808903821ea43af857b0de902261cf82330de90216275805080d7012c99440518f761584056404b92720e7c18087830db20abc31b85e306f20ddc1ba800306f60b440358051010a012c2568089047608f401b8f3881130abc0e084f90656226438687330b9629ea042c6370ec61d7c2cb854b0b961e9c3994051816211b455c404b8f0624e436c82af073e001404282d106f6000c1bb8379060218dc025832909ce09ac0e08065047e091c01b866f0b8e10bc2d280610a060f42025c06b0f0624e436c82af073e001404282d100060c0431b8737265e0224089866f00a208fc0e084f90af60c3c19580f90b8e039401b86e315aa012c051897112be253c4ad89570b22059411081fc8147028c49b893b128a24f4279845902e103e600187830db2031c07c896f1282027449940898f060abc0028085265e0dec001837506f20c0408c88990656139c03280370b8e022208cc56d0a96171420d40ad91424f243bc406b8d6201aa03ac14f09da02b2035c78312721b64157839f000a02141ba83790bc618dc337807500d6139c310846d083615b466f832b11310216180863703be070416c875f083a239203ac7830db21ca4168839f12721e0c31b866f06ea0ddc1bc830100ca4cbc08c87830c6e17f400180050bc60c0432486bf0e6e07ac9978359043a08cc31080330d360d4423387ab1846108c02580751086155404286a701521de447f8907108a312c354896112b225741488165063209ba042c979010a248220ec335003d0b463c186d912720abc1cf83010c6e0b44337841d06ea0de420d82e119bd10763c186370db224e4157839f06020b4420e82e10ebd107631b866f08da174c2f182af083a09ac31087330df24efa20ec2af0f520cd43998b6115790b4631b8783047e0b440e083bd8f5a1d7a1cfc7830c6e29d4338846f073e0de41ba83bd0839115e3dd85610ef2161c2298eb2885f18dc3c1875f113215b42cc80fd0a95107666f841a87a31bdc5fc41398ada164c0ea40f986f60ddc27185031a821bdc44c40b18a1a0f42044c00300660222029c8e11326260c0298988815f03e409c80b1015e282a204c03b1e710e7e31b85e70c6e1e0c1de839f0ebd0ef649c82f90f061b6431b8671055e0b5c1de43db88a61b1a1e9c58708a61eec36343bd8d6a07021cfc6370f0619fc33843238bee13541d1432191220c7629c81d4862f0f349b2850b00690c5622a840b081e11d422f84b685e716cc14285f90d190bbe126848918661c342f582f085d31e9c16242e78b2613942e5854e856b0314154c51f0ab5072e02182dd06761c840e5429784b209740e042958a8a1e1c64682e10c7a2942149c6430a820fd2146c41107ce141c1c2428b807609c6156862284ab0b640e0424585ba182a121c211007e072434b8078847300540c141d385ba09220a5c01709e904ce0d083cf073d04be2f683bd0c3a14241c64119883a19d4090846d0a1a0f4a088c3bd0b9103ce1bd864e815b118445040a58b120692028c051014a15842b18aec814b014457385691a0501462af85650ace2bf2011c0510bc6000c0118111015a0bfc07982b3048602940e083250cc103ce07985110a1a01440018039004604440b0808881e701441ba802302220584001837707a203cc0a58023023234b41264119848a04642e080ad05fe04bc3ca879700a2178c39287af02660c94193870d0b361fb2097c05106ea03cc1bb83d1004604440b08003025e1e0c9b88245029700dc044412f80461cd4154824c8233075408c87850f121cd41b3937082330144088837906f6008c05682b702c21d9c08c901b20221204807411983aa01441bd8023022205841ba837707a203cc00186110f1a4dc412280371ed903ce088802300a2000c2f182b304860c54052873302660854079817e822308fc334937081e70aa4011824326e204cc334828b014902b6011824e81130dd47b6402380a20c14157808905e21b4c08882930e6a172c281850d1d72199c334802302ba0992011c4e90b86172c371873706f60ddc2f283790bc6090c0e087a726060c3c196832510a20a3419786a30eca069c413854b0046012c06f80ad01e625d42c5895481e716b42d481710b122542056c003000a052c07980ad12de04644b8812f126103ce001800512ce03cc4b4812f125902b62af837508b206944ba8955126a02b47108294834b1ee49a9414b92d624bc4a6896d025f02b419186a1025d04ce9b8878f03810146099805080e31ee422c858d00e104ce0a585f10222074c9b8866902b60694099866706fe3db4072803b03db295404941d38be2039408881a5029608fc122815b00763cca0d6c32f038106962f881330a1a15741b393710cce17cc04b414b8be2044412193710cd217d405241338da216aa088c2af0da61cba072c511056a1cca052c2b302c20692038c55f09e62294440840880a3014420c88c280a30144217937106c21e4a028c08911861b8c35f86d100ce185c2f38359043a0d8411f8239048a1974331815b03da)) (q (ReplayFast.packedGroup 6 0x408c28680a309da156c319901c8a1b126c02544eda05613ec27644f3a04e105c210848b091a40ac247849309f6143480e84f30822105481181d50c661344427902c8a1b123421083750c6e179c2ad8743018a028c381902c89e713ec279902689f7094c126824f0fa2401a279c48b0926123c210902b091a105c31b838106ca0fd48118633109e40b434781d507963cd220bc4171d6913ae20a85bc81e307541b784d30919028e8159023014613ac81440a3a056094c31b84f309da028c31983ff203a0e040a88b25075a06043b380f089e70dec2f3902b04a613b4319901d07bb1b0418284430d2631e2051c37b09da18cc80e89490146408401f85531f86123c2158d4f11b2237493d929712023a0c1ee44ed992622b46a7848f0aa513ae12990230c9218ac64988ad1a9e123c80f9365070a11b4683849109164092274c6350ce6139c19683310d3d120615f8480829f17ec244814f0919137e2fc865b09aa053c24444cba5c220cc02b44b38c7e0de498844818c62149464344778c322a12209c25105f209321ebc5c30b260f5c1d1429d8a6a0a72206c413081a075223ac26d085a12cc379446390820702230c189031607021cac04108220a341f6838518420e54252445d8cce2eea22cd36505720e0204dc09b07d2095c09dc2d3038101fe020834f076a11142b689db00fe04ec2a6445789722402229c5b10a0e0752221c2c70602071a0a7c01b029d10fe3178d16885f093c1288b1705460d5413244238a6a14b43438488883b00549d141b18362070220dc0470ae11026157826487e7132c5a643db8c6218bc81a40fb81f60c1469d43d38c5a33421e8c2dd0cf90f1625c8cee877b0a1498580030ee90eae2ee85a107550ede245824f2716041a1d9c42b11650e7e08f84bb01690e2e3e1938080ff004403f4389861219b46aa42ab854a0aac12643518a02137a19ac047076a0d3c222867d04221cfc598869700f50c7e0c88dcc8637110c0ea4313877613241d44311857e204a17bc4ad05d733f47b842d988820752168c2b118d10b0e3188633245d0a7629681d485331b6c36f85091a590a4635c92688513000406642798ada20a42a7426f8b3621820a7c56b1812053a121c18f101d08f612787d1049908e600d85fb046733f41df8c9f0ffe0e9a110c641048508762fa877083ff0a9441f41fd83c22042092c62f024907de21f83f2817b0a1405e41ed81522cba0f5c6351595077e3178b4e813b02740b041718a0e31ea0b2c0450e7905561ab883a829f006c302414d85aa2c12077c5f501dd046600987b682271f3c1ef40b7865e02da088c353101903e6007815481cb07fc59a40df854a1b52068c44b047102c617f87a0815f17d414440ad801e0f12055c12d04f1028e1a98006813b0e146028a0481230b341bc8007012200d2044c5ed0221021645c84fa80eb1c34383876f1172167c28181d480d718cc8f240678f4e26ea028c077089a0142032c65100ca476425d91ea80cb12f426191d280c30f2c20a838080a70dbc246405188760752025c04b00a2014c340932880a724e41cf8051047e1e0c36c82af00960c040e0806509f20ca4030805308ee01ac307806701ca17d49e581ed1a49018649c839f06021e0c36c82af00a208fc0e08065065618dc0308615159a17c43f64053873e0144335837f12720c043c186d9055e08fc0e08065065618dc030805300ea1fb42f885f501ca22bc9e580ab01963f7a03ac939073e0c043c186d9055e014411f81c10096019419588990c1e0a62032c6370f060ef2030c335064e1d7a029c1810f061b6402886b112720e7c18082af047e07043d687ed0be2039401d866b06fe3ce2028c04b0c9a014200fc327003d014605889390f061b64157839f01461074044873309d2170c56688af01ca18dc337804b0602192435f8737091233d42f3831100ea0cac12382e105be09ac03080650be600ec0288053015a285c4d58ae115b22b745718adb029a118c2c3808480a7032c029809d015e3d3a04ec09d1e82180c6988f77161e3dca029c07b00a63d2a03ac7830c6e19bc1cf89390096179c67a86d9011222bc05882af0146107439984e90b86172c56680e506021afc3b1807500da088c9978065081102b606887bb03ee02b4089898e81a3297404e8ce2815b241c625831f14b60274670405180a202b44e88b9f17322e745cb8569023102b605680d108c21eec0fb86c7120e312c18f8bb10b0e2ea2056c9d713a60f4c4ee4051952a2a4c4d18a9715322a742c38453029e014203ac3110912107418086490e6e152c06f93bf16c20cc413581c10bea019410e828f015201d4056814f01f22a545498a971532115c54e40f981a20bdc0fb88ff120e212462580f9063e027452540f997122dcc18982c281a32ebc5da8bad1782158c08c40ad9346261404e89d480eb01d40a680d101f21efc08989af135626e44d889b30b0e02b2089c09d13f627e44ff89f30b0e0f6a07cc9b7013a27f2068c29d01a21fdc3fc87fd10924f244378c4b063e03e423083b302262bd41c48b0082270c6c04e8d3881f3329461680f915c101d603a81128233161c1c54113932e26044c9898f07a6267203ac11314ce29a45108a6514c6296c3dd85610636161c9e480748227118c35588c911a6212442983b714ae293c50b80f98626) (q (ReplayFast.packedGroup 6 0x15e6205838488cf124c44442298af208a21a0c5e906810eae2fd83aa850f176c143430b88220c2a223c40f0709106e323841a82e315cc0b84085890a0212137c46704dd090e2f7824287c318bc1f043218be61c7a0b3c1671bee111c2af838c8397281c0e5832d06750c76190853111210a9e00c84d701f20c4c18e82a70b4619ba243c1d50a62121c2bb87408cdf3ad411243a58a0e01741d24435823e19ba0cbc197086910e621c87de8d8f14041ea46c18a4617e235ac43703a91aae01e86a28d5300f41bb92908d4f0b84646803d026e27b418193b28d470dd494046a18d721bd234dc4b90976443a34bc08b00651a363498b388d0f18f43d388970add19fe1ba92b885472e9c22b42958a8a0a5464693bf05c209cc15182650f1603ea33dc5f3046519e603084170a6f154c24980f08367006450084d70a6e122403181b31a7a0d5c2ac40ad815a13542fb8cfc8ce30dec20c466f898609b43e04393898609b442b40ad801e196c26a80ad0726122232bc42b0f95186630c84348b3b080c42d81c08adf1e9c31e85d108d31d7c2b787988047099c0b681f30dea1a8c2348023089e165432b44358c66015a19accbd049d07e680581f9044315042458493092e167421a4011866a00442228221069d07e60fc866d859a3cca30ac5df0b0b4adc43484b90b09161e93885871a2d07e68088fc10cde185480583790ce207e433c862d0cda2aca33cc4b9202a104468a83e68c2b1854804467188324062337c4b3201919b640f927680af207441880568ccb0d5c0a1466390d24adc19b4615808e190c1c4c8d705be1e7c97e8ccd07121852330c53b0869197644a886b066f0cdc23f459d881615cc2088541084225f4294859d07dd196613687e68ca30eb45b844fb8a7612da1a4c7ab07dd0a4e2a0848b0c860e642ba8349052513ce2a0848d091613fc321841109e613ea30fc4970869187601f82111661173e2e782508c334a5c0a94617803e2be214dc4b90536012a1eec5e10ab616d41ee46158d261d7a309c49b109518460d48178878f00c41e342af8e623a4c157824c8c1f12ec729452b803614aa2dccceb0bbd04a6248884e806b006c449831306ea0efc003861f0f8a00d401c824100ba04a223bc5210e950eae00d80d1116e11dc5fb42a18036183c32085b90eea0834150847707561a6a307c6410e7109ae13581c68bf317e495a4605a63e3e6436146038a42146c2fcc48f253e0e122f2c5b509aa196c24484930ac633a22e7c2671b1917260308553092e124c0ea84d10d1e158e2cb856289b33a0c48044cd879e13321ebc4d50cb616ec244881919d2003c1eb428789b20a1a2e3c2a9018916f60928c9b0a3504be66292af025e39fa2d6c3751e0916ae31a93148467003c11945a986ea4ca22d2c62f0c5645922d0c41305ca0d5c132459b8c5e18cc8a443a98c663632154c2a9000a4cb21d3c015074e0ea22b3c62b0c66450a066c0c716ee03321c1c4e711e10dce1c1838086a322e41a883728a570a1444944cd8a560f1e06984588193174c20f406980160efc4258459099a0c5c285854703ae03240348128866f36ac88842bd83420af419b83c700ba2b52238c5970eae33a2192c4b50a2a09c40d08ba1079e04cc414855f08e200ea058c25f2116093c14c832501621d543c7812b05c90bbe246848905de165c3d38ce8850f123424482870cb24c0c2b34177831a00341d8801f02ed046e08d801f13e90f261e486130701112613181c0874f11241d3459189ae00644108a008b1b197c67441ff84be422c14c8155050607fc17f824e8b17135c58c45898972329a2c3d27525c2015a1e0c00f03aa18941e081828b0718ac953457f8a7614cc9b2850d879a1432283c50b0a0e00d2051d0272046028c816457b8b261b82084cc4902111126264844880c7018c064456d878207522b4c25b0381159e2eb8ce88acb1e442e784970915158e382885f0e190a9e26b801906b5035e06e80d7054e4b6a2b0c447276111ce196869e886b18fc1fa82d988660b62043c47307cd01b631c806d07da021c339431b8c722b1a184c4350635021e184808687af17141eb45018a0e1404244455d8b82170c25243fb892e0a740ea84f309190fe631f83f907f610cc14e43bb892e222402983210b760e8a1bec51f070a0e041dc84a109190d6e1ad80ce863b1574236837d07760c74243455f8ae61a1a182c3050e660d7c1578bce860b1b7418286d88abb15b42b984868aaf123424485390d0d155600a83a48a8f003c1d244a189260a72114c22909421e5a296c76921a90c16182879686030c040f7452b801600e2294c4ff110d147e26784c901b6147c1dc83808a3f133c26480db11120e1211dc23b19b5131e30582ab058e0b4c25184c68a23140427f9364886f00241e5808d00690d8e21b85f30c7a1d6416f8a6b0d4611cc35d80d106c514361e581d489f7036c24b82930cca0e0206dc40f1145036630f80db01b113ce2c9859b07e91286182816087e7128433740a38146409481583f3205e18bc27643f381464094815837507e613cc25c8ca1204113ce2ef92b7194e240c13393bf1fe10fce31386330bce40742f984a905be40847f882510972240c13383f289db14840ba40a3a05617f42a9848f09f6213c317862b205e40a427983750146193c81640a38a82) (ReplayFast.packedGroup 6 0x406c31f8371097609cc33f930721ed09161228fee81d7401c80580eb201209bc1668d1709963f02137c0eb20123dcc2c38f4b076a0d3c20584a109c21222075c27103f23ccc075826f059a427a137c27103f203ac8928379008e4ae487792a70fe2196413740eb86f2011c95c860b083616d416682b70a261a242ef92a7100e23f416480eb2152429436190a281d70b1407590f3102643e2164d12d16261d32162d12b01d643d2161c4110af215ec1bf42a1823e0e4a139d3051eed09c631f82bd202109be98391b0823b3b4c1fb41198a86122c24684ff008a125c17e830907ed0226000808881f704641d540d789fa3f5a05ad2150c624952058c00f06ee20d2056c6330c56486a046c16103c6012201ac0350b1600d444f808d0aa617cc01a801501ae119c411408da09e402c04682a11e71023679c80ad04de058c01a8377201602ec0468eb700422ab48ff80b124564434913811d095a121a058c48d01620ee2056cf3904de058c01a8377201602ec0468fdf067a02d2046c035002a21dc01080ad047a095c06a808d091217fc28083a4811b08f412b85e104c600d400a887709920e6c04080990382023406cc36f0dd502b601a801506ee098c0108823015a4ca4264852f01f6036413982d70bda093412b81c103321a5a137cf3920162aac80f406b8c6201aa0ffc3db2081047625982c2816b09b458c84ad0be6112c00a81ff254e345c31a87f111c64b8405a86f3085a04743cd81f300f61a7c03986bc83ff09b49538d1711c64b843ec832082af0a9c8be40ed8e764852056c035002a02b441140d7802a10e2056c4cf099200d42b683a6806b12cc056803501da035c2a987c905e23d32076c0ad216a00d601a80ad06ee03b406b81570b6a08f40ff8553222e094c88c84d7091e444c42786272621055e01a80ed01ae02b411e855304e20bc40ab8fb103ff3284191415781da1b8c26b82ff194200d407680d70aa608f413882f104b609bc24782530b6a02b42f985ab0afa055c8f0884f23b9055e13681fe81db00d407680ad05423e5a076ce9b058a02b42f980ed0bca0f5c91640ed8be63a6c16280ed006a055c1bb85f31fee15f40568587242d0b1607680ad06ee17cc2c88ff71d360bfc2be8d17058a132c1369104858b15f444d91fe83ff3e2c5598fac83a3446c3149114836741ac3149064829f18a491440ed815a471407680ad09be48b2076c0ad1d3647141bb85f31fee1b8c056801b029e224c07681ff095a099c0e8412f84620c7a01ac12f006a06cc1628f4a836702b484e8035896604bc0568035235a17dc26a82ea806b04bc056803506863dc201ac035025e02b48d381b3235e0b248d585f301ae16ac87691a904da18a417b8ca6836702b48d386e3006a058c09781b3052a43b47f7826d023e0b248d58857095a12342448493085e0d8c02942c98c263dc2162c37d0a3e10141df854726ca10f42af4035825e02b4162916f058a17ec45d80351ee10b16202851f0846123215ec543008a15c20e8d22723fe48ac1618ca682730afc8d7412f815a12cc8c640ad87b202b42da80d7062632842a9823d057a125c2498a27025e074418e84cf068e00043a0412f815a17cc2d583d905920c4c17f8ca1027208f412d85b5057a04bc19385530926125c31283770bce035c0248007058a12341d184711eea1a7a193d3810eda0572162c493092e189417f8ca1073a119c1c0846f06820b1417283270d3d0d061288b170bba11ca189c3d9015a3ccc164c5f3001e0efc42584b106260eea09cc139015909be2fd801b112605ec13e8460815b0f6480585f30b220d0479c80ad001e2aac43b88230992133c06c83c105fe0124298848b0aee030c16a82c90f6a17b4126825703820664019803904de01ca1a0c5f306ee0f641a08f39001e21dc4b28048818709440618104827317cc00d814f09620c4c448846702720e122b0c5a10499121e1368ca68623149c18843b9891a163424443238bee1fa41eb85f709aa1644412865b0912000429885390926121c1dc86250645135e2da812e81af17cc26b80190ac2035a1c6d093109e4252183c15f060e0582178c377001e0efc4bd8c6710e6001a15ec7e90719055e15e83d7057a008426a848906ee179c11e856b05e21a2c0ab44998c5618bc919444982be2d0c0b0443f8c66161a1c6c5f707ae13540e8433d8c6618bc90042ff86ee17cc98642a78c6618bc8c44299899610fa07cc62b0c5e46d206bcc2f0bb2006426b80f906260a9c03180d70cca037212ec62b0c5e44720b3c62b0c5e4962097c12f071a059c35b846682cf04bc35b816681df0b74021833d15a23122076c3770bf63fdc26f801b1126053c2648d2d04ea09f4076825d049e0bfc14c40ed81da070436c80ef0932189218fcb79089108160e08205063d0c76258831c89e309d413e8b7909e2070412d824e86830a54994834083a317cc246848903a215ae2468489074615ac29c87db03aa0ee42ff45e58c82072a1ebc5e507ad17b6262828e8787429c84b8055214506ce26b80f9080206ca1a0ccbb0a8a0b8407d8272857b0ddc3e984d50042205c39383c30682055a150c377001e0af400341ff8bf60a820c7c18f03fd0fee24983fa87e718d41f94173846205ca295c5fb0a550d8e16b836280db1044036456581f61592097c5ed025d))))) (q (q (q (ReplayFast.packedGroup 6 0x46341d9919682fb46b40a4c86d236d039e02d838701ce04f61ec806c81cf04f480740cd81ce0332053c711110a029c3644139888212da04bc035012d039e07383d9006a016c03640f9882207aa073c13901ce402c06283dd0551039e02d900b0272052407380f9097d05260a483dd0b510526073813d897e18bc80d413980b6402c07382c5201104d60ab84be81cf00d403640e58c8a1672057c62f077502ae319842b0611016e7e0900b0156016c29582f71ede402c055805b260e0bdc0c98f7108563dcc2d7901a815700d480580ab015e039412e80e722f503961de80e481cf17d445d839b04ba439c1c99187098645f415385b8815f17d445d839b085e0e4c05782f71ed502be8be803522f6439c14a8421184e461a055c5f511763f6480581ab015e039401a80ab201903962fa82850b66052417440ab815e402c0558ef307260e6c3f285f51ff246a48d691af057e0f4c93b87ef1ee207cc3f3800d1a3902ae8058ef3015502be05780cd806a4032057d00b052a0e4c80780ab87361f941dd405b80b6427c1c9909d015642a4290862f019a426c05780e38c5e183a066c05b04723d2a057d089050602bc071829702ea4292055c5f504d616a41e1405b8812016c8cd8393234a36bc48584be80b74064204805b015636bc2178157019a04f414180af01c60a5c07291a3233213b48cf40cd819a0396151900e819b468c23b91988157102402d842f1b5e011434484210c7e011430a900c80b702ac2fa80cd00b60b1c7ec40ab86ea17d497d8409015207b427180e51fde2ccc073811f09062d5c446888f01564c5c93d92bf087a32dc22b8139071103961ba85f5019a4bec02d8442819b10242fa81351b5e03940068393027a0a0c05780e302fa05fc14b83c70199039620481351b5e17d4072813d002e0a0c071817d02fe06a415880cc827b43ac87c83b321d903962fa80e50736108416390eb21c60f1487c4135881202a46d7813d032204d47f78157087a0b2419e8245235d04d621e84af026a108221ed12122f609148d1413d9b5e102405484e303da17d42238fef1666039c08f8b57027a0d5c1ac827d0879111e6d7844381ca402480d82451eb5102611c8f3284bb10bc1c9826b04b90ba612882e908121c1a21ec2150c2109762fa88bb006a0834320825d05ce12242dd897719d1097601a848d0ca629320e8c25d03a110e6317852710b90fee31c8411070a0c6c04383fa881316d42044245857e0912217c20d0c820cea216c63320d50e862618f5485a32ac484842c78506005c1684191801a1dd4553820d0c8209f40c882c70886093a122c4bd1005039602380e483e316640a240e5841a19040e682d305da16fc19d85f5048a07c447680e50e020e82135c2b500024cec31e820d05be2a9c135855a871346241c4917c83bf10ac0ef433d82ae45f48c4833d22fd108e9b883a086c7198428642a786c60a9c8be40f981f246bc31491a888431f948c4862923050a9e1b1862b2305055e15381570c6246ba1fcc64706450fb62579068812f018404b43d7853a40ec3149040853b18c43169080815b02b4908862d249103b61ec863301d9025e1f3828d0822025c14e861e87831f8c316863122c907ae0f5838481bf010c06f43bb885616e47419286874f3ef43148fba874b41a420c906a874742b43b490b0873b0afc302439b8bea16aa1c9c3790bea4bfa1c4c42b1b450b460bf80cd05a203742e185050e89037e320820d154e1dd417680df03990df6023868886e3060432840fb81f617d4980900a868712ec2ef8d4510d20d0a1b1c63326310d1e25c88f68687123c52f9364867b183c87340fb825a03ec00982f3067a466c19e87d5140646848d1919914260a0c5878e52867b0cf400982f2867b404419e87d514263fbc141900f054e0d0c307901a868743e41e290f686831a8c805433d807a004c003837520150c8e25d92a711624acc2c043218b9a174c252431f89ce19ca18ec2f10a161162189d37b070907de1df8233109610142f081f683bf077c24787cc8613132c30c886b09b10bde00682f2852f0a5c12642eb86f2010494142c989762162162c633097d0b0e268855684ef0214272859f020508de26881d4826f0a0c09b8bb704ee08da139c4bb0ef509be0098714826b12e4208813484b3104469741b18ac20942036d00d00da403a075c49300a501b607581b122d601b48b8862704b245a4023826f22ee18a48b983ed0baa4c1c2898425259245d2137c0470711096603691710c5a45cc208930722ea12e409ac3e7070a0eb42478135072101b68b5825922d21e8c8bb862922e610442d68d2f00d90966316863122e613cc8bb41b181d609cc0d8900b0c6218a40fc86272012011c2f28245202906c60fc826f036216d48cb41b18c5218c41619179008e182c20d82d3058e14d48c881b1058a096439584950db90b0e24d8ac50842405422382c284df09bc80541b1840606c2162c40d07f109be137827383f2406a137c1f90c5218c480a85ab201201b6208804713c21a04036424588220fb423e854d0b620e12075d00d201e0914075916b0c7e4c142579174848b03ac12285df0c7e4c1c8ca81f9232e0f1488f80450b09091612284af260e09ba138c52502e909be33690a6848b345c12284cb2011091602385df256e07e431f8585048a) (ReplayFast.packedGroup 6 0xffc55881cf0139039e038823d04a6154c24783db05c6418c42780e720d10b8e1ed80710aa608f4129848f05c640e4427903f01cf17c407342e38a4e0afc9388c6d250e49dc93a92cf084e07d42338ab0834b0294038823d04a6154c247857d1a2e177c64986cd10664a5c45686cf0ed61da483290771bb240ec2938da3109e1c6415f82e301ee49cc2148427063206920b6c16d1e91087e3279086834f0e04438822e82db0294038823d04ae094c2a9848f07b6069c12882671e7a149c68b8c9318da4a1c970845f115a109c0b6821f11061b3a0d3c16305f60d640d3815d039e345c22fc83315623cda1dccc93115a2d8c7a140a580e2008419280a51e890c9601b800b064902961a280a51e910d161bd864c85df154c24b845f0b7502964f58071047a096c1298553091e058c2ef8c930d9a21a494b88ad0e1e1b3c3b587691f5a149c6368da307fe11441c083ad0722029412882671b1a0604180815c814b13bc25689eb056e0b941239273061e0bbc3728f1f014901c601a904300e20d14131864505be03142ad825f07710d161a2807106f63ce405d802108c511a65a4823d04ae0702231d155211e454c0578ff90c16106c08882b70a26204c8a84345806a410c1a28439804241321a2c0710d7e0d14131864505be03142ad83b984ae0ebc0d483310382077410181c6875f080c203434580e20dec79c80bb068a1afc1ec83b9095a414421c8fc6868b41143d1904520a2182c20d84c7056e144c4098151209501c68188ff5006a410c010904d1e7201c41d742938382139c5a3407180420dec038862d0c66412c149904480e301c4822834502a7161c7e340719cc202ac7e38009209236f41bd823d0832094c82785df109e02e46688869252e123c46f848b0912144c2568153252a0e440388fe0875f3ce482882bf0c620084231904924e2177c2c3927724ea4afc96788691f8e07d455882cd077212b41c883af208a149c1f0846791061d32231c631022e073c67f42939fee150414984aa840f18c452c4073840e01cc03d440983de102222bd20b241a213c903444b8d96324a223c27f08870b5c128429f8c7e0a7a17dc2e506be0b9412d82fa85170a0414542e39a2e3634419818105c510fe21f803505ce0ee221fc48b0cbe03b221ec1ab0afa08f41298553091e324c28e88ad0d9e10f43b490d9109e437221ed0e1109e436a10cc219089a1ecc34f442f8be20a043d889ba853308f41298553091e008401a842f248a48e414c90be885f147432a86cc879f1da438b858285170b541284133870a4d941e680da806f04cc01b41a18342045c25a83cf1742145478d828a885b418433c8fe288571064839442188423f3201bc1a1022e0f3c4fb8963006d035e06b906a884332147f24409a11a05721f8c5211ad5021e208828d01f20f9c1c283d5010e0c6a180cbef05220c021f1c4191e8d0d86318842c85f70d8417d87ea87bb18fc1ee403382ba27dc4b180328243068409043dd86f638f21e3c9e1161611bc34f43c39ff218bc7b3414f8932053c9174295a0ea18a4837416782ce0a520e2c1dd02ba08d40e243bd8b86164c2b143b3857e149c5dc438981763d1211bc23700a50d1e00480b8867b1eb417441218cea2004090433589664892184d2110a3a4312033c5f100cd0bde34d848285d311a43b242e396b20572164c7a70c7a32f43438160858f40d4162c62b20750a8e54892090c56480a11cc1ed04710a6e273846284d709ac315862f24850a5e29690d2852b495c314925084d748dc314923a84bb12fc85542458a3a42ea11cc1a1079e00243ad4205897224320f6c1a1099906a63228244831f06340c740ed806a293205ac0ed0169064e2fa8204824f00d40934149a2e203ee07d805a826b12242a540e78b6a1722011cfc1004640342f98025201503361708334804b08cc7994023819a40440f680e7019a06a409a8023004a064c21581492329064e012842b032605260a482a28327461c3198196804b009431e842b232a12e422b92c910ce144c29188e307e23fba012c63d08564c5401292c9203105261ec8633054e0a6c8c340258a26148c7f782e30d1a2d82011c0cd01ce06a409a83d90be21e9c0a481930cae008c31982a721ce012c44c8b1f0d3a00920c9c5130a4617441708fee829303340d482390269008e3d385f10c7a10ac1ec838707c6217443a84ad24c61dcc9818723004504d609a819307b2055c15181488327190421583d902924b240e58b32826b09740c983d90269077e31781de84bb1904982819387b2064a0f9d2b711c60d1a0f5c5e906f24bfa0d4c05b0321039e066901101ce016c0d4916a81cf06a40f980e7087e45e2073c0e703d607ca073c0e704724062122c2df066908e62f885c683e7039c0fc918d0353033480881a903db016c80341a983da016c07381f903220dd40d481f30c6629dc8c386e70972115c8c088670e224acc4718e510de107ce151901883db016c0c881a9203207ae07384b908ae219c959890309523fba0d4c36d01cd06461c3806c82fb002c28382b881cf0e1c066805b02fa039c0c8813d032506468b891b322fe18c42c3417d870e016c09e805b019a05f40bf81910327465c436918c83230e1c2f2813d234a242c599842b250d05fe1ba930a82fb016c1c3813d01ce03348c7817d01ce)) (q (ReplayFast.packedGroup 6 0x1aec3da8c85064e1a7c23282250701042e05a8071047a094c2a9848f004201342ed87c901b23e2c7c88f93079e3e3a05ac071009a01bc2a9938901aa02d207fc2d5052503f614d84eb05aa02142ab40f1847a095c2a9849701ee155c20a809d01e2139a07bc37b190a08f412b85530926125c24284d30186075416a841509ce027206ac553047a301412b8493092e0084037803506f6193406a8ff70382061c16a81050a7207540308415034d02d605a80f681e3061c13f80ca816b15f405a8071004201345de832501e103de03885530926008405a82af047a095c026806f2712125c0b180f7060217a40ae819b0382061c16a81050a720f240ea40f78afa02d403885530926125c11e8021009a01bc01a837b02c61024039801d190a03c62c3843d1fa5007601a84e5003901ce2e288291c3500761ac8b17006a0dec2468557045a03f407f8073003902d6038823d04ae00842a9804d00de0a2c0e080b50536139c1cb809d070610542f0810d0abd02d602680710aa6176c3e480b501b301bc11e8257051607042a9849703ae0f2c161850c816b08f41298553004202d2042c035010a0edc062c03d018502d624780a59e8a3d0c37d8f4880e301c421c4073887601ca038c04d0d7e01c48188361014902be3b480a6814b013479c8bbd02a501c615e8543008a189c24684ab095a0e6408e406f84b63522026c16300e2154c11e80210926096c12b804d016a01bc010803520b601c4026822100de08f41298553091e00d405280d901ee40cc829863301e1029601a806f00e202940268221054608f41298553091e0dec20c80f0814b01c4704804d80de01c411e8253004200d406280a520b600d40268553091e09ac05740c580de008401a905b00de01c411e82530aa6123c0108035018a0fec0558207015d03160378071047a094c2a9848f006a280c062834501e603c682b884f20b903160378035140601c411e82530aa6123c057cc93115a1b3c82f876920b102ae90786fb241101be038823d04ae096c2a984930042058c05580b500de01c4055804d047a094c01080a5015e4002026c04d0aa502be2a9848f06f63fe42d281152616042a055c06f0042400403880af044201bc7fc823d04a6154c247837b1c12106406280f11fe618cc055838c818b02bc1bd807108323824110806f1ff208f41298553091e159c0b640af80de01c411e82530aa6123c01080af018a0fec80083c10352213c98391670df6458a0d4d1610df6457a062c06f004240040378ff90b3602bc038823d04a6154c247837b018a193c0b641a5a282213c8a3416d9ffa213c80140d583ce2cea062c06f1ff2166c0578071047a095c12d82530aa6125c247802102160a1c21785f101aa070408680c50a1a075a086c3bd0d1d042e085915f109e458a085c3cf0d9a459c3889160818b3d9c37d8f60815f01bc010900106f619340388553091e08f4129806f200a1bec7ff406f80e208f412b825b0aa6124c010816300de02bc05ac2b505be031402782a900020ebc605856503520b0419886ff090a11a41ad8b16815f01c403780af1c1200841109067207a02ac7e980f1016a3d1207bc23d04ae096c2a98493092e334c0e084e7072e4ccc20a8236815f01c403780af01b2088411e82530aa6123c1bd864f01e2012443b80f71f8a40e481f82a11fba002c79b40f78e6e0dec23c80f70c66418c1d28fcb054210b479e40f786f6039c0559063109e0e92078c637047a095c12d85530926125c07886b3082a10ec18f84e9088503c60ea836f0bae11343d586eb00e6070206cc637047a095c12d8553092613ac06c829a815f01c403782211c1202bc163863301d318b483240af86f6106411e82530aa6123c0579039109e40fa057c37b083208f41298553091e02bc05a851d01cf3f3c4278fd4816b08f412b825b0aa6124c24b80b501aa111c07881c10796020205ac009006610dc3f9819903aa08640e040af84a6123c057837b07c502be4278f4080df01c42a9806f015e0136023841b03b6013425040af815e01c4010806f07f640f41eb85871fa60b347a240af80e2008403783fb016a154c01083fb047a094c24783d7015e41ec4279308815f02bc7a440b580e201bc2a9848f047a094c37d83d720760ee416685871fa102be01b82cd013f002c0d0406f804201bc04f908520ce0dec05783891fa5027e038806f014a08f4129809f20d602941bd90810c563d2405d84bf1fad029611e825704b600841bd81e30c763c143e383970d0607041698406813f154c247809f20ca06cc225409f8aa6123c1bd862f079e0ee405d84bf1fa101be01080a5210a01c40528021016a154c11e906700de19242938c0504ae096c249849706f640f46f08ddd057e02ac7e985ab0c9e420c7a2806103aa0bbc2eb809f07fe05c41d983e10102073c43a887910fa07040ae9263100a23f4419830f030203a43a680f702d60434085878103ea09a4377409f80120e0404e822f075a073c27385b7156201ec415802d24f62f1c04f8fe880df149c010903d20fa0afc938806f25290296052807102da039c83581a5047a094c2a9848f06f641ec8208361109e087a0d2c57d047a095c12d82530aa6123c010907b2082213c05590871fae0a1c004842f01aa07040cc803281cf05b405280e703490b8e9388c6d24ea) (q (ReplayFast.packedGroup 6 0x59c2a881d1078612e421a8bab08e903c61a18f2e81cf1904073404385ba010c08340e7838e0bfc01340d783ba06fc059c1c104fe0942057c115001d029e8308295097e3f32013c3752616095c12d82030c820b4c56981c103ba07240ae803f0fe61a7c087844e801f0084053802701ae003c0739307015e40c425983e7082203641d683851182123c18d86a501e2482c90680b3240d03c60ec903e81cf003c818802701ae12cc007930701b20f5c2ef40d9a07e198c81940a7801e40c401384b3260e021c06b83d7014d035e00e800f206d02be015812080ef3e6c7ca8d591f39003e01080270966003c828800f015e009c16686310a3a3f1a007c027001e02bc00e80d7260e00b403b829d07ce10441d68385091e417c0ec908680ef14747eb402d86f20e540208009076a11149d18517161a4d942cc8077005e00b401940d7a60e035c31880d90a3a3f4a06cc4910c6214746a28fc909723f5206bd3070c620ed428981750bbe416c3319082815f02bc2598026818b35ac17b9222815f02bc7a440c386260e02057c00f004e4c1c31880a881573f4c24880e681533ce4053cf47095e3cea04ec5cb0a121e5c67a400f8042009c1ec801d009a027419a800f080a0efc0fb884b08b20c5c28581d70125027600e9075003a029c02690470c62009c00e80ab015218e41f38411072a0eb41c2809d048a145c0e783f5084a0e3c43292751b4e0b42054c01d260e18c495388bd20e241bc83680af20e5029e026801d208e009c1668045003a1d1c05593070c624a9c28e88bd21aa435c14b80a721a1009e01080270152411482684910a364142060c25714c102a601380a5803a411a015c257033e057a013c0210056009c05292030cf63e2a052c0a90cf602940158f930c5e14840ba8f90815302940158027140602a205ac175241502a690784ed241502960158027003a481433d8f8c80570084015867b1e7a00ac052801d01520efc4bd884b08b20ffc27f87e10a8d02a67a486330c0500ae052802706ea0074501802b24723e7c28e81752172016400493a2805702a4301924502ea147401586ab218502a63018fa8814b008400e9061004e007405288fb009a031400e86ab048a0efc18e884a814b007447d9061009a007428e80a50d563f32026c01d1e7d009e0108027206a0074013804d015240dc0ff903d0efa3fca054c6ab015241040ef8fc48153242412e404d9e6e009e1ba801d009a009c83080a900124e8c7fc906706c209c483540a9804e0d840604027804e013406180b506ea02a43279001040a420a054c63306ea035c37188b50151035e31984af01ab1df480140b581861aac27e86330169030e1ba80c300124e8c00e80c58c6641d41718ffa8187007427e8fcc809b3cf40268026815335cc1f8864f22cd013600e804d1e7e3cc41ba890d0972193c7a3404d803a13f479f8f4906ea038c7978c851e59009e00e857d004e01340548ff8815707b401b8009034102a6830906b04e2419a026c0a50d8240040618ffe804f009c2be801d0d56013418483430155013600e84fd015602a402640278afa00740138f3d014a3d0c7a280c38b061b0495983f12009009e01380a9003a15f41ba8c85015702ac060c51d1f9502ae05584fd016b035c2768fd281570dd427e8420804f15f400e8027015641841a18fe28157029479784bb01c6243480240a5a0ea41c483783111ff502160b0823b02bd01d6224830300ad009e03780570afa009c00e838702c601d40cb804d007a05342f6824d04a6095c05281c1091e0e149b2846d1002107c2e583d503360a4203ac3ed20c101ce610854880e315744148384804f08f4129801d014a009c2478c2110f60e1202bd389163a0e12013c387003a08f412980a5091e0e149b2846d083e172c1ea83ad07fe009c01e804d00ae04c44348f3f0eee3f8a026cfcd1f7e09cc7e940278bd6123c9b283ad00de0e1458e823d04ae0e1c00e8107029a040c15b8247038201d40cd879b02ba073c0da882b105e49ec47e83911e7e12ec23d874f1fd90076026806f004e00740e582dd01de281c3138ce7030e099c0e081dd105a2b7a013c2e10f0e151420083b72712031200ec01d006a410c026806f0aa64e24038854302320114013848d0186040c2eb80c10d5901c611e8257009a01bc2a99389092e01c4042804d00e201cc00e8035140608f4129806f0aa64e2424780211a7e03c405a80ab08ad02d611e82570aa6125c03780fc815701340378553271208f469f80f100e6125c055809d082a02d42ab40ab809a01cc0378553271208f412b84e70156053205ac035009a01bc2a99389092609dc055c03d053101c600e8035140608f41298553091e008402680b500e22ef419282990156482a038c01d00e102d60268553003a176c3e480d900e300d479d401d809a01c42a98497003a150c02282fd091a0e041b283f6810b01842ab80f701fe021200ec071009a0074037855327120352039c23d04ae154c24b828b09ce027420a82c30abd00762be80b500e208f41298553091e0084026801d177a01cc90a84bf215d01ce2be92a7117a1b3c1d183bb24321bec909401d80e2154c249802102160abc2be823d04ae01340378163003a0c040ae81810336070416a85ce803b154c2498497047a01bc01a837b00e610240ea8359003a) (ReplayFast.packedGroup 6 0x2c0008041030205ac40e92b70189010e0158003001e0074060806f0526111c0b1800505c218dc9df83310ebe1d9c6468253065a099c026800b000201040c0816b102a22b41d4924d24962214923404182ba343c3ce401f803e098c669829a80573ce4013c00f000618dc00e80270822030c00f8c210f121bac273830a804f000c013802b001d009e79b8027001e000c015c01d0055009e001846b0082009c021404d85c2098c4f6803d0015010e05486331e7901060078003003a00ac026403381820a4c27382cb04b61e2c186402b818211ac31b826305260b5c3d686eb049e09443af8c21065a00ac2a5855d0b2a0e1422e869e8057308403086ab0a7e113c286869f0cce0e0200fc257098a0932002c0c104c6334c1494003801e001400182df008e2b440e2801f1c0232e45c8871a8007018c0019031000620f4015800f000a12cc00186430a3a0de47e380412506010a015c0a5000700ac002800f260e000c259805904a600cc039862d206640f481c8071207d01ce83b907d20fe4164038c4910cc622aa019c00f000a4c1c001802b00b2094c25980330bbe01c406c851d015501c61da8513034615fa019c0a91e6e18b47a1402b800a003c00e80330006190c1bc90371e7e10ac02c8253197a1eac099848f005641b442790708067007400782b705ae0b2c0428257038240dc79f8b47039e49b4015c62d20dd0016007800505be00ac12f824e8057003c002801f8b8e191416f8ad105d21a4c2ad81c704ae077401981c08017098c9df8c8d05c2042412b832f051d000e015823d003e000a002c0210016003c002802b8056098c0388057038101c62f4806783360a4435c88010c410016005800f000a12d400fc11701820b2416b801f0d420d72002c00b001e000e2f586e70c7a1e9c0028003047a32f4015826305ae091c0e093030e0e066c35c85030c424d7c34c406384be0162005c021001501660b0815f0476093a005c00b0479015e16b80338c7a0cf2005c06704ae096c129800f194201640058033206a0b1481f807300c6148c05a40338016003c12d825700b218f46508067277e0334133879b206a40fc1628e4d097240ca005c00f04b6095c02c8ca100ce015c129800b006641a4074807320a500ce019863300e613f40388009017248fc094924080e712bc3038491209900ce31980d52105002e007825b04ae016431e8ca100ce015c1298163277e0b8406682670f5a1eac0e0828f03322d1c353800b0066073c05b810900e605941a590cd219642e42c490c680e718cc1a580718c6602aa033c05704ae096c0078059003a02b481b800f003a1474839906120de0d1c7e64063a28a12440d24057909a01340078ca100ae003a02cc56f048e019a02bcf3906da02a2013c36d001f009c007825f096a3ce4057800f804e003c02b825f02562d24060816103c2048c0e0809d05a6254c3994057804e097c007812b02c605840af83070566048a013c00f004e015c0f180c102c2096c14982d3041e101a02bc027001e18ec0f18163025605743e383970d624232021cfdf0646410a013c043001e0304013809b15a2080a013c043001e00740398027029e2cdc00e904702ea4132013c01d00c6009c0388375001e01cc0608b4900ae232c02c92b90376070c0b083e904b603f40e0832d1819016600e8063001e01cc013805880c70efc4bd884b08b215cc0644059803a0dd4007930b00b1015e00e800f00e2015c013807301822d240588001011e01a407e806301a61164105815d13ee06f4059408f80b2212c31182f080b3029c02c81d102ce1544135865d04da1fd41cf85a51ff1016604780590bf2414a047c5df256e334493d808e814f029c82a40b1801e03045a48ad103820b4c5a2408f866e0d0c7f5405781822d2411e825b03820b4c66740278182007411c801d001e02c40388ad1169219f4169802700ad01ce5a480ef15a201ca02bca610381010e0478043009a015c79c409b95a22c8411181dd0275015e0078ad108b6077402b802b03820b4c101822280af015c007820f001e116c02b81b903ba2b4441b81c102be0a941254057801e116c0ee8ad1003a088c16981c104ae057c3e88181056227c402b80d70966191c023809b074e161440e92851e5d035e00e800f08b60774568822305a6070412b815f0fa20ac402b84b301ad015e22d81dd15a2070412b831505d6015c06585590b4612da06bc00f0446116c0ee804715a20b4c0e0825702be27c40c0864701360c8c078409b9f4a3e8c7a9858f1f4d023e007804315a2191c0778cfb0676077419981c1106e1abc0e94043809a010c79c407385ba281c67381ac8087003c021815d02c22b5c0c0825b00e6066c0e0820305a6071c31385ce80e70074038804302c2058c0ae908d001e08d40734043815e058c021815f060e0a94126405783ba07841ba809b049206f495492830032050c07e80ca8087003c0f082570406010c79d82ff001d010e12b80dd001e07740f081c1003a01c4039805700860e1c04781dd03c2070416983e901ae09fc07e82890399023e1c382d300e20d4407b8281065e023a078c4af1eb1023e133867d011e03c40b3855103a20f0c25c8435023e2eac0ca40dd9a7e0374287838481fb30ac26e936481ef0e1c038835105a60dd4985867d027e023c19c879b01e2)))) (q (q (ReplayFast.packedGroup 6 0x178c001802301763cca016c633008100ae00f85f30053000c806401f8bea007c80340278bc229b200fc09d013617d479a8039003e02b402685f10bd217d40139365070a04cc1e683ff081e10441148441060a1cb47ba802b0052073c5c1802d005e144c2cb85990b261a7c4bf8031007647d48f984b901c100ee03f808323f100c68fe91f123ee47ec25c8711187a351c3258d4c805f073c1da84b707161a7c3cd802f23fa47c48fb91c123f612e47f088df07a500be292802f237e47d41ce91f8805f12e401d402da27644e4041913e80571104022853d19a900a601c802726ca0574017802900622d1c56b816108b6007c02685f10bd20e14208840f079a3dd42fa813308820eb42f08579015a00ac1da802d0d3e1ecc2b4403b890201fc8de402d8be617c42fa8693043621fc199805f0b4d00ae22085130b2e16642c983eb258a2c2c028887f019643fc872910100fe440a013c021003e00e42f0802708220a3418d86810055009e2ae801f0be2123c01c80ad0be617a407e8321004e02d401d815f02ba27dc9c5880b005a1ed434f844507ca1c2c02c816905c9016601c8027016a00ec0ae85f1003e02b4247804d0be603f40af85e90642202c01687b50d3e111468784250efe17d422a817d1fb500b61ab8359005900ee01c8027016a0c842f985f101fa013424780ad0bd217d42f08199033a1fcc0168085030a011c039845506d22e540be869f0f7a3f6a016c04d0be617c42fa84f905f2070419583290d3e303421280651fcd009e01c83210bc2009c023807308aa0da40e6845301b6083c285807d0075009e01c8321003e178403a80270d2a00ac2e583cd0a1601642a68709005a172c30d86c480b30ed41fe8d27013100ae25282b918420fd2013c0390bea007c02685f1091e02b42f080270002011428b802b075a05c41fa8425205a12e416d81b68057024422c4027807201d400f804d091e02b42fa85e1086216c422980db0a16075c01383b507fa024c212817d0efe3f6a013c0390be217841f2854d16160aec362401f807217c42f185e1015e007c0558027184214ec099850d0702102c1f580db093e142c05881d70f5a1a4c11681cd018215a402c40278bc600e4055802700c6023a013c5e3007202ac2f080b30056009c24e88a901b61eac3ae87650dae0212059c03901621a4445488e9081605c415c80010123142c04840b18072178c055808f0bc202c41f28c21018612949bd840b0a16075c58580b30ebe02d64bf860d02b902ce6728eb902c102c62f0875d0aea0fba047d365070a04cc1e6836b081e0d22031c02b00c5009e2198441004d007e05780ad013a00e402685f10bd217d48f1808f1ab2478400f822b0161023e2f485f1015e17d404e804d23c6477405684b9011e00848f0408f911622b444688df09222d346a7826704a603040af8161011e092a058c47f091e07946ac91e0815f17d479a40ad8be617d481040ab88220f9c14683630a661e241f988a8814b3d446428f5c813b17d42f483d9007217c401080a2809b013463f403980721824001918e807317cc30480a50006008c04e91790c6600e2054c003232902962f88609000602948ca40a78006462a052c0a70c12000c0529196814f18242f985e5014e02763048003013a4632053c62f0006462c1e28fee814b000c027c04f0045027630480030be617d409e409b8bea408a03fc629078901ce108867d00e6004422283b500fe0024431408f85ae128a03ccb210d3e08fc1e34073808e00441a78445076a084430e88d700121d6434f80790cd622fa02ac003201d014e029817f00e1014e00a80438006402200ac0410966000c011804101a2010c00a918d077e3dc200ac003004617cc00a837719da10747f740438082000c01a90108083000c011803980e2000c020803902c6013402186ab00da40340018fef040a4062026c00320210106020803900060dd420c9011201e180c80d4039807216d4038403980720106001866c807301c4020800302c601cc021808f00da000c704900d2032015401c901720264054653867909863f6201cc0030012099c126841304ca0aac156843700720eb42808053095a0132047c003035606c41338fef0006403c80d82bf0a4e49c46c68c6d250e49b49678451044e119a039c6ab008501c6001900a80830f7433880408017094c005404181e6000c805828700e2154c0218ba110520102038c5b5050e17c40868043177a0104245848904f212b41bf83ad009b000c6fd900c8087000c79940418f92125c24986b48057116c0f081dd08aa103c205804701ca098479382b30dba127424f82d909f5009e24f8132803f0674793401d88aa0014205855f0265003e158815a8017123c37d40058a6a04e2001c00f0006008400282df15a2078c203825102ba0a9410140058056001401384b3003a000c983800f0016138c1bc829f01821cbc253904720864134824904f0d3634ca002c027000a40c2005c0c1088e098c1494005800600ac060800f000a007c09040058056009c0058003001e11ac00280c1003a129c31b826305260b5c22387ad0dd60944271875f04ce0cb43c481350b2a1a7c334815d0302411c0b5881d1036410c0f9904e8017003c001802b000a11ac0218637018201bc14993bf06621bac2898447065a099c0138163009a) (ReplayFast.packedGroup 6 0x54002901e8147030c00a800506f606bc7bd407180e216ea00ac39b002a030c002834501450056061800506f606bc00a901e806700cc80540c3818602ec00e837b035e46e2061c39b018500ce01983df031a00341098b28818702ec00e901c81770074021409d85aa4ce2022c2f3050a16cc022809c816300d43634031804200c2038c03505ce049a01cc5d7028100c62da900a803b00740088003004600fc3518f32803b01c4008c031003a08c401c80010062007432082ed03fa0042034c4f90fa1017e79d8f3f00f23cba01dc0351e7d00e600e803110aa190410687750072058427c81c6807300742fa820d0fae00c442a81e103c60704018801d0c8200e2018c031003b007402f802122d5007601d801d00be00842f280b11fdd00ee01d902480bf00ec812901f00be007481180931fe1017e8158069003a408c2489007203e0dd405d902900be40b40618419205d030e24886e904a608f205dc753200d02662de902e80d30264810401990960bc40608622800f0ddc00c8007004201a204cd01f0076007c1198f34808f024c898403b806a408400e9023007602647e1403b86f602ec79a401d808e030c00e803b203d030e01d8f34808f011c01d9024808f00ec2599021008e3f6c1a68f3480af0d5402b402d86ae00b2008c6410021027e3e18326806f00dc004809e817b0d9c1af81ef15ad02e608980fa816f168c2cf8d20816b12e402540b395563cda058c093204502be00f88d4815b0014021406d8a4601b2055c523012d01ce00080170026042403981450b824e4204ec01300b501fe212807e80c709bc02d405180a2229c031402d86aa0cbc100402789ce009a00ac4f30059001600280148137001425f4099800a0eea04bc00518e5024e00286c081230014366408f800a1622046c005109d021e0028ca6810b00143b04083800a4a5203fc00518ed01f600292a6808f001402383f8805b00b412c8035010d01e600283428097012c622400b847a002c2a94073820e07c4080406d800a30f2029c00500a5019e1bb8003017e3e02032c5ef00cd011612d825f00ca02f4022825080d708c41418d5702ee0942032c231050a093408d825080c70dcc1b8817a80c30014668405f800a181a02cc005095d01460028c92809f00142ef404b800a22d2022c839065611840a3404182be05840f48460801f031c0678713055a003a01dc677006100e610a84030439009e230815c800b00ec01c80050082009c314804f23c9009e0208005004e00ec02791de808300e4013803b0c5e18ac02791f6804f009c020875100950106013803f0046000c01d8039008218bc8174041800a000c811803b800a009c018803b06a604b410688eb0eea037c2038247011900ee3138027006217d4106803b00022f14553821d0eea1f5c23081e1038e091c0c2403b804e189c01882ed002208c40fe401180620bb410681cd09b617d4545833e800b0044002804f1e6900460088005009e009c01d811122d500460278005007201448144005800a009c02380390c4e03ec42a801105da083402282230b8a110426d84228023011c4754005804e011c002801111d600c2008c005004e010400881110045010601380050222013c0204005809e189c0138039000a011481480390c4e009c0028045009e0146314902e808b011c01885f505da083411184db008a2e540fe827b0f69013e001804b8046009c0258011059a012e013803f0682012c3178f708097406c01cc0390f46009a022c047151601e2020d16b00770df401683948073010401d8039004e0114025804d8006408a025c19d02a2012a022c041007600e400180271efe18ac7c181e315ad010601d8039004e010402280032046012e001862b205101160f1840702c2096c101404185be009a01dc039004e189c42a8041008a00ec1044045804e00e40c585f5041a30fc0bc4041804e00e4000804103162a9a020c02700722f14000862710aa00ec02081c7080e078410e81c080830834013403b859e095201cc04f004d00c6096805a804f00e40138031000607e4153803b233200d400f85a9208900ee01c80270062000c0fc82a70c6645ec2f985a9201500e60138163070e000c0368633008500c60188043004d00c601c803107ae18c401380031ef218c4001802d232d00e601c80268063009c01880398006055a018c3d70c62009c0019197072a008a017c7d500b5009e0178393004d00be0138031005e00e4089839b201500e6017863307363e22018c027006200be2be884d0bea044c01740318062009a019c23109ce0ec2018c39b208900be72a80fa804f4074319862d004e3dfc8ef802f003e16ac8e2402f8c6618b48ef806b0c4e00d48e8802f238a018433c841701e600c42a984850dd62c5c68f8033032100c60758488805f189c8e284010f0e151403085290f560b843b24027804e407423c8631205e007c46b4027a03a18b43188627005e00e4013803123f613cc8e54027a53609648e7854100961e0c44c8495004e1eac2064031806200e68e4822123ed00c635f80311f0e473c07c8096806313cc80f402f8c5a18c48e3801f23da16a48f4402d88222e8404b402b81f645a200fc02b003e000c02680390be617c42fa806d005e00b48c38003004600c4355802d1ed500c625c80031fde2434804402f803e)) (q (ReplayFast.packedGroup 5 0x3679d8029001202e4810400b801200bc00580fb22da0024006800b007d0036004802f001603ec7b4400b806200bc006800b2046004c01980391ef500ce008804f009646fc8e686ab19e244f2009c00d005e002c81180311efa470c3558046801700d4018800d001600cc3e782311f4e004c2fe80211f4a1cbc388804f256e00dc09b8d731ebd00de0048fa709c63d4c25e890312e64e8c7af403380663e7a005c031001a002c0198fb1004202d47d7400b802600c43e7800b006e3d9401e80f51f3900de0498f9c801700c425c806d006200d43e78037009e4adc0058076806f004c1ba802127463d8c3fd808e806b00d402a87cf006a0154018802f0022003481180570d5600dc049913680af00bc02a803123864734025c4b90042012c8154055801200bc07d916d001200d401fc00d005e03ec8118031007e1aac7f78523012e002407d9174807f002407d802f22d500d60048031005e003401a80fb1efa3dec00480fb204600e61ba80790126029201ac02f1e6a00c40068013006a13d47d14035802600d401c8bf714260554141812f1eae038c7dc4039802613d201ac01309ea3eaa018c009005e00c47c08fa101f6004c01a84f51f6500d600480fb1f6e2fdc509818f04ce0a0c7da83a1010d00ce00487cf01f500c600480310f9e4092018c009029100be0028043002a00240018f73001200fc00186a3231d00560068055002a02b401780ab07a2000c7f7402f815a00fc79d86a3014d00560028015005e00fc021402f8d4602a200ac0031eed00363ea813d059a00240018f7d1f0a3e0402c8f7a8017002401080fa801300240118003001a407c00480230006003400590231f8600d404d902080170024011800d0b6a0f740018221205e40ac00a823d03d6154c129848f001602448fa871123dd002600e800900860014004c009001a401a004c00d002a40a411e800d005e00c48158009002a007401980bd04b6154c24b80570382022c0cc80810f3a0f2c29b803880af0034815801500ae00e6005902e8067003480f402f9e6a0036006827d005e00cc278806f0072091c0394039847a00ce031802f801a09f42fa88bb008a005401c8033005e016c5fb82171de601c403d82410162025446893710d3e17743da8597091900ce019800d04fa09d40c2824e80670e4c2fa800d04fa09d412d81c1008a22ec12f806503260dec97d8032801b17d445d80451426094412684131126016c006908b04ae046c051933b013a0e4c019c43f006602c62e685c50a9e03b2051ca1300b617d4230871d0381025604a807a8067154c24b80150162130200ac03101e6005405180330186) (q (ReplayFast.packedGroup 4 0x1bb43cd8009003a0224000800300260dd400f8ff7030618047ba88f30d3e1aa404f40178026000c02683ff095a18040fd902e802b002c00680012761001e004837512f6212c1df80bf000e0084060862305720064633851100ba1552005c011001600240018013204a000c00980592059002e1c3800b0045004e00480fb0042002407d81130012004c07d8015001a090c022803b1e8a3d0400b8f46802b002400a800901f63cbc79f814b1e823d1400b80451e8d005e00480fb00b201440064013801203ec08982830026017a00ac0791e7d004e00480fb002609f400b83aa8027002407d801502f605bc13e8283002e00a4004801d003603ec27a817b031217ec35e8373002600bc25984f700920bd40164015801203ec05782830012017a008d00b002a004200bc2310082096c013401582263ce2009c377264900468058003203d003e00780bb0021003e004800f1f1a0024007917f000602bc8dd400fa062005401880150066003403c807d256600840228013002e01ac141817304b60944015815d001e0ca4230402b8462056430b4015801200cc0158015004500ce0048033008600aa019c0b30063000c80e402f82f6062c0c4801b0bf61a1403480a1030900b603a81048053006c2fd80b7005a051200ac0530029004e8848d59220d) (ReplayFast.packedGroup 3 0x480050022004c003804d00060dd40008419013100260048005000600440099024800f4c1c0004005801e00140088013200d000600480010022002c006801f00490006005800d09660084008801300160034001902b00020e041c28df7075a123c00a8ca1000d00560048003002647ac8f3808d0a320212003c013000640bc1c2848f0a360132000c011001600041ff800719420032003c009001a000c009804d00ce0494817400187fe0044009804d00fe0024008800b001a02241ff8003002640ac0268007002a12b400b91eb23ce0184041871111be)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35814 : (runProg 6 (evenMask 217) (s35814,get4 s35814 0) p35814).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1.H3 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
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
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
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
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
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
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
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
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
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
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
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
  have Z1254 := (m.sepC 24 (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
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
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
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
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1637 := (m.upC 31 0 [27, 15] (by decide))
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
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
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
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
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
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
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
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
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
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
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
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2464 := (m.upC 47 0 [45, 15] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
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
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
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
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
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
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3107 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3114 := (m.upC 60 0 [61, 52, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3120 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3164 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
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
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3224 := (m.upC 62 0 [60, 58, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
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
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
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
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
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
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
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
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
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
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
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
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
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
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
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
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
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
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5914 := (m.poolC false [33] [15, 63] 0 1 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [63] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [63] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6045 := (m.poolC false [5, 17] [15] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6053 := (m.poolC false [5, 20] [15] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6061 := (m.poolC false [5, 33] [15] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6065 := (m.poolC false [5, 34] [15] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6073 := (m.poolC false [5, 40] [15] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 40] [63] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6077 := (m.poolC false [5, 51] [15] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 53] [15] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6089 := (m.poolC false [5, 57] [15] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 57] [63] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6149 := (m.poolC false [6, 53] [15] 0 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6165 := (m.poolC false [6, 60] [15] 0 0 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 12] [63] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6255 := (m.poolC false [10, 33] [63] 0 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6293 := (m.poolC false [12, 17] [15] 0 0 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6313 := (m.poolC false [12, 34] [15] 0 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6361 := (m.poolC false [17, 33] [15] 0 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6389 := (m.poolC false [17, 57] [15] 0 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [15] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 53] [15] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 58] [15] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 60] [15] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [15] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [63] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 40] [15] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6577 := (m.poolC false [34, 51] [15] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6581 := (m.poolC false [34, 53] [15] 0 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6597 := (m.poolC false [34, 60] [15] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6601 := (m.poolC false [36, 40] [15] 0 0 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 40] [63] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6609 := (m.poolC false [36, 53] [15] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6617 := (m.poolC false [36, 57] [15] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6625 := (m.poolC false [36, 60] [15] 0 0 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6641 := (m.poolC false [40, 57] [15] 0 0 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6649 := (m.poolC false [40, 60] [15] 0 0 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [15] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6705 := (m.poolC false [57, 60] [15] 0 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 60] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 60] [] 0 0 (by decide))
  intro h2 h3 h9 h10 h50 h51 h57 h70 h73 h74 h89 h114 h119 h121
  have u2 := posOk (f:=f) (i:=2) ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mpr h2)
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u121 := negOk (f:=f) (i:=121) (fun eq => h121 ((cell (p:=z) (x:=56) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u5 := (R u2 (R u1 Z4 1) 2)
  have u17 := (R u2 (R u1 Z6 1) 2)
  have u33 := (R u2 (R u1 Z7 1) 2)
  have u66 := (R u2 Z35 2)
  have u4 := (R u10 (R u2 (R u1 Z37 1) 2) 10)
  have u6 := (R u10 (R u2 (R u1 Z40 1) 2) 10)
  have u18 := (R u10 (R u2 (R u1 Z43 1) 2) 10)
  have u34 := (R u10 (R u2 (R u1 Z44 1) 2) 10)
  have u25 := (R u89 Z1254 89)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u55 := (R u119 Z2787 119)
  have u81 := (R u113 (R u89 (R u65 Z876 65) 89) 113)
  have good : Claims4 f s35814 := ⟨⟨⟨⟨⟨⟨(R u65 Z24 65),Z3439,(R (R Z6943 u6 6) u70 70),(R u65 Z24 65)⟩,⟨Z1177,Z4889,(R Z7651 u34 34),Z1177⟩,⟨Z1927,Z5493,Z1927,Z1927⟩,⟨Z2646,Z6144,Z2646,Z2646⟩⟩,⟨⟨Z353,Z3675,(R (R Z7030 u6 6) u70 70),Z353⟩,⟨(R u89 Z1399 89),Z5066,(R u89 Z1399 89),(R u89 Z1399 89)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),Z5683,(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨(R u119 Z2819 119),Z6422,(R u119 Z2819 119),(R u119 Z2819 119)⟩⟩,⟨⟨(R Z665 u73 73),Z3874,Z7330,(R Z665 u73 73)⟩,⟨(R u96 Z1556 96),Z5179,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u112 Z2273 112),Z5797,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3044,Z6626,Z3044,Z3044⟩⟩,⟨⟨Z989,Z4733,(R Z7506 u18 18),Z989⟩,⟨(R (R Z1761 u66 66) u114 114),Z5359,(R (R Z1761 u66 66) u114 114),(R (R Z1761 u66 66) u114 114)⟩,⟨(R u48 Z2403 48),(R Z5982 u4 4),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3184,(R Z6811 u4 4),Z3184,Z3184⟩⟩⟩,⟨⟨⟨Z173,Z3509,(R (R Z6962 u6 6) u70 70),Z173⟩,⟨(R u32 Z1206 32),Z4917,Z7686,(R u32 Z1206 32)⟩,⟨(R Z1975 u70 70),Z5526,(R Z1975 u70 70),(R Z1975 u70 70)⟩,⟨(R Z2677 u114 114),(R Z6255 u34 34),(R Z2677 u114 114),(R Z2677 u114 114)⟩⟩,⟨⟨(R u10 Z475 10),Z3758,(R Z7089 u18 18),(R u10 Z475 10)⟩,⟨(R u32 Z1432 32),Z5091,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2183,Z5711,Z2183,Z2183⟩,⟨(R u119 Z2838 119),Z6468,(R u119 Z2838 119),(R u119 Z2838 119)⟩⟩,⟨⟨Z736,Z4044,(R Z7402 u18 18),Z736⟩,⟨(R u32 Z1581 32),Z5217,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨Z2312,Z5825,Z2312,Z2312⟩,⟨Z3078,Z6684,Z3078,Z3078⟩⟩,⟨⟨Z1031,Z4751,(R Z7537 u18 18),Z1031⟩,⟨Z1809,Z5381,Z1809,Z1809⟩,⟨(R u112 Z2435 112),(R (R Z6030 u6 6) u70 70),(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3234,(R Z6849 u4 4),Z3234,Z3234⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3543,(R (R Z6981 u6 6) u70 70),(R u65 Z233 65)⟩,⟨(R u96 Z1244 96),Z4934,Z7788,(R u96 Z1244 96)⟩,⟨(R u119 Z2017 119),Z5581,(R u119 Z2017 119),(R u119 Z2017 119)⟩,⟨(R u119 (R u113 Z2720 113) 119),Z6304,(R u119 (R u113 Z2720 113) 119),(R u119 (R u113 Z2720 113) 119)⟩⟩,⟨⟨Z556,Z3799,Z7143,Z556⟩,⟨(R Z1488 u25 25),Z5133,(R Z1488 u25 25),(R Z1488 u25 25)⟩,⟨Z2208,Z5744,Z2208,Z2208⟩,⟨Z2958,(R Z6552 u34 34),Z2958,Z2958⟩⟩,⟨⟨Z773,Z4168,Z7428,Z773⟩,⟨(R u32 Z1630 32),Z5263,(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨Z2338,Z5854,Z2338,Z2338⟩,⟨Z3114,(R (R (R Z6725 u4 4) u6 6) u70 70),Z3114,Z3114⟩⟩,⟨⟨Z1078,Z4771,Z7577,Z1078⟩,⟨Z1851,Z5413,Z1851,Z1851⟩,⟨(R u112 Z2472 112),(R (R (R Z6064 u6 6) u34 34) u70 70),(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨(R u112 (R u96 Z3300 96) 112),(R (R (R Z6887 u6 6) u18 18) u70 70),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩⟩,⟨⟨⟨Z334,Z3620,(R (R Z7009 u6 6) u70 70),Z334⟩,⟨Z1348,Z5030,Z1348,Z1348⟩,⟨(R u48 Z2048 48),Z5631,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2764,(R Z6365 u18 18),Z2764,Z2764⟩⟩,⟨⟨Z621,Z3854,Z7172,Z621⟩,⟨(R u89 Z1511 89),Z5153,(R u89 Z1511 89),(R u89 Z1511 89)⟩,⟨Z2238,Z5770,Z2238,Z2238⟩,⟨(R Z2998 u114 114),Z6592,(R Z2998 u114 114),(R Z2998 u114 114)⟩⟩,⟨⟨(R (R (R Z934 u66 66) u81 81) u114 114),Z4500,Z7478,(R (R (R Z934 u66 66) u81 81) u114 114)⟩,⟨(R u96 Z1649 96),Z5306,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2360 48),Z5870,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨(R Z3154 u121 121),(R Z6788 u4 4),(R Z3154 u121 121),(R Z3154 u121 121)⟩⟩,⟨⟨Z1126,Z4807,Z7609,Z1126⟩,⟨(R (R Z1896 u5 5) u33 33),Z5443,(R (R Z1896 u5 5) u33 33),(R (R Z1896 u5 5) u33 33)⟩,⟨(R u113 Z2511 113),(R (R Z6091 u6 6) u70 70),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3388,(R (R Z6923 u6 6) u70 70),Z3388,Z3388⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z3452,(R (R (R Z6947 u6 6) u18 18) u70 70),(R u65 Z115 65)⟩,⟨Z1185,Z4903,Z7655,Z1185⟩,⟨(R (R Z1950 u6 6) u34 34),Z5498,(R (R Z1950 u6 6) u34 34),(R (R Z1950 u6 6) u34 34)⟩,⟨(R (R Z2650 u50 50) u51 51),Z6160,(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩⟩,⟨⟨(R (R Z379 u4 4) u6 6),Z3684,(R Z7054 u18 18),(R (R Z379 u4 4) u6 6)⟩,⟨Z1403,Z5070,Z1403,Z1403⟩,⟨(R (R Z2133 u73 73) u121 121),Z5693,(R (R Z2133 u73 73) u121 121),(R (R Z2133 u73 73) u121 121)⟩,⟨(R u119 Z2823 119),Z6432,(R u119 Z2823 119),(R u119 Z2823 119)⟩⟩,⟨⟨(R Z670 u73 73),Z3878,Z7341,(R Z670 u73 73)⟩,⟨(R u96 Z1560 96),Z5186,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u112 Z2280 112),Z5807,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨(R Z3048 u121 121),Z6641,(R Z3048 u121 121),(R Z3048 u121 121)⟩⟩,⟨⟨Z1016,Z4737,(R Z7511 u18 18),Z1016⟩,⟨Z1770,Z5366,Z1770,Z1770⟩,⟨(R u48 Z2407 48),(R Z5996 u4 4),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3192,(R (R Z6819 u4 4) u34 34),Z3192,Z3192⟩⟩⟩,⟨⟨⟨Z177,Z3515,(R (R Z6966 u6 6) u70 70),Z177⟩,⟨(R u32 Z1215 32),Z4921,(R Z7743 u34 34),(R u32 Z1215 32)⟩,⟨Z1988,Z5540,Z1988,Z1988⟩,⟨(R u49 Z2686 49),Z6268,(R u49 Z2686 49),(R u49 Z2686 49)⟩⟩,⟨⟨Z512,Z3762,(R Z7094 u18 18),Z512⟩,⟨(R u96 Z1446 96),Z5101,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R Z2187 u74 74),Z5720,(R Z2187 u74 74),(R Z2187 u74 74)⟩,⟨(R Z2862 u55 55),Z6484,(R Z2862 u55 55),(R Z2862 u55 55)⟩⟩,⟨⟨Z740,Z4068,(R Z7406 u18 18),Z740⟩,⟨(R u96 Z1601 96),Z5230,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨Z2318,Z5834,Z2318,Z2318⟩,⟨Z3092,Z6705,Z3092,Z3092⟩⟩,⟨⟨Z1041,Z4757,(R Z7541 u18 18),Z1041⟩,⟨Z1815,Z5393,Z1815,Z1815⟩,⟨(R u48 Z2456 48),(R (R Z6042 u6 6) u70 70),(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3250,(R Z6855 u4 4),Z3250,Z3250⟩⟩⟩,⟨⟨⟨(R Z244 u70 70),Z3589,(R (R (R Z6995 u6 6) u34 34) u70 70),(R Z244 u70 70)⟩,⟨(R u89 (R (R Z1301 u73 73) u81 81) 89),Z4946,Z7798,(R u89 (R (R Z1301 u73 73) u81 81) 89)⟩,⟨Z2021,Z5586,Z2021,Z2021⟩,⟨Z2734,Z6314,Z2734,Z2734⟩⟩,⟨⟨(R Z560 u73 73),Z3826,Z7147,(R Z560 u73 73)⟩,⟨(R u89 Z1498 89),Z5140,(R u89 Z1498 89),(R u89 Z1498 89)⟩,⟨Z2217,Z5748,Z2217,Z2217⟩,⟨(R (R Z2967 u50 50) u57 57),Z6569,(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4212,Z7433,(R u48 (R u32 Z787 32) 48)⟩,⟨(R u32 Z1634 32),Z5267,(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨Z2342,Z5858,Z2342,Z2342⟩,⟨Z3121,(R (R (R Z6730 u4 4) u6 6) u70 70),Z3121,Z3121⟩⟩,⟨⟨(R Z1091 u81 81),Z4777,(R Z7592 u34 34),(R Z1091 u81 81)⟩,⟨Z1856,Z5420,Z1856,Z1856⟩,⟨(R u112 Z2476 112),(R (R Z6070 u6 6) u70 70),(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3318,(R (R Z6892 u6 6) u70 70),Z3318,Z3318⟩⟩⟩,⟨⟨⟨Z341,Z3649,(R (R Z7014 u6 6) u70 70),Z341⟩,⟨Z1369,Z5052,Z1369,Z1369⟩,⟨(R u112 Z2064 112),Z5645,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2775,(R Z6380 u18 18),Z2775,Z2775⟩⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z3858,(R (R Z7310 u18 18) u34 34),(R (R Z643 u5 5) u9 9)⟩,⟨(R u32 Z1521 32),Z5159,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2242,Z5776,Z2242,Z2242⟩,⟨Z3009,Z6600,Z3009,Z3009⟩⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z4588,(R Z7489 u18 18),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨(R u96 Z1653 96),Z5316,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u48 Z2364 48),(R Z5914 u34 34),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3163,(R (R Z6793 u4 4) u18 18),Z3163,Z3163⟩⟩,⟨⟨Z1139,Z4837,Z7613,Z1139⟩,⟨Z1905,Z5456,Z1905,Z1905⟩,⟨(R u119 (R u113 Z2602 113) 119),(R (R Z6098 u6 6) u70 70),(R u119 (R u113 Z2602 113) 119),(R u119 (R u113 Z2602 113) 119)⟩,⟨Z3395,(R (R Z6929 u6 6) u70 70),Z3395,Z3395⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z125 65),Z3465,(R (R (R Z6952 u6 6) u18 18) u70 70),(R u65 Z125 65)⟩,⟨(R u119 Z1190 119),Z4907,Z7660,(R u119 Z1190 119)⟩,⟨Z1956,Z5502,Z1956,Z1956⟩,⟨Z2660,Z6166,Z2660,Z2660⟩⟩,⟨⟨(R Z401 u70 70),Z3703,Z7075,(R Z401 u70 70)⟩,⟨(R u32 Z1418 32),Z5077,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R u10 Z2146 10),Z5698,(R u10 Z2146 10),(R u10 Z2146 10)⟩,⟨(R u119 Z2830 119),Z6444,(R u119 Z2830 119),(R u119 Z2830 119)⟩⟩,⟨⟨(R Z695 u6 6),Z3882,Z7364,(R Z695 u6 6)⟩,⟨(R u32 Z1573 32),Z5196,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u112 Z2287 112),Z5813,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3054,Z6652,Z3054,Z3054⟩⟩,⟨⟨Z1021,Z4742,(R (R Z7526 u18 18) u34 34),Z1021⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z5371,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R u48 Z2411 48),(R Z6008 u4 4),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3205,(R Z6826 u4 4),Z3205,Z3205⟩⟩⟩,⟨⟨⟨Z187,Z3524,(R (R (R Z6972 u6 6) u34 34) u70 70),Z187⟩,⟨(R u32 Z1221 32),Z4926,(R Z7753 u34 34),(R u32 Z1221 32)⟩,⟨(R Z2002 u55 55),Z5552,(R Z2002 u55 55),(R Z2002 u55 55)⟩,⟨(R u49 Z2699 49),Z6282,(R u49 Z2699 49),(R u49 Z2699 49)⟩⟩,⟨⟨Z531,Z3767,Z7117,Z531⟩,⟨(R u96 Z1456 96),Z5110,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2193,Z5727,Z2193,Z2193⟩,⟨(R u119 Z2867 119),Z6492,(R u119 Z2867 119),(R u119 Z2867 119)⟩⟩,⟨⟨Z747,Z4096,Z7414,Z747⟩,⟨(R u96 Z1605 96),Z5252,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨Z2328,Z5839,Z2328,Z2328⟩,⟨Z3101,(R (R (R Z6716 u4 4) u6 6) u70 70),Z3101,Z3101⟩⟩,⟨⟨(R Z1064 u17 17),Z4761,(R Z7550 u18 18),(R Z1064 u17 17)⟩,⟨Z1826,Z5404,Z1826,Z1826⟩,⟨(R u48 Z2461 48),(R (R (R Z6048 u6 6) u18 18) u70 70),(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨(R u119 Z3255 119),(R Z6861 u4 4),(R u119 Z3255 119),(R u119 Z3255 119)⟩⟩⟩,⟨⟨⟨Z310,Z3596,(R (R (R Z7000 u6 6) u34 34) u70 70),Z310⟩,⟨(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),Z4971,Z7810,(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121)⟩,⟨(R u48 Z2032 48),Z5607,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z2750,Z6328,Z2750,Z2750⟩⟩,⟨⟨(R Z590 u4 4),Z3830,Z7152,(R Z590 u4 4)⟩,⟨Z1502,Z5144,Z1502,Z1502⟩,⟨Z2227,Z5752,Z2227,Z2227⟩,⟨Z2984,Z6574,Z2984,Z2984⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4232,(R Z7448 u34 34),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u32 Z1640 32),Z5287,(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨Z2346,Z5862,Z2346,Z2346⟩,⟨Z3133,(R Z6766 u4 4),Z3133,Z3133⟩⟩,⟨⟨Z1099,Z4789,Z7597,Z1099⟩,⟨Z1865,Z5427,Z1865,Z1865⟩,⟨(R u112 Z2480 112),(R (R Z6075 u6 6) u70 70),(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3328,(R (R Z6896 u6 6) u70 70),Z3328,Z3328⟩⟩⟩,⟨⟨⟨Z345,Z3658,(R (R Z7019 u6 6) u70 70),Z345⟩,⟨(R Z1382 u25 25),Z5058,(R Z1382 u25 25),(R Z1382 u25 25)⟩,⟨(R u112 Z2071 112),Z5658,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R Z2782 u114 114),(R Z6400 u18 18),(R Z2782 u114 114),(R Z2782 u114 114)⟩⟩,⟨⟨Z648,Z3862,(R Z7314 u18 18),Z648⟩,⟨(R u32 Z1532 32),Z5166,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u48 Z2249 48),Z5780,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R (R Z3023 u51 51) u57 57),Z6604,(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨Z968,Z4672,(R Z7494 u18 18),Z968⟩,⟨(R u96 Z1657 96),Z5330,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2378 112),(R (R (R Z5954 u4 4) u6 6) u70 70),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3167,(R (R Z6798 u4 4) u18 18),Z3167,Z3167⟩⟩,⟨⟨(R Z1147 u70 70),Z4854,Z7622,(R Z1147 u70 70)⟩,⟨Z1912,Z5463,Z1912,Z1912⟩,⟨(R u119 (R u113 Z2612 113) 119),Z6112,(R u119 (R u113 Z2612 113) 119),(R u119 (R u113 Z2612 113) 119)⟩,⟨Z3427,(R (R Z6933 u6 6) u70 70),Z3427,Z3427⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z129 65),Z3501,(R (R (R Z6957 u6 6) u18 18) u70 70),(R u65 Z129 65)⟩,⟨(R u119 Z1194 119),Z4912,Z7666,(R u119 Z1194 119)⟩,⟨Z1971,Z5508,Z1971,Z1971⟩,⟨Z2673,Z6242,Z2673,Z2673⟩⟩,⟨⟨(R u10 (R u2 Z470 2) 10),Z3721,(R (R Z7085 u18 18) u34 34),(R u10 (R u2 Z470 2) 10)⟩,⟨(R u32 Z1425 32),Z5082,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2168,Z5704,Z2168,Z2168⟩,⟨(R u119 Z2834 119),Z6458,(R u119 Z2834 119),(R u119 Z2834 119)⟩⟩,⟨⟨(R Z721 u70 70),Z3886,Z7375,(R Z721 u70 70)⟩,⟨(R u32 Z1577 32),Z5205,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨Z2304,Z5818,Z2304,Z2304⟩,⟨Z3066,Z6670,Z3066,Z3066⟩⟩,⟨⟨Z1027,Z4746,(R Z7531 u18 18),Z1027⟩,⟨Z1798,Z5376,Z1798,Z1798⟩,⟨(R u112 Z2431 112),(R Z6022 u4 4),(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3210,(R (R Z6841 u4 4) u34 34),Z3210,Z3210⟩⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3531,(R (R Z6976 u6 6) u70 70),(R Z191 u66 66)⟩,⟨(R u96 Z1236 96),Z4930,Z7773,(R u96 Z1236 96)⟩,⟨Z2010,Z5576,Z2010,Z2010⟩,⟨(R u113 Z2713 113),Z6292,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z545,Z3774,Z7137,Z545⟩,⟨Z1476,Z5122,Z1476,Z1476⟩,⟨Z2203,Z5739,Z2203,Z2203⟩,⟨(R u119 Z2873 119),(R Z6536 u34 34),(R u119 Z2873 119),(R u119 Z2873 119)⟩⟩,⟨⟨Z764,Z4148,Z7418,Z764⟩,⟨Z1624,Z5259,Z1624,Z1624⟩,⟨Z2334,Z5848,Z2334,Z2334⟩,⟨Z3107,(R (R (R (R Z6721 u4 4) u6 6) u34 34) u70 70),Z3107,Z3107⟩⟩,⟨⟨Z1070,Z4766,(R Z7568 u34 34),Z1070⟩,⟨Z1845,Z5408,Z1845,Z1845⟩,⟨(R u48 Z2466 48),(R (R Z6054 u6 6) u70 70),(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R Z6873 u4 4),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩⟩,⟨⟨⟨Z328,Z3616,(R (R Z7004 u6 6) u70 70),Z328⟩,⟨(R u89 Z1337 89),Z5007,Z7848,(R u89 Z1337 89)⟩,⟨(R u48 Z2041 48),Z5619,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R Z2757 u50 50),(R Z6352 u18 18),(R Z2757 u50 50),(R Z2757 u50 50)⟩⟩,⟨⟨(R Z614 u74 74),Z3843,Z7158,(R Z614 u74 74)⟩,⟨Z1507,Z5149,Z1507,Z1507⟩,⟨Z2231,Z5760,Z2231,Z2231⟩,⟨(R (R Z2993 u114 114) u121 121),Z6580,(R (R Z2993 u114 114) u121 121),(R (R Z2993 u114 114) u121 121)⟩⟩,⟨⟨Z920,Z4300,Z7454,Z920⟩,⟨(R u96 Z1645 96),Z5300,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2350 48),Z5866,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3147,(R Z6777 u4 4),Z3147,Z3147⟩⟩,⟨⟨(R Z1119 u6 6),Z4794,Z7603,(R Z1119 u6 6)⟩,⟨Z1871,Z5434,Z1871,Z1871⟩,⟨(R u112 Z2484 112),(R (R Z6081 u6 6) u70 70),(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3337,(R (R (R Z6918 u6 6) u18 18) u70 70),Z3337,Z3337⟩⟩⟩,⟨⟨⟨Z349,Z3666,(R (R Z7024 u6 6) u70 70),Z349⟩,⟨Z1394,Z5062,Z1394,Z1394⟩,⟨Z2083,Z5678,Z2083,Z2083⟩,⟨(R u119 Z2815 119),Z6414,(R u119 Z2815 119),(R u119 Z2815 119)⟩⟩,⟨⟨Z658,Z3868,(R Z7319 u18 18),Z658⟩,⟨(R u96 Z1546 96),Z5172,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u48 Z2259 48),Z5785,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3032,Z6617,Z3032,Z3032⟩⟩,⟨⟨(R Z984 u81 81),Z4716,(R (R Z7502 u18 18) u34 34),(R Z984 u81 81)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5337,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u112 Z2388 112),(R Z5966 u4 4),(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3179,(R (R Z6805 u4 4) u18 18),Z3179,Z3179⟩⟩,⟨⟨Z1160,Z4876,Z7630,Z1160⟩,⟨Z1920,Z5480,Z1920,Z1920⟩,⟨(R u113 Z2616 113),Z6134,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3433,(R (R Z6938 u6 6) u70 70),Z3433,Z3433⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z27 65),Z3445,(R (R Z6944 u6 6) u70 70),(R u65 Z27 65)⟩,⟨(R u119 Z1178 119),Z4891,Z7652,(R u119 Z1178 119)⟩,⟨Z1932,Z5495,Z1932,Z1932⟩,⟨Z2647,Z6146,Z2647,Z2647⟩⟩,⟨⟨(R (R Z375 u4 4) u6 6),Z3677,(R (R Z7034 u6 6) u70 70),(R (R Z375 u4 4) u6 6)⟩,⟨(R u89 Z1400 89),Z5067,(R u89 Z1400 89),(R u89 Z1400 89)⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),Z5684,(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨(R u119 Z2820 119),Z6424,(R u119 Z2820 119),(R u119 Z2820 119)⟩⟩,⟨⟨(R Z666 u73 73),Z3875,Z7331,(R Z666 u73 73)⟩,⟨(R u96 Z1557 96),Z5183,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u112 Z2274 112),Z5800,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3045,Z6628,Z3045,Z3045⟩⟩,⟨⟨Z998,Z4734,(R Z7507 u18 18),Z998⟩,⟨(R (R Z1762 u66 66) u114 114),Z5360,(R (R Z1762 u66 66) u114 114),(R (R Z1762 u66 66) u114 114)⟩,⟨(R u48 Z2404 48),(R (R Z5990 u4 4) u34 34),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3189,(R Z6813 u4 4),Z3189,Z3189⟩⟩⟩,⟨⟨⟨Z174,Z3510,(R (R Z6963 u6 6) u70 70),Z174⟩,⟨(R u32 Z1209 32),Z4918,(R Z7738 u34 34),(R u32 Z1209 32)⟩,⟨(R Z1976 u70 70),Z5529,(R Z1976 u70 70),(R Z1976 u70 70)⟩,⟨(R Z2678 u114 114),Z6260,(R Z2678 u114 114),(R Z2678 u114 114)⟩⟩,⟨⟨(R u10 (R u2 Z477 2) 10),Z3759,(R Z7090 u18 18),(R u10 (R u2 Z477 2) 10)⟩,⟨(R u96 Z1440 96),Z5093,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R Z2184 u74 74),Z5712,(R Z2184 u74 74),(R Z2184 u74 74)⟩,⟨(R u119 Z2839 119),Z6472,(R u119 Z2839 119),(R u119 Z2839 119)⟩⟩,⟨⟨Z737,Z4052,(R Z7403 u18 18),Z737⟩,⟨(R u32 Z1582 32),Z5221,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨Z2313,Z5826,Z2313,Z2313⟩,⟨Z3080,Z6686,Z3080,Z3080⟩⟩,⟨⟨Z1036,Z4752,(R Z7538 u18 18),Z1036⟩,⟨Z1812,Z5383,Z1812,Z1812⟩,⟨(R u112 Z2436 112),(R (R Z6032 u6 6) u70 70),(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨(R Z3235 u55 55),(R Z6850 u4 4),(R Z3235 u55 55),(R Z3235 u55 55)⟩⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3564,(R (R (R Z6992 u6 6) u34 34) u70 70),(R u65 Z237 65)⟩,⟨(R u96 Z1245 96),Z4935,Z7790,(R u96 Z1245 96)⟩,⟨Z2018,Z5582,Z2018,Z2018⟩,⟨(R u113 Z2724 113),(R Z6310 u34 34),(R u113 Z2724 113),(R u113 Z2724 113)⟩⟩,⟨⟨Z557,Z3810,Z7144,Z557⟩,⟨(R Z1489 u25 25),Z5137,(R Z1489 u25 25),(R Z1489 u25 25)⟩,⟨Z2209,Z5745,Z2209,Z2209⟩,⟨Z2959,(R Z6560 u34 34),Z2959,Z2959⟩⟩,⟨⟨Z774,Z4172,Z7429,Z774⟩,⟨(R u32 Z1631 32),Z5264,(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨Z2339,Z5855,Z2339,Z2339⟩,⟨Z3115,(R (R (R Z6726 u4 4) u6 6) u70 70),Z3115,Z3115⟩⟩,⟨⟨Z1082,Z4773,(R Z7588 u34 34),Z1082⟩,⟨Z1852,Z5414,Z1852,Z1852⟩,⟨(R u112 Z2473 112),(R (R Z6065 u6 6) u70 70),(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨(R u112 (R u96 Z3306 96) 112),(R (R Z6888 u6 6) u70 70),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩⟩,⟨⟨⟨Z335,Z3644,(R (R Z7010 u6 6) u70 70),Z335⟩,⟨Z1351,Z5032,Z1351,Z1351⟩,⟨(R u48 Z2050 48),Z5637,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2768,(R Z6368 u18 18),Z2768,Z2768⟩⟩,⟨⟨Z622,Z3855,(R Z7293 u18 18),Z622⟩,⟨Z1512,Z5155,Z1512,Z1512⟩,⟨Z2239,Z5772,Z2239,Z2239⟩,⟨Z2999,Z6596,Z2999,Z2999⟩⟩,⟨⟨Z936,Z4512,Z7481,Z936⟩,⟨(R u96 Z1650 96),Z5308,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u48 Z2361 48),Z5871,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨(R Z3156 u121 121),(R Z6790 u4 4),(R Z3156 u121 121),(R Z3156 u121 121)⟩⟩,⟨⟨Z1128,Z4820,Z7610,Z1128⟩,⟨(R (R Z1897 u5 5) u33 33),Z5446,(R (R Z1897 u5 5) u33 33),(R (R Z1897 u5 5) u33 33)⟩,⟨(R u113 Z2513 113),(R (R Z6092 u6 6) u70 70),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3392,(R (R Z6924 u6 6) u70 70),Z3392,Z3392⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),Z3460,(R (R (R (R Z6949 u6 6) u18 18) u34 34) u70 70),(R u65 Z116 65)⟩,⟨Z1186,Z4904,Z7657,Z1186⟩,⟨Z1951,Z5499,Z1951,Z1951⟩,⟨(R (R Z2651 u50 50) u51 51),Z6162,(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩⟩,⟨⟨Z385,Z3697,(R Z7058 u34 34),Z385⟩,⟨Z1404,Z5071,Z1404,Z1404⟩,⟨(R (R Z2134 u73 73) u121 121),Z5694,(R (R Z2134 u73 73) u121 121),(R (R Z2134 u73 73) u121 121)⟩,⟨(R u119 Z2827 119),Z6438,(R u119 Z2827 119),(R u119 Z2827 119)⟩⟩,⟨⟨(R u10 Z677 10),Z3879,(R Z7353 u34 34),(R u10 Z677 10)⟩,⟨(R u96 Z1561 96),Z5188,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u112 Z2281 112),Z5809,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨(R Z3049 u121 121),Z6646,(R Z3049 u121 121),(R Z3049 u121 121)⟩⟩,⟨⟨Z1017,Z4738,(R (R Z7522 u18 18) u34 34),Z1017⟩,⟨(R (R Z1786 u33 33) u51 51),Z5368,(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨(R u48 Z2408 48),(R Z5998 u4 4),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3193,(R Z6821 u4 4),Z3193,Z3193⟩⟩⟩,⟨⟨⟨Z184,Z3519,(R (R Z6968 u6 6) u70 70),Z184⟩,⟨(R u32 Z1216 32),Z4922,(R Z7745 u34 34),(R u32 Z1216 32)⟩,⟨Z1990,Z5541,Z1990,Z1990⟩,⟨(R u49 Z2687 49),Z6270,(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨Z518,Z3763,Z7111,Z518⟩,⟨(R u96 Z1450 96),Z5103,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R Z2188 u74 74),Z5723,(R Z2188 u74 74),(R Z2188 u74 74)⟩,⟨(R Z2864 u55 55),Z6486,(R Z2864 u55 55),(R Z2864 u55 55)⟩⟩,⟨⟨Z741,Z4080,(R Z7408 u18 18),Z741⟩,⟨(R u96 Z1602 96),Z5236,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨Z2319,Z5835,Z2319,Z2319⟩,⟨Z3094,Z6712,Z3094,Z3094⟩⟩,⟨⟨Z1042,Z4758,(R Z7543 u18 18),Z1042⟩,⟨Z1817,Z5394,Z1817,Z1817⟩,⟨(R u48 Z2457 48),(R (R Z6044 u6 6) u70 70),(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨(R u119 Z3251 119),(R Z6857 u4 4),(R u119 Z3251 119),(R u119 Z3251 119)⟩⟩⟩,⟨⟨⟨Z300,Z3591,(R (R (R Z6996 u6 6) u34 34) u70 70),Z300⟩,⟨(R (R u89 (R Z1302 u81 81) 89) u121 121),Z4948,Z7800,(R (R u89 (R Z1302 u81 81) 89) u121 121)⟩,⟨(R u119 Z2022 119),Z5597,(R u119 Z2022 119),(R u119 Z2022 119)⟩,⟨Z2736,Z6316,Z2736,Z2736⟩⟩,⟨⟨(R Z561 u73 73),Z3827,Z7149,(R Z561 u73 73)⟩,⟨(R u89 Z1499 89),Z5141,(R u89 Z1499 89),(R u89 Z1499 89)⟩,⟨Z2223,Z5749,Z2223,Z2223⟩,⟨(R (R Z2968 u50 50) u57 57),Z6570,(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4216,(R Z7444 u34 34),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u32 Z1636 32),Z5272,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨Z2343,Z5859,Z2343,Z2343⟩,⟨Z3125,(R (R Z6734 u4 4) u18 18),Z3125,Z3125⟩⟩,⟨⟨(R Z1093 u81 81),Z4778,(R Z7594 u34 34),(R Z1093 u81 81)⟩,⟨Z1857,Z5422,Z1857,Z1857⟩,⟨(R u112 Z2477 112),(R (R Z6072 u6 6) u70 70),(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3320,(R (R Z6893 u6 6) u70 70),Z3320,Z3320⟩⟩⟩,⟨⟨⟨Z342,Z3651,(R (R Z7015 u6 6) u70 70),Z342⟩,⟨Z1378,Z5053,Z1378,Z1378⟩,⟨(R u112 Z2065 112),Z5646,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2776,(R Z6384 u18 18),Z2776,Z2776⟩⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z3859,(R Z7311 u18 18),(R (R Z644 u5 5) u9 9)⟩,⟨(R u32 Z1522 32),Z5160,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u48 Z2243 48),Z5777,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3018,Z6601,Z3018,Z3018⟩⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z4600,(R (R Z7491 u18 18) u34 34),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨(R u96 Z1654 96),Z5318,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2375 112),Z5930,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3164,(R (R Z6794 u4 4) u18 18),Z3164,Z3164⟩⟩,⟨⟨(R Z1142 u70 70),Z4843,Z7616,(R Z1142 u70 70)⟩,⟨Z1906,Z5457,Z1906,Z1906⟩,⟨(R u113 Z2603 113),(R (R Z6100 u6 6) u70 70),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3397,(R (R Z6930 u6 6) u70 70),Z3397,Z3397⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z126 65),Z3467,(R (R (R Z6953 u6 6) u18 18) u70 70),(R u65 Z126 65)⟩,⟨Z1191,Z4909,Z7662,Z1191⟩,⟨Z1958,Z5503,Z1958,Z1958⟩,⟨Z2664,Z6236,Z2664,Z2664⟩⟩,⟨⟨(R Z403 u70 70),Z3704,Z7076,(R Z403 u70 70)⟩,⟨(R u32 Z1419 32),Z5078,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2164,Z5701,Z2164,Z2164⟩,⟨(R u119 Z2831 119),Z6448,(R u119 Z2831 119),(R u119 Z2831 119)⟩⟩,⟨⟨(R (R Z718 u70 70) u74 74),Z3883,Z7371,(R (R Z718 u70 70) u74 74)⟩,⟨(R u32 Z1574 32),Z5197,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨Z2295,Z5814,Z2295,Z2295⟩,⟨Z3055,Z6656,Z3055,Z3055⟩⟩,⟨⟨Z1022,Z4743,(R (R Z7528 u18 18) u34 34),Z1022⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z5372,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2428 112),(R Z6012 u4 4),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3206,(R Z6828 u4 4),Z3206,Z3206⟩⟩⟩,⟨⟨⟨(R Z188 u66 66),Z3525,(R (R Z6973 u6 6) u70 70),(R Z188 u66 66)⟩,⟨(R u96 Z1229 96),Z4927,(R Z7762 u34 34),(R u96 Z1229 96)⟩,⟨(R u119 Z2006 119),Z5557,(R u119 Z2006 119),(R u119 Z2006 119)⟩,⟨(R u49 Z2700 49),Z6286,(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z3769,(R Z7128 u34 34),(R (R Z536 u3 3) u9 9)⟩,⟨(R u96 Z1457 96),Z5114,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2197,Z5732,Z2197,Z2197⟩,⟨(R u119 Z2869 119),(R Z6533 u34 34),(R u119 Z2869 119),(R u119 Z2869 119)⟩⟩,⟨⟨Z748,Z4100,Z7415,Z748⟩,⟨(R u96 Z1606 96),Z5253,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨Z2329,Z5840,Z2329,Z2329⟩,⟨Z3103,(R (R (R (R Z6717 u4 4) u6 6) u18 18) u70 70),Z3103,Z3103⟩⟩,⟨⟨(R (R Z1065 u5 5) u17 17),Z4762,(R Z7551 u18 18),(R (R Z1065 u5 5) u17 17)⟩,⟨(R (R Z1840 u4 4) u34 34),Z5405,(R (R Z1840 u4 4) u34 34),(R (R Z1840 u4 4) u34 34)⟩,⟨(R u48 Z2462 48),(R (R Z6050 u6 6) u70 70),(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨(R u119 Z3257 119),(R Z6863 u4 4),(R u119 Z3257 119),(R u119 Z3257 119)⟩⟩⟩,⟨⟨⟨Z320,Z3613,(R (R Z7001 u6 6) u70 70),Z320⟩,⟨Z1307,Z4996,Z7811,Z1307⟩,⟨(R u48 Z2035 48),Z5608,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z2754,Z6332,Z2754,Z2754⟩⟩,⟨⟨Z600,Z3831,Z7153,Z600⟩,⟨(R u89 Z1503 89),Z5145,(R u89 Z1503 89),(R u89 Z1503 89)⟩,⟨Z2228,Z5757,Z2228,Z2228⟩,⟨Z2985,Z6576,Z2985,Z2985⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4236,(R Z7450 u34 34),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u32 Z1642 32),Z5292,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨Z2347,Z5863,Z2347,Z2347⟩,⟨Z3134,(R Z6770 u4 4),Z3134,Z3134⟩⟩,⟨⟨Z1104,Z4791,Z7598,Z1104⟩,⟨Z1866,Z5429,Z1866,Z1866⟩,⟨(R u112 Z2481 112),(R (R Z6076 u6 6) u70 70),(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3331,(R (R Z6898 u6 6) u70 70),Z3331,Z3331⟩⟩⟩,⟨⟨⟨Z346,Z3660,(R (R Z7020 u6 6) u70 70),Z346⟩,⟨(R Z1383 u25 25),Z5059,(R Z1383 u25 25),(R Z1383 u25 25)⟩,⟨(R u112 Z2073 112),Z5668,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R Z2783 u114 114),Z6402,(R Z2783 u114 114),(R Z2783 u114 114)⟩⟩,⟨⟨Z652,Z3863,(R Z7315 u18 18),Z652⟩,⟨(R u32 Z1533 32),Z5167,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u48 Z2253 48),Z5781,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨(R (R Z3025 u51 51) u57 57),Z6608,(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨Z971,Z4684,(R Z7496 u18 18),Z971⟩,⟨(R u96 Z1658 96),Z5333,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2385 112),(R (R (R Z5956 u4 4) u6 6) u70 70),(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3168,(R (R Z6799 u4 4) u18 18),Z3168,Z3168⟩⟩,⟨⟨Z1148,Z4861,Z7624,Z1148⟩,⟨Z1917,Z5464,Z1917,Z1917⟩,⟨(R u119 (R u113 Z2613 113) 119),Z6118,(R u119 (R u113 Z2613 113) 119),(R u119 (R u113 Z2613 113) 119)⟩,⟨Z3428,(R (R Z6934 u6 6) u70 70),Z3428,Z3428⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z130 65),Z3503,(R (R (R Z6958 u6 6) u18 18) u70 70),(R u65 Z130 65)⟩,⟨Z1195,Z4913,Z7668,Z1195⟩,⟨(R Z1972 u70 70),Z5512,(R Z1972 u70 70),(R Z1972 u70 70)⟩,⟨Z2674,Z6244,Z2674,Z2674⟩⟩,⟨⟨(R u10 Z471 10),Z3724,(R Z7086 u18 18),(R u10 Z471 10)⟩,⟨(R u32 Z1426 32),Z5083,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2170,Z5705,Z2170,Z2170⟩,⟨(R u119 Z2835 119),Z6460,(R u119 Z2835 119),(R u119 Z2835 119)⟩⟩,⟨⟨(R (R Z723 u70 70) u74 74),Z3976,Z7376,(R (R Z723 u70 70) u74 74)⟩,⟨(R u32 Z1578 32),Z5208,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2305,Z5822,Z2305,Z2305⟩,⟨Z3074,Z6672,Z3074,Z3074⟩⟩,⟨⟨Z1028,Z4748,(R Z7532 u18 18),Z1028⟩,⟨Z1799,Z5377,Z1799,Z1799⟩,⟨(R u112 Z2432 112),(R Z6024 u4 4),(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3211,(R (R Z6845 u4 4) u34 34),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R Z193 u66 66),Z3533,(R (R Z6977 u6 6) u70 70),(R Z193 u66 66)⟩,⟨(R u96 Z1238 96),Z4931,Z7775,(R u96 Z1238 96)⟩,⟨(R u119 Z2013 119),Z5577,(R u119 Z2013 119),(R u119 Z2013 119)⟩,⟨(R u113 Z2714 113),(R Z6293 u18 18),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z547,Z3793,Z7138,Z547⟩,⟨Z1480,Z5126,Z1480,Z1480⟩,⟨Z2204,Z5741,Z2204,Z2204⟩,⟨(R u119 Z2876 119),(R Z6540 u34 34),(R u119 Z2876 119),(R u119 Z2876 119)⟩⟩,⟨⟨Z768,Z4152,Z7420,Z768⟩,⟨(R u32 Z1627 32),Z5260,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨Z2335,Z5849,Z2335,Z2335⟩,⟨Z3108,(R (R (R Z6722 u4 4) u6 6) u70 70),Z3108,Z3108⟩⟩,⟨⟨Z1071,Z4767,Z7571,Z1071⟩,⟨Z1846,Z5409,Z1846,Z1846⟩,⟨(R u48 Z2467 48),(R (R Z6056 u6 6) u70 70),(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R Z6876 u4 4),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩⟩,⟨⟨⟨Z329,Z3617,(R (R Z7006 u6 6) u70 70),Z329⟩,⟨(R u89 Z1338 89),Z5017,(R u89 Z1338 89),(R u89 Z1338 89)⟩,⟨(R u48 Z2044 48),Z5620,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R Z2759 u50 50),(R Z6356 u18 18),(R Z2759 u50 50),(R Z2759 u50 50)⟩⟩,⟨⟨Z616,Z3847,Z7162,Z616⟩,⟨Z1508,Z5150,Z1508,Z1508⟩,⟨Z2235,Z5762,Z2235,Z2235⟩,⟨(R (R Z2994 u114 114) u121 121),Z6581,(R (R Z2994 u114 114) u121 121),(R (R Z2994 u114 114) u121 121)⟩⟩,⟨⟨(R (R Z931 u81 81) u114 114),Z4396,Z7455,(R (R Z931 u81 81) u114 114)⟩,⟨(R u96 Z1646 96),Z5303,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2351 48),Z5867,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3151,(R (R Z6779 u4 4) u18 18),Z3151,Z3151⟩⟩,⟨⟨(R (R Z1121 u6 6) u18 18),Z4796,Z7605,(R (R Z1121 u6 6) u18 18)⟩,⟨Z1873,Z5435,Z1873,Z1873⟩,⟨(R u112 Z2485 112),(R (R Z6084 u6 6) u70 70),(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3339,(R (R Z6919 u6 6) u70 70),Z3339,Z3339⟩⟩⟩,⟨⟨⟨Z350,Z3668,(R (R Z7026 u6 6) u70 70),Z350⟩,⟨Z1395,Z5063,Z1395,Z1395⟩,⟨Z2084,Z5679,Z2084,Z2084⟩,⟨(R u119 Z2816 119),Z6416,(R u119 Z2816 119),(R u119 Z2816 119)⟩⟩,⟨⟨Z659,Z3869,Z7323,Z659⟩,⟨(R u96 Z1547 96),Z5173,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u48 Z2260 48),Z5786,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3034,Z6620,Z3034,Z3034⟩⟩,⟨⟨(R Z985 u81 81),Z4720,(R Z7503 u18 18),(R Z985 u81 81)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5353,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u112 Z2389 112),(R Z5968 u4 4),(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3180,(R (R Z6808 u4 4) u34 34),Z3180,Z3180⟩⟩,⟨⟨(R Z1172 u55 55),Z4883,Z7631,(R Z1172 u55 55)⟩,⟨Z1922,Z5481,Z1922,Z1922⟩,⟨(R u113 Z2617 113),Z6136,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3434,(R (R Z6939 u6 6) u70 70),Z3434,Z3434⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z30 65),Z3446,(R (R Z6945 u6 6) u70 70),(R u65 Z30 65)⟩,⟨(R u119 Z1181 119),Z4899,Z7653,(R u119 Z1181 119)⟩,⟨(R Z1945 u34 34),Z5496,(R Z1945 u34 34),(R Z1945 u34 34)⟩,⟨Z2648,Z6148,Z2648,Z2648⟩⟩,⟨⟨(R Z377 u6 6),Z3680,(R (R Z7035 u6 6) u70 70),(R Z377 u6 6)⟩,⟨(R u89 Z1401 89),Z5068,(R u89 Z1401 89),(R u89 Z1401 89)⟩,⟨Z2110,Z5685,Z2110,Z2110⟩,⟨(R u119 Z2821 119),Z6426,(R u119 Z2821 119),(R u119 Z2821 119)⟩⟩,⟨⟨(R Z667 u73 73),Z3876,Z7335,(R Z667 u73 73)⟩,⟨(R u96 Z1558 96),Z5184,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u112 Z2275 112),Z5801,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨(R Z3046 u121 121),Z6632,(R Z3046 u121 121),(R Z3046 u121 121)⟩⟩,⟨⟨(R (R Z1010 u4 4) u18 18),Z4735,(R Z7509 u18 18),(R (R Z1010 u4 4) u18 18)⟩,⟨(R (R Z1763 u66 66) u114 114),Z5362,(R (R Z1763 u66 66) u114 114),(R (R Z1763 u66 66) u114 114)⟩,⟨(R u48 Z2405 48),(R (R Z5992 u4 4) u34 34),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3190,(R Z6816 u4 4),Z3190,Z3190⟩⟩⟩,⟨⟨⟨Z175,Z3512,(R (R Z6964 u6 6) u70 70),Z175⟩,⟨(R u32 Z1210 32),Z4919,(R Z7741 u34 34),(R u32 Z1210 32)⟩,⟨Z1977,Z5537,Z1977,Z1977⟩,⟨(R Z2680 u114 114),Z6262,(R Z2680 u114 114),(R Z2680 u114 114)⟩⟩,⟨⟨(R u10 Z478 10),Z3760,(R Z7092 u18 18),(R u10 Z478 10)⟩,⟨(R u96 Z1444 96),Z5097,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R Z2185 u74 74),Z5713,(R Z2185 u74 74),(R Z2185 u74 74)⟩,⟨Z2840,Z6474,Z2840,Z2840⟩⟩,⟨⟨Z738,Z4056,(R Z7404 u18 18),Z738⟩,⟨(R u96 Z1599 96),Z5224,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨Z2314,Z5827,Z2314,Z2314⟩,⟨Z3082,Z6688,Z3082,Z3082⟩⟩,⟨⟨Z1037,Z4753,(R Z7539 u18 18),Z1037⟩,⟨Z1813,Z5388,Z1813,Z1813⟩,⟨(R u112 Z2437 112),(R (R Z6038 u6 6) u70 70),(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨(R Z3236 u55 55),(R Z6853 u4 4),(R Z3236 u55 55),(R Z3236 u55 55)⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3572,(R (R (R Z6993 u6 6) u34 34) u70 70),(R u65 Z238 65)⟩,⟨(R u96 Z1247 96),Z4936,Z7795,(R u96 Z1247 96)⟩,⟨(R u119 Z2019 119),Z5583,(R u119 Z2019 119),(R u119 Z2019 119)⟩,⟨(R u113 Z2725 113),(R Z6312 u34 34),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z558,Z3813,Z7145,Z558⟩,⟨Z1490,Z5138,Z1490,Z1490⟩,⟨Z2211,Z5746,Z2211,Z2211⟩,⟨Z2962,(R Z6564 u34 34),Z2962,Z2962⟩⟩,⟨⟨Z775,Z4188,Z7431,Z775⟩,⟨(R u32 Z1632 32),Z5265,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨Z2340,Z5856,Z2340,Z2340⟩,⟨Z3119,(R (R (R Z6728 u4 4) u6 6) u70 70),Z3119,Z3119⟩⟩,⟨⟨(R Z1089 u81 81),Z4775,(R Z7589 u34 34),(R Z1089 u81 81)⟩,⟨Z1853,Z5416,Z1853,Z1853⟩,⟨(R u112 Z2474 112),(R (R Z6066 u6 6) u70 70),(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨(R u112 (R u96 Z3309 96) 112),(R (R Z6889 u6 6) u70 70),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩⟩,⟨⟨⟨Z336,Z3645,(R (R Z7011 u6 6) u70 70),Z336⟩,⟨(R Z1359 u74 74),Z5038,(R Z1359 u74 74),(R Z1359 u74 74)⟩,⟨(R u112 Z2058 112),Z5642,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2769,(R Z6372 u18 18),Z2769,Z2769⟩⟩,⟨⟨Z628,Z3856,Z7294,Z628⟩,⟨Z1516,Z5157,Z1516,Z1516⟩,⟨Z2240,Z5774,Z2240,Z2240⟩,⟨Z3005,Z6597,Z3005,Z3005⟩⟩,⟨⟨Z941,Z4536,Z7482,Z941⟩,⟨(R u96 Z1651 96),Z5309,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u48 Z2362 48),Z5872,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨(R Z3157 u121 121),(R Z6791 u4 4),(R Z3157 u121 121),(R Z3157 u121 121)⟩⟩,⟨⟨Z1130,Z4829,Z7611,Z1130⟩,⟨Z1899,Z5448,Z1899,Z1899⟩,⟨(R u113 Z2516 113),(R (R Z6094 u6 6) u70 70),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3393,(R (R Z6925 u6 6) u70 70),Z3393,Z3393⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z3462,(R (R (R Z6950 u6 6) u18 18) u70 70),(R u65 Z117 65)⟩,⟨(R u119 Z1187 119),Z4905,Z7658,(R u119 Z1187 119)⟩,⟨Z1953,Z5500,Z1953,Z1953⟩,⟨(R (R Z2652 u50 50) u51 51),Z6164,(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩⟩,⟨⟨Z386,Z3699,(R Z7068 u18 18),Z386⟩,⟨Z1405,Z5072,Z1405,Z1405⟩,⟨(R (R Z2135 u73 73) u121 121),Z5695,(R (R Z2135 u73 73) u121 121),(R (R Z2135 u73 73) u121 121)⟩,⟨(R u119 Z2828 119),Z6440,(R u119 Z2828 119),(R u119 Z2828 119)⟩⟩,⟨⟨(R u10 Z678 10),Z3880,(R Z7354 u34 34),(R u10 Z678 10)⟩,⟨Z1570,Z5189,Z1570,Z1570⟩,⟨(R u112 Z2285 112),Z5811,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨(R Z3051 u121 121),Z6648,(R Z3051 u121 121),(R Z3051 u121 121)⟩⟩,⟨⟨Z1018,Z4740,(R (R Z7523 u18 18) u34 34),Z1018⟩,⟨(R (R Z1787 u3 3) u33 33),Z5369,(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,⟨(R u48 Z2409 48),(R Z6000 u4 4),(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3201,(R Z6822 u4 4),Z3201,Z3201⟩⟩⟩,⟨⟨⟨Z185,Z3521,(R (R Z6969 u6 6) u70 70),Z185⟩,⟨(R u32 Z1218 32),Z4923,(R Z7746 u34 34),(R u32 Z1218 32)⟩,⟨Z1992,Z5547,Z1992,Z1992⟩,⟨(R u49 Z2688 49),Z6272,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z519,Z3764,Z7113,Z519⟩,⟨(R u96 Z1451 96),Z5104,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2189,Z5725,Z2189,Z2189⟩,⟨(R Z2865 u55 55),Z6488,(R Z2865 u55 55),(R Z2865 u55 55)⟩⟩,⟨⟨Z742,Z4084,(R Z7410 u18 18),Z742⟩,⟨(R u96 Z1603 96),Z5242,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨Z2326,Z5836,Z2326,Z2326⟩,⟨Z3099,(R (R (R Z6713 u4 4) u6 6) u70 70),Z3099,Z3099⟩⟩,⟨⟨Z1044,Z4759,(R Z7544 u18 18),Z1044⟩,⟨Z1818,Z5395,Z1818,Z1818⟩,⟨(R u48 Z2458 48),(R (R (R Z6045 u6 6) u18 18) u70 70),(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨(R u119 Z3252 119),(R Z6858 u4 4),(R u119 Z3252 119),(R u119 Z3252 119)⟩⟩⟩,⟨⟨⟨Z308,Z3594,(R (R (R Z6998 u6 6) u34 34) u70 70),Z308⟩,⟨(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),Z4960,Z7801,(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121)⟩,⟨(R u119 Z2023 119),Z5600,(R u119 Z2023 119),(R u119 Z2023 119)⟩,⟨Z2748,Z6320,Z2748,Z2748⟩⟩,⟨⟨(R Z562 u73 73),Z3828,Z7150,(R Z562 u73 73)⟩,⟨Z1500,Z5142,Z1500,Z1500⟩,⟨Z2224,Z5750,Z2224,Z2224⟩,⟨(R (R Z2970 u50 50) u57 57),Z6572,(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4220,(R Z7445 u34 34),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u32 Z1637 32),Z5274,(R u32 Z1637 32),(R u32 Z1637 32)⟩,⟨Z2344,Z5860,Z2344,Z2344⟩,⟨(R Z3130 u57 57),(R Z6740 u4 4),(R Z3130 u57 57),(R Z3130 u57 57)⟩⟩,⟨⟨(R Z1094 u81 81),Z4779,(R Z7595 u34 34),(R Z1094 u81 81)⟩,⟨Z1859,Z5423,Z1859,Z1859⟩,⟨(R u112 Z2478 112),(R (R Z6073 u6 6) u70 70),(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3322,(R (R Z6894 u6 6) u70 70),Z3322,Z3322⟩⟩⟩,⟨⟨⟨Z343,Z3654,(R (R Z7016 u6 6) u70 70),Z343⟩,⟨Z1380,Z5056,Z1380,Z1380⟩,⟨(R u112 Z2067 112),Z5649,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z2780,(R Z6389 u18 18),Z2780,Z2780⟩⟩,⟨⟨Z646,Z3860,(R Z7312 u18 18),Z646⟩,⟨(R u32 Z1523 32),Z5163,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u48 Z2247 48),Z5778,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨(R (R Z3020 u51 51) u57 57),Z6602,(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z4620,(R Z7492 u18 18),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨(R u96 Z1655 96),Z5319,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2376 112),Z5943,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3165,(R (R (R Z6796 u4 4) u18 18) u34 34),Z3165,Z3165⟩⟩,⟨⟨Z1143,Z4846,Z7617,Z1143⟩,⟨Z1907,Z5459,Z1907,Z1907⟩,⟨(R u113 Z2604 113),Z6106,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3399,(R (R Z6931 u6 6) u70 70),Z3399,Z3399⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z127 65),Z3498,(R (R (R Z6954 u6 6) u18 18) u70 70),(R u65 Z127 65)⟩,⟨(R u119 Z1192 119),Z4910,Z7664,(R u119 Z1192 119)⟩,⟨Z1962,Z5505,Z1962,Z1962⟩,⟨Z2671,(R Z6238 u18 18),Z2671,Z2671⟩⟩,⟨⟨Z404,Z3706,Z7080,Z404⟩,⟨(R u32 Z1420 32),Z5080,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2165,Z5702,Z2165,Z2165⟩,⟨(R u119 Z2832 119),(R Z6454 u34 34),(R u119 Z2832 119),(R u119 Z2832 119)⟩⟩,⟨⟨(R (R Z719 u70 70) u74 74),Z3884,Z7372,(R (R Z719 u70 70) u74 74)⟩,⟨(R u32 Z1575 32),Z5202,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2300,Z5815,Z2300,Z2300⟩,⟨Z3060,Z6664,Z3060,Z3060⟩⟩,⟨⟨Z1023,Z4744,(R (R Z7529 u18 18) u34 34),Z1023⟩,⟨Z1796,Z5373,Z1796,Z1796⟩,⟨(R u112 Z2429 112),(R Z6018 u4 4),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3207,(R (R Z6839 u4 4) u34 34),Z3207,Z3207⟩⟩⟩,⟨⟨⟨(R Z189 u66 66),Z3528,(R (R Z6974 u6 6) u70 70),(R Z189 u66 66)⟩,⟨(R u96 Z1232 96),Z4928,Z7769,(R u96 Z1232 96)⟩,⟨Z2007,Z5573,Z2007,Z2007⟩,⟨(R u119 (R u113 Z2708 113) 119),Z6288,(R u119 (R u113 Z2708 113) 119),(R u119 (R u113 Z2708 113) 119)⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z3771,(R Z7129 u34 34),(R (R Z538 u3 3) u9 9)⟩,⟨(R u96 Z1458 96),Z5116,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2201,Z5733,Z2201,Z2201⟩,⟨(R u119 Z2870 119),(R Z6534 u34 34),(R u119 Z2870 119),(R u119 Z2870 119)⟩⟩,⟨⟨Z749,Z4120,Z7416,Z749⟩,⟨(R u96 Z1607 96),Z5255,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨Z2332,Z5845,Z2332,Z2332⟩,⟨Z3104,(R (R (R Z6718 u4 4) u6 6) u70 70),Z3104,Z3104⟩⟩,⟨⟨(R (R Z1067 u5 5) u17 17),Z4763,(R Z7560 u18 18),(R (R Z1067 u5 5) u17 17)⟩,⟨(R Z1843 u4 4),Z5406,(R Z1843 u4 4),(R Z1843 u4 4)⟩,⟨(R u48 Z2464 48),(R (R Z6052 u6 6) u70 70),(R u48 Z2464 48),(R u48 Z2464 48)⟩,⟨Z3260,(R Z6866 u4 4),Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R (R Z321 u3 3) u5 5),Z3614,(R (R Z7002 u6 6) u70 70),(R (R Z321 u3 3) u5 5)⟩,⟨(R (R Z1329 u18 18) u25 25),Z5001,Z7816,(R (R Z1329 u18 18) u25 25)⟩,⟨(R u48 Z2038 48),Z5617,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R Z2755 u50 50),Z6344,(R Z2755 u50 50),(R Z2755 u50 50)⟩⟩,⟨⟨(R Z612 u74 74),Z3832,Z7155,(R Z612 u74 74)⟩,⟨(R u89 Z1504 89),Z5146,(R u89 Z1504 89),(R u89 Z1504 89)⟩,⟨Z2229,Z5758,Z2229,Z2229⟩,⟨Z2988,Z6577,Z2988,Z2988⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4252,(R Z7452 u34 34),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u96 Z1643 96),Z5293,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2348,Z5864,Z2348,Z2348⟩,⟨Z3141,(R Z6772 u4 4),Z3141,Z3141⟩⟩,⟨⟨(R (R Z1116 u6 6) u18 18),Z4792,Z7600,(R (R Z1116 u6 6) u18 18)⟩,⟨Z1869,Z5430,Z1869,Z1869⟩,⟨(R u112 Z2482 112),(R (R Z6077 u6 6) u70 70),(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3333,(R (R Z6899 u6 6) u70 70),Z3333,Z3333⟩⟩⟩,⟨⟨⟨Z347,Z3663,(R (R Z7021 u6 6) u70 70),Z347⟩,⟨(R u89 Z1388 89),Z5060,(R u89 Z1388 89),(R u89 Z1388 89)⟩,⟨(R u112 Z2074 112),Z5669,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R Z2785 u114 114),Z6404,(R Z2785 u114 114),(R Z2785 u114 114)⟩⟩,⟨⟨Z653,Z3864,(R Z7317 u18 18),Z653⟩,⟨(R u32 Z1534 32),Z5168,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u48 Z2254 48),Z5782,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3030,Z6609,Z3030,Z3030⟩⟩,⟨⟨Z979,Z4692,(R Z7499 u18 18),Z979⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5335,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u112 Z2386 112),(R Z5958 u4 4),(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3175,(R (R Z6800 u4 4) u18 18),Z3175,Z3175⟩⟩,⟨⟨Z1149,Z4862,Z7625,Z1149⟩,⟨Z1918,Z5473,Z1918,Z1918⟩,⟨(R u119 (R u113 Z2614 113) 119),Z6120,(R u119 (R u113 Z2614 113) 119),(R u119 (R u113 Z2614 113) 119)⟩,⟨Z3430,(R (R (R Z6936 u6 6) u34 34) u70 70),Z3430,Z3430⟩⟩⟩⟩,⟨⟨⟨⟨Z139,Z3505,(R (R Z6959 u6 6) u70 70),Z139⟩,⟨Z1201,Z4915,Z7672,Z1201⟩,⟨(R Z1973 u70 70),Z5516,(R Z1973 u70 70),(R Z1973 u70 70)⟩,⟨(R Z2675 u114 114),Z6246,(R Z2675 u114 114),(R Z2675 u114 114)⟩⟩,⟨⟨(R u10 Z472 10),Z3735,(R Z7087 u18 18),(R u10 Z472 10)⟩,⟨(R u32 Z1430 32),Z5086,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2176,Z5706,Z2176,Z2176⟩,⟨(R u119 Z2836 119),Z6462,(R u119 Z2836 119),(R u119 Z2836 119)⟩⟩,⟨⟨Z724,Z3980,Z7391,Z724⟩,⟨(R u32 Z1579 32),Z5211,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨Z2306,Z5823,Z2306,Z2306⟩,⟨Z3075,Z6680,Z3075,Z3075⟩⟩,⟨⟨Z1029,Z4749,(R Z7533 u18 18),Z1029⟩,⟨Z1800,Z5378,Z1800,Z1800⟩,⟨(R u112 Z2433 112),(R Z6026 u4 4),(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3224,(R (R Z6846 u4 4) u34 34),Z3224,Z3224⟩⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3534,(R (R Z6979 u6 6) u70 70),(R u65 Z231 65)⟩,⟨(R u96 Z1241 96),Z4932,Z7781,(R u96 Z1241 96)⟩,⟨Z2014,Z5579,Z2014,Z2014⟩,⟨(R u119 (R u113 Z2718 113) 119),(R Z6296 u18 18),(R u119 (R u113 Z2718 113) 119),(R u119 (R u113 Z2718 113) 119)⟩⟩,⟨⟨Z548,Z3794,Z7139,Z548⟩,⟨Z1482,Z5127,Z1482,Z1482⟩,⟨Z2205,Z5742,Z2205,Z2205⟩,⟨Z2892,(R Z6544 u34 34),Z2892,Z2892⟩⟩,⟨⟨Z771,Z4156,Z7421,Z771⟩,⟨(R u32 Z1628 32),Z5261,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨Z2336,Z5852,Z2336,Z2336⟩,⟨Z3109,(R (R (R Z6723 u4 4) u6 6) u70 70),Z3109,Z3109⟩⟩,⟨⟨Z1076,Z4769,Z7573,Z1076⟩,⟨Z1847,Z5410,Z1847,Z1847⟩,⟨(R u48 Z2469 48),(R (R (R Z6061 u6 6) u34 34) u70 70),(R u48 Z2469 48),(R u48 Z2469 48)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R Z6883 u4 4),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩⟩,⟨⟨⟨Z330,Z3618,(R (R Z7007 u6 6) u70 70),Z330⟩,⟨(R u89 Z1340 89),Z5019,(R u89 Z1340 89),(R u89 Z1340 89)⟩,⟨(R u48 Z2045 48),Z5624,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2762,(R (R Z6361 u18 18) u34 34),Z2762,Z2762⟩⟩,⟨⟨(R Z617 u74 74),Z3848,Z7165,(R Z617 u74 74)⟩,⟨(R u89 Z1509 89),Z5151,(R u89 Z1509 89),(R u89 Z1509 89)⟩,⟨Z2236,Z5764,Z2236,Z2236⟩,⟨(R (R Z2996 u114 114) u121 121),Z6582,(R (R Z2996 u114 114) u121 121),(R (R Z2996 u114 114) u121 121)⟩⟩,⟨⟨(R (R (R Z932 u66 66) u81 81) u114 114),Z4408,Z7460,(R (R (R Z932 u66 66) u81 81) u114 114)⟩,⟨(R u96 Z1647 96),Z5304,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2352 48),Z5868,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨(R Z3152 u121 121),(R Z6780 u4 4),(R Z3152 u121 121),(R Z3152 u121 121)⟩⟩,⟨⟨Z1122,Z4797,Z7606,Z1122⟩,⟨(R (R Z1893 u5 5) u33 33),Z5438,(R (R Z1893 u5 5) u33 33),(R (R Z1893 u5 5) u33 33)⟩,⟨(R u112 Z2487 112),(R (R Z6089 u6 6) u70 70),(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3341,(R (R Z6920 u6 6) u70 70),Z3341,Z3341⟩⟩⟩,⟨⟨⟨Z351,Z3670,(R (R Z7028 u6 6) u70 70),Z351⟩,⟨(R u89 Z1397 89),Z5064,(R u89 Z1397 89),(R u89 Z1397 89)⟩,⟨(R (R Z2105 u9 9) u33 33),Z5681,(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨(R u119 Z2817 119),Z6418,(R u119 Z2817 119),(R u119 Z2817 119)⟩⟩,⟨⟨Z660,Z3870,Z7325,Z660⟩,⟨(R u96 Z1548 96),Z5176,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u48 Z2261 48),Z5787,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3035,Z6624,Z3035,Z3035⟩⟩,⟨⟨(R Z986 u81 81),Z4724,(R Z7504 u18 18),(R Z986 u81 81)⟩,⟨Z1749,Z5355,Z1749,Z1749⟩,⟨(R u112 Z2390 112),(R (R Z5976 u4 4) u18 18),(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3181,(R Z6809 u4 4),Z3181,Z3181⟩⟩,⟨⟨(R Z1173 u55 55),Z4885,Z7632,(R Z1173 u55 55)⟩,⟨Z1923,Z5482,Z1923,Z1923⟩,⟨Z2628,Z6138,Z2628,Z2628⟩,⟨Z3436,(R (R Z6940 u6 6) u70 70),Z3436,Z3436⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u73 73) u81 81),Z3447,(R (R (R Z6946 u6 6) u18 18) u70 70),(R (R (R (R u65 Z34 65) u66 66) u73 73) u81 81)⟩,⟨(R u119 Z1184 119),Z4900,Z7654,(R u119 Z1184 119)⟩,⟨(R Z1948 u6 6),Z5497,(R Z1948 u6 6),(R Z1948 u6 6)⟩,⟨(R (R Z2649 u50 50) u51 51),Z6149,(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩⟩,⟨⟨(R Z378 u4 4),Z3683,(R (R Z7036 u6 6) u70 70),(R Z378 u4 4)⟩,⟨(R u89 Z1402 89),Z5069,(R u89 Z1402 89),(R u89 Z1402 89)⟩,⟨(R Z2130 u121 121),Z5692,(R Z2130 u121 121),(R Z2130 u121 121)⟩,⟨(R u119 Z2822 119),Z6428,(R u119 Z2822 119),(R u119 Z2822 119)⟩⟩,⟨⟨(R Z669 u73 73),Z3877,Z7340,(R Z669 u73 73)⟩,⟨(R u96 Z1559 96),Z5185,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u112 Z2279 112),Z5803,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨(R Z3047 u121 121),Z6636,(R Z3047 u121 121),(R Z3047 u121 121)⟩⟩,⟨⟨(R (R Z1015 u4 4) u18 18),Z4736,(R Z7510 u18 18),(R (R Z1015 u4 4) u18 18)⟩,⟨Z1765,Z5363,Z1765,Z1765⟩,⟨(R u48 Z2406 48),(R Z5994 u4 4),(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3191,(R Z6817 u4 4),Z3191,Z3191⟩⟩⟩,⟨⟨⟨Z176,Z3514,(R (R Z6965 u6 6) u70 70),Z176⟩,⟨(R u32 Z1212 32),Z4920,(R Z7742 u34 34),(R u32 Z1212 32)⟩,⟨Z1978,Z5538,Z1978,Z1978⟩,⟨Z2681,Z6266,Z2681,Z2681⟩⟩,⟨⟨(R u10 (R u2 Z479 2) 10),Z3761,(R Z7093 u18 18),(R u10 (R u2 Z479 2) 10)⟩,⟨(R u96 Z1445 96),Z5100,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R Z2186 u74 74),Z5714,(R Z2186 u74 74),(R Z2186 u74 74)⟩,⟨(R Z2861 u55 55),Z6476,(R Z2861 u55 55),(R Z2861 u55 55)⟩⟩,⟨⟨Z739,Z4064,(R Z7405 u18 18),Z739⟩,⟨(R u96 Z1600 96),Z5229,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨Z2315,Z5832,Z2315,Z2315⟩,⟨Z3086,Z6704,Z3086,Z3086⟩⟩,⟨⟨Z1040,Z4754,(R Z7540 u18 18),Z1040⟩,⟨Z1814,Z5389,Z1814,Z1814⟩,⟨Z2453,(R (R Z6040 u6 6) u70 70),Z2453,Z2453⟩,⟨(R u119 Z3248 119),(R Z6854 u4 4),(R u119 Z3248 119),(R u119 Z3248 119)⟩⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3575,(R (R (R Z6994 u6 6) u34 34) u70 70),(R u65 Z239 65)⟩,⟨(R u89 Z1281 89),Z4940,Z7797,(R u89 Z1281 89)⟩,⟨(R u119 Z2020 119),Z5585,(R u119 Z2020 119),(R u119 Z2020 119)⟩,⟨(R u113 Z2726 113),Z6313,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R Z559 u73 73),Z3823,Z7146,(R Z559 u73 73)⟩,⟨(R u89 Z1497 89),Z5139,(R u89 Z1497 89),(R u89 Z1497 89)⟩,⟨Z2212,Z5747,Z2212,Z2212⟩,⟨Z2965,(R Z6568 u34 34),Z2965,Z2965⟩⟩,⟨⟨Z777,Z4196,Z7432,Z777⟩,⟨(R u32 Z1633 32),Z5266,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨Z2341,Z5857,Z2341,Z2341⟩,⟨Z3120,(R (R (R Z6729 u4 4) u6 6) u70 70),Z3120,Z3120⟩⟩,⟨⟨(R Z1090 u81 81),Z4776,(R Z7590 u34 34),(R Z1090 u81 81)⟩,⟨Z1854,Z5417,Z1854,Z1854⟩,⟨(R u112 Z2475 112),(R (R Z6068 u6 6) u70 70),(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨(R u112 (R u96 Z3310 96) 112),(R (R (R Z6891 u6 6) u34 34) u70 70),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩⟩,⟨⟨⟨Z340,Z3647,(R (R Z7013 u6 6) u70 70),Z340⟩,⟨Z1360,Z5043,Z1360,Z1360⟩,⟨(R u112 Z2061 112),Z5643,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2774,(R Z6376 u18 18),Z2774,Z2774⟩⟩,⟨⟨Z634,Z3857,(R Z7308 u18 18),Z634⟩,⟨(R u32 Z1520 32),Z5158,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2241,Z5775,Z2241,Z2241⟩,⟨Z3006,Z6598,Z3006,Z3006⟩⟩,⟨⟨(R (R Z958 u17 17) u51 51),Z4568,Z7488,(R (R Z958 u17 17) u51 51)⟩,⟨(R u96 Z1652 96),Z5312,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u48 Z2363 48),Z5883,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3158,(R Z6792 u4 4),Z3158,Z3158⟩⟩,⟨⟨Z1134,Z4833,Z7612,Z1134⟩,⟨Z1901,Z5453,Z1901,Z1901⟩,⟨(R (R (R u113 (R Z2521 u81 81) 113) u114 114) u121 121),(R (R Z6096 u6 6) u70 70),(R (R (R u113 (R Z2521 u81 81) 113) u114 114) u121 121),(R (R (R u113 (R Z2521 u81 81) 113) u114 114) u121 121)⟩,⟨Z3394,(R (R Z6926 u6 6) u70 70),Z3394,Z3394⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z3464,(R (R (R Z6951 u6 6) u18 18) u70 70),(R u65 Z118 65)⟩,⟨(R u119 Z1189 119),Z4906,Z7659,(R u119 Z1189 119)⟩,⟨Z1955,Z5501,Z1955,Z1955⟩,⟨Z2659,Z6165,Z2659,Z2659⟩⟩,⟨⟨(R Z400 u70 70),Z3701,(R Z7072 u34 34),(R Z400 u70 70)⟩,⟨Z1411,Z5073,Z1411,Z1411⟩,⟨Z2136,Z5696,Z2136,Z2136⟩,⟨(R u119 Z2829 119),Z6442,(R u119 Z2829 119),(R u119 Z2829 119)⟩⟩,⟨⟨(R u10 Z690 10),Z3881,(R Z7360 u34 34),(R u10 Z690 10)⟩,⟨Z1572,Z5192,Z1572,Z1572⟩,⟨(R u112 Z2286 112),Z5812,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3052,Z6649,Z3052,Z3052⟩⟩,⟨⟨Z1019,Z4741,(R (R Z7524 u18 18) u34 34),Z1019⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z5370,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R u48 Z2410 48),(R Z6002 u4 4),(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3202,(R Z6824 u4 4),Z3202,Z3202⟩⟩⟩,⟨⟨⟨Z186,Z3522,(R (R Z6970 u6 6) u70 70),Z186⟩,⟨(R u32 Z1219 32),Z4924,(R Z7747 u34 34),(R u32 Z1219 32)⟩,⟨(R Z1998 u55 55),Z5548,(R Z1998 u55 55),(R Z1998 u55 55)⟩,⟨(R u49 Z2698 49),Z6274,(R u49 Z2698 49),(R u49 Z2698 49)⟩⟩,⟨⟨Z522,Z3765,Z7115,Z522⟩,⟨(R u96 Z1452 96),Z5106,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2192,Z5726,Z2192,Z2192⟩,⟨Z2866,Z6490,Z2866,Z2866⟩⟩,⟨⟨Z746,Z4088,(R Z7413 u34 34),Z746⟩,⟨(R u96 Z1604 96),Z5247,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨Z2327,Z5837,Z2327,Z2327⟩,⟨Z3100,(R (R (R Z6715 u4 4) u6 6) u70 70),Z3100,Z3100⟩⟩,⟨⟨(R (R Z1063 u5 5) u17 17),Z4760,(R Z7545 u18 18),(R (R Z1063 u5 5) u17 17)⟩,⟨Z1824,Z5401,Z1824,Z1824⟩,⟨(R u48 Z2460 48),(R (R (R Z6046 u6 6) u18 18) u70 70),(R u48 Z2460 48),(R u48 Z2460 48)⟩,⟨(R u119 Z3254 119),(R Z6860 u4 4),(R u119 Z3254 119),(R u119 Z3254 119)⟩⟩⟩,⟨⟨⟨Z309,Z3595,(R (R (R Z6999 u6 6) u34 34) u70 70),Z309⟩,⟨(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),Z4969,Z7802,(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121)⟩,⟨Z2025,Z5603,Z2025,Z2025⟩,⟨Z2749,Z6324,Z2749,Z2749⟩⟩,⟨⟨(R Z564 u73 73),Z3829,Z7151,(R Z564 u73 73)⟩,⟨Z1501,Z5143,Z1501,Z1501⟩,⟨Z2226,Z5751,Z2226,Z2226⟩,⟨(R (R Z2971 u50 50) u57 57),Z6573,(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4228,(R Z7446 u34 34),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u32 Z1639 32),Z5280,(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨Z2345,Z5861,Z2345,Z2345⟩,⟨(R Z3131 u57 57),(R (R Z6765 u4 4) u18 18),(R Z3131 u57 57),(R Z3131 u57 57)⟩⟩,⟨⟨Z1095,Z4782,(R Z7596 u34 34),Z1095⟩,⟨Z1860,Z5426,Z1860,Z1860⟩,⟨(R u112 Z2479 112),(R (R Z6074 u6 6) u70 70),(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3326,(R (R Z6895 u6 6) u70 70),Z3326,Z3326⟩⟩⟩,⟨⟨⟨Z344,Z3656,(R (R Z7017 u6 6) u70 70),Z344⟩,⟨(R Z1381 u25 25),Z5057,(R Z1381 u25 25),(R Z1381 u25 25)⟩,⟨(R u112 Z2070 112),Z5652,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R Z2781 u114 114),(R Z6396 u18 18),(R Z2781 u114 114),(R Z2781 u114 114)⟩⟩,⟨⟨Z647,Z3861,(R Z7313 u18 18),Z647⟩,⟨(R u32 Z1531 32),Z5164,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u48 Z2248 48),Z5779,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R (R Z3021 u51 51) u57 57),Z6603,(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩⟩,⟨⟨Z967,Z4652,(R Z7493 u18 18),Z967⟩,⟨(R u96 Z1656 96),Z5322,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2377 112),Z5951,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3166,(R (R Z6797 u4 4) u18 18),Z3166,Z3166⟩⟩,⟨⟨(R Z1145 u70 70),Z4848,Z7618,(R Z1145 u70 70)⟩,⟨Z1911,Z5462,Z1911,Z1911⟩,⟨(R u113 Z2605 113),Z6108,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3424,(R (R (R Z6932 u6 6) u18 18) u70 70),Z3424,Z3424⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z128 65),Z3500,(R (R (R Z6956 u6 6) u18 18) u70 70),(R u65 Z128 65)⟩,⟨(R u119 Z1193 119),Z4911,Z7665,(R u119 Z1193 119)⟩,⟨Z1967,Z5507,Z1967,Z1967⟩,⟨Z2672,(R Z6240 u18 18),Z2672,Z2672⟩⟩,⟨⟨(R Z405 u70 70),Z3719,(R Z7083 u18 18),(R Z405 u70 70)⟩,⟨(R u32 Z1424 32),Z5081,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2167,Z5703,Z2167,Z2167⟩,⟨(R u119 Z2833 119),(R Z6456 u34 34),(R u119 Z2833 119),(R u119 Z2833 119)⟩⟩,⟨⟨(R Z720 u74 74),Z3885,Z7374,(R Z720 u74 74)⟩,⟨(R u32 Z1576 32),Z5203,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2302,Z5816,Z2302,Z2302⟩,⟨Z3061,Z6668,Z3061,Z3061⟩⟩,⟨⟨Z1025,Z4745,(R (R Z7530 u18 18) u34 34),Z1025⟩,⟨Z1797,Z5374,Z1797,Z1797⟩,⟨(R u112 Z2430 112),(R Z6020 u4 4),(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3208,(R (R Z6840 u4 4) u34 34),Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3530,(R (R Z6975 u6 6) u70 70),(R Z190 u66 66)⟩,⟨(R u96 Z1235 96),Z4929,Z7771,(R u96 Z1235 96)⟩,⟨(R u119 Z2009 119),Z5574,(R u119 Z2009 119),(R u119 Z2009 119)⟩,⟨(R u113 Z2712 113),Z6290,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z544,Z3773,(R Z7134 u34 34),Z544⟩,⟨Z1466,Z5119,Z1466,Z1466⟩,⟨Z2202,Z5738,Z2202,Z2202⟩,⟨(R u119 Z2872 119),(R Z6535 u34 34),(R u119 Z2872 119),(R u119 Z2872 119)⟩⟩,⟨⟨Z761,Z4124,Z7417,Z761⟩,⟨(R u96 Z1608 96),Z5258,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨Z2333,Z5846,Z2333,Z2333⟩,⟨Z3105,(R (R (R Z6719 u4 4) u6 6) u70 70),Z3105,Z3105⟩⟩,⟨⟨(R (R Z1068 u5 5) u17 17),Z4764,(R Z7566 u18 18),(R (R Z1068 u5 5) u17 17)⟩,⟨(R (R Z1844 u4 4) u34 34),Z5407,(R (R Z1844 u4 4) u34 34),(R (R Z1844 u4 4) u34 34)⟩,⟨(R u48 Z2465 48),(R (R Z6053 u6 6) u70 70),(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3264,(R Z6867 u4 4),Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R (R Z326 u3 3) u5 5),Z3615,(R (R Z7003 u6 6) u70 70),(R (R Z326 u3 3) u5 5)⟩,⟨(R u89 Z1335 89),Z5002,Z7817,(R u89 Z1335 89)⟩,⟨(R u48 Z2039 48),Z5618,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R Z2756 u50 50),Z6348,(R Z2756 u50 50),(R Z2756 u50 50)⟩⟩,⟨⟨(R Z613 u74 74),Z3842,Z7156,(R Z613 u74 74)⟩,⟨(R u89 Z1505 89),Z5147,(R u89 Z1505 89),(R u89 Z1505 89)⟩,⟨Z2230,Z5759,Z2230,Z2230⟩,⟨Z2991,Z6578,Z2991,Z2991⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4288,Z7453,(R u112 (R u96 Z823 96) 112)⟩,⟨(R u96 Z1644 96),Z5298,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2349 48),Z5865,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3145,(R Z6773 u4 4),Z3145,Z3145⟩⟩,⟨⟨(R Z1117 u18 18),Z4793,Z7602,(R Z1117 u18 18)⟩,⟨Z1870,Z5432,Z1870,Z1870⟩,⟨(R u112 Z2483 112),(R (R Z6080 u6 6) u70 70),(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3335,(R (R Z6900 u6 6) u70 70),Z3335,Z3335⟩⟩⟩,⟨⟨⟨Z348,Z3665,(R (R Z7022 u6 6) u70 70),Z348⟩,⟨(R u89 Z1389 89),Z5061,(R u89 Z1389 89),(R u89 Z1389 89)⟩,⟨(R u112 Z2076 112),Z5671,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R Z2786 u114 114),(R Z6412 u34 34),(R Z2786 u114 114),(R Z2786 u114 114)⟩⟩,⟨⟨Z654,Z3866,(R Z7318 u18 18),Z654⟩,⟨(R u32 Z1535 32),Z5171,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2255 48),Z5784,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3031,Z6612,Z3031,Z3031⟩⟩,⟨⟨(R Z983 u81 81),Z4712,(R Z7500 u18 18),(R Z983 u81 81)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5336,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u112 Z2387 112),(R Z5960 u4 4),(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3176,(R (R Z6804 u4 4) u18 18),Z3176,Z3176⟩⟩,⟨⟨Z1159,Z4865,Z7626,Z1159⟩,⟨Z1919,Z5478,Z1919,Z1919⟩,⟨(R u113 Z2615 113),Z6124,(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3432,(R (R Z6937 u6 6) u70 70),Z3432,Z3432⟩⟩⟩⟩,⟨⟨⟨⟨Z172,Z3506,(R (R (R Z6961 u6 6) u34 34) u70 70),Z172⟩,⟨(R u32 Z1203 32),Z4916,Z7681,(R u32 Z1203 32)⟩,⟨(R Z1974 u70 70),Z5520,(R Z1974 u70 70),(R Z1974 u70 70)⟩,⟨(R Z2676 u114 114),Z6248,(R Z2676 u114 114),(R Z2676 u114 114)⟩⟩,⟨⟨(R u10 (R u2 Z473 2) 10),Z3756,(R Z7088 u18 18),(R u10 (R u2 Z473 2) 10)⟩,⟨(R u32 Z1431 32),Z5089,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2179,Z5707,Z2179,Z2179⟩,⟨(R u119 Z2837 119),Z6464,(R u119 Z2837 119),(R u119 Z2837 119)⟩⟩,⟨⟨Z735,Z3984,(R (R Z7401 u18 18) u34 34),Z735⟩,⟨(R u32 Z1580 32),Z5216,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨Z2311,Z5824,Z2311,Z2311⟩,⟨Z3077,Z6681,Z3077,Z3077⟩⟩,⟨⟨Z1030,Z4750,(R Z7536 u18 18),Z1030⟩,⟨Z1801,Z5380,Z1801,Z1801⟩,⟨(R u112 Z2434 112),(R Z6028 u4 4),(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨(R Z3233 u55 55),(R Z6848 u4 4),(R Z3233 u55 55),(R Z3233 u55 55)⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3536,(R (R Z6980 u6 6) u70 70),(R u65 Z232 65)⟩,⟨(R u96 Z1242 96),Z4933,Z7782,(R u96 Z1242 96)⟩,⟨Z2016,Z5580,Z2016,Z2016⟩,⟨(R u119 (R u113 Z2719 113) 119),Z6300,(R u119 (R u113 Z2719 113) 119),(R u119 (R u113 Z2719 113) 119)⟩⟩,⟨⟨Z555,Z3797,Z7142,Z555⟩,⟨Z1486,Z5132,Z1486,Z1486⟩,⟨Z2206,Z5743,Z2206,Z2206⟩,⟨Z2946,(R Z6548 u34 34),Z2946,Z2946⟩⟩,⟨⟨Z772,Z4160,Z7422,Z772⟩,⟨(R u32 Z1629 32),Z5262,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨Z2337,Z5853,Z2337,Z2337⟩,⟨Z3113,(R (R (R Z6724 u4 4) u6 6) u70 70),Z3113,Z3113⟩⟩,⟨⟨Z1077,Z4770,Z7576,Z1077⟩,⟨Z1848,Z5411,Z1848,Z1848⟩,⟨(R u48 Z2471 48),(R (R (R Z6062 u6 6) u34 34) u70 70),(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R (R Z6885 u6 6) u70 70),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩⟩,⟨⟨⟨Z333,Z3619,(R (R Z7008 u6 6) u70 70),Z333⟩,⟨(R u89 Z1342 89),Z5028,(R u89 Z1342 89),(R u89 Z1342 89)⟩,⟨(R u48 Z2047 48),Z5627,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2763,(R (R Z6364 u18 18) u34 34),Z2763,Z2763⟩⟩,⟨⟨Z618,Z3852,Z7166,Z618⟩,⟨(R u89 Z1510 89),Z5152,(R u89 Z1510 89),(R u89 Z1510 89)⟩,⟨Z2237,Z5765,Z2237,Z2237⟩,⟨(R (R Z2997 u114 114) u121 121),Z6584,(R (R Z2997 u114 114) u121 121),(R (R Z2997 u114 114) u121 121)⟩⟩,⟨⟨(R (R (R Z933 u66 66) u81 81) u114 114),Z4488,Z7474,(R (R (R Z933 u66 66) u81 81) u114 114)⟩,⟨(R u96 Z1648 96),Z5305,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2359 48),Z5869,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨(R Z3153 u121 121),(R Z6784 u4 4),(R Z3153 u121 121),(R Z3153 u121 121)⟩⟩,⟨⟨Z1125,Z4802,Z7607,Z1125⟩,⟨(R (R Z1894 u5 5) u33 33),Z5442,(R (R Z1894 u5 5) u33 33),(R (R Z1894 u5 5) u33 33)⟩,⟨(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),(R (R Z6090 u6 6) u70 70),(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57)⟩,⟨Z3384,(R (R (R Z6922 u6 6) u34 34) u70 70),Z3384,Z3384⟩⟩⟩,⟨⟨⟨Z352,Z3672,(R (R Z7029 u6 6) u70 70),Z352⟩,⟨(R u89 Z1398 89),Z5065,(R u89 Z1398 89),(R u89 Z1398 89)⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),Z5682,(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨(R u119 Z2818 119),Z6420,(R u119 Z2818 119),(R u119 Z2818 119)⟩⟩,⟨⟨Z664,Z3873,Z7327,Z664⟩,⟨(R u96 Z1549 96),Z5178,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u112 Z2269 112),Z5788,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3043,Z6625,Z3043,Z3043⟩⟩,⟨⟨(R Z988 u81 81),Z4732,(R Z7505 u18 18),(R Z988 u81 81)⟩,⟨(R Z1759 u114 114),Z5357,(R Z1759 u114 114),(R Z1759 u114 114)⟩,⟨(R u48 Z2402 48),(R Z5980 u4 4),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3182,(R Z6810 u4 4),Z3182,Z3182⟩⟩,⟨⟨Z1175,Z4887,(R Z7644 u34 34),Z1175⟩,⟨Z1924,Z5483,Z1924,Z1924⟩,⟨Z2645,Z6142,Z2645,Z2645⟩,⟨Z3437,(R (R Z6941 u6 6) u70 70),Z3437,Z3437⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35814 ok35814)
