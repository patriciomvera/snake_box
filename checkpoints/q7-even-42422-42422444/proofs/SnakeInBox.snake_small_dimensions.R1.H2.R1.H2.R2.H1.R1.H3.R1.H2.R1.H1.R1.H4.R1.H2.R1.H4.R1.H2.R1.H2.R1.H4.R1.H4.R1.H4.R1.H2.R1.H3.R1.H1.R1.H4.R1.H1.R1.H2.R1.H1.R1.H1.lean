import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H2_R1_H1_R1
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
private def s39208 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3293515) (lf 1126008766682005574) (lf 57349)) (node (lf 29140078338053) (lf 6198808653873847435288) (lf 29140078338053) (lf 29140078338053)) (node (lf 1630279) (lf 9224011622776840503304) (lf 1630279) (lf 1630279)) (node (lf 860197) (lf 1125981278890770452) (lf 860197) (lf 860197))) (node (node (lf 2885804043) (lf 3441023) (lf 2885804043) (lf 2885804043)) (node (lf 61026049777679) (lf 7896026202248525037592) (lf 61026049777679) (lf 61026049777679)) (node (lf 5436465229) (lf 9224317867551502254088) (lf 5436465229) (lf 5436465229)) (node (lf 7852433461) (lf 8781596017478249103382) (lf 7852433461) (lf 7852433461))) (node (node (lf 10134659219) (lf 954852741804097566) (lf 10134659219) (lf 10134659219)) (node (lf 34638307680295) (lf 7379517376979811090472) (lf 34638307680295) (lf 34638307680295)) (node (lf 103367511432038939215052822) (lf 7748524300655548481548) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 140204578824415) (lf 891803990382395428) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 119309428007063) (lf 954863187500105782) (lf 119309428007063) (lf 119309428007063)) (node (lf 1548349) (lf 141297176576020) (lf 1548349) (lf 1548349)) (node (lf 1810525) (lf 1125977980355821582) (lf 1810525) (lf 1810525)) (node (lf 3293467) (lf 9224443984833743274022) (lf 3293467) (lf 3293467)))) (node (node (node (lf 2483200005) (lf 3424599) (lf 1126035154961088616) (lf 2483200005)) (node (lf 8486322021408760414342) (lf 7822131139562495524888) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1646665) (lf 675614713715015688) (lf 1646665) (lf 1646665)) (node (lf 2056427) (lf 1107966880113393684) (lf 2056427) (lf 2056427))) (node (node (lf 112710479093899) (lf 954852740864573456) (lf 112710479093899) (lf 112710479093899)) (node (lf 3288719405) (lf 9371846792941266337816) (lf 3288719405) (lf 3288719405)) (node (lf 14027432081) (lf 666609712409772044) (lf 14027432081) (lf 14027432081)) (node (lf 9372063017957162926262) (lf 108856349065242) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 99516071190675) (lf 963862690173468712) (lf 99516071190675) (lf 99516071190675)) (node (lf 135802505322647) (lf 9150512894450206359592) (lf 135802505322647) (lf 135802505322647)) (node (lf 135804116066455) (lf 666610812592488462) (lf 135804116066455) (lf 135804116066455)) (node (lf 2105599) (lf 115454224252964) (lf 2105599) (lf 2105599))) (node (node (lf 10404368998033204142090) (lf 1144016570873266234) (lf 10404368998033204142090) (lf 10404368998033204142090)) (node (lf 12685058205) (lf 6979616801) (lf 12685058205) (lf 12685058205)) (node (lf 14832803997) (lf 1107963581578412046) (lf 14832803997) (lf 14832803997)) (node (lf 3227943) (lf 115455700910122) (lf 3227943) (lf 3227943)))) (node (node (node (lf 10134610055) (lf 3375473) (lf 10134610055) (lf 10134610055)) (node (lf 101716168335497) (lf 7895963151853741735960) (lf 101716168335497) (lf 101716168335497)) (node (lf 1486237360290627594) (lf 1071931485487136776) (lf 1486237360290627594) (lf 1486237360290627594)) (node (lf 1648386740299874350) (lf 945838390623109142) (lf 1648386740299874350) (lf 1648386740299874350))) (node (node (lf 81605370723237347941498886) (lf 954852741401444376) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 16174686381) (lf 7379454319987958022172) (lf 16174686381) (lf 16174686381)) (node (lf 1089990970819895442) (lf 76968632729612) (lf 1089990970819895442) (lf 1089990970819895442)) (node (lf 69827377979451) (lf 115454224187418) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 30238650343447) (lf 1080958479508570156) (lf 30238650343447) (lf 30238650343447)) (node (lf 8120639529) (lf 7896107282434980642868) (lf 8120639529) (lf 8120639529)) (node (lf 5973286937) (lf 9076473702282449567758) (lf 5973286937) (lf 5973286937)) (node (lf 3449251) (lf 1126015363751493668) (lf 3449251) (lf 3449251))) (node (node (lf 8117414157133615890572) (lf 1144026466477916236) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 12819325111) (lf 137447611514922) (lf 12819325111) (lf 12819325111)) (node (lf 14967070927) (lf 81366276587540) (lf 14967070927) (lf 14967070927)) (node (lf 3506479) (lf 108858631045170) (lf 3506479) (lf 3506479)))) (node (node (node (lf 79790579942186610048679940) (lf 3187075) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 11068316686594672508940) (lf 7895990173451506008088) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 5302181903) (lf 74774575661064) (lf 5302181903) (lf 5302181903)) (node (lf 111225898279995991730552880) (lf 82470351749142) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 44531361898505) (lf 927831143905607708) (lf 44531361898505) (lf 44531361898505)) (node (lf 29140480991253) (lf 7379535385880762466334) (lf 29140480991253) (lf 29140480991253)) (node (lf 1761367) (lf 747674511742386188) (lf 1761367) (lf 1761367)) (node (lf 114852675792889672658288700) (lf 115455700910106) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 6715326495144419672198) (lf 819754099167117364) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 34638576115755) (lf 747672307484598280) (lf 34638576115755) (lf 34638576115755)) (node (lf 8255152219) (lf 945833992576598030) (lf 8255152219) (lf 8255152219)) (node (lf 3522833) (lf 1071947978161668134) (lf 3522833) (lf 3522833))) (node (node (lf 8191210140627843072142) (lf 1117010366271782998) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 1564857) (lf 7748263089678137262088) (lf 1564857) (lf 1564857)) (node (lf 1827025) (lf 8781397857995132813332) (lf 1827025) (lf 1827025)) (node (lf 3375425) (lf 1126030756914511922) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 1138823) (lf 3490125) (lf 1108000964973756498) (lf 1138823)) (node (lf 10773132750418941878276) (lf 6862891440528599253016) (lf 10773132750418941878276) (lf 10773132750418941878276)) (node (lf 1468216364308684806) (lf 6124985639985762959368) (lf 1468216364308684806) (lf 1468216364308684806)) (node (lf 16040911015) (lf 9224263830953043476500) (lf 16040911015) (lf 16040911015))) (node (node (lf 352267) (lf 734170311808974864) (lf 352267) (lf 352267)) (node (lf 131403519221927) (lf 9371765728147973521432) (lf 131403519221927) (lf 131403519221927)) (node (lf 5436448841) (lf 1125974681821446152) (lf 5436448841) (lf 5436448841)) (node (lf 66528440148023) (lf 82471157563414) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 1220629) (lf 1116982328389730334) (lf 1220629) (lf 1220629)) (node (lf 65424633258023) (lf 8043600163634562908200) (lf 65424633258023) (lf 65424633258023)) (node (lf 135804250415303) (lf 945832894541742092) (lf 135804250415303) (lf 135804250415303)) (node (lf 140204310388927) (lf 91267250044964) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 7969714099905612644488) (lf 1116992774085738550) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 8389107771) (lf 945838393777602582) (lf 8389107771) (lf 8389107771)) (node (lf 6241869853) (lf 78073110609934) (lf 6241869853) (lf 6241869853)) (node (lf 3440925) (lf 115454224252970) (lf 3440925) (lf 3440925)))) (node (node (node (lf 2617319431) (lf 3375457) (lf 1126035154961088628) (lf 2617319431)) (node (lf 31338833174565) (lf 9150296712871999160344) (lf 31338833174565) (lf 31338833174565)) (node (lf 12101460473106039095304) (lf 9076473698983914684424) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 16174915757) (lf 747680004065935382) (lf 16174915757) (lf 16174915757))) (node (node (lf 112711552868493) (lf 1116982327450206224) (lf 112711552868493) (lf 112711552868493)) (node (lf 3288703017) (lf 8043708241229526974488) (lf 3288703017) (lf 3288703017)) (node (lf 8855378520966094717072) (lf 666609714020384780) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 66528305946681) (lf 135247849357338) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 117110136283283) (lf 1134999476013858856) (lf 117110136283283) (lf 117110136283283)) (node (lf 1107989974287310998) (lf 7600869301964008489006) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 9076770979996205891734) (lf 666610817155891214) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3162371) (lf 135247849472036) (lf 3162371) (lf 3162371))) (node (node (lf 15944730714125) (lf 981894680869027912) (lf 15944730714125) (lf 15944730714125)) (node (lf 16980091037) (lf 10805477412) (lf 16980091037) (lf 16980091037)) (node (lf 9298154428528259072156) (lf 9224443971639603740686) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 3522857) (lf 1126015363751493674) (lf 3522857) (lf 3522857)))) (node (node (node (lf 13355901063) (lf 3539313) (lf 13355901063) (lf 13355901063)) (node (lf 101166412513416) (lf 9297915701458217795608) (lf 101166412513416) (lf 101166412513416)) (node (lf 1679437) (lf 747672308289945608) (lf 1679437) (lf 1679437)) (node (lf 140203773485263) (lf 1107967979624366102) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 113810124972175) (lf 1116982327987077144) (lf 113810124972175) (lf 113810124972175)) (node (lf 32439284441139) (lf 6420223629252828135454) (lf 32439284441139) (lf 32439284441139)) (node (lf 51132995624981) (lf 76973598785548) (lf 51132995624981) (lf 51132995624981)) (node (lf 1702429936633724986) (lf 137447141097498) (lf 1702429936633724986) (lf 1702429936633724986))) (node (node (lf 47832447049751) (lf 819750800632234030) (lf 47832447049751) (lf 47832447049751)) (node (lf 12416639129) (lf 7822320307239519846454) (lf 12416639129) (lf 12416639129)) (node (lf 16711885015) (lf 78068144357390) (lf 16711885015) (lf 16711885015)) (node (lf 3383707) (lf 137447141605412) (lf 3383707) (lf 3383707))) (node (node (lf 52228882882575) (lf 1080977171206242382) (lf 52228882882575) (lf 52228882882575)) (node (lf 12819292335) (lf 10805477480) (lf 12819292335) (lf 12819292335)) (node (lf 17114587351) (lf 747678904554389524) (lf 17114587351) (lf 17114587351)) (node (lf 3277107) (lf 1126008766681628722) (lf 3277107) (lf 3277107)))) (node (node (node (lf 110512261177481) (lf 3309947) (lf 110512261177481) (lf 110512261177481)) (node (lf 103365905588364) (lf 9371729699350954491928) (lf 103365905588364) (lf 103365905588364)) (node (lf 131405666967751) (lf 945830694041829384) (lf 131405666967751) (lf 131405666967751)) (node (lf 132507191877809) (lf 891795194289471510) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 82209907429036952849072136) (lf 1116982328255512604) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 93089501971846011145191444) (lf 7896107270340352737310) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 65426915254295) (lf 945832893065019404) (lf 65426915254295) (lf 65426915254295)) (node (lf 16980598973) (lf 1126015363751493658) (lf 16980598973) (lf 16980598973))) (node (node (lf 7896026205551489900678) (lf 927840490224205876) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 67623924949035) (lf 141296639623180) (lf 67623924949035) (lf 67623924949035)) (node (lf 8255135827) (lf 1107963581577854990) (lf 8255135827) (lf 8255135827)) (node (lf 3277079) (lf 891803992664358950) (lf 3277079) (lf 3277079))) (node (node (lf 270353) (lf 1117012565295038554) (lf 270353) (lf 270353)) (node (lf 1548473) (lf 9224002615577585745928) (lf 1548473) (lf 1548473)) (node (lf 1810641) (lf 945837291111530516) (lf 1810641) (lf 1810641)) (node (lf 3506497) (lf 945864780378947654) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 1335435) (lf 3227987) (lf 9224444009022999085138) (lf 1335435)) (node (lf 30239724199943) (lf 6346391613663047041048) (lf 30239724199943) (lf 30239724199943)) (node (lf 127007486189767) (lf 7748299118475156291592) (lf 127007486189767) (lf 127007486189767)) (node (lf 8121098345) (lf 9076743921558627172372) (lf 8121098345) (lf 8121098345))) (node (node (lf 24740152582155) (lf 774708755769425936) (lf 24740152582155) (lf 24740152582155)) (node (lf 131403384938639) (lf 8043618169236979400728) (lf 131403384938639) (lf 131403384938639)) (node (lf 5436416017) (lf 6124958620587021942796) (lf 5436416017) (lf 5436416017)) (node (lf 140204444672215) (lf 9076870023447705403414) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 46730922074117) (lf 783718705078321192) (lf 46730922074117) (lf 46730922074117)) (node (lf 65424633159703) (lf 7822257249148155150376) (lf 65424633159703) (lf 65424633159703)) (node (lf 135804653068499) (lf 9224317869750525509644) (lf 135804653068499) (lf 135804653068499)) (node (lf 9445881521099733975230) (lf 108856349114404) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 32437673631771) (lf 918836589504331834) (lf 32437673631771) (lf 32437673631771)) (node (lf 4094009373) (lf 17247272986) (lf 4094009373) (lf 4094009373)) (node (lf 8389369933) (lf 8781541969884674048014) (lf 8389369933) (lf 8389369933)) (node (lf 3359007) (lf 135247849472042) (lf 3359007) (lf 3359007)))) (node (node (node (lf 4764852231) (lf 3490145) (lf 4764852231) (lf 4764852231)) (node (lf 57727649128487) (lf 6420223625954293252120) (lf 57727649128487) (lf 57727649128487)) (node (lf 13490512009) (lf 74773770223624) (lf 13490512009) (lf 13490512009)) (node (lf 131957100478636) (lf 945838390623027222) (lf 131957100478636) (lf 131957100478636))) (node (node (lf 918828891648401546) (lf 756694357796782104) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 7583703081) (lf 7896161310237346398232) (lf 7583703081) (lf 7583703081)) (node (lf 185823505580115) (lf 8781316788803793485836) (lf 185823505580115) (lf 185823505580115)) (node (lf 136905775325369) (lf 945847186716147738) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 117110136348821) (lf 819749701120606252) (lf 117110136348821) (lf 117110136348821)) (node (lf 3825655861) (lf 8043681231726390607918) (lf 3825655861) (lf 3825655861)) (node (lf 5973401685) (lf 675618011847245838) (lf 5973401685) (lf 5973401685)) (node (lf 3252619) (lf 1071965570347876388) (lf 3252619) (lf 3252619))) (node (node (lf 85837127663781805736280076) (lf 1144024267454660680) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 4228341791) (lf 135248588226596) (lf 4228341791) (lf 4228341791)) (node (lf 6376087583) (lf 675621310784782356) (lf 6376087583) (lf 6376087583)) (node (lf 3309867) (lf 137447141605418) (lf 3309867) (lf 3309867)))) (node (node (node (lf 13745036271621) (lf 3309943) (lf 13745036271621) (lf 13745036271621)) (node (lf 1342097980676988938) (lf 7600833261072361553944) (lf 1342097980676988938) (lf 1342097980676988938)) (node (lf 14027432077) (lf 8781397851398063046664) (lf 14027432077) (lf 14027432077)) (node (lf 8855513644349823500462) (lf 7748380190965030502422) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 6420178585566483398790) (lf 756694358065217564) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 168229171789875) (lf 7379454321087469649950) (lf 168229171789875) (lf 168229171789875)) (node (lf 14564368595) (lf 76969169682444) (lf 14564368595) (lf 14564368595)) (node (lf 139105067032763) (lf 130849266090010) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 10256777044239291965446) (lf 927837191689322542) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 16711622837) (lf 9371927876426256826426) (lf 16711622837) (lf 16711622837)) (node (lf 14564368537) (lf 78072305106958) (lf 14564368537) (lf 14564368537)) (node (lf 3211535) (lf 135247850012708) (lf 3211535) (lf 3211535))) (node (node (lf 86441664369572614550765582) (lf 963886879429279828) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 17114325167) (lf 5239505895649074839560) (lf 17114325167) (lf 17114325167)) (node (lf 17114587295) (lf 945837291111481364) (lf 17114587295) (lf 17114587295)) (node (lf 3424565) (lf 1108000964973576242) (lf 3424565) (lf 3424565)))) (node (node (node (lf 900812294115631238) (lf 3416479) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 26941189316623) (lf 7600869289869380583448) (lf 26941189316623) (lf 26941189316623)) (node (lf 122609439662223) (lf 1107960283043086344) (lf 122609439662223) (lf 122609439662223)) (node (lf 16577880275) (lf 82471157121046) (lf 16577880275) (lf 16577880275))) (node (node (lf 114908697059465) (lf 774708756708950046) (lf 114908697059465) (lf 114908697059465)) (node (lf 103366442524820) (lf 6641611585233067819048) (lf 103366442524820) (lf 103366442524820)) (node (lf 47834326425623) (lf 1125976880844193804) (lf 47834326425623) (lf 47834326425623)) (node (lf 115457138711704186634747998) (lf 137447141605402) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 84626873552489231146975240) (lf 1080962877555081268) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 94905178124558541550665754) (lf 78073982828558) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 138003542139091) (lf 747675610448707598) (lf 138003542139091) (lf 138003542139091)) (node (lf 3408153) (lf 9076743931454231822374) (lf 3408153) (lf 3408153))) (node (node (lf 1319057) (lf 1135039058432458864) (lf 1319057) (lf 1319057)) (node (lf 1515681) (lf 639585916293333000) (lf 1515681) (lf 1515681)) (node (lf 1925351) (lf 1107966880112787476) (lf 1925351) (lf 1925351)) (node (lf 3227975) (lf 9224317901636362715206) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 1409359877) (lf 3391829) (lf 130849669234792) (lf 1409359877)) (node (lf 1324087980348203014) (lf 6862900447727854010392) (lf 1324087980348203014) (lf 1324087980348203014)) (node (lf 963883583378350214) (lf 9076464691784659927048) (lf 963883583378350214) (lf 963883583378350214)) (node (lf 66528037642281) (lf 1107966880113295380) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 42334217707533) (lf 837759150552727568) (lf 42334217707533) (lf 42334217707533)) (node (lf 1071953480082833550) (lf 7600959361861928157208) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 16174948559) (lf 8781289767206029213708) (lf 16174948559) (lf 16174948559)) (node (lf 9372063017957968363734) (lf 9224480004834669281302) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 46732801187861) (lf 900812295390167080) (lf 46732801187861) (lf 46732801187861)) (node (lf 135802102669479) (lf 7896107275837910876200) (lf 135802102669479) (lf 135802102669479)) (node (lf 135804116164759) (lf 9224443970540092112908) (lf 135804116164759) (lf 135804116164759)) (node (lf 1056895) (lf 7784972324) (lf 1056895) (lf 1056895))) (node (node (lf 50029859659787) (lf 981886984287633466) (lf 50029859659787) (lf 50029859659787)) (node (lf 12685107373) (lf 17247928346) (lf 12685107373) (lf 12685107373)) (node (lf 14832853197) (lf 9076743918260092289038) (lf 14832853197) (lf 14832853197)) (node (lf 3490079) (lf 1071965570347876394) (lf 3490079) (lf 3490079)))) (node (node (node (lf 9597689991) (lf 3244399) (lf 9597689991) (lf 9597689991)) (node (lf 57727649128457) (lf 7379454317788934766616) (lf 57727649128457) (lf 57727649128457)) (node (lf 14564270217) (lf 74770146426888) (lf 14564270217) (lf 14564270217)) (node (lf 69826572574767) (lf 747680004066017302) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 25840603766799) (lf 819744752580083736) (lf 25840603766799) (lf 25840603766799)) (node (lf 11879702673) (lf 9372062965723380514840) (lf 11879702673) (lf 11879702673)) (node (lf 120410819158163) (lf 675616912738271244) (lf 120410819158163) (lf 120410819158163)) (node (lf 1153058410315055288) (lf 1107976775717404698) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 954862087519248530) (lf 927836092177694764) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 3825639465) (lf 7379517383576880857140) (lf 3825639465) (lf 3825639465)) (node (lf 5973385289) (lf 7305586271203111387150) (lf 5973385289) (lf 5973385289)) (node (lf 3318163) (lf 115455700910116) (lf 3318163) (lf 3318163))) (node (node (lf 846764701413179532) (lf 981896879892283468) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 8523341879) (lf 8657453098) (lf 8523341879) (lf 8523341879)) (node (lf 8523604047) (lf 8781325800401094754324) (lf 8523604047) (lf 8523604047)) (node (lf 3440941) (lf 135247850012714) (lf 3440941) (lf 3440941)))) (node (node (node (lf 22541666230281) (lf 3449251) (lf 22541666230281) (lf 22541666230281)) (node (lf 26941055131685) (lf 6862972505321892069400) (lf 26941055131685) (lf 26941055131685)) (node (lf 14832738445) (lf 74770146476040) (lf 14832738445) (lf 14832738445)) (node (lf 1974385) (lf 9076545764274534137878) (lf 1974385) (lf 1974385))) (node (node (lf 7600842271574581174406) (lf 819744752848519196) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 64325255864371) (lf 7379472335485979164702) (lf 64325255864371) (lf 64325255864371)) (node (lf 14295916693) (lf 1071933684510392332) (lf 14295916693) (lf 14295916693)) (node (lf 9372081034555501134010) (lf 945864778902454298) (lf 9372081034555501134010) (lf 9372081034555501134010))) (node (node (lf 118209782161559) (lf 1080959579020197934) (lf 118209782161559) (lf 118209782161559)) (node (lf 9150418326558640242840) (lf 9372026973210245202010) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 9150562459341049888920) (lf 747675606019506190) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 3408145) (lf 91266444771366) (lf 3408145) (lf 3408145))) (node (node (lf 855771900802154638) (lf 1135023665269669972) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 466993) (lf 6124949611188743929864) (lf 466993) (lf 466993)) (node (lf 1056861) (lf 1107966880112738324) (lf 1056861) (lf 1056861)) (node (lf 3359035) (lf 135247849914418) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1812045835) (lf 3539325) (lf 1812045835) (lf 1812045835)) (node (lf 61026049810471) (lf 6863008534118911098904) (lf 61026049810471) (lf 61026049810471)) (node (lf 1071971074416623758) (lf 891787500795248648) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 68727597867061) (lf 891795196571336726) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 7674566190327676371080) (lf 837759151492251678) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 31339772796967) (lf 7600869298665473605672) (lf 31339772796967) (lf 31339772796967)) (node (lf 65427317907479) (lf 1071933684510507020) (lf 65427317907479) (lf 65427317907479)) (node (lf 115457138711701987074490430) (lf 137447141703706) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 84122774184073) (lf 837769597188259894) (lf 84122774184073) (lf 84122774184073)) (node (lf 137451705696443) (lf 141297176494100) (lf 137451705696443) (lf 137451705696443)) (node (lf 1126021967399051474) (lf 78068681359374) (lf 1126021967399051474) (lf 1126021967399051474)) (node (lf 3522841) (lf 1107976775717945382) (lf 3522841) (lf 3522841))) (node (node (lf 3020234789) (lf 6198817656675055681552) (lf 3020234789) (lf 3020234789)) (node (lf 14228750536) (lf 7305550239107557474312) (lf 14228750536) (lf 14228750536)) (node (lf 1925283) (lf 81370840186900) (lf 1925283) (lf 1925283)) (node (lf 3539273) (lf 1126008766681907270) (lf 3539273) (lf 3539273)))))) (node (node (node (node (node (lf 90117) (lf 3342667) (lf 9224480031222948347974) (lf 90117)) (node (lf 3557138469) (lf 6420169582758764707864) (lf 3557138469) (lf 3557138469)) (node (lf 47834058006599) (lf 5534689829625983565832) (lf 47834058006599) (lf 47834058006599)) (node (lf 958501) (lf 7748524305053594992660) (lf 958501) (lf 958501))) (node (node (lf 122891) (lf 3473791) (lf 122891) (lf 122891)) (node (lf 91277957943850287122137102) (lf 8043600154838469885976) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 5436465225) (lf 1071931485487693832) (lf 5436465225) (lf 5436465225)) (node (lf 2023543) (lf 9076743922658138800150) (lf 2023543) (lf 2023543))) (node (node (lf 14161191059) (lf 963859941058854942) (lf 14161191059) (lf 14161191059)) (node (lf 34638307680279) (lf 7600878305864728363048) (lf 34638307680279) (lf 34638307680279)) (node (lf 119311441748167) (lf 891789699013197836) (lf 119311441748167) (lf 119311441748167)) (node (lf 140204578824383) (lf 945847186716147748) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 101715094446217) (lf 963870386754863158) (lf 101715094446217) (lf 101715094446217)) (node (lf 4094124085) (lf 81370840047636) (lf 4094124085) (lf 4094124085)) (node (lf 6241869909) (lf 891790796242960398) (lf 6241869909) (lf 6241869909)) (node (lf 3326235) (lf 1107976775718043686) (lf 3326235) (lf 3326235)))) (node (node (node (lf 1105927) (lf 3473751) (lf 1108016358136643694) (lf 1105927)) (node (lf 8486322024707295297670) (lf 7895918115857467949080) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 57730333745223) (lf 675614714251886600) (lf 57730333745223) (lf 57730333745223)) (node (lf 16846282987) (lf 1125981278891311124) (lf 16846282987) (lf 16846282987))) (node (node (lf 112711552835723) (lf 963859940119330832) (lf 112711552835723) (lf 112711552835723)) (node (lf 3288719401) (lf 7600977376260437671960) (lf 3288719401) (lf 3288719401)) (node (lf 16174948553) (lf 666609713080860684) (lf 16174948553) (lf 16174948553)) (node (lf 9372058511608756486326) (lf 115454224138266) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 117108257235091) (lf 981877088682983464) (lf 117108257235091) (lf 117108257235091)) (node (lf 135801968320663) (lf 7896161319033439420456) (lf 135801968320663) (lf 135801968320663)) (node (lf 9076798002144061571270) (lf 666610812995141646) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2105597) (lf 6979731492) (lf 2105597) (lf 2105597))) (node (node (lf 10404369013426366930954) (lf 927851485340483656) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 16980091061) (lf 10805379108) (lf 16980091061) (lf 16980091061)) (node (lf 16980353229) (lf 1125977980356329486) (lf 16980353229) (lf 16980353229)) (node (lf 3260711) (lf 1071972167417741354) (lf 3260711) (lf 3260711)))) (node (node (node (lf 11208351879) (lf 3457393) (lf 11208351879) (lf 11208351879)) (node (lf 828759099802173576) (lf 8043537104443686584344) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 181424653697034) (lf 74774575611912) (lf 181424653697034) (lf 181424653697034)) (node (lf 140203907735759) (lf 82470351699990) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 81605370723245044522893318) (lf 963859940656201752) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 11879653521) (lf 7600815248872875294748) (lf 11879653521) (lf 11879653521)) (node (lf 1089990970954113170) (lf 76969169600524) (lf 1089990970954113170) (lf 1089990970954113170)) (node (lf 68727731871803) (lf 6979665946) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 47830836387863) (lf 1116987276527599660) (lf 47830836387863) (lf 47830836387863)) (node (lf 8120639513) (lf 8043708256622689763380) (lf 8120639513) (lf 8120639513)) (node (lf 8120901657) (lf 9224047654872394416142) (lf 8120901657) (lf 8120901657)) (node (lf 3482023) (lf 130849266532388) (lf 3482023) (lf 3482023))) (node (node (lf 1302559) (lf 954876381639639118) (lf 1302559) (lf 1302559)) (node (lf 12819325103) (lf 6979731489) (lf 12819325103) (lf 12819325103)) (node (lf 17114587355) (lf 81367216111636) (lf 17114587355) (lf 17114587355)) (node (lf 3522863) (lf 1071965570347876402) (lf 3522863) (lf 3522863)))) (node (node (node (lf 79791760605869319544422404) (lf 3219847) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 11068316686594672459788) (lf 8043564126041450856472) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 7449731087) (lf 1107960283043020808) (lf 7449731087) (lf 7449731087)) (node (lf 13577380161131920359472) (lf 1071939182068580374) (lf 13577380161131920359472) (lf 13577380161131920359472))) (node (node (lf 82208726765350394861289480) (lf 954852741669879836) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 64324987412517) (lf 8043618172535514284062) (lf 64324987412517) (lf 64324987412517)) (node (lf 48934106587159) (lf 9224119711366920847372) (lf 48934106587159) (lf 48934106587159)) (node (lf 14020102025499227422780) (lf 1071972167417741338) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 7895918115861830975622) (lf 837768497676632116) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 34638576050203) (lf 74773770280968) (lf 34638576050203) (lf 34638576050203)) (node (lf 6241869851) (lf 78072305188878) (lf 6241869851) (lf 6241869851)) (node (lf 3277077) (lf 91267250143270) (lf 3277077) (lf 3277077))) (node (node (lf 270367) (lf 1135024764781297750) (lf 270367) (lf 270367)) (node (lf 1564849) (lf 630578721601978376) (lf 1564849) (lf 1564849)) (node (lf 2105567) (lf 747678909788897300) (lf 2105567) (lf 2105567)) (node (lf 3408193) (lf 135247850012722) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 1204359) (lf 3359055) (lf 1126015363751673938) (lf 1204359)) (node (lf 1368103) (lf 7379400274593406222360) (lf 1368103) (lf 1368103)) (node (lf 1468220762355195910) (lf 666607514460258312) (lf 1468220762355195910) (lf 1468220762355195910)) (node (lf 16577781959) (lf 945837292588253204) (lf 16577781959) (lf 16577781959))) (node (node (lf 9597722763) (lf 734172510832263184) (lf 9597722763) (lf 9597722763)) (node (lf 131403519221903) (lf 7379535382582227583000) (lf 131403519221903) (lf 131403519221903)) (node (lf 7583965261) (lf 1071931485890396168) (lf 7583965261) (lf 7583965261)) (node (lf 69826975031351) (lf 1107967979624923158) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 29139004497941) (lf 1134996726899245086) (lf 29139004497941) (lf 29139004497941)) (node (lf 65424633258007) (lf 9150404808059149271080) (lf 65424633258007) (lf 65424633258007)) (node (lf 119311441649815) (lf 8781596011980690964492) (lf 119311441649815) (lf 119311441649815)) (node (lf 140204310257855) (lf 1107976775717404708) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 7969822190145161576596) (lf 1135007172595253302) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 4094074925) (lf 1107967979624341526) (lf 4094074925) (lf 4094074925)) (node (lf 6241820749) (lf 1107963581577969678) (lf 6241820749) (lf 6241820749)) (node (lf 3473693) (lf 6979731498) (lf 3473693) (lf 3473693)))) (node (node (node (lf 4764803079) (lf 3408225) (lf 4764803079) (lf 4764803079)) (node (lf 22542605918217) (lf 9297870665461944008728) (lf 22542605918217) (lf 22542605918217)) (node (lf 99135754527527676485877768) (lf 9224047651573859532808) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 16980222125) (lf 82466190868502) (lf 16980222125) (lf 16980222125))) (node (node (lf 112711552966797) (lf 1144003925214478352) (lf 112711552966797) (lf 112711552966797)) (node (lf 3288702993) (lf 9150512885654113337368) (lf 3288702993) (lf 3288702993)) (node (lf 1728595) (lf 7305577262904345001996) (lf 1728595) (lf 1728595)) (node (lf 113643749955258445950812216) (lf 137447141048346) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 99516339658901) (lf 1144006675268616232) (lf 99516339658901) (lf 99516339658901)) (node (lf 1107986675685179542) (lf 8043618181331607306286) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 9076798002144061472918) (lf 8781316789903305113614) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3195139) (lf 137447141163044) (lf 3195139) (lf 3195139))) (node (node (lf 85835946946058649289785356) (lf 1080973872671359048) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 1564735) (lf 8657993764) (lf 1564735) (lf 1564735)) (node (lf 1826911) (lf 9224480000436622770190) (lf 1826911) (lf 1826911)) (node (lf 3195179) (lf 130849266532394) (lf 3195179) (lf 3195179)))) (node (node (node (lf 13356032135) (lf 3211639) (lf 13356032135) (lf 13356032135)) (node (lf 828759099802173576) (lf 9371702677753190219800) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 1495245659191222284) (lf 7305658325498614562824) (lf 1495245659191222284) (lf 1495245659191222284)) (node (lf 140203773255855) (lf 1125982378402283542) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 113811198713999) (lf 1134996726496591896) (lf 113811198713999) (lf 113811198713999)) (node (lf 1378133375436881971) (lf 6641584558137745408030) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 64327135158293) (lf 1125976880844062732) (lf 64327135158293) (lf 64327135158293)) (node (lf 140204713140443) (lf 108856349179930) (lf 140204713140443) (lf 140204713140443))) (node (node (lf 10256632915856673923078) (lf 837765199141748782) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 16711622839) (lf 9150485880549023481910) (lf 16711622839) (lf 16711622839)) (node (lf 14564384921) (lf 78068681228302) (lf 14564384921) (lf 14564384921)) (node (lf 3178761) (lf 130849669234724) (lf 3178761) (lf 3178761))) (node (node (lf 86440483642843358226989070) (lf 1117005968225271886) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 12819292319) (lf 17247928424) (lf 12819292319) (lf 12819292319)) (node (lf 14967038111) (lf 81366679322644) (lf 14967038111) (lf 14967038111)) (node (lf 3309875) (lf 115455700910130) (lf 3309875) (lf 3309875)))) (node (node (node (lf 110512261243017) (lf 3342715) (lf 110512261243017) (lf 110512261243017)) (node (lf 1433647) (lf 6715425574329711493144) (lf 1433647) (lf 1433647)) (node (lf 114912858267791) (lf 74773770420232) (lf 114912858267791) (lf 114912858267791)) (node (lf 16174948529) (lf 945838390623223830) (lf 16174948529) (lf 16174948529))) (node (node (lf 82209907429036952849055752) (lf 1134996726765027356) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 93091568025198314593222676) (lf 8043681222930297585694) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 52232641470535) (lf 76972793610252) (lf 52232641470535) (lf 52232641470535)) (node (lf 1153060609606779068) (lf 130849266532378) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 7896026205551422750854) (lf 954862087988478004) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 67623924949019) (lf 88520081571852) (lf 67623924949019) (lf 67623924949019)) (node (lf 6107586587) (lf 1125977980355772430) (lf 6107586587) (lf 6107586587)) (node (lf 3293463) (lf 891803993469665318) (lf 3293463) (lf 3293463))) (node (node (lf 1319071) (lf 1135026963804553306) (lf 1319071) (lf 1319071)) (node (lf 1548465) (lf 5460875831733246869512) (lf 1548465) (lf 1548465)) (node (lf 1777873) (lf 81370840121364) (lf 1777873) (lf 1777873)) (node (lf 3522881) (lf 8781596043866528170054) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 1335443) (lf 3277139) (lf 1108000964973854802) (lf 1335443)) (node (lf 10846928735012546469894) (lf 6420178589958019465240) (lf 10846928735012546469894) (lf 10846928735012546469894)) (node (lf 113812943986823) (lf 666607518621007880) (lf 113812943986823) (lf 113812943986823)) (node (lf 7584161833) (lf 9224317874148572020756) (lf 7584161833) (lf 7584161833))) (node (node (lf 24740152582149) (lf 783715955024183312) (lf 24740152582149) (lf 24740152582149)) (node (lf 131404458745999) (lf 9150422813661565763608) (lf 131404458745999) (lf 131404458745999)) (node (lf 7583965201) (lf 639588116256112652) (lf 7583965201) (lf 7583965201)) (node (lf 140204444672183) (lf 9224443976037650251798) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 46732801155093) (lf 810740302842593320) (lf 46732801155093) (lf 46732801155093)) (node (lf 93696104730989123407855638) (lf 7896044225443127574568) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 122609976631447) (lf 76973599424524) (lf 122609976631447) (lf 122609976631447)) (node (lf 9445881521099197104318) (lf 115454224187428) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 50029859676187) (lf 927843788759089210) (lf 50029859676187) (lf 50029859676187)) (node (lf 8389107757) (lf 8657453082) (lf 8389107757) (lf 8389107757)) (node (lf 6241755165) (lf 9076689875064563744782) (lf 6241755165) (lf 6241755165)) (node (lf 3408159) (lf 137447141163050) (lf 3408159) (lf 3408159)))) (node (node (node (lf 2617434119) (lf 3514795) (lf 2617434119) (lf 2617434119)) (node (lf 57728185999399) (lf 6641584554839210524696) (lf 57728185999399) (lf 57728185999399)) (node (lf 114912455614601) (lf 1125974681820807176) (lf 114912455614601) (lf 114912455614601)) (node (lf 138554170245292) (lf 1071939182068449302) (lf 138554170245292) (lf 138554170245292))) (node (node (lf 918828892453707914) (lf 774708756306296856) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 7583703057) (lf 8043744270026546003992) (lf 7583703057) (lf 7583703057)) (node (lf 185823505596499) (lf 666609718449569804) (lf 185823505596499) (lf 185823505596499)) (node (lf 140754200477912) (lf 91266444738586) (lf 140754200477912) (lf 140754200477912))) (node (node (lf 810733705035423890) (lf 837764099630121004) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 3825655849) (lf 9150485876150976970798) (lf 3825655849) (lf 3825655849)) (node (lf 5973401673) (lf 6124994650483552600078) (lf 5973401673) (lf 5973401673)) (node (lf 3260675) (lf 108859436351524) (lf 3260675) (lf 3260675))) (node (node (lf 85837127663781805736230924) (lf 927853684363739212) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 8523341883) (lf 91266444738593) (lf 8523341883) (lf 8523341883)) (node (lf 6376054863) (lf 675621311321653268) (lf 6376054863) (lf 6376054863)) (node (lf 3326251) (lf 130849669234730) (lf 3326251) (lf 3326251)))) (node (node (node (lf 22541129293829) (lf 3375481) (lf 22541129293829) (lf 22541129293829)) (node (lf 1342104577746755594) (lf 7895981166252251250712) (lf 1342104577746755594) (lf 1342104577746755594)) (node (lf 1810637) (lf 747672312719130632) (lf 1810637) (lf 1810637)) (node (lf 9372026984762365821102) (lf 747680008495218710) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 7600770206283894702214) (lf 774708756574732316) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 168229171806259) (lf 7527028273677414498334) (lf 168229171806259) (lf 168229171806259)) (node (lf 119311307530389) (lf 891789696731217932) (lf 119311307530389) (lf 119311307530389)) (node (lf 140204578791643) (lf 7785037850) (lf 140204578791643) (lf 140204578791643))) (node (node (lf 100615582834835) (lf 954858789453594670) (lf 100615582834835) (lf 100615582834835)) (node (lf 12416524441) (lf 9372026955618059157562) (lf 12416524441) (lf 12416524441)) (node (lf 16711885001) (lf 1071934784021938190) (lf 16711885001) (lf 16711885001)) (node (lf 3244303) (lf 137447141703716) (lf 3244303) (lf 3244303))) (node (node (lf 105014031999119) (lf 981901277938794580) (lf 105014031999119) (lf 105014031999119)) (node (lf 17114325151) (lf 5460866824533992112136) (lf 17114325151) (lf 17114325151)) (node (lf 9371950412022486253726) (lf 81370840072212) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 3359031) (lf 1126015363751493682) (lf 3359031) (lf 3359031)))) (node (node (node (lf 900812294652502150) (lf 3441021) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 61026184060967) (lf 7896017195049270280216) (lf 61026184060967) (lf 61026184060967)) (node (lf 131405532684431) (lf 1125974681821003784) (lf 131405532684431) (lf 131405532684431)) (node (lf 16846315731) (lf 1107967979624480790) (lf 16846315731) (lf 16846315731))) (node (node (lf 114910844559503) (lf 783715955963707422) (lf 114910844559503) (lf 114910844559503)) (node (lf 12349513876) (lf 9150368779262130241576) (lf 12349513876) (lf 12349513876)) (node (lf 65426781003799) (lf 891789696731332620) (lf 65426781003799) (lf 65426781003799)) (node (lf 115457138711704186634747966) (lf 130849669234714) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 84628054252200188107210772) (lf 1116991674574110772) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 94905178124558541550600218) (lf 78073982910478) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 138003676356819) (lf 8781397854696597929998) (lf 138003676356819) (lf 138003676356819)) (node (lf 3424537) (lf 9224317884044176670758) (lf 3424537) (lf 3424537))) (node (node (lf 1368227) (lf 1144046257687216240) (lf 1368227) (lf 1368227)) (node (lf 2105529) (lf 6124958618387998687240) (lf 2105529) (lf 2105529)) (node (lf 1990887) (lf 1125981278890704916) (lf 1990887) (lf 1990887)) (node (lf 3260743) (lf 1071965570348154950) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 2483101701) (lf 3424597) (lf 1108016358136594536) (lf 2483101701)) (node (lf 100617059377319) (lf 7379409281792660979736) (lf 100617059377319) (lf 100617059377319)) (node (lf 1035941177416278150) (lf 675614712641273864) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 62129453998121) (lf 1071938082960162836) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 42334217674757) (lf 900809545336029200) (lf 42334217674757) (lf 42334217674757)) (node (lf 1071961176731410574) (lf 8855337958876459368472) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 14027448465) (lf 639588120685297676) (lf 14027448465) (lf 14027448465)) (node (lf 9372063017957968363702) (lf 91262015537178) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 46732801122309) (lf 918826693899681832) (lf 46732801122309) (lf 46732801122309)) (node (lf 135802102669463) (lf 8043681228427855724584) (lf 135802102669463) (lf 135802102669463)) (node (lf 135804653068487) (lf 1107962482066882572) (lf 135804653068487) (lf 135804653068487)) (node (lf 1056893) (lf 135247849406500) (lf 1056893) (lf 1056893))) (node (node (lf 50031738740763) (lf 1080966176089964602) (lf 50031738740763) (lf 50031738740763)) (node (lf 12685107357) (lf 141303753916442) (lf 12685107357) (lf 12685107357)) (node (lf 14832853149) (lf 9224317870850037137422) (lf 14832853149) (lf 14832853149)) (node (lf 3522847) (lf 108859436351530) (lf 3522847) (lf 3522847)))) (node (node (node (lf 10134560903) (lf 3285391) (lf 10134560903) (lf 10134560903)) (node (lf 89464347826477860678582280) (lf 7527028270378879615000) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 972891882211819656) (lf 891787497707962376) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 62129856700463) (lf 82466190950422) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 43432789811215) (lf 837759151089598488) (lf 43432789811215) (lf 43432789811215)) (node (lf 16174686383) (lf 6198817663272125448220) (lf 16174686383) (lf 16174686383)) (node (lf 1089990970954121427) (lf 675616913275142156) (lf 1089990970954121427) (lf 1089990970954121427)) (node (lf 140754200232120) (lf 1125991174495322138) (lf 140754200232120) (lf 140754200232120))) (node (node (lf 954862087519273109) (lf 954857689941966892) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 3825639449) (lf 7896044232040197341236) (lf 3825639449) (lf 3825639449)) (node (lf 8120901717) (lf 7748308128972945932302) (lf 8120901717) (lf 8120901717)) (node (lf 3326211) (lf 1071972167417741348) (lf 3326211) (lf 3326211))) (node (node (lf 990879889489035404) (lf 1080976071694614604) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 4228243487) (lf 17247387690) (lf 4228243487) (lf 4228243487)) (node (lf 6375989279) (lf 675621315750838292) (lf 6375989279) (lf 6375989279)) (node (lf 3457325) (lf 137447141703722) (lf 3457325) (lf 3457325)))) (node (node (node (lf 40133852274697) (lf 3473785) (lf 40133852274697) (lf 40133852274697)) (node (lf 33538124898341) (lf 7379481339386699038744) (lf 33538124898341) (lf 33538124898341)) (node (lf 1695823) (lf 945830694041763848) (lf 1695823) (lf 1695823)) (node (lf 13577380161132323209296) (lf 82466727870486) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 7600842271574514024582) (lf 837759151358033948) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 33538661834789) (lf 7379481342685233922078) (lf 33538661834789) (lf 33538661834789)) (node (lf 14564368533) (lf 76973598867468) (lf 14564368533) (lf 14564368533)) (node (lf 9372081034554964132026) (lf 108858631045146) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 100615985488019) (lf 1116988376039227438) (lf 100615985488019) (lf 100615985488019)) (node (lf 1531963) (lf 10805583898) (lf 1531963) (lf 1531963)) (node (lf 1794139) (lf 78068144439310) (lf 1794139) (lf 1794139)) (node (lf 3440913) (lf 891803990382493734) (lf 3440913) (lf 3440913))) (node (node (lf 999887088878010510) (lf 1144030864524427348) (lf 999887088878010510) (lf 999887088878010510)) (node (lf 1056825) (lf 630578717441228808) (lf 1056825) (lf 1056825)) (node (lf 106390194915959185433296928) (lf 1125981278890655764) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3391803) (lf 137447141605426) (lf 3391803) (lf 3391803)))) (node (node (node (lf 2885787659) (lf 3359103) (lf 2885787659) (lf 2885787659)) (node (lf 34637770743823) (lf 7379517368183718068248) (lf 34637770743823) (lf 34637770743823)) (node (lf 1071978771065200782) (lf 945830695518486536) (lf 1071978771065200782) (lf 1071978771065200782)) (node (lf 66528305913909) (lf 891795197376643094) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 7674638256168252850316) (lf 900809546275553310) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 31339772698647) (lf 7822230227550390878248) (lf 31339772698647) (lf 31339772698647)) (node (lf 65426780905495) (lf 76973598982156) (lf 65426780905495) (lf 65426780905495)) (node (lf 140204578889967) (lf 1126035154961088538) (lf 140204578889967) (lf 140204578889967))) (node (node (lf 101715094462613) (lf 900819991971561526) (lf 101715094462613) (lf 101715094462613)) (node (lf 137451705696443) (lf 81366276644884) (lf 137451705696443) (lf 137451705696443)) (node (lf 137453853442267) (lf 78072305238030) (lf 137453853442267) (lf 137453853442267)) (node (lf 3195163) (lf 1125991174495862822) (lf 3195163) (lf 3195163))) (node (node (lf 29139809902597) (lf 7600842263873569800208) (lf 29139809902597) (lf 29139809902597)) (node (lf 1671368) (lf 639585920856735752) (lf 1671368) (lf 1671368)) (node (lf 1990819) (lf 1071938082557018132) (lf 1990819) (lf 1990819)) (node (lf 3195211) (lf 1071965570750857286) (lf 3195211) (lf 3195211)))))) (node (node (node (node (node (lf 90119) (lf 3391821) (lf 1071972167417921618) (lf 90119)) (node (lf 3020201989) (lf 6641530511643681980440) (lf 3020201989) (lf 3020201989)) (node (lf 47834057990151) (lf 666607513386516488) (lf 47834057990151) (lf 47834057990151)) (node (lf 16577847527) (lf 891794097059708948) (lf 16577847527) (lf 16577847527))) (node (node (lf 2885902347) (lf 3506559) (lf 2885902347) (lf 2885902347)) (node (lf 91277957943849737030778894) (lf 9150404799263056248856) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 7583965263) (lf 74774576168968) (lf 7583965263) (lf 7583965263)) (node (lf 69827109511255) (lf 9224317875248083648534) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 14161207443) (lf 981874339568369694) (lf 14161207443) (lf 14161207443)) (node (lf 65425170161715) (lf 7822239234749645635624) (lf 65425170161715) (lf 65425170161715)) (node (lf 135804250415315) (lf 891789699818504204) (lf 135804250415315) (lf 135804250415315)) (node (lf 140204578693311) (lf 91266444738596) (lf 140204578693311) (lf 140204578693311))) (node (node (lf 119307280490633) (lf 981884785264377910) (lf 119307280490633) (lf 119307280490633)) (node (lf 4094124077) (lf 82465788272662) (lf 4094124077) (lf 4094124077)) (node (lf 6241869901) (lf 78072305303566) (lf 6241869901) (lf 6241869901)) (node (lf 3375389) (lf 1125991174495961126) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1006706695) (lf 3539287) (lf 1126030756914561134) (lf 1006706695)) (node (lf 1384489) (lf 8043492068447412797464) (lf 1384489) (lf 1384489)) (node (lf 48933166964745) (lf 675614717875765256) (lf 48933166964745) (lf 48933166964745)) (node (lf 16980517069) (lf 9224480003735157653524) (lf 16980517069) (lf 16980517069))) (node (node (lf 95118293082253) (lf 981874338628845584) (lf 95118293082253) (lf 95118293082253)) (node (lf 3288719377) (lf 7822347312344609701912) (lf 3288719377) (lf 3288719377)) (node (lf 14027399313) (lf 6124985642184786214924) (lf 14027399313) (lf 14027399313)) (node (lf 2039929) (lf 6979616794) (lf 2039929) (lf 2039929))) (node (node (lf 99516339626131) (lf 1080956280485314600) (lf 99516339626131) (lf 99516339626131)) (node (lf 855785096552431766) (lf 8043744278822639026216) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 8191327264458147414166) (lf 666610813532012558) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2105593) (lf 130849266090020) (lf 2105593) (lf 2105593))) (node (node (lf 10404369013426501148682) (lf 954873083104755784) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 12684992669) (lf 17247830052) (lf 12684992669) (lf 12684992669)) (node (lf 14832738461) (lf 1071934784425279502) (lf 14832738461) (lf 14832738461)) (node (lf 3309863) (lf 115456506216490) (lf 3309863) (lf 3309863)))) (node (node (node (lf 13355835527) (lf 3482023) (lf 13355835527) (lf 13355835527)) (node (lf 101166882300070) (lf 8855193843688383250456) (lf 101166882300070) (lf 101166882300070)) (node (lf 181425459003402) (lf 1107960283042971656) (lf 181425459003402) (lf 181425459003402)) (node (lf 140203907735727) (lf 1071939182068531222) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 87420906365067) (lf 981874339165716504) (lf 87420906365067) (lf 87420906365067)) (node (lf 16174686377) (lf 8043618171436002656284) (lf 16174686377) (lf 16174686377)) (node (lf 1744981) (lf 891789696731136012) (lf 1744981) (lf 1744981)) (node (lf 69827243499579) (lf 130849266024474) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 47832447000599) (lf 1144008874291871788) (lf 47832447000599) (lf 47832447000599)) (node (lf 12416639157) (lf 7379535399074901999670) (lf 12416639157) (lf 12416639157)) (node (lf 14564384981) (lf 78067741704206) (lf 14564384981) (lf 14564384981)) (node (lf 3514795) (lf 7785480228) (lf 3514795) (lf 3514795))) (node (node (lf 17044242358287) (lf 963883580894396494) (lf 17044242358287) (lf 17044242358287)) (node (lf 12819325087) (lf 135247849472033) (lf 12819325087) (lf 12819325087)) (node (lf 14967070879) (lf 81371645296660) (lf 14967070879) (lf 14967070879)) (node (lf 3195187) (lf 108859436351538) (lf 3195187) (lf 3195187)))) (node (node (node (lf 92919001391241) (lf 3244411) (lf 92919001391241) (lf 92919001391241)) (node (lf 11879686285) (lf 9150368770466037219352) (lf 11879686285) (lf 11879686285)) (node (lf 61028197523471) (lf 1125974681820938248) (lf 61028197523471) (lf 61028197523471)) (node (lf 16175194321) (lf 1107967979624415254) (lf 16175194321) (lf 16175194321))) (node (node (lf 82209907356971112272592904) (lf 963859940924637212) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 64324987412501) (lf 7527172388865490616350) (lf 64324987412501) (lf 64324987412501)) (node (lf 65426915254343) (lf 76969169731596) (lf 65426915254343) (lf 65426915254343)) (node (lf 14020102025498824769596) (lf 115456506216474) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 7896026205551489900690) (lf 900818892459933748) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 67624193450027) (lf 88520081489932) (lf 67624193450027) (lf 67624193450027)) (node (lf 6376087635) (lf 1071934784022020110) (lf 6376087635) (lf 6376087635)) (node (lf 3293461) (lf 1107976775717503014) (lf 3293461) (lf 3293461))) (node (node (lf 270365) (lf 1144031964036055126) (lf 270365) (lf 270365)) (node (lf 1564833) (lf 630578722407284744) (lf 1564833) (lf 1564833)) (node (lf 1826977) (lf 81367216242708) (lf 1826977) (lf 1826977)) (node (lf 3440961) (lf 137447141703730) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 1335431) (lf 3457359) (lf 1071972167820623954) (lf 1335431)) (node (lf 30239724216359) (lf 7600761203478323494936) (lf 30239724216359) (lf 30239724216359)) (node (lf 1468220762757849094) (lf 666607514997129224) (lf 1468220762757849094) (lf 1468220762757849094)) (node (lf 16577781927) (lf 8781596016378737475604) (lf 16577781927) (lf 16577781927))) (node (node (lf 9530605707) (lf 734173610343907344) (lf 9530605707) (lf 9530605707)) (node (lf 105015105872015) (lf 7600896311467144855576) (lf 105015105872015) (lf 105015105872015)) (node (lf 5436448785) (lf 1125974681821544456) (lf 5436448785) (lf 5436448785)) (node (lf 1684412239320891446) (lf 1125982378402840598) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 46731190542357) (lf 1144003926154002462) (lf 46731190542357) (lf 46731190542357)) (node (lf 34638307581975) (lf 7379535391378320605224) (lf 34638307581975) (lf 34638307581975)) (node (lf 135804250415255) (lf 945832895347048460) (lf 135804250415255) (lf 135804250415255)) (node (lf 9445881521099734106334) (lf 1125991174495322148) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 7969822190145161576584) (lf 1144014371850010678) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 4094074909) (lf 10804822042) (lf 4094074909) (lf 4094074909)) (node (lf 8389369941) (lf 7748524301755060109326) (lf 8389369941) (lf 8389369941)) (node (lf 3490077) (lf 130849266090026) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1543626759) (lf 3440993) (lf 1543626759) (lf 1543626759)) (node (lf 57727112241189) (lf 9371657641756916432920) (lf 57727112241189) (lf 57727112241189)) (node (lf 14027399367) (lf 747672307484540936) (lf 14027399367) (lf 14027399367)) (node (lf 138554573144268) (lf 82466727739414) (lf 138554573144268) (lf 138554573144268))) (node (node (lf 774704907479523466) (lf 734172511369134104) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 7583703085) (lf 9298086838244058185752) (lf 7583703085) (lf 7583703085)) (node (lf 50033618231379) (lf 7748299120674179547148) (lf 50033618231379) (lf 50033618231379)) (node (lf 113643749955258445145505848) (lf 91262820859930) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 117108525703317) (lf 783720904101576748) (lf 117108525703317) (lf 117108525703317)) (node (lf 1107989974220062870) (lf 7822320302841473335342) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 9076798001593970114710) (lf 666610817961197582) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3219847) (lf 945864778902454308) (lf 3219847) (lf 3219847))) (node (node (lf 85837127537679366701088780) (lf 1117002669690388552) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 4228341815) (lf 17247928356) (lf 4228341815) (lf 4228341815)) (node (lf 6376087639) (lf 675621310382129172) (lf 6376087639) (lf 6376087639)) (node (lf 3244331) (lf 7785480234) (lf 3244331) (lf 3244331)))) (node (node (node (lf 7305658333200028598407) (lf 3252619) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 101166882300040) (lf 6420241640352802766872) (lf 101166882300040) (lf 101166882300040)) (node (lf 1712333) (lf 7748380183268449107976) (lf 1712333) (lf 1712333)) (node (lf 9372026984762366017742) (lf 747680004871340054) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 113810124955787) (lf 1144003925751349272) (lf 113810124955787) (lf 113810124955787)) (node (lf 1378133375436881971) (lf 6715371534432717832222) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 12544200349672429731860) (lf 747674506507878412) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 140204713140411) (lf 115454224252954) (lf 140204713140411) (lf 140204713140411))) (node (node (lf 10256777031044749778950) (lf 900815593925050414) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 12416622761) (lf 7896107285733515526202) (lf 12416622761) (lf 12416622761)) (node (lf 14564368585) (lf 891790796242763790) (lf 14564368585) (lf 14564368585)) (node (lf 3211529) (lf 1108016358136594468) (lf 3211529) (lf 3211529))) (node (node (lf 86441664369572614550798358) (lf 1135020366734786638) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 17114325175) (lf 135247849914401) (lf 17114325175) (lf 17114325175)) (node (lf 17114587343) (lf 81367216193556) (lf 17114587343) (lf 17114587343)) (node (lf 3326259) (lf 1071972167417741362) (lf 3326259) (lf 3326259)))) (node (node (node (lf 756688309946753158) (lf 3375485) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 26941189349415) (lf 6862999526919656341528) (lf 26941189349415) (lf 26941189349415)) (node (lf 131405666967695) (lf 1071931485487251464) (lf 131405666967695) (lf 131405666967695)) (node (lf 1153054011731607728) (lf 82470351814678) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 79724190736521) (lf 1144003926019784732) (lf 79724190736521) (lf 79724190736521)) (node (lf 103366442524820) (lf 9150485867354883948574) (lf 103366442524820) (lf 103366442524820)) (node (lf 52232641470487) (lf 76973598916620) (lf 52232641470487) (lf 52232641470487)) (node (lf 2089087) (lf 7785480218) (lf 2089087) (lf 2089087))) (node (node (lf 1253401) (lf 963869287243235380) (lf 1253401) (lf 1253401)) (node (lf 67623924883483) (lf 76974471282700) (lf 67623924883483) (lf 67623924883483)) (node (lf 67626072694811) (lf 747675606824828942) (lf 67626072694811) (lf 67626072694811)) (node (lf 3326231) (lf 9076689888258703278118) (lf 3326231) (lf 3326231))) (node (node (lf 1319069) (lf 1144034163059310682) (lf 1319069) (lf 1319069)) (node (lf 1548449) (lf 5534662808028219293704) (lf 1548449) (lf 1548449)) (node (lf 2105561) (lf 1071938082556952596) (lf 2105561) (lf 2105561)) (node (lf 3547567) (lf 945864781184254022) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 89070240874630) (lf 3293523) (lf 1126015363751772242) (lf 89070240874630)) (node (lf 1324083581899038726) (lf 6641539518842936737816) (lf 1324083581899038726) (lf 1324083581899038726)) (node (lf 118210990497927) (lf 8781316786604770230280) (lf 118210990497927) (lf 118210990497927)) (node (lf 8121032745) (lf 1071938082557460500) (lf 8121032745) (lf 8121032745))) (node (node (lf 24740957921293) (lf 810737552788455440) (lf 24740957921293) (lf 24740957921293)) (node (lf 855780697969049742) (lf 9297996766251510611992) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 14027448525) (lf 7305550241306580729868) (lf 14027448525) (lf 14027448525)) (node (lf 136905775308983) (lf 1107967979625021462) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 29139004465157) (lf 819747502097350696) (lf 29139004465157) (lf 29139004465157)) (node (lf 93696104730989123407757334) (lf 8043618178033072422952) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 135804116164807) (lf 1107962482066784268) (lf 135804116164807) (lf 135804116164807)) (node (lf 9445881518900173848766) (lf 6979665956) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 50031738724379) (lf 954865386523361338) (lf 50031738724379) (lf 50031738724379)) (node (lf 8389107741) (lf 108860308766746) (lf 8389107741) (lf 8389107741)) (node (lf 8389369885) (lf 945833994053369870) (lf 8389369885) (lf 8389369885)) (node (lf 3440927) (lf 945864778902454314) (lf 3440927) (lf 3440927)))) (node (node (node (lf 4764917767) (lf 3539297) (lf 4764917767) (lf 4764917767)) (node (lf 57727112241161) (lf 6715371531134182948888) (lf 57727112241161) (lf 57727112241161)) (node (lf 119310502125705) (lf 747672307484622856) (lf 119310502125705) (lf 119310502125705)) (node (lf 1957999) (lf 1107967979624284182) (lf 1957999) (lf 1957999))) (node (node (lf 918828892453732493) (lf 783715955561054232) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 11879702701) (lf 9150548914451132366872) (lf 11879702701) (lf 11879702701)) (node (lf 120410953392339) (lf 9224038646573628030988) (lf 120410953392339) (lf 120410953392339)) (node (lf 140754200477880) (lf 1071947978161569818) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 954848893111279762) (lf 900814494413422636) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 3825655833) (lf 8043744282121173909550) (lf 3825655833) (lf 3825655833)) (node (lf 8120901719) (lf 675618012249899022) (lf 8120901719) (lf 8120901719)) (node (lf 3285391) (lf 1107994367903711268) (lf 3285391) (lf 3285391))) (node (node (lf 121506572181645) (lf 954875282128011340) (lf 121506572181645) (lf 121506572181645)) (node (lf 4228309039) (lf 1071947978161569825) (lf 4228309039) (lf 4228309039)) (node (lf 8523604055) (lf 7305586274501646270484) (lf 8523604055) (lf 8523604055)) (node (lf 3375405) (lf 1108016358136594474) (lf 3375405) (lf 3375405)))) (node (node (node (lf 40133315338245) (lf 3408249) (lf 40133315338245) (lf 40133315338245)) (node (lf 1342104577880973322) (lf 6641611576436974796824) (lf 1342104577880973322) (lf 1342104577880973322)) (node (lf 14832738445) (lf 9076545756577952743432) (lf 14832738445) (lf 14832738445)) (node (lf 9372026984762097385646) (lf 8781397859094644441110) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 7600842263877932630150) (lf 783715955829489692) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 1482805) (lf 7822176178857304195102) (lf 1482805) (lf 1482805)) (node (lf 14832804051) (lf 945832893064970252) (lf 14832804051) (lf 14832804051)) (node (lf 140204578660539) (lf 135247849472026) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 100615985504407) (lf 963865988708352046) (lf 100615985504407) (lf 100615985504407)) (node (lf 16711622825) (lf 9150539933640156676168) (lf 16711622825) (lf 16711622825)) (node (lf 14564270233) (lf 1107963581577773070) (lf 14564270233) (lf 14564270233)) (node (lf 3293455) (lf 1126035154961088548) (lf 3293455) (lf 3293455))) (node (node (lf 122606218043535) (lf 1080980469741125716) (lf 122606218043535) (lf 122606218043535)) (node (lf 516145) (lf 5534653800828964536328) (lf 516145) (lf 516145)) (node (lf 778329) (lf 1071938082556903444) (lf 778329) (lf 778329)) (node (lf 3408183) (lf 130849266532402) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1138699) (lf 3473789) (lf 1138699) (lf 1138699)) (node (lf 34637770743847) (lf 8043591147639215128600) (lf 34637770743847) (lf 34637770743847)) (node (lf 131406606491791) (lf 7748524298456525225992) (lf 131406606491791) (lf 131406606491791)) (node (lf 137455464243410) (lf 1125982378402398230) (lf 137455464243410) (lf 137455464243410))) (node (node (lf 114908697043081) (lf 810737553727979550) (lf 114908697043081) (lf 114908697043081)) (node (lf 12617949332) (lf 6715425583125804515368) (lf 12617949332) (lf 12617949332)) (node (lf 65427317907527) (lf 945832893065084940) (lf 65427317907527) (lf 65427317907527)) (node (lf 115457138711704186634616894) (lf 1108016358136594458) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 84628054252200188107210760) (lf 1135006073083625524) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 12752224443) (lf 1071934784021995534) (lf 12752224443) (lf 12752224443)) (node (lf 1126021967399051474) (lf 747675611254013966) (lf 1126021967399051474) (lf 1126021967399051474)) (node (lf 3473689) (lf 1071947978162110502) (lf 3473689) (lf 3473689))) (node (node (lf 29140078370853) (lf 1135043456478969976) (lf 29140078370853) (lf 29140078370853)) (node (lf 9445588753034933305504) (lf 639585916695986184) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 1892515) (lf 891794094777843732) (lf 1892515) (lf 1892515)) (node (lf 3293511) (lf 108859436630086) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 1409392645) (lf 3490133) (lf 135247850012776) (lf 1409392645)) (node (lf 127005338443943) (lf 7526983234382605828120) (lf 127005338443943) (lf 127005338443943)) (node (lf 1035945575462789254) (lf 675614713312362504) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 66527500509225) (lf 9076870022348193775636) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 42334217805837) (lf 918823943845543952) (lf 42334217805837) (lf 42334217805837)) (node (lf 1071961176664227982) (lf 9150485864056349065240) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 14027432137) (lf 9076437672385918910476) (lf 14027432137) (lf 14027432137)) (node (lf 9372063017957968232630) (lf 2818867226) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 10182981059645284720644) (lf 927833893154439208) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 105015642742935) (lf 9150485872852442087464) (lf 105015642742935) (lf 105015642742935)) (node (lf 122609976533143) (lf 9224479999337111142412) (lf 122609976533143) (lf 122609976533143)) (node (lf 1056889) (lf 137447141097508) (lf 1056889) (lf 1056889))) (node (node (lf 50031738707979) (lf 1116994973108994106) (lf 50031738707979) (lf 50031738707979)) (node (lf 16980091067) (lf 137447141023770) (lf 16980091067) (lf 16980091067)) (node (lf 14832804045) (lf 1071934784022577166) (lf 14832804045) (lf 14832804045)) (node (lf 3309861) (lf 1107994367903711274) (lf 3309861) (lf 3309861)))) (node (node (node (lf 11208302727) (lf 3309935) (lf 11208302727) (lf 11208302727)) (node (lf 89464347826477860678565896) (lf 7600815246673852039192) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 6107553869) (lf 945830694041714696) (lf 6107553869) (lf 6107553869)) (node (lf 69826438094895) (lf 82466727821334) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 43433863553039) (lf 900809545872900120) (lf 43433863553039) (lf 43433863553039)) (node (lf 11879686313) (lf 7379409283991684235292) (lf 11879686313) (lf 11879686313)) (node (lf 981902380739747986) (lf 9076473701182937939980) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 2056315) (lf 3355787290) (lf 2056315) (lf 2056315))) (node (node (lf 1237015) (lf 963864889196724268) (lf 1237015) (lf 1237015)) (node (lf 8120639541) (lf 8043618184630142189620) (lf 8120639541) (lf 8120639541)) (node (lf 5973385241) (lf 675618016410648590) (lf 5973385241) (lf 5973385241)) (node (lf 3350935) (lf 115456506216484) (lf 3350935) (lf 3350935))) (node (node (lf 990895282853224596) (lf 1117004868713644108) (lf 990895282853224596) (lf 990895282853224596)) (node (lf 8523341871) (lf 6979665953) (lf 8523341871) (lf 8523341871)) (node (lf 8523603999) (lf 9076473705580984451092) (lf 8523603999) (lf 8523603999)) (node (lf 3506477) (lf 1126035154961088554) (lf 3506477) (lf 3506477)))) (node (node (node (lf 40134926016521) (lf 3506553) (lf 40134926016521) (lf 40134926016521)) (node (lf 24741897609229) (lf 7600842268271616311320) (lf 24741897609229) (lf 24741897609229)) (node (lf 6375989319) (lf 74773770354696) (lf 6375989319) (lf 6375989319)) (node (lf 13577380161132323209264) (lf 891795194289405974) (lf 13577380161132323209264) (lf 13577380161132323209264))) (node (node (lf 1187857) (lf 900809546141335580) (lf 1187857) (lf 1187857)) (node (lf 33538661834773) (lf 6862999530218191224862) (lf 33538661834773) (lf 33538661834773)) (node (lf 14832803989) (lf 1107962482066227212) (lf 14832803989) (lf 14832803989)) (node (lf 9298289549712696230074) (lf 1107994367903711258) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 118209782145171) (lf 1135002774548742190) (lf 118209782145171) (lf 118209782145171)) (node (lf 33539064487979) (lf 630578723279699976) (lf 33539064487979) (lf 33539064487979)) (node (lf 6241869907) (lf 78068681310222) (lf 6241869907) (lf 6241869907)) (node (lf 3457297) (lf 945847186716246054) (lf 3457297) (lf 3457297))) (node (node (lf 999903581619609750) (lf 981902377450422358) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 96718788214909369626001440) (lf 630578717978099720) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 1827037) (lf 747678904822841364) (lf 1827037) (lf 1827037)) (node (lf 3506491) (lf 130849669234738) (lf 3506491) (lf 3506491)))) (node (node (node (lf 106507) (lf 3383707) (lf 106507) (lf 106507)) (node (lf 61027123585067) (lf 7600878297068635340824) (lf 61027123585067) (lf 61027123585067)) (node (lf 1071978770998018190) (lf 8781596009781667708936) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 8389566517) (lf 9076689879462610255894) (lf 8389566517) (lf 8389566517))) (node (node (lf 7674638256168252850312) (lf 918823944785068062) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 65424767508519) (lf 7896017203845363302440) (lf 65424767508519) (lf 65424767508519)) (node (lf 103366625961301253300994070) (lf 1107962482066341900) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 140204578889951) (lf 91262283989028) (lf 140204578889951) (lf 140204578889951))) (node (node (lf 119307280507029) (lf 918834390481076278) (lf 119307280507029) (lf 119307280507029)) (node (lf 16778756283) (lf 88520618442772) (lf 16778756283) (lf 16778756283)) (node (lf 137453719216338) (lf 1071934784022069262) (lf 137453719216338) (lf 137453719216338)) (node (lf 3244315) (lf 1071947978564812838) (lf 3244315) (lf 3244315))) (node (node (lf 3557105701) (lf 8043618164838932889616) (lf 3557105701) (lf 3557105701)) (node (lf 1736904) (lf 639585921662042120) (lf 1736904) (lf 1736904)) (node (lf 133056612319394) (lf 81371645493268) (lf 133056612319394) (lf 133056612319394)) (node (lf 3244363) (lf 9076870049835984470086) (lf 3244363) (lf 3244363)))))) (node (node (node (node (node (lf 141837671120900) (lf 3457357) (lf 115456506396754) (lf 141837671120900)) (node (lf 3557072901) (lf 6715317487938654404632) (lf 3557072901) (lf 3557072901)) (node (lf 1468220762757857351) (lf 666607514057605128) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 16040911047) (lf 891794097865015316) (lf 16040911047) (lf 16040911047))) (node (node (lf 221195) (lf 3539327) (lf 221195) (lf 221195)) (node (lf 97318524477583) (lf 9297978751853001097240) (lf 97318524477583) (lf 97318524477583)) (node (lf 5436465169) (lf 1107960283043528712) (lf 5436465169) (lf 5436465169)) (node (lf 69827109511223) (lf 1071939182069088278) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 115458788458643) (lf 1080953531370700830) (lf 115458788458643) (lf 115458788458643)) (node (lf 30239992635415) (lf 7896026211044618059816) (lf 30239992635415) (lf 30239992635415)) (node (lf 119311441748119) (lf 9224263826554996965388) (lf 119311441748119) (lf 119311441748119)) (node (lf 140204310388959) (lf 1071947978161569828) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 6789122479188201341064) (lf 1080963977066709046) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 4094124061) (lf 747680010172940310) (lf 4094124061) (lf 4094124061)) (node (lf 8389369947) (lf 1071934784022134798) (lf 8389369947) (lf 8389369947)) (node (lf 3391773) (lf 108856349179946) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1543577607) (lf 3318163) (lf 9224480053213180903534) (lf 1543577607)) (node (lf 26940786663461) (lf 8855148807692109463576) (lf 26940786663461) (lf 26940786663461)) (node (lf 57729259986953) (lf 675614718681071624) (lf 57729259986953) (lf 57729259986953)) (node (lf 16980517037) (lf 82465788215318) (lf 16980517037) (lf 16980517037))) (node (node (lf 112710479126669) (lf 1080953530431176720) (lf 112710479126669) (lf 112710479126669)) (node (lf 7583703087) (lf 7896134288639582126104) (lf 7583703087) (lf 7583703087)) (node (lf 16174948497) (lf 666609713483513868) (lf 16174948497) (lf 16174948497)) (node (lf 66528440393833) (lf 7784923162) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 117108525670547) (lf 1116985077504344104) (lf 117108525670547) (lf 117108525670547)) (node (lf 1107989974287311014) (lf 9150548923247225389096) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 9076798002144061571222) (lf 7305577264003856629774) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2105585) (lf 7785037860) (lf 2105585) (lf 2105585))) (node (node (lf 1286173) (lf 963880282359513160) (lf 1286173) (lf 1286173)) (node (lf 16980091053) (lf 7784923169) (lf 16980091053) (lf 16980091053)) (node (lf 16980353181) (lf 9076870019049658892302) (lf 16980353181) (lf 16980353181)) (node (lf 3326247) (lf 1108000964973576234) (lf 3326247) (lf 3326247)))) (node (node (node (lf 11208417415) (lf 3506545) (lf 11208417415) (lf 11208417415)) (node (lf 96768366002312) (lf 9150341748868272947224) (lf 96768366002312) (lf 96768366002312)) (node (lf 181425459019786) (lf 1125974681820889096) (lf 181425459019786) (lf 181425459019786)) (node (lf 132507191861423) (lf 82471157006358) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 96217938927759) (lf 1080953530968047640) (lf 96217938927759) (lf 96217938927759)) (node (lf 16174686353) (lf 6346436652957855711262) (lf 16174686353) (lf 16174686353)) (node (lf 48933972369429) (lf 945832893064888332) (lf 48933972369429) (lf 48933972369429)) (node (lf 1702428837122097210) (lf 7784972314) (lf 1702428837122097210) (lf 1702428837122097210))) (node (node (lf 30238650327047) (lf 810743601377476654) (lf 30238650327047) (lf 30238650327047)) (node (lf 12416639145) (lf 9150422830154240180278) (lf 12416639145) (lf 12416639145)) (node (lf 14564384969) (lf 747675606019424270) (lf 14564384969) (lf 14564384969)) (node (lf 3547567) (lf 135247849914404) (lf 3547567) (lf 3547567))) (node (node (lf 34636696838159) (lf 981897979403911246) (lf 34636696838159) (lf 34636696838159)) (node (lf 17114325179) (lf 137447141163041) (lf 17114325179) (lf 17114325179)) (node (lf 14967038159) (lf 1125981278890573844) (lf 14967038159) (lf 14967038159)) (node (lf 3227955) (lf 1107994367903711282) (lf 3227955) (lf 3227955)))) (node (node (node (lf 110511187435657) (lf 3277179) (lf 110511187435657) (lf 110511187435657)) (node (lf 12684992653) (lf 9297942723055982067736) (lf 12684992653) (lf 12684992653)) (node (lf 100949364644900102929432590) (lf 891787497708077064) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16175194289) (lf 1125982378402332694) (lf 16175194289) (lf 16175194289))) (node (node (lf 82209907429036952849072140) (lf 981874339434151964) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 64324987297813) (lf 7822320294045380313118) (lf 64324987297813) (lf 64324987297813)) (node (lf 48934106488855) (lf 891789696731267084) (lf 48934106488855) (lf 48934106488855)) (node (lf 16980599005) (lf 1108000964973576218) (lf 16980599005) (lf 16980599005))) (node (node (lf 7896026202252887867526) (lf 918833290969448500) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 32439015923739) (lf 76974471200780) (lf 32439015923739) (lf 32439015923739)) (node (lf 6376087579) (lf 78073110495246) (lf 6376087579) (lf 6376087579)) (node (lf 3211543) (lf 7748524314949199642662) (lf 3211543) (lf 3211543))) (node (node (lf 270361) (lf 1080983768276009050) (lf 270361) (lf 270361)) (node (lf 2105535) (lf 9076428662987640897544) (lf 2105535) (lf 2105535)) (node (lf 1810649) (lf 891794094777778196) (lf 1810649) (lf 1810649)) (node (lf 3473729) (lf 1126035154961088562) (lf 3473729) (lf 3473729))))) (node (node (node (node (lf 1204363) (lf 3195219) (lf 9076870056433054236754) (lf 1204363)) (node (lf 30239321546759) (lf 6198817661073102192664) (lf 30239321546759) (lf 30239321546759)) (node (lf 118211393167559) (lf 7305577260705321746440) (lf 118211393167559) (lf 118211393167559)) (node (lf 15503777959) (lf 945837293393559572) (lf 15503777959) (lf 15503777959))) (node (node (lf 1155085) (lf 756694357259911184) (lf 1155085) (lf 1155085)) (node (lf 131404458746023) (lf 7896044216647034552344) (lf 131404458746023) (lf 131404458746023)) (node (lf 7583965257) (lf 639588115316588556) (lf 7583965257) (lf 7583965257)) (node (lf 1684415537855774774) (lf 1071939182471790614) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 29138736029701) (lf 774711505823563816) (lf 29138736029701) (lf 29138736029701)) (node (lf 65425170161687) (lf 7600896320263237877800) (lf 65425170161687) (lf 65425170161687)) (node (lf 122609976631495) (lf 9076743917160580661260) (lf 122609976631495) (lf 122609976631495)) (node (lf 9445881521099734106302) (lf 3355787300) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 7969822190145161560200) (lf 900822190994817082) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 8389107765) (lf 8657338394) (lf 8389107765) (lf 8389107765)) (node (lf 6241820701) (lf 891790798524825614) (lf 6241820701) (lf 6241820701)) (node (lf 3522845) (lf 7785037866) (lf 3522845) (lf 3522845)))) (node (node (node (lf 2617368583) (lf 3473761) (lf 2617368583) (lf 2617368583)) (node (lf 26940786663433) (lf 6346436649659320827928) (lf 26940786663433) (lf 26940786663433)) (node (lf 14564270279) (lf 74770146344968) (lf 14564270279) (lf 14564270279)) (node (lf 138554573144236) (lf 891795194289274902) (lf 138554573144236) (lf 138554573144236))) (node (node (lf 918820095555379338) (lf 734173610880778264) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 3288670225) (lf 9371873814539030609944) (lf 3288670225) (lf 3288670225)) (node (lf 185823237144659) (lf 666609717644263436) (lf 185823237144659) (lf 185823237144659)) (node (lf 113643749955257345633878072) (lf 891803990382395418) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 117110136316053) (lf 810742501865848876) (lf 117110136316053) (lf 117110136316053)) (node (lf 1515577) (lf 7896107279136445759534) (lf 1515577) (lf 1515577)) (node (lf 1777753) (lf 675618011176157198) (lf 1777753) (lf 1777753)) (node (lf 3227907) (lf 108858631045156) (lf 3227907) (lf 3227907))) (node (node (lf 85837127663781805736280084) (lf 1135017068199903304) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 4228341807) (lf 135247849357345) (lf 4228341807) (lf 4228341807)) (node (lf 8523604059) (lf 6124994653782087483412) (lf 8523604059) (lf 8523604059)) (node (lf 3260715) (lf 135247849914410) (lf 3260715) (lf 3260715)))) (node (node (node (lf 1122313) (lf 3277175) (lf 1122313) (lf 1122313)) (node (lf 32438747504683) (lf 7379472332187444281368) (lf 32438747504683) (lf 32438747504683)) (node (lf 14027432077) (lf 747672311913824264) (lf 14027432077) (lf 14027432077)) (node (lf 9372026984762366017710) (lf 7305658333195195957270) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 113811198828687) (lf 734173611149213724) (lf 113811198828687) (lf 113811198828687)) (node (lf 168228903354419) (lf 6862945487022662680606) (lf 168228903354419) (lf 168228903354419)) (node (lf 12544308438262711230484) (lf 76968632811532) (lf 12544308438262711230484) (lf 12544308438262711230484)) (node (lf 139105067229371) (lf 6979731482) (lf 139105067229371) (lf 139105067229371))) (node (node (lf 10256777044238889312262) (lf 918829992434565166) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 12416622745) (lf 8043708259921224646714) (lf 12416622745) (lf 12416622745)) (node (lf 16711885013) (lf 945833992576516110) (lf 16711885013) (lf 16711885013)) (node (lf 3326217) (lf 1126030756914511908) (lf 3326217) (lf 3326217))) (node (node (lf 86441664369572614550798350) (lf 1144027565989544014) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 12819226783) (lf 135248588226664) (lf 12819226783) (lf 12819226783)) (node (lf 14966972575) (lf 891794094777729044) (lf 14966972575) (lf 14966972575)) (node (lf 3391797) (lf 115456506216498) (lf 3391797) (lf 3391797)))) (node (node (node (lf 900803498022609030) (lf 3391869) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 26941189349391) (lf 7379508360984463310872) (lf 26941189349391) (lf 26941189349391)) (node (lf 131406606491847) (lf 74774575726600) (lf 131406606491847) (lf 131406606491847)) (node (lf 16846348531) (lf 1071939182068645910) (lf 16846348531) (lf 16846348531))) (node (node (lf 114908697059469) (lf 756694358199435294) (lf 114908697059469) (lf 114908697059469)) (node (lf 12617973941) (lf 9298059819944828796958) (lf 12617973941) (lf 12617973941)) (node (lf 65426781003847) (lf 1107962482066276364) (lf 65426781003847) (lf 65426781003847)) (node (lf 69827243729007) (lf 135247849914394) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 13745439023113) (lf 981883685752750132) (lf 13745439023113) (lf 13745439023113)) (node (lf 94905178124558541550665770) (lf 141296639705100) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 8255135771) (lf 7305658328797149446158) (lf 8255135771) (lf 8255135771)) (node (lf 3375385) (lf 945847188192903206) (lf 3375385) (lf 3375385))) (node (node (lf 1319065) (lf 1117024659922944112) (lf 1319065) (lf 1319065)) (node (lf 1515697) (lf 639585915622244360) (lf 1515697) (lf 1515697)) (node (lf 9445732885817342951584) (lf 81371645427732) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3211591) (lf 9076743949046417866822) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 872488965) (lf 3342675) (lf 9224480037820018114642) (lf 872488965)) (node (lf 1324087979945549830) (lf 6715326495137909162008) (lf 1324087979945549830) (lf 1324087979945549830)) (node (lf 1035945575865450695) (lf 666607519426314248) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 66528037642313) (lf 81371645935636) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 42333143965709) (lf 819744752043212816) (lf 42333143965709) (lf 42333143965709)) (node (lf 1071961176731410598) (lf 9371783742546483036184) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 14027448521) (lf 639588119879991308) (lf 14027448521) (lf 14027448521)) (node (lf 140204310192311) (lf 1125982378402938902) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 46731190509573) (lf 837761900606865448) (lf 46731190509573) (lf 46731190509573)) (node (lf 101717107859607) (lf 7822320299542938452008) (lf 101717107859607) (lf 101717107859607)) (node (lf 118211661586583) (lf 1125976880844701708) (lf 118211661586583) (lf 118211661586583)) (node (lf 2105473) (lf 130849266024484) (lf 2105473) (lf 2105473))) (node (node (lf 32437673615371) (lf 963872585778118714) (lf 32437673615371) (lf 32437673615371)) (node (lf 12685107381) (lf 115459526115354) (lf 12685107381) (lf 12685107381)) (node (lf 14832853205) (lf 8781596013080202592270) (lf 14832853205) (lf 14832853205)) (node (lf 3473695) (lf 108858631045162) (lf 3473695) (lf 3473695)))) (node (node (node (lf 4765048839) (lf 3211631) (lf 4765048839) (lf 4765048839)) (node (lf 57727112224777) (lf 6862945483724127797272) (lf 57727112224777) (lf 57727112224777)) (node (lf 14027399305) (lf 74769609555976) (lf 14027399305) (lf 14027399305)) (node (lf 69826572574799) (lf 1125982378402201622) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 1171471) (lf 810737553325326360) (lf 1171471) (lf 1171471)) (node (lf 11879702697) (lf 9371909843336049639448) (lf 11879702697) (lf 11879702697)) (node (lf 118211795902611) (lf 675616912335618060) (lf 118211795902611) (lf 118211795902611)) (node (lf 1153058410315055288) (lf 91267250044954) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 954862087250813074) (lf 918828892922937388) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 8120639543) (lf 6863008549512073887796) (lf 8120639543) (lf 8120639543)) (node (lf 5973401625) (lf 675618012786769934) (lf 5973401625) (lf 5973401625)) (node (lf 3293443) (lf 1126008766681628708) (lf 3293443) (lf 3293443))) (node (node (lf 121508719730837) (lf 963882481382768716) (lf 121508719730837) (lf 121508719730837)) (node (lf 4228309023) (lf 10804936746) (lf 4228309023) (lf 4228309023)) (node (lf 6376054815) (lf 675621314945531924) (lf 6376054815) (lf 6376054815)) (node (lf 3391789) (lf 1126030756914511914) (lf 3391789) (lf 3391789)))) (node (node (node (lf 22541666164741) (lf 3424633) (lf 22541666164741) (lf 22541666164741)) (node (lf 1417261) (lf 6715398552731947221016) (lf 1417261) (lf 1417261)) (node (lf 1679501) (lf 9224119709167897591816) (lf 1679501) (lf 1679501)) (node (lf 9372022478413690945710) (lf 747680009300525078) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 7600842271574581174410) (lf 810737553593761820) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 31339638579237) (lf 9150341752166807830558) (lf 31339638579237) (lf 31339638579237)) (node (lf 121510330785941) (lf 76972793561100) (lf 121510330785941) (lf 121510330785941)) (node (lf 9372081034555501134042) (lf 137447141163034) (lf 9372081034555501134042) (lf 9372081034555501134042))) (node (node (lf 118208171548823) (lf 981880387217866798) (lf 118208171548823) (lf 118208171548823)) (node (lf 16711622809) (lf 9150548940839411433544) (lf 16711622809) (lf 16711622809)) (node (lf 16711884953) (lf 1125977980355690510) (lf 16711884953) (lf 16711884953)) (node (lf 3375377) (lf 891803990382428198) (lf 3375377) (lf 3375377))) (node (node (lf 122608365592727) (lf 1117009266760155220) (lf 122608365592727) (lf 122608365592727)) (node (lf 499745) (lf 630578717038575624) (lf 499745) (lf 499745)) (node (lf 761945) (lf 81371645378580) (lf 761945) (lf 761945)) (node (lf 3506487) (lf 7785480242) (lf 3506487) (lf 3506487)))) (node (node (node (lf 1006739467) (lf 3506557) (lf 1006739467) (lf 1006739467)) (node (lf 25841409253391) (lf 9150395792063801491480) (lf 25841409253391) (lf 25841409253391)) (node (lf 999913480378695822) (lf 891787499989942280) (lf 999913480378695822) (lf 999913480378695822)) (node (lf 68727597867093) (lf 7748524306153106620438) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 114910844559497) (lf 819744752982736926) (lf 114910844559497) (lf 114910844559497)) (node (lf 1499191) (lf 7379508369780556333096) (lf 1499191) (lf 1499191)) (node (lf 52232641372183) (lf 76972793675788) (lf 52232641372183) (lf 52232641372183)) (node (lf 115457138711704186097745982) (lf 1126030756914511898) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 84628054252200188107194376) (lf 1144013272338382900) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 137451705696443) (lf 88520618360852) (lf 137451705696443) (lf 137451705696443)) (node (lf 122060556427474) (lf 9224119712466432475150) (lf 122060556427474) (lf 122060556427474)) (node (lf 3490073) (lf 91267250585638) (lf 3490073) (lf 3490073))) (node (node (lf 24741763391493) (lf 1144050655733727352) (lf 24741763391493) (lf 24741763391493)) (node (lf 14295867593) (lf 639585917232857096) (lf 14295867593) (lf 14295867593)) (node (lf 1990891) (lf 945837291111596052) (lf 1990891) (lf 1990891)) (node (lf 3342663) (lf 1107994367903989830) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 2483134469) (lf 3359063) (lf 137447141703784) (lf 2483134469)) (node (lf 8486285992611741450374) (lf 7600770210677578252312) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1035945575865442438) (lf 6124994647185017716744) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 1958123) (lf 9224443974938138624020) (lf 1958123) (lf 1958123))) (node (node (lf 86321394720907) (lf 927831143100301328) (lf 86321394720907) (lf 86321394720907)) (node (lf 1450033) (lf 9298059816646293913624) (lf 1450033) (lf 1450033)) (node (lf 16174948557) (lf 5534689831825006821388) (lf 16174948557) (lf 16174948557)) (node (lf 9150697582724241866934) (lf 3355738138) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 86321931657363) (lf 954855490918711336) (lf 86321931657363) (lf 86321931657363)) (node (lf 135802505322663) (lf 9298059825442386935848) (lf 135802505322663) (lf 135802505322663)) (node (lf 135804653068439) (lf 5534689832924518449166) (lf 135804653068439) (lf 135804653068439)) (node (lf 1056881) (lf 108856349179940) (lf 1056881) (lf 1056881))) (node (node (lf 10404224882845128286218) (lf 1135009371618508858) (lf 10404224882845128286218) (lf 10404224882845128286218)) (node (lf 12685058221) (lf 137447611514906) (lf 12685058221) (lf 12685058221)) (node (lf 16980353237) (lf 78073111052302) (lf 16980353237) (lf 16980353237)) (node (lf 3211559) (lf 1126008766681628714) (lf 3211559) (lf 3211559)))) (node (node (node (lf 13355786375) (lf 3342703) (lf 13355786375) (lf 13355786375)) (node (lf 97318121824393) (lf 7822176175558769311768) (lf 97318121824393) (lf 97318121824393)) (node (lf 6107537419) (lf 74773770305544) (lf 6107537419) (lf 6107537419)) (node (lf 1648379043718479918) (lf 891795194289356822) (lf 1648379043718479918) (lf 1648379043718479918))) (node (node (lf 43433863667727) (lf 927831143637172248) (lf 43433863667727) (lf 43433863667727)) (node (lf 11879686289) (lf 6420223628153316507676) (lf 11879686289) (lf 11879686289)) (node (lf 1089988771796639890) (lf 76968230076428) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 69827377979483) (lf 108856349114394) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 17044108140551) (lf 981879287706239020) (lf 17044108140551) (lf 17044108140551)) (node (lf 3825541145) (lf 7822320306140008218676) (lf 3825541145) (lf 3825541145)) (node (lf 8120901705) (lf 8781325797102559870990) (lf 8120901705) (lf 8120901705)) (node (lf 3416479) (lf 1108000964973576228) (lf 3416479) (lf 3416479))) (node (node (lf 990895282853224588) (lf 1135019267223158860) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 8523341855) (lf 7784972321) (lf 8523341855) (lf 8523341855)) (node (lf 14967070935) (lf 9224047658170929299476) (lf 14967070935) (lf 14967070935)) (node (lf 3457327) (lf 945864778902454322) (lf 3457327) (lf 3457327)))) (node (node (node (lf 40134926082057) (lf 3539321) (lf 40134926082057) (lf 40134926082057)) (node (lf 90671650296583557193433100) (lf 7822203197156533583896) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 7449731143) (lf 1071931485487185928) (lf 7449731143) (lf 7449731143)) (node (lf 13577380161132323012656) (lf 945838390623158294) (lf 13577380161132323012656) (lf 13577380161132323012656))) (node (node (lf 26939175854089) (lf 918823944650850332) (lf 26939175854089) (lf 26939175854089)) (node (lf 64325524299827) (lf 7379508364282998194206) (lf 64325524299827) (lf 64325524299827)) (node (lf 990910679573217428) (lf 1125976880844144652) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 9372076526007534436538) (lf 1126008766681628698) (lf 9372076526007534436538) (lf 9372076526007534436538))) (node (node (lf 118209782210711) (lf 1144009973803499566) (lf 118209782210711) (lf 118209782210711)) (node (lf 33539064487963) (lf 74769206878216) (lf 33539064487963) (lf 33539064487963)) (node (lf 67626206978131) (lf 891790796242845710) (lf 67626206978131) (lf 67626206978131)) (node (lf 3490065) (lf 91266444836902) (lf 3490065) (lf 3490065))) (node (node (lf 999903581619609742) (lf 1080981569252753494) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 1564861) (lf 7305541231908302716936) (lf 1564861) (lf 1564861)) (node (lf 1827033) (lf 747678908983590932) (lf 1827033) (lf 1827033)) (node (lf 3350935) (lf 1108016358136594482) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1812062219) (lf 3408255) (lf 1812062219) (lf 1812062219)) (node (lf 61026049810447) (lf 7822239225953552613400) (lf 61026049810447) (lf 61026049810447)) (node (lf 1712209) (lf 945830696323792904) (lf 1712209) (lf 1712209)) (node (lf 68727329169461) (lf 945838392099880982) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 7674638256168252833928) (lf 927831144039825438) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 65424767508503) (lf 8043591156435308150824) (lf 65424767508503) (lf 65424767508503)) (node (lf 103367511432038939215151126) (lf 1125976880844259340) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 140204578889919) (lf 91262820859940) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 119307280507017) (lf 927841589735833654) (lf 119307280507017) (lf 119307280507017)) (node (lf 16778772667) (lf 81372517793812) (lf 16778772667) (lf 16778772667)) (node (lf 137453853434066) (lf 78073110544398) (lf 137453853434066) (lf 137453853434066)) (node (lf 3277083) (lf 9076870032243798425638) (lf 3277083) (lf 3277083))) (node (node (lf 2751766533) (lf 5829873772398985314328) (lf 2751766533) (lf 2751766533)) (node (lf 1736908) (lf 9076437670186895654920) (lf 1736908) (lf 1736908)) (node (lf 958569) (lf 1107966880112853012) (lf 958569) (lf 958569)) (node (lf 3260747) (lf 1107994367904088134) (lf 3260747) (lf 3260747)))))))
set_option maxRecDepth 524288 in
private def p39208 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x32a40e288af027a329c1b3862114320f041e186cf142e284c2fe830b04fe18343048e1ca20704f488150dd838a04f405b90dd0242283c892912387d60932090c1ef024143760d3813d21ba2dbc892839722462862892cbbb2247333c1b38cd0a23b18843184b6f8266328a5b5c2bd073e2dbc5b583f4a2230af41cf8268a1bb069c09e90f9222214bc2a885550aae152c56c8ae915ce2bb41c8858f0e3a06cc3c387890e7e1d04415881b09c613321f2d0dd07c92b861c68ae0a1bb03740d3800f21b904860c390f9223a04842aa838d15bd44860f790f90bda0fd288ec1ef030e43e409081230aaa155c56f8ae715da0cf42c7867b223306cc175878910b21f4288ac66f0bf944460f79121030d443605b81eb221a07621f2c1c5027a014402980df03d202dc00c801700360f9419783e107d2445c1ba9107070e2bac507834d068e28545708a1687cb0f940d381c5027a015402880df03d2037405b8019002e006c02791152206443450d911107be37346e582ed06ce285450c86cf871a0f7c1d5837d07821b3c50b8a2b06624352886d10d032a446288ac1a7027a445c8818a1b222237346ed866f065237641858a16a22304d40999109221f0fdc05a5109873e0bba881d0f92183154488743e5834e071409e805100a6037c0f480b70032005c00d83e507c20fa488b8375220e2bac507834d068e04cc50a8a1705923732575c387065e0d3c1a9834915962b34570c2c9075a430417443e58426069c0e2813d00aa014402980dd016e006400d804f07ca37346e58dc922360d9c0f98ae1016a02b4004911d222e440c50d8a1907ee0e5c1ce8a21142a28ac33f8dd695c302dc88483e322510f960d381c5027a0154028805301ba02dc02783e5016a2b841ef912b034e04f487c8551222204e2570c1a7222e445488b81a721f215442aa813915d606545dd839715c10f9605b912307be0f8c1f2912522570bbc0995129a21a449e1268a0ea24b43e42ef855503b609345685123a22e448450782bd049944860f790f90bda15442aa813915a2447e1cf82bd07e9442688b8bbb0732442288ec3e3027a446c0e280b7221a283c50d8a19093a0f041e18a13017a287c12582230c1e182423c511b83de061a575c12f21f2152c25f85df0bce15542bb8aeaa2330f9405b81db079e177c2e285cf21f2298c05e8aa8a22f07ac0ec5115826a0fdc50d5111827a4442889c6210bf9444609790f9221f15541fe510d87ca02dc0ed83c5079e177c2e790f922172a3405e8a5897770dd45dd81d9221328640c68ae0a20f2b3c1a98a18a20b1e341ee87450fd1440e1ba8bbb03b2061c50c4bbb83d607bc50c4b1f9492063458f4bb797762edc1fa4adb87820dd2509cadb031a284a880c4b3211f423c3b350ff8efe43f641d87aea1f711242224735834a1dfc39a87af04a94176221905d04a506360f78555031943e60f7818c809b1834305804d00291e7e847879ea1ef1ff440850f580060694363878121e7209c43450f18186439c3f850ef8c0e17f2876c39521a943ae06190e98f42439e42687528df31c642da86f889c713b427185daa1cb18142fe50e38fde1cb43fd8442a1c31bec30286a2a1bf145426147d990fa1f6286ec457015d433608190cca1b7181c7a150d98e3216e437c50d78e321be286ac71b0b2a0f740d990d38fc643464388786a19f1c7c330876987ba210c42287e68427084c0e2805100a6000486783070ed1433e00d8f0ea19b136426050cb800606943bf873521931ffc22350c7902221964268864a18b115c05a476982961da439a87a3042d207e43e881e901721f440542138426014c13b800300020c34128421381be07a400c801700360e4410985d983661e2c3a187bb04c50c3683287aa84270714028805304ee084c17d830d0722006c00b81e901be17643dbc3dd0fc61cfc3db8262a187181434f50c18f9e1f4439f87410fc61e241ee85d90365084e0008213029642fe3d190bd90761da285dd0a308111fd641387f4a173111c85bd05d04a942d6040827704a942ce00e90b1a112001c833877ca15f070c0d250ad8fee095439ec73d0f6542ae3d88739800e1cde39c8736a153111c82e9042a09f413c20447a78e7a1e9a853c7a7081a1cf43fb475190c61d42839d0730431429628b804902d5428e3fa88270f49428626283fea13f102484ec42107f5426e848840ca1330dd436c509789de42562069093896642463f7908f90c6203a3fec84d0ff9423618482d2a117204425850898352068a843c30909de41ea842c03b0029420e1689079096120564138814a10320ec409507f806e085a83ec27904a141ee25982d320f3205441387caa0ef00bc1408218a0eb218c3e250738f3e1cb43e282d2a0e340d43e2506f85c60b42836c83b0f9141ae2229069800e1ff4833c84d0e5d419681a8214a0c71ec439c880120c3022422250578116415a82fd05b088d41763d8905b904e200282cc087088d415e0228014a0ab022412a505388be4146223840d209f40fc3fd504d86ce0b4a825c517083d41260208014a08f022c01c8014a08b022c00a5043810a0952820c7b104a940fe43187eea07b21343d6503b8a2e130a81cc2792066086481bc7ab206b218c3cf5033810a09e412a5031806e0862817c1f3052940b624782b10c361982815c21b0489) (ReplayFast.packedGroup 6 0x28165048a9314f22a5c54a833d077243524ffca75140a29cc53b8589035614d44ff4aff8e322a2a57dc21b06492a2e53d8a6f033e2a2a3e7c13d016e013c3e78ad587c2445a569cb13162a04845884ac795fe2bec0908afc943b0a5414d860904411d9e83a876690af1d0442b41ad835a27fe2ed878710e220aa3e7c1eb027a43e42ef81da8ef72d5459f8b490e3a0dea090c5830241133688281aa829b16042cd85a1144a2884090c5ad099902860f480e101be014c0288055038a048405080b7027a0f8488b814d141e0d54514801b00320d3450a8347142e1c740cf91070e5b0fa41ba419f875a0dea0a6c3f107d20cbc09e80190036013c0018001069e0d4c1a4835715762b445668acb15ae15540c4812d15aa19ec29d830f07160e0c563819f01561dec569872d0b161d9c1bc814c861f1c7417587cf0e7e1f8c42a83dd061e1aaa418c5a103b316941ff40ab83da169405581be8143013c00d8017003207a407080df00a6014402a81c5024209ec0ec8b6f0141133629884ad0bb6133440cc82b10e220623dec7451062176a12fcf3509e23cfa050c1c500a2013c00d8017003207a407080df00a60154090827b03b227fc0f68a0f04be0e8405081bd0b4216942d38b6b143a28ac50887b987262022050c1c500a2013c00d8017003207a407080df00a60154090827b03b227fc12f83a103da286c50788af027a02dc092813114422dac508826307ea0adc50980bd143e1ee43de8a1d0b4a02840df47bd8b161ef2050c49701420054209843b1037177c23b47b9809e014402a813d00a6283c4ff83a10036005c0988b6b14220e145dd42638e461c945158a290b1a0e4c33b853b099e098c40d88590f712dae5b58aef81560ffa12fc04f0036005c00c81e901c2037c029805100aa0714090827b03b2283c4ff8a1515de097c89181ed037a0fd42d285a7057a28745158a11071e202212fc1c500a2013c00d8017003207a407080df00a60154090827b03b2283c891825ea25314bc2a385530a9a288c5148a21067a19ec2c68378901316443dec26308961ef43ddc8331011097e0f480df00a20714090804f0036005c00c80e100a6015413d81d9142a2bbc4ff81ed1436283c09e83f5057a0b1415b8a11144e284c1c5871f017a287c12f8e1d037e16042d085a7144228ac33f82630dca1eec42288749c3b07b40da8e1c84bf1c7c1c580170036000c00085ab0b8217342e38a25145a288c1de8639224e052c3b3872d0ef6067c12786c504be1bdc86e87b4a24f0cc4345912587ba435c886c7e121bb21f443d4e1d892e28542f7852f0a8e154c2a68a23145204dc510833d020619ec1bc85830aee2892577c0190036000c00087170e421c8c3928a2d145628a41c78679067a0bac3e7873f0fc60f741d983b9033e052c3bd8aed90c61d9a575c7170e421c8c3928a2d145628a41de8ae9871e0cf4573c6790d9d0766027801b002e00640f480e101be014c0288055038a048413d813d016e07ac0ec81db079e173c5728a31017a28f2572c3e3009e0932570c6870d162ad256fc56b1e810dee1c1833105920f741bd82e895b321c43e74acf94d202f45574abd94ae02f453e4a0d94aa02f45384a03940602f4506427b827a02dc0f7818721f214bc2ef85e70bda15442aa85570a96076c5688ae915ce2bb455e871d02562b7c33d833d04f60de42c5858d15ca2bbc1d483f5037e0eac0558ad907161b3e17583dd06f71f3c43887e286f31c7426788190e7e20ac42a85db09f21aaa13dc2bd056e2b64509838b05d61f3c3e8873f0e821f8c3dc83dd04f6097a090c1c5027a014402980df03d202dc00c80170036048435e837b065e0f841f491170d9e283c1a68347142a285c5708379220d1b3e1f483e106a62bac1bc8ace86f704840e2813d00aa014402980b70032005c00d804f221a440c507837b0d9e328a35cc5530d711b3e02786cf002e006c0278e1d224a0e5c50c836b19a138760d380170036000c099813b020613146688cd506d615b4652c4b1034a2df6408877d909a1df21bdc04f00a204f488681c50242440c1bd804f00a2014c5b7ca0f0d9f0f8c12645d9867a43521bdc04f00a244340298a0f034e037400c801b0d9e0dec2ec839714320db46e5437b86f60e5c50c836d06d63c3a1bdc6bd034e2dbc09a83ff020611541bd4b6f89b213741bdc37b0afa28640ca8a248d9f014402a8a1b00a6283c06e80190036013c1f291230bb32df45c083f5057a43121f2c1330276003c109c3f7015d048610981a7038a04f402a805100a6037c07081e9016e006400b801b009e0f9409083e1222e17643678a0f14360d3450a838d194a328a367c01300160d4c1a48acd199a334436782208bb3069c2ec8a0f069a2dba2ecc3f107de0fa40d3813d069e0d4c5688acb0aaa0e340c4813904d22b1c1fb85d915a51b3e185860d19b904861f281c5027a0154028805301c207a400c80170036013c88690dd07c61b3c090912685e30f7c1784ca582760fdc50e859303661e2c3a1880708951b3e027801b002e00640f480e101be014c028805507ca04f488690dd07be069c0e2910314361b3c5b782f1034e04d4508839107ee28742ecc5930bb11b3e884804f00a204f488681c50036005c00c81e901c2014c02a83e501be084c86e9103034e04cc50a8cb5194a)) (q (ReplayFast.packedGroup 6 0xe2c3db437b867a1c741bd424b892e103c21d41ad8e4a1aea09dc04f0036005c00c80e101be014c028805503b6013405180a1027606ae15b824c829b0adc10d824a827728540f6813d03d20bfc509813b029a179c8948a2b075206f20a6ca1515d6125c0f681ad144606ac35d8a290e3a05320d5c8af03550fc61cd829b83da06f20d5c4970876104c2088223049104ee50a8aeb03da04ec2ef85e7225228ac1d48e1d037d04ee0f68a1515d604ec514871d092e06b451181ab029b0a6c0a685ee85370cf438e85ab0b8217345128a2d0d0a0ef414d82e914320dee1c186c50f9d0ba60f6839b07820fd214dc3bd067a1c7415e82c51422289c1c58639224906b624b81ed0b8e20c42f741ab942a07b4575813b14521c7419e8497144614d40d58a210cf60de40908581140628920d5ca29142e288c344849703da16842f785cd152504ee2a986ba814707b409e81e9030e43e40c6812b025a047c2ef85e70aae152c05180b9038e04ec15b829b04f606ac0d68331067a2d2a13dc3c915f506b60d581ad04f61c745ab814916950a6e1cd83c3224109ee1bd877b07062d2c33d86ce835b2d140a48b4c83572ce40a48b40827707a45968b2f16661c740908b3102532ae42bb40a3834e09ea026c1db01420154028805301be07a400c801701460cbc026812914722b44560834f06ae071c57b813b163904a6197834d06a60d545378a1b141606b454e404d81460fbc1f0832f03b6028409e805100a6037c07081e9016e006400b801b009e04a40d58a0f1162280405c81c7017628c451e8213099a0e34519834506a228d414a829b029218243258a410442151c2e3840f0a560024005804c8427125c1f983ef0e321c7c5258a450c9619b20d5c3f1065e04f40f480dd016e15541a7834906ae062410981ab038e02ec1748cbf0bc60fcc1f883ef07c20f9427180af001228722f1c3ef07c240ba271c49707ee11542f281390bde2e3c08185cd0b8e3a8c34e8ad3158e3aa41bd84f3160d0f961f483e106e90ba657c8b2102762b0a0d5cabb15962b5c566838d0e3a06ac3c387890e7e1d043f187d107ba0c0c174421383d2084c05c81c715e22afc09d8af284272aec5658ad7159a2b241c6871d076a1332094c0a10032006c0948dc0835b071c09dc38d0e3a1332094c0a306a60d3405080dd002e006c099813b001e0fdc0578cbe8147076c050813d00aa014402980e103d2006400b804f0252028c51c8ad1158243e40e4852f0aa2155c58b8b1d0b1e1c740d640a38252076c050813d00a2014c06f80e103d2037405b8019002e006c027818d141e02e40e381c9017628c451e8dc1027a06345078cbf027a06340518497079228d40a48a410b8e103c23b40a3892e04f40c68a0107ca297451b838703561e143c387490e7e21ec3f1882b0146003c08180ad015e0ad41cf84550bc615dc23d8a430c6a191c3258a4514961c7c36286f6814704f40c68a0107ca297451b8387026a084c88780a309c628ec38b87251732164c1ee8a470d52176a271c497056a0e7c05185e307ea136451d8477172e2d6c2c9840f09c6290252ec39706e9287e3f7840a940717042f747ad8a9a137a17fc2ff0f5917962e0821d1411178e2f185e507e90bfe05e80bb142508762cb859907fd04a654b81db014204f402a805101be07a406e8019002e006c17f821d143602e40e38a5b14060ff40948dc09407003c5438a0d14de280c5054a0d87a20f0c1e48a7694070e340d587870e7e1f8c57d8a7b066243b41ee8a9f0e3e189c54d421d95ca08723d6ca1f01722972398c5df087517663f183dc843b0bfc00780a101ba005c00d821d17222b3c543421d8142006400d8dc10036005c05080dd05fe003c54382bd152e04f402880df01c207a400c81030276153426e83f7015e2d945b48b671986331c1fa86bb0732330410e84970bde16ac2e085cd0b8e176419483250c1a1a643378ccb06d215a4548421d8142005c06e82ff001e2a5c09d801b150e0af41fb80af1982040c66384c504ae002c02880df016e00640018a0304d60a54128821d0f5a1cc440884af09c213c420f8cc49407037409d83f7015e2da45b283f5070207a45018a0d0356434c501838d03d203741fb80af16ca2da45b38cc319920fd416c839907ba33041b0910a85ff2b9417f4a4f829229f217fca9703b6028402a805101be07a405b8019002e006c56a8a1b141602e40e381c90176296c54c8abd05fe293c5c88ace85ff0adc1c881ab0f0a1e1c3a4873f10f61f8c14a829b043618d43258a7b15421c6486b82ff07b92b5654b80a10032005c00d8ad49413125c50485ee94af285c05c8a5695ab037455e8ad516ee2de4650911f21892b5609a8b9101ba2b3c1fb80b5197d2b3e5c6911e957b04cc6e04ab9897a12fc339857a952f013c8814a958aa20ff2543c0ad197d076e09e80b715aa076a3e7c6f50d4344341ee41db83d604f405b8a870d420f4c1e783cb07ce1f3c050805100362af456781db0bbe172c35d8ae115271a7475441db83d604f405b81da882b07cc121404d8d3a013434d8671002a10542924a878b9e076a53bcaff154129d60f581da941310bc23b46a1827a02dc88b469d8d3a17cc3504a078cde1a62502c7190e3a2ae24ffc36905a517661c089ff074e28140cf8a89150a281c54383b30bb1) (q (ReplayFast.packedGroup 6 0x84c35547d1867a07942a1810b02e50de60f383788f9f0f740ba87e50ee721643b947a98fca0f72028c05107b91e460f3817701d61e263b988590eb51e1e3a2881c8ef721f43e9477990ba1dde41987768ebb056487c474b872a06ca3a4c103097d1d0e2ed80e70e7e20ba3a0c6bb10511cfe3a1875c8e2f210435dc87d0f210de60bb837903651aa634787c50d3b218c4254655895e41e41674653842e17b63d184e3a0da0b3a209c1790202059a0cfc569033d0fce3a3876087cb079488c42eb85d62b643b8437b8602433a1bcc78710e21dc2187c74310850bfe3a387a885d30acc249866284970e542ca86af0dca084e42a81db90e221ba0e4c7470ef1071e32a85f10ca506f60418442833f0da483d418d8966061e003881310761cca0a6c6050c9904ee303841e8243001c0318729023f21843a540e18092107a06fc5690961028e39085cd0bdd02862cd81be80ab0ed419883dc80a70f74356805190ae1f92026c05500a2014c06f80e103d202dc00c801b009e076c02681ed01420fcc08f80a3141e28e405c81c7039202ec5188a3d042604840c385df0bce2822090c49707e607b42d0854d0bde103c2e685c71486292c5208149146a0d2c1a28a4714661a141bd8a3707d22b6a051c11f03d202dc1a6834706aa028c0e381c90176048454e871d07ca2a2a090c355068e0d341f9832f029a06340cf81210e922a045398ab50a7619ec187838b14a60fbc1f4813a833f0d541a3834d07de0fa41978a7114fa2aac552853b0cf60c3c1c5813b14a106360f684e102921d2453e8a6b150a14ec33d83790e3a160417f85c1141105361aa8347069a15340a6818d04962a045398ab50e3a067c1f28a8e831b0d541a3834d14e229f4555871d033e0f94546414d8a9a16841aa8347069a0fcc0f6814914fa29ac5428497081e17bc54185cd15121a141bd83e514f1028e1aa8347069a07a450a8a17014628a209dcaef04d104962d0829a8243151c125411f83d20d3c1a9834906ae047c0e480bb02422bdc5808b1d0e3a067c1f28b0c82430d5c1a48353069e0fcc19781ed027a15540c4812d0242125c2078125029a2bf45938b23164a1c7429d867b0b061b3a092c14916122bd45828b0b0b0614ec33d837882432c8457c8b030e3a067c1f28b0e823f0d5c1a48353069e2b2c5668ad701471c740cf83e5220d028602681db027a0154028805301be03840f480b70032005c00d804f0142028c5078a390172071c0e480bb146228f408f81210e2e1c8c3928b1f148e049434e8a3e824b04c45c041218276138c51f81870bbe179c2a38a4102420494521411f827a28cc08f87170e461c9458f8ae9148d047e5198a39092e07b409e813b023e28fc0c3852f0bbe151c2a98a41148e052419e867b146a0de41e4858d14920ea41fa847b05120c920c3ca3f092e103c0a68a430242290208fca390a9a047a0a6c49703da171c174413b892e1c6438f8a4b148a192c15d866c823f28cc51c849703da04f42d085ef0b9a171c5258a410e32052451a83c9023e0fd415a8a2f07161aec523833d0f6d047e51c8381074a0ea45178b1f10120fdc51d40a383da04f40f4818721f20634096811f0bbe179c2ab854b162e2c7458c871d024204a458d40a1809a076c09e805500a2014c06f80e103d2006400b801b009e028c0508a1b0172071c52d814d027506ae2a283fc829b138c1fe413b856e07b45378a0d02760fd438b87230e4a2a7c5748a9c82770e6c1d48a9f0e3609ec54540a1809e006c00b801901c2037c029805100aa076c02680a303da028409e81e902760e840d581c70392053429785df0bce17b42a385530a9a06f415b83f507a20f0c1e4874908262a0455b8a8f15c21aa40928ab288270f441e48a05024a0bfa0dec0b903d229845328a5f0e3a04840928a62829b02ec0e481c703d206f420987170e461c9439f814d04962aac5568aa50d3b14ec3a0414d829a1c94390869d0ef62a0455b8ae117351dee392872102922a2454286851d511d2653f814915611cfe0988b7888270adc1d081ed07ea0f441e183c90d762814209824b155e2a3453e8aab0d0e138c552853b0d522aa42cd85bf0bde1274551858b0bb620ac39f88050895104e1d081ed056e0fd41e883c307921aec5028413092e103c27182ff15022ad455b8a8f15622acc29d8ae10d510bfe0a48a7f02422a0a0dec1c9017204f40f482ff049629842718a5f0a6206f438b87230e4a299c53287418cee1634367c5db1032133a0dec497081e298c090871d0d7629920d5c1ab0379049609281288d531c642c186c504c7176c13186f487cf176c86b8263a1ba20a20dec1e9016e0bfc13185ed0a8e154c2a68a231452288438e812107ce2892092c3a103da04940de43e783da1792131c4970496288c0d68a290e3a138c5108121144a103c1f3826316d62842271c3a103da168409881bc881f07b420742e987fe16942f7413b809e006c00b801901c2037c029805100aa076c02680a3027606ac1744413954e0534527440f8b36280a174c0b903da04f405b82ff14aa0ba42ef85e70bda2822174c497017207240e381e9035a299438e833d049629840a48a57081e0ba43918a67071e2b9a174c1ed05d217ba207c59b0b42298c0908a5e85d30cf438e85c10b9a298c534868506f6296417482bd149a) (ReplayFast.packedGroup 6 0x1ec257bc187095d2bd6019815095e70c44019821895e310c41fe4aef885a106a575c27f04a12ba624a83fa95cf117c2034a8780362a1a572caed02a12b861848a8295b31e641ee4ad788b6070c06d4ad58f321f72569c277005e0862568c03708152b3e1fe83fb0a8a16742f74acd8a921ada565c7db0bb12b2640a8858958f05e40394ac385c60b3a560c327157f0d240b14abd895e2aee21084c507f92ade346861d042d2ad600e8738956309dc1284aaf884e102a556c3fb07fe1084262840b212212ba555c16f0032009c554c14f217a1cca553c0250e712a9639c87cb059d2a8e00c873a95430d1c194485590aa076c3704a9f88aa0ffa54ec0190e712a6e01a840a953313bc2798e3e952f0bdc1114a93888e2a3e270845b083d2a362b5841b083a116c2708a8b888e43dc42c4a898ad6216487b9060950f009c39c4a658522087a515c4cb05ca1952511c0890ad621641b3881120f640f417b825504d6088a43ec08910f928861b38a84943f1a74346479b87761e6a50ec1790269286e534840a9423110c506c421141311241fd4845943e1caa3b3c03110890446000811b02220b3c3b3814e90fb15ac1b3844710e30b4c431c7cd100521662b584b2908b1184206483b80ce03f241ac3b9224d204e1588812899b079426642138e36084a1f2c38d07c9092e38d824a84f70d1c13d4833806a29921bcc53d06f11f4e0f287d2905f0794876482d8e3e288240cc71d103110a62448428904f079c50447ed8b1628423efc71b14351d2e0f2874a8d5f1c7435746ad8e3a1ab20d8c1e5036106be0f281ae836707940d946f58e321bd237bc7190ded1bc638c86f08de71c6437940e383d2038a072c1e901c91aae38e86aa81d707a407540e783d2039a32ec71f0cb9196e38f865a8cc71c7c331417783ce05da0b9c1e702e505c60f3817082eb079c0ba46e18e361b82372c71b0dc91b8e38d86e28cbf1c7c32f47c38fda1f0a3c7c7ed0f1d1e6641987988e771f7c39d47cd8fbe1f323c1c7df0f051db63ef876c8e9f1f7c3a74781904e1e023b5c8270ed51d964138764901b21144064807908a201a3dfc8450f7d208642c8820900b21c440247db90e21f6a3bfc83b0efd1d8e41d87628e9b218c3a645db906a176a415c82f0bb520a641685da8fd320ac2ed47e79052176a1eec7e907b91ca63f383dc800f1ca4003473b8e76001a395c72b000d07360f181cc839f078c0e741cb83c6072a074c1e901d107460f181d08e4b123c51547238e46287235cc7250d7107c60f88a2283df07bc43e4a03871e280a421c1e910851c9e2c48a0c85d31c7c17441ed8092412a050c1ed014107ae1a6910881ff07c407f40f983e203e207ec1f101f903ee0f880fa837707b40dd41b983da06e20dfc1ed037d07860f581e083bb07ac0ee466d8e4e19b2390c71f2059063e0f7818e831307bc0c4418b83de062a10fc1f3043d08860f98220844707cc11147158e421c5235bc7250d6d1ad639286b48d671c9435941df83d6077a389c7210e251c4639087108e1f1c84387470d8e421c32375c7230dd5289e0f88a26942f07bc50b40ab874a02aa209c03b08252a1616987c904a51f863f083dc8fd70f743f687ea95070b4c12a87c9a1fa1f2253fc60708e6011420f4a7d811603b40584a7b896229e622490a094ef03b4069447981da0342002c4ef0ad211e40028a71888e11f687b84b288f313bc538429d88fa178423c429985320f8c14e4a2d80fe28b2539c2e3168529c62b4909494df19cc2fe4a6b80624142400c6c921e62002399c733000d29a681f87c494cf15b42584755904e1d52532c4fb0819298e2b684b294c300fc00a472f8e5e001a52fc6a70d19208e40688451045296e11a821694b3103434687f3109f20ec42748679076219a52bc40d207e1eaa52ac4611099294e01b90bb206129468348446949f01e48444a4d810e292e2b78446946f086439bc0070e6e1e92426c037146d20e6377884d10721902524c25d04a5291e04490a8948b13c401a8a3c94831b2486384b2947f00d427d8a3c8f671ecc36487df10d528f620687ef800e1fbc431872a943f218c50f4a3b806e41ca51cc6ef0c8120de4318836946f429c10c4a3589c21032519c08920b928c68318252945f10ec1fd4a2d838a00b43a9c0c3000e419c3a94a2b8e3e0ac430d8662945317242914183830604da513c4a7058e03f2512c49d0b3217ba330c71f0cc1288e25280fa94430a9c32f4a1d8b3e1baa0e0c1ed0381286e1ca86e294331aec3b74a1782b20d2443e4a158a8e171c24b85ee9427187c32b4a118912112a3cdc1e3090202fc3a0c5db0e82074202ac38f0e360a8402a879b1405283e0cd86c305923b5a214c539085128360f28387032a06ba505c62b07fd282629b814302e528160f28391012a06ca1f6c3ed07d6128405380fe94071c6c2c6867f0dc9280617182e71be921f62a5818a90f70194068486f89be0ff2430c60317491d863b087ed0ff10de6086858f06f1212e423875f90661d7a421c2b30926039a3a2c1e5072a16543a2874a903b10c41fd481983ce0d0c2a181730ef21aba3e9c595072a1f4a3c6c8330f191f8e21880728f37076c3f147478e8e1e6a409c619068220263b486628fcb0db412946db8c421b6a3e9c1af0e8b1e343a288770dc9084e1ca85950dc2)))) (q (q (ReplayFast.packedGroup 6 0x292c3778800a1c7117c1fe83ff084211248718ae6a417166c14d51cda39a36b28adc59b22b52ac60408ab083431df40d04bb3869e04bc5b1c551031d2d865d98b63045a2d825d9c22b046e2eca904c27f0c7d481e00f844a975f2f141718baea40b01cc07e5203857e03fa900c07f0e7547fe09d9179169947f601b873aa3f70c8c8c74a8b810e2a2a8fcc41d092e107a8fbc39f05d947d61d382b504d12be657c8254a3e712643365091886242428f8c02508c629428f7c803088d47b63e3881105a212c416a84c5027147ae2e88710a2cb12543398b230ce62c0c8b284c0a3d313441fe51e78ad2431e25890c70d8d47962cf85a307fd478e1d8837315aa073a8f0c24d0441477e2799102a3bb1bec0a651db89e641ea8ecc4f1060e41ea8ebc2e105a147560d781cd0d761e128e9c5bd077e073a8e8cb2505a5473e1a48220a26b0d341a2822081b3165c2df913481af035c00480d8a39b34840e28dc0a39700c42308a3ca39301cc0368547094a0fd28e3c2b3092619823c4c3cf0ba2191438a452d8686150c0ba878901d114a629685df0a51471605c83bb03a1470e1a186aaa38317440f051bf807605aa8dec54d0a8a10728ddc60f009615f42bd85c10a1e107a8dcc5dd0bd211ea8dbc3cd0b921a5c38a51b587461c8a59fd191167e19b2532c0430c1229928d9d1910cda129c03851158c1a44528d8c047063a088a8d7c4f1095d46b625280fca34f469c23184611f8546ae1e985d103bd46a633c8e70a34f361c22f8d82a34b154c8d1c54f07f9331e1e88cc6a34317348cfc3cd0e2146762a381aaa33717bc2e383fd0a8a0fd28bcc5bf22f146661a4832495ff15a457f51978c0e19428cac5a50381464e3c18802a2df012c8b75191894619b28c7c0430c120a44111518d8096107a8c5c56909654626032818ea30f1a6c35191858a9206b28c1c5cd0e25331e2e68cc69733183c5cc518182de018a8bfc56914e145f62e085c7098545ee2778a8aa2f3151c50a517788c6111a8bac5cf0ba2195a8b9c2bd07320dfa8b8c56f0d9145063059140a2df183c20d516d8be218cc317849f0cd945ae08184d907fe0ff425f84c1087216fc50a51698b9629d28b3c151081a1db43fb51658a8a171c1fa51638c0a1bec34c5161860e457e39b8216a2bb022c0768a7d015e456e1d2829a963b1a5458e51598a8a12d42935157820a146433884bea2ab0d540d65153821614dc0b95151875a0cc42ec514f82aa062a8a6c33d0cf21aaa8a4c5c92291452e06c815f8b96057c1e581dca2930f3434b8710a28f0b1c07f51458a8e15540b351438aae062a8a0c0490a42107a0b4c557035905960b2800b02d106160c2843900dd439633790e4a27f115c1fd513d87a21932591c5990b3a1302585c5e7036a135c09c8135069e43e2430c86116152b3e4308ace960b21845914a2590c22c1250ac861144917be4308a148bcb21842f2440f90c2103a1fac8610bdd0dfe43083f486fb0da41b68dc285eb0df41ef837e85e70bd41f482f2880f13bc203513b80621022131c5bd077e098a89cc3bf0ded2c0658090bd029544de86e86f6897312e41ff5135896a15da899c4b507fd42662fc85fb213144c60d88843225f1cfc3c5512d84d62a0a895c3430a861ab4894c661061e216a59ec56f1679418e1839062a24f2834833512586da0952891c661109603a2890c307059d447e26c83fe8ec315bc1b68a4688571d84215511990ae20a2887c04b0441443604080c0a217070c13580daa20f011c10f51038dde290257ccaf9018543f621084610062413c0de50f380961072546c087151943b60e687470bb542de04490b720cd2f2e1168214975b09140384861975a2f2c5d68860a173022485c4bad8bfe18045d650d58c3e17f2869c1c501851ece3d98254a18b219c3d750a9845a2d02850c281005e0852848c03f08394226492892b0c72244283cc95f0c6e256283ac1db0fd10ba6174884b1085417e82f87b0a0cf02242215063806641ca82ec4090e9f1d3c3fb5051807a087a825c80d110540be03d8250a05b01ec1b48a849c3b00ac5c64cc98c3e1932663c64b0e2932860dd81bf074204da5ddc5e70bbe15442a58128974b165c2bd4b9b819e2e5a5ccc04b04452e5e1e781de972301ac1a9818e971f10bc1fe4b8d8fde10225c0c3c916f30d241934a9784d62a5a5bbc45f08852b861b38ae096df076c2ec4b6ba156094a5b4c1051cdd2d9e1e28374953b009c54e4b6586160b4a5adc5cf03bd2d5e1888d3696ab0dd436f4b4d8c0e106a5a5c309059d2d26224881c966713ec5994b458aa2062a5a1c84f0f4528460188a10968300cc10b4b1395122164224880f07f640fc5894af589e60c4457a4ad189de2b4259fc49908352a8e0148aa296731a8437b4b3386222aaa598c651058e0352597c04b008a3562596c36715052c9e22f8832964b41b43994b238ce6130425f850316092c862348aee963f172438a4b1d86961ada508c46114212c6e1298b198f920b4258bc44907fd2c4e2108ad0865b260c195c32d07c20caa508ca1108112c461b3908c961f09ac10c4b0d8206135c2604b0b8ce6040c26c874909820fe4281842d16092c262ad84e116052c162b885730bdd2c0e33984c29603009c00c873295ff111c57ed0f709612bee83682d0951715ac5454af98eaa) (ReplayFast.packedGroup 6 0xbc96f527d87a2192c8c14a4786ce15ac51184e1083e116c43e8a97148d0c5e18b927ca69337b40808e62a68f42ac85a5253820604146dc4165864614849298221172205929a2c02f24014d0e1838aa4a6830a04061533f85ca0b3a911c33324452e6617b8b98a32702248c9533d838a0d9c57c445988a2116299dc515083d4ce639b90a088e311c423583f4a66f146c238841ea32741848c981a4a5db4bb416953358ad6205c401885909c2107c22d9058a66715dc36e52df8e724b7a96bc0ed015d1e2e3df878aa29729fc2398291231e299499992d722954cce53f84730522463c532914b00d2106a998c77f034940ce1b39032a65f0f2414a532d860e41da995c36b1f3d41ce13c9072a6531a7c1e69182a64f142420e5325806a109c0b7823500c54c8e11a8214a4c7021c93153219e42041471e531f8aee1b7a98ec4cb09614c6e73681051f9547be043846125a247ba98cc34b03594c5e1e281dca62b3f2c0818df8a5ff4bfc08281031b6529ae2308a6aa62713843b353119d460414713530f889229f2983d307020a040c6db530d84d62b5a572cae505a54c2e2788858a6130d9c96487c920dd29de0e18a76a60f39fc0808e0aa60b0da412a52c9810a4b22981c40510b1413e6e981031e71110e8278442a60300c49008461100606f297fce6b020237da97dc16d25f54bf62e781dc946b116c51a52fb884201ca96ad2d50d454be603681f100e54bde1708cb2a5eb08ec17f8848a5e70b8c1708deea5e301dc39c52efa24241c485452ed834a1e043e54a598d4e13ec1858a58a5d70b9494050f1806243c420452e985ee463a973c4fb0616459a972c2f715054b8e0158035184d4b8601a8e38a56b00ac95a52df8f622ac296ec26b24614b6e018807f0e7142a618390a8a5b3088c1a3821ea5af0b0c95c52d58dda1902572cae50f894b4e85f8af4a5a300c490052cf9bd60404730509ba13612ba966ce890202385a965cdcd020238f2964c36704a54b1e0808dc0a58b0c1c5a052c382da053a1bcc38706f1424e278909315354b060b6811ca57f08b483f52bd9cda04046fc52bb820237ea205c4ef08154ae610f8223068e093295bcf23046a3bfa95ac03518452da65b48fcca5673a1c0808e14a563203c83d8aed032e0542354c30b0d514abe3e6886aa35f00d48d7505d884e417495552458ad6021c922523ba47601c2956c2b906fd4aae01a8021084e08dc8c052a989e200d420651af89e2426c8d752a7879e077254dc4f115354a962ee85e70a494a8e05680b10b4a0a6a22cc45907e94a862e08ba4a53f02240438d48a53b13848c6529b8a2e107294cc22d04562fea94bc2c1058e02c294ac2ef074204d204fc0090a96151c09a809f00dd4a4e1a7854b21f14a460d381a2a51f13c401a9094a51b00d439c528b872e0bba944c10305e54a1e22880f501614a161ce8374a5070f041bf4aa184462a8410f51e187be0fac1f4832923c14a061b382d0a4ff0f3432b527d8482088293dc4031a712b7659d8add028629b293cc5c514e949de2c887bca4eb354c22f8d4ca4e734dc69a83671a5d49c61a4818aa4df361c1718da4a4d70ae407e4d89a4d634b41708d88a4db0f44389426784ce09941bf526b85c60b9c69252698ad612c2933c54b00e5499637d869aa4c715ac2225261a11e053a92fc36d20652d0e1168b42a4bb153c359525b810e1cea5a1c0330622085c5a18a5ea4b30b8c5a552578a9604da92ac507097d41ae2b5808720d544861719120a4a71484024841ca4a302141b38b2520dd493e278924d86d615b483d524b86d615b484144178a96105a924c2bb0529491e0d38257016549160c384b09423020c508521183ce484241ac71910691f3e0f387ce901307a4404405383ce014a8e5c08323952be60408af8a2c300cc8b05167806a459a131c1e304c52b860428ae090271c74409522b875a48aa911c1e9244544660f39118a41b0214906517b810e45ea8a8c38322a1490e24a92388aff0acc2bf4661854e1982518c089146148960809084a1cb188c87251538676454a3e9c71b0fa5485e2a192248493124c90b41238aa2048a123c24907de091a8eec62323b9470e2a191c2a077041481d514f8692453a8acc5bf22b1438633790e0a2c719bc8b15241806e08523f1c03f0fc51f7e2ca87de8e9716543a55231808e48c28c6c60f231947ae1e991eaa3830f4c8e050f38c1e43ca91fc55322a948f61ab8168963b152458e5147894e451a8a1c35722852e462aa8b90a4770d4c0c55239892e0fea91bc4650502213291ac3e307de0c922bfc49301ce212c90b457d8afe17742be523389f6102a918c60d0646088a917c53f0c2e1ab2916c2b5052948ae1c183310e51198631d8660a4530adc1e4821b0529489e1f783eb05d948961a186aca4470e1415587ea8f9f150c1a187cea44319bc88948098566124c404521f810e15ac0c64bc986ce2ea6184897897472ea430185ff17452ea65d48601179148762778aaca437189432652198c0a435286fc67121bd485e159865ea25f44bc075447d88fa1112029c3430a86014a89cc5bd22711dee42a86ae86271f843bd8312a42b20a441084fea2331c741a1854322321ab2909c73f0e5148460a0833515b20742091c1230315483e37d869b230a4382906c27915c1292e043836b0ade)) (q (ReplayFast.packedGroup 6 0x10742f9841107fa40ec591849509a24fa2a3dc2f312c544563109114a8f309e482054778c161a62208c41107f551d63e58b64a8e711840de5471801201baa37c45f1499110e1fe84490842110aa36c09d03454cc62b79330a8d713cc0c650418e724102877c61f21dd4c2612e9308a8d31e045274abd957a102aa33c25d04a12ad603c8ab4a8cb00dc39b9240a8c7118c9dd4a3384ba28caa30c66d0c615156a2a90b4a8bf09dc5704b25964a4cfa221c45f0885517659282d0a8b71d343955459889228c2a2bcab128ab40dc56947ef8fde44ea82fd05f04a1514e224906aa8a309dc9204a93902a416c0058a930965513ea268a9f171e0fd2a26c4db09ba0fd2a25c35303dd149e2e38526a893153c25f5447844600f412654458a96154425f54138aa2504a6b7cd7308be35baa21c36d28830da474f543f8a8a167c1fa42f187c20bc2a1ec3cb02ce29d2a1dc1dd03be01040b350c38e26430c3885439869e04ac0c5543780760582a1ac12d03dd10ae29f805d0c3a10ac0744ed9a86a3fc42b78ed8a86b15ac2b48edea867031c10f44678806119aa18c2ff110d17c62f8862c847708ec17f885ea85f07cc192542d91760052a15c3a504d14ab61e492aca8530afc134540591f200525e1c39b06e92e86053940497072e845c182e11785509e2508630a84b12841fd53fd894e4ff2a11c3a128014bc601792f0834306844084bbf889a0fea5decbbf0bfe2ef2a10c80f261550561a494148ebb0d243ae541f8776073a941c345250550761b38b192591085613c8214a8370d9c3d887cb2592506610182d0956f1a7481a903f006e13bc1848ab715a1492e5888085164946c6265924a851f0a3c8d85417826604dc2d081bea82b152c3ae5413825e062a9cac07f272950466a7856f1b35503e56f8eab0ad23a8a56fc56f15bd503654c84f11e693e0612f8e489d6b3e042b78eb49ee750347b9856f1d6150362b4856b1d7528e63fd8837147144068808150a81714a4293854708354bf606892fd01a9092e33c824aa8070e0ca015409894e19b2a03c5a7037d50162d281bea8070ce43f0540182560a6a9ffc5cf019229d23e1c7c3110d4ff616380faa4670b3c3e2903f24654fee1e482bb06fd4fe62a986b2823b05bc00c811c8e4718c431683a70e4538762138e1ca7ef165c2a285bf07e94fb69f683fca7eb0f2c19353f38aae0d5c35b53f183e63d6677e86011eb143de42c90f724c54fbe2e486dea7db0ffc8bc84c0a7d7170c26153e98b820fd29f3c96512d2100c4b6407780ee41da9f2c27705023e329f1c1c301854f863058f46a4230edc908479b8b761e6a41ac5b510694c9600c932494d7020c535514b8c0e452a04fc545013d4176015905c90131c7c40442638e32098a8c0c01923012c2e0818b0a8e8b1c6c3a2431780760c5a18fc60d063d4cde0229336a53f020c94f4661890a19829e8c0ed007201c29d6c2771ac9105e2aa8416a74f0d3c17752b184ee020451b511583e64452831c27715052b9613b9062833b0e641ba4199806a13c418393a7256206740cc8ae4a74f0c1c01a84f10e6606349e891d0832f13cc01993ad274e1f2c5b28197033a44020cbc03315ea065c9d353df810e2cb29a1c03326854f762e386a2a7b7180c7c74e7b8c0639ea9ecce69020237d29ebc4ef1e354f5622f917aa7a738fc0808dcea7a342f40cd8150a79f00d49e352b1806a13c495884b2a79b1f641b942eb85d605da9e5c5450d3d0c7e18f828d0445339e03e8ce6a79315a4947c45f251d4f1e043818726154f16606810118454f0e0ed86e4a7831aec0e8478b8f1606ca8edc30b23b51f9604287e4a77f117c84a53bd8f4a42829d6c033275a1ce29ddc56b20b14ee62e4870ca76f1bbc3d953b584d64492957d2af0d914ece09e8106a75b13cc9d653b1868e0c9a9d7c3d30e294eb63b5881515ea066425953ab810a0d9c8e853a980e601bc1618244a74f13cc1858733031a42f4836815103362d929d2c80f095d4e8e13f9124a743095c318539f878e0dd283bc73720ed2df65be8a4ea73b0c2483b539b9be204047325399804e05bc0a7539794962a3c8814a5b8052296a9cac1c503492bf62b58afd24c54746019830723a14e4e13f8254a0e700cc1839072a72302241b491d0a71f18f4364507386d241ca9c6c56906d242e29c5c81f0a014e260448446a443004c9105387805e0da40409346a70b1cf499a41658c16002c0b253838ad247c604191f0a4970b94925538181da30a29bfc0510d5505960808164a24b0214892537d86da42d29bdc5c90e254de61918106a6ef0c2c9aa4a6f8c4629ba9afc30706163dc2929d25326bd4dd603f802d038a4db69b68732a5bf020496f533180fe00b40e293310e654ca69948698a6e737240808e38a6e337fc0808e72a5774aec737536f9d16040470c536da17a05429b5c369188d4da6612810118254d9e69e81011a514d9686b936383a21d1e3a38886a6c339d40808e00a58f392c0808dda9c4f4b1c713535f9c1a0404740535d8ade11129adc3691d754d661888216a6af07148655181804e46029a7c025240105960b29231269e45042e78b96a6ab38d41838eb8a6a70d9c1b58f1ca07300cc1b38307207128de0198307146d4d461728f32a69f45040b280cf24614d362908a7ea69708b40179338a5bf) (q (ReplayFast.packedGroup 6 0x52942f385dd0bf6004c2fc862d0c5e1674591859908b20af4134813907321b7443a837d105e267c4ca89990cfe3b923a5c36303e60b143a587d386a609123a5c363058a07cc12288730e964794465810b0676004ca52813306c607cc1a38355131627d42a186031bfa378c18383090fa21de4355474b86c60b1443991e5294a004c0f985f9048a0f841f4835506a604cc43b87d30cf219fc4eb859d0b2e18cc670874a8fa71d143e98dfd011e09741b3826906ea24ca43bc5810bf20b9c0858119118216742cb863310ee338604794ae978f2f1c17082e71fad2f1e70b82e31bf121ce1b18bc723ca388c2cb88e70b3a529446b88eb071e33841628581002607cc00885f9048a091c1f0832f068e0d541a9804f0c6652a446c88e9026622b4a5786e30cf2150c05780ed10e60a546c488570ee623548a6817504ee0c2c7b14e2391d60b14a5288d70bce07cc4719155140623a4439833d0a761dcc122824706a6013c456811302ed338616281f317252f1ea5288d706c6179c2ee85fb002617e48f288eb0c5a18bc2ce8b230b32116415e88e311ce09a433f83990dba236c77286c306ce3f925c9c3e904890d8e8f2836290eb38041718e22905f0df4393c56f13311b9617082e702323f94769856f13a50d8e1b194d1229d197631985d98bf617e4266c39905ea4e7c36b43658bf218ca1b1d14f0b2e3384a5285fb0bf21b741b189131252234448b8923032a1b0c76b82e105c6531a1b1c5f90b3a18cc11482270b2e52942c0836503fa25d446b8963072a17641b085f90bf61b741b184cd0e36176447386c30dc62f1c5b745d98e3607942ec81db21a21f7c1b681ae899b23ac4f581e5032a1c9c5c9910486cb16742cb8227045213342fc85fb0dba52941b2897511d6267c4f582e71df10d9611482270b2e1674a5285810e3620bc0f2839506ca258c4b781950d861f7c76b887906c21faa1b2c71b045a08a411382e105ce1b9443a8879061e1fac13a8363133226444a594d3056a18d432e899b294e10f44c9436386c60d9476b482f8b2e529446b88db11ce0b8417386c31fc913362fc85fb0dba52942c083ab07be52bc04784cd105e1c6c93888d711b6239c1c782e105ce1b0c5e38b6f0dc949c638d94a50b0207941ca85d903b6434437287df03620b9c1b68962905f52942c0897511d6267c4f5838d05c207940ca8b93220a06c2266c5f90bf61b74a52882f12ea23ac4cf89eb071a06542668b9f06d22e4a417d4a50b021c6c41788d711b6239c1c786c30dc621e43f58bc706ce2e728a7c60319c25294a64914f1226234408c891ea29f52940098139044e08a411694cf229e25d408c89d8a29f0794a5285e70b0207cc38d83950dca21b443c881f0fd60eac13a8fd705c20c041b0896b12c20b2c08687c5116e40d450b8349229e49c4818896d064e23d409e85b70a621a0c28054d383e60ad414b54cf845a529446b82e11fad5326a528013027233846fe94c7045a385aa63c92911a2531c3a28367011e097448b890f07320dd41f1826899c3180c67081f31d6d3386a6494a503e6533c170836711ae258c0d494d1153e3382a68c2f50bf617e42ce85970dae0f1c1ba83990c65533e0f98f62a99b4cbc4ab54c98c065322a65c2e312c553260f98de3294a17a42ee8013289a04e2a63c9290fa62342a62c0330295530e2b58fa8a98315a47604429880610a2a5fd4bd19fe0d9c66554bd86da0da466154bb845a1deaa52d4a52973114c1ff54b7832252d61ee878d035d52ce05c88d48b53114c2d4548ba9163b0277cc1951df23b1c1b48ed29dcb3b942b48ef8a963025404b8936a95f17e431682c104d152b6027817490ef004c0068011118a232c1ca86e510ee1e340d8819529570dd4a16474b93d227d43a5878d10ee1f7c35e86c306ee2672a54c6bd0d860ddc46d54a783e6191c14b54a58bd21774a2682f2a9470f1452e54a183e6091c48788b3128624ec009892f026e19ec0898c6f1bae08dc70b549f989e321c1848c6aa93b0d0430c86aca9370acc0745499820613645d15497a292195a875c5c107e92bce0178af3038a43aa2f2c5c10b2e134423883f50bca2ba2004c00f0012107c2f984bea7d3058c0b5855127d14a6e024929a9473118c51c84468f671bbc1b682790f652af6080817902c5090627787c50f9640fc40a8abc847f08fc120837ea92b169c1d4829a98df31bc61c8c4305ca301a637d49518de0b9c606549585c60b8460b5493990a30fc1718c6aa923171c1fd948f892a2b3a950c4bf2542130aa46c44f159d522e77483691d995226017827715f1521e4bf8014a90b020c230917e97472e8c25f50fd87fe0ff422490fca907003c00580d4a903429c92053ed892e128c8ee4ba397464fb2956cba3255951365d1944ca87f2e8ca1f53fb97464feaa27cba3289d4fde5d193f6a5072e8c941445997461162238cba308e1099e5d18266a3ff2e8c8ff51c9974647228bccba322f145965d19164a2d72e8c8b55173974645ca8cdcba3233521865d18860959f2e8c5674b0597462c12512cba3144928565d18a148bdf2e8c2f745e597461792051cba301450fd65d183f486ff2e8c1bf447d8ad211f2885caf522162bca3d4c71907721ea2a3fc0a924051fbe041846100621fbaa3ec16327d30d240c744119746041421885170832) (ReplayFast.packedGroup 6 0x22400880db1646455443b8e7ca2ab07cc65e800d0022075c06d8b23065609ac06982b9153602dc2d590ab01120c1c47b8a8307620d9c1b481cf0f32221437a898d07a20a5c3808efa953717d40068cbd083e075c855808900223ca47e3922315360d6c8aa80d3006e1d2c3ac8cfd01da31c28aac5fb0bf217142e89154a447003400885f90bea09ac13c80db22ea3f7a54dc5f5001a32f420f8fc7006e3ca40eb90ab0112004c12a87ab206a4904818822504560bdc6388a9b1ce607540b54a9ba156022412a87ab207e3ca42ef85e10bf6004c006801115363f442618a250b8a0bd44cb814928092a6e54d874b08424f4467e4cbd83ae42ac044800d002216fc2e585c901b609ac65e8033220a3ca490d835b04aa1eac81a8bcb1fb1486e2fd85f922ab1b7c90d510583e604f419590ab011217ec2fc8307130a23dc4c68a8306b61b140cd86df1df532f6006801103ae172c06d85c90b7e17ec2fc8cbd0dbe1b5c1e19284997b16fc85582f5197a486c74c8efb0a260d9c80b856b133132f62df90ab06c6486c71a83690a2626642b48ee683af42ac2fd81f30bf217d465e81d70b7e1724882826b0532193415d932f052a0f0c36f915524460d8c76e851d1c69488e801851d1d3145562fd85f90dbe455490dd0ab1fce0d8c76a51558bf617e436f90ab060e26144c6897927be1b1477d510583ae172465e90ab03e617e42fa865722aa364c6c58da70a3a09e488251558bea17e40eb85c90cae32f485581f304ee25442318ffd1fbe1474882c82f06560c1c4a441d7997a42ac2fd8013001a17e42fa841f1b2609dc0eb895108c63ff432b87010b86400c26189570ad23fba0ebd0ab197a17d4006841f1b2609dc7e381f30532075c1958e7d060e44142e288f7038a3b72882cfc7215602242fd80130bf2130c4c28fef0ad22a0c801835b0e021b7a65ed21b197a07cc14c85fb0bf217d427085bf0b96172432682bb052a0f0c36f8dab08c229ac47f89cf13261b140cd8efa9b5742ac6d583631aa932f60f9921b053218d413580370bf6004c65e8461138a488c26189c7220a15ac2788e3503af07cc14c85f90bea45542e881d7249349243265105a1563f44882915503862be41b38ee6a20b3f440f9832b220a3a0a911c46104d600dc2d590ab011207cc2ad85c30b8a42e422389cf164623fc1d887fb10061c6486b832b0ea240d439e888712fe03049209223156132f665e8d68a43742ac2fd80130bf217d490d827704f2362c6d3865722ea1c042e485c3170236ac2618d4106d236642b491d8a43717ec00985f90bea2544230845f1b4e195c38085c90b8636ac26189570ad2366276bc5fb00263b5a8f2c5fb0026134c25f465385c2194a178d22703e60bc414b5155802600340f985f90bea058c591816b0cae453e1a483cd064d4416183897ea1573c6c7f2c6031f713be615b82949dcb1b2c3164ed78a9a151c25f4e238bf617e42fa921b0dad2d360da800d0bea10745a685c71b8311a41fa4ce188ae0ffa65ec6011b412e06009800d03e600442fc85f502c605ac591834901b60c9c93f8da69647004c00681f302c62e040b549758ad60d9c8c9487783e6396401b8e651c92003400880db01a609ac3a58759270232f2439c5fb002612fc2df84c0906317ec009800d0bea143c20f85c1098520be72486011d151d66115801b28c91d2e12e801f215640ba3a2c1c31cca02247398e490bf6004c2e284c31c6a3a0c2b58367034a1e04a0d46e583e6013c02c85e8891b12342c880e70dc6076c3ac465d825a04a22f4c247122516a608c81131159169e009800d002226640c994048b4307cc123459f924a249c30b89188b3b0af420a44d79396100c4d644cda87a077a0dac5f92972167c2ce81b5099a18ca0dad4b90b3e165c0da85fb0bf21b742d484d706c615bc78793531331135ea5c85970b4e135c2fd85f90b3e1b742d081b51e56376c1728f528bcf268431e894a8b5352e42d384d70b4206d474f8ea705ca3702266c5f92972167c2cb85fb0999169e2fc94b90b3e165c0da85fb0dba169c4cc85dd0b4a3c3c1b58e9c8b4347942f385a103b208742d085a88bbb510c2d2cf2b26a63aaa2d0c1b5294a17ec2fc85970b4253444b185a50dba0d9c1b48eaa8b4f17ec2fc86dd281d16964b188d712ea17ec2fc896f0dba06543618ed686c715bc1b68998836b17a42ee81b5289a0d8c2f392f306c606dc2f341b586c6179c0da92f3036f3e3c1738de4836b529400985f9027206d40db85a50b4e52bc31945e7a97252942fc859d0b3e16842cb865d12de235c4ba85fb0bf2258c36e81950d863b221b1c83106c517666e282e11da516063d8878103450d8e8f285f906c616742cb86330bb25294372887323ca17e41b1859712de17ec4b186dd0c063be21b1c87323ca1b941b181f30b020af42f38b9304d1179ea52896b12ea179c2ee808f08b221dc8aa87448b035294372896b10e647944ba83630bce24bc2c0915504ba1d1645b8973021a19dc3a24581a94a1b941b1801302722e444b285e706a6063c03288950922013c4b5887323ca25d41ca8581125e455412e825912e603ac33b93c30eb10e661cc82688dcb21cc8f283630bce17742fd85f90e9618b4317859d0b32116415e8269073220bc36e86e490ef0d4c00880b3015e0af40328414905f))))) (q (q (q (ReplayFast.packedGroup 6 0x7cc3d4800d0022129406a8a2f116a01644494a2f84fe283e6ac86031ae91ea67ba82371e0d1afe45c938100b2129444b4231a20a083402f8059129a1294449414d8626004c00681f306960d5c1f783e1029a059c11882970d7e07cc2d19493287a307c1168307186e09e44a4423180260d5c006834b029a059c0f985a30bd60c4c2fd85f507d20f843599493287a307c35186fb045a0c1c1bb936b12f105362f587a906260d2c0a682308f531a4435945a38b463122118c98d07d20f84a1e82c906ea26820a6cc6f021217ac18981f30bf20d2c1ab832f07de0f843599493287a168c116823116be310c61b82df0f521afc613814c8f5307cc31a829704f222d44a483070f521dcc0b845a398a60b8c61a43138b460c4c35946bf9882488c636431386260d441aa8913001a0d2c1ab85490aa601cc61145a386260d441aa891306ae22c4006834b065e0fa41f786b10b464f7424d84970932125423f806d111e246449294dd18de150415982690212023c3c845a38d620d441aa8913069624540da800d06ae0fa41f08bed145e01cc25283f50b461bf42e185d10dd60ddc50745a38d6206d45f68357001a0d545178073094a0fd448e8351122622c41a589150bf6004c0f980110bf217d449586a30a3e172c2df88ef1246050421e891b0b460fdc49486d7026e247c35f81131b7d28be5f686b106260d441aa8913036a004c1a5835707de31bc611813324de0fd407f851b014e28ba937c4a1094a0fea911c2e319152fb61aa86b106260d4448981b5001a0d2c1ab83ef07c201b4611869124de2fb42e583f5184f127c25183fa97db223c006806d123a22c448a80130022058447780d3028202ec5f64c239162004c00681672446307461182e3184d0c4e1aa83571162079c1a889130696245419783e907de0f849cf94e329d61a0ca7684a50946223c49282b30e3e49bc348922306ea245c16483ad07060c4a937c925111e247400681f3002217e4495814d0c6e0a5c48880d5017a49bc6b254ed9162246402d9425111d53ae8d286b2a9d30c24a73ce6909de39aa9cfd1a50d660d5c1a5835506a2244c8d293dd036a0fd42d5804f1162245400681f300220fbc1f08683273e146c34885cb087624ac47789190772050402d888f01fa02dc06d81d1052e1e6431a888521ad4e7e48e81b507ea17ec009800d0bea107c351892108761bf42e189191246130c9cf53dd836a0fd42fd85f501464f744588915036a004c00683f50146173c2e3892b02c2486c490868b29cb39cc72482e31d29538e24d849729c3223ca6fc05b123153762fc8630a9b70b8461f54d986160c1c62a4c1f83e6307c61254d783e6533ca4f8c1f983a08b460f54cf83e64adca678e3929ab08dc72954cf8456533aa68c9a3094a227aa67c23506123d1a95bd2b7045608dc7af54c980ba22f2a63cdc9046a374aa55c98512de0b244cc549f83e6527aa54c22d181150f6a1e8c38a94f0dd44c74c6586d60d9c6324c2b80b2017c44d4c1b985630841b18c1aa94b0b24a5554658b921b5a1bcc91312ca235c4b5805f06f150f60f98c49045a31aa9b5cc3726d630e29e8c83107e94f0e0c88e2ca76324440fa892ca73f100c76c5381922a017c4bd527f8b96148a938c60118ed488e48a81451241486e90d89830282240a90dc143028a23da471c1130216238a8aac0cb0bc5283e494892311de283c48b512d9c9e39642778e50a20b22c410688b486f322dc1bc8962a15b24c405288d88b470fa42d190ad093a154c1fa835506960d5c1f783e127f21bac37e86a30c4a146c2e385cb0c9a10ec14b845700da036c0f850ada7f219bc3754ee786c216f477347d3858a07cc3e94fef83e64ec2773c36706d21d1e0e687470de93b762db85bd13c936ae29785510aae26044c48cbd8cf60cf4355487782560bb23a2c013001a1d142e785c710ee3b9c3a28dab08ea17042f081b50bbe028c2e785c710ee32f42fd80130986116c85582f71dba09e4807887d1de936ae3a285c10bc206d42ef80a30b9e171c43b8cbd215617ec009800d03e617e47f7816b02c63b741a48277064e0f0436f8daa9fdf21dc4174ee782d620ba76ec5fb002600340f985f90656058c5918349064e0f044a586df06ce0da477d4cbd802600340f9921b1ce605ac0b18a9b87822de243bc7450b8e173c2f081b50bbe028c2e0845b215607cc09e8033065621dc54d8cbd220a362c7e3921b08de0d6c14c8af912aa05244a44cbd84ee09e46c9846f1b4d2a6e43b81f3027a0cac2fd80130e8a171c2e084c30b9e17840da85df014642ac54d8307220a260c13b84f11b312a6e43b85fb00261d142e385c1098617840da85df0146116c85580891b16486c7e8827706b642b495448778bf6004c3a285c70b82130c2f081b50bbe028c22d90ab011211d443b8a9b24363f447ef835b255209e48564a9b90ee1d1423a81f3027a0cac2fd80130b8e170426185cf0bc206d42ef80a321560c1c882898304f213c480748778e8a11d42ef81b508e2173c2f080a30b8242ac7e38ffd04f244123a2c5fb002600340f985f503ae32f420f8a9b10ee17142e881d509860cac3a28307130625fc4c28ee71dba15ac7f74ee7860e42ac04485f90bea13c422f8ee7201e0d9c89686568e8b075c43b81d5197a1d1243bc5f5001a32f420f81d72156) (ReplayFast.packedGroup 6 0x4d2a87c0f101a5543620f91f90145542e03c80170e6546b615c91aca7cf0f4c9f346dba92a0a6c2cd86daa9b316d4a6c538f8b6a4e3aa84c827076216dc0a1876f2a0f1aec0e65505858a0d1c1bf512f940a025489755038df6188c32744678906119a11dc6190476527297ac72500ba186c97a55018b7a02fc31e93648f87435c3e18282a0930d4c121471782024122330c661017e0eec38b54ff876e16ec0e854fd8b8211eaa7dc3d10e2152f617082e51d4d332e66094bd199553e626a83fea3eb18b48fa8630a9ef180c7e254f5805208ac1848652a9e70c2455254f19d42180476d5441a8823a72425d1c7109631221edc75b0e7e1dcc41583db02e90d561aa837ea0d3419c0449068a9df07942ca90750fbd53b616291908d9f14e43674ba187522e82a75c15703b9538e1d881cea9b31a1437a54c98b8a077aa53c0b9054a03a265ec53b1979529625685ad2429526e2dd874086af0d5c2ab90f8a8ff05549f3c5d103b94f7624e83f4a73f1284a3f4a7d811629f41d280aea71f1a2c37a536b8916197a233c5b308cd312e0f385430f792b363488acc9893124ca4d4575892a0fd4268862f0c4215d25f6c14302e92d7e33885110985219e14082791b0121261e1837e8d6341b4840886705a212c433f86c68d53117c13c90b88d430c4427d814e86971aa45b242558d920954376826b14250c4e2b4836915fe12c4408903d10ca4e3c12a414d869617d42fd814d0626177c2e685c70d461aca2d1c553092e0fd2189c14d036a4694181d24307e908c661594c9111106ce0f994d92879053618981b5002600340f9834b06ae053411881b3060650f42d183f50d621524a6c8167183d168e1188313060650f40d9814d001a07cc2fa835106960d5c2ef910517da307c20d83070b46312c45b93e70282172c47a4303836608c40a68313036a17ec00685f506aa0d441a5835707d20fbc03680730aa64fe41fa86830b560c0c33686350e0e284c35185e3018e144405b80ed04d2312435088bf139e24e447f871907160aa490846a1865e2d7c35081e702822122350c8cd116622bc38c83b921b20e2c15481e30d412d7e05b81b507ea44142d5832f26d622cc5af81f51c794dae0f3936b109324344788719077221229b5c1b5076e07443ca87990ee622140b890d90212044c26f89da989322dc4b4897711ea0ee486c814126c50c0e88281f307d20fbc1f0939f06060a5c07d8c49116e25a44b889470c76083472a8141028a23d42e5896c989307cc9cf829726d631249ee820d27e209fc6b682e31ae94f760da85f912b24ec44a886370152257c31686fd0dd531260f98c49275b3c142ff8f08989317ec009820d1892256431b895f0dfa17242e189570986503a9b5c78d1e0e3c941838e448f1b1e34116901905c63f523c6c78d1ef906ce118814d062606d400681f306aa0d441a5835707de0f8445c896112fe079c0d985a300da01cc2a993f907ea4dac4c3939f052e252431d8f7d1e0e1e361718f6083670d5c1a588b903ce25fc1a889610462053418981b5001a07cc1aa832f07d20fbc1f0878d00da01cc2a993f907ea4dac4c3939f052e25240d9822d060618ec9d68f1686070fbc1f081f3273e0a5c2fd800d002217d418180db0ba21a8a9cfc5f90bea1c1c326536b8d0625fc2fa832f07d20fbc33686350e0e284c4c685e3018e1c6407688f704d20efc4988849a1b20e2c15486a08f1b0d2c1a8896104620c4ca49822d05ff17fc62141b392c2261c4a482b10cc2211c424878d05fe08f40fa893104d202a404790ad12fa0e3408585930365488e4a889c90c72273a891c9c72956469a882c013001a05842e58166989325fc10689509847441445c4231829a0c4c0da800d0bea0d5c02791a507ea08c4611888900ba2fb445e4c23829a06d48d283f50462013c189800d0bea30ac5f6c6b30876146c20f46e587060e3c4cf423187de053402780fd0dca0c4c0f985f506aa0d2c1ab83e907c24adc1188b5f00be4e0416494a696bf004c006801107d20f84a5288b8945f191414b46e5809e053418981b50bea0d441ab83ef116e1b9402f889512ca03f42a9823107e91c5e38b81d0860700340f980110bf217d41f783e10b92172c326829701b508c62a986b3266e10ea0a6c31306a20d5c0a68231116e1b9402f8895094a25920a6cb5f284a0d5c1a8835506ee053445b8b5f12ca15044b4834b12c217ac23f831303e60cbc1f783e1112a28bc15785e3052e02dc31a80e90d6650f43ab875b0ebe1a0c86e8773108e05d4390830312e24364322897696bf0d5c1a8835506ee053445b834b12c217ac1898013001a07cc2fc85f507de0f8425284a3145e0a5c32686b30d22059c4b68145183d28be44a8969001a07cc008894701aa083405e8bf28d7f07cc1f783e10bc60a5c05b863522450dde006806d094a01ca118c231145e12941ab834b06aa0c4c35f85eb002600340f9801107d20f8435992b727da0b241bb889900b250b2517c23106ae0d2c1aa83130d7e17ac0f983e907c21acc95b82c9145e017c615898f094e47741bb4a2f8026003400888bd285a01741bb8889094e4772118c35706960d5418986bf03e60fbc1f0829704621ea45178b5f17da22d445e863b00ba231c253888897db017c615894d094e18ec4d54b5f917e017c4d14a2fa7e2)) (q (ReplayFast.packedGroup 6 0x242c4818013001a07cc48486770d0a27044ed8a9b02d5276e7f181f31f060cac74a830711ed2706009800d03e6058c457832b24363a521d9c0130bf6131425f89030a622434071800d03e6004435e86d1280a0ecc4e089090d0a536444088570ee632f447a89db02c622bc195921b23860d0c74184cb02e5276e1d193a693832434009800d1206038c0f989db0d16270447b49db86a223d40098011001a1b44a0280e313b605ac47b82c91ce6486c9f988ae93b7004c00680e303e6270619593f302c505a62d183fc81c717d4503814d0bf61a8c009800d01c60f7c0b440e38bea17ec3518adb0bea281c07181b50bf617e436f85c10b462704a9383fa938306d42e089b18b46468a3fcc12d09bd038e2fa95bf0bf61a8c2fc80e30dbe0e7456d40e38bea003450395bf06a217ec3518683002607cc00885f90d7a1b44ae083ab07be0f8c19083c90cae036c07194051206243447f88f511e616d431e87f911de0a8c89b8bbd16ea09dc5da47f9829a10a60f9824481c705340f982451dba078c2fc85f50cae0d44ae289e51342273c4bb892b12be0e0c19c82a3017e2dcca0187eb07ba1aec3fc875f29c607440c8814311da2334a4a80a106ae04b4047804f13b6038c4558067174226c421489c096e707f45b955c583c607cc38c9563110a43743cc95c52b8602fc31e95c71aca35cc6c38963122e0b6c11382d70fc1570e4a389112b860ac415489590c4e24b2ae3c0bf0c7a538c6be83671b0d57164c98969123a25441519402ab87252ca018910ab8317d42fd86a3140e0534a178013001a058c2ab85f52b7a281aadfc5f5140e17e42fd86d90d460f040068013029a05a2adec14d03594e2e29984030906488e9c587e68e8f3b741df8746a0f3488c83c863d0c7627ca0b4d42f02d2058aaddc5390a6627422d3c46d07e906562d3819503222412adcc71f0e3a27baadbc6f7227216d448147ed8bfa09a448d891d123e2464495808f0fd956d61e883c30db1198e1588662ab671b742e186d8ab63121433149f983c607a44fc55a987820c9aa63d2732b5152a61e980da992f180464b4ddfa952377ca6355af81723672ad6c1c309c2486c0a488b8a6c716f49b186f2ab5713cc1888982ab5334fc6998d390d5234d2ad3c1f303ae3dc2ad2cf2d2b4718047f455a18b3217042bb559f9cfa11846a0551b8d16546c37c559d8cda0f8c1ba559b9c6e1bec7194779a42e150c3bc8172ab3301248fc51f18ad647c2949d293097d565e1408af2a55f4abc5b2533b808a182c99d52f7a5ee0b941718ca2ab2b002ca92841cab2719c42614b7d8ada2df453355918fca0db42c0558f87fe0fec24b944ca8270d3ca09502f8072022c07692fc956300dc817430d84ee2ac4017830c84370adc1e4821b052d5636025860f043d562e01580170e7140be10a9037205d56261848216a46f13ec1889236ab0f43f4ac2c4c515fd51c60bc9470a54f034c95380d4ab0719c490c4aa780362a9a6efc22b046e377aac0cf3d05ca3c82abfc237178d55f609e81dc8df31a2c37c4d93880602ec6c95447a88e0912abdc2e105ce39c21a8c3a306a154061dd9500aaf3154c1fe4c2b83e630aca545577821604344b55575858a09123f6c4830e3216e43f654a9982652a460346cf8912162c3674b398e322ce23f6c58b0a7220ac40387ecaae708ac1168c5caae33c2462982371eed55be13c82811a6955b6ab587a918a155ae115822d190555a66e995678bfe375a707cdd11c1e0b8c6fb46f987721be2a8dd51b09fd4bde66d92f719f544de38c83b3226e500aab2c05f02ed0f9e38c85b50d160f9a1a8c35105dd558e1df86f4a91b45e42df948caac317842f58524aabf14448ee849f07e94fe62f783faa3d311ac022842d0831427e224909e8d674fe48f486b2aabb180c630526b8b82171406d510781fa49ac1619106aab7130c26095598a1e44be26a83f4a1670aac897407980f242ca8adc0af22b602c289ad13506fd555e9139282aaab125c25280d2aaa700846054527883a149c20d555189b20ff2aa7c673293155360bc9436aa970b8c5525549808241126e0c46f1b811d3e01f90910e9e106a879d0f3292245baaa3c4a11039068604381e503c615ac0d08858a4d7126c935554589de12ba596c003060e2cb2aa1c50307e9443e307910f043e0bdc13593deaa830d9c85c431f80860c7aa9fc5bf0af554f6001953b86d22c6a05ac0b5292a18caa9cca27284e03f240dc5eb103554de3fa905b142145de0419176aa6b0c2c2799100a16301e401b90b0aa67070c270816aaa63182c28a952f8986165e25f841f23f217042cb91bd07e945461c182c922a21f6c1b8552d85520e2c1ee552b866a05140b95529832606ba8b9c3c322e546b603391aca5070e5c94155278b8212541fa55258b8e2b3a9e5c54f27952bf6262844915f94e4e22490f6a4ab0f7c1f58294a27702049c94a9d88c244ea534ca9d28e91d3e2e3874e906720cc5348b6489a7134c92a5523802a17d48de83fca4d7032c9355521856e090c1f08294a05f09e4817551f868a0c9c1ef82eea21f183c887551d8612296aa8ac6072a2a0384217851d07e9546e41088808e9f0fec1fe84952899018e3a78062aa3300ec5635295a52a04daa8bc3eb07de0bbaa8ac0490835544e6508134a5274a4c09a55118a96) (q (ReplayFast.packedGroup 6 0x1b7a402c9e5081e038c0f98b808cff279417681b50bf6004c0f985f9000219fc1fa8d8b138a103423a85c10fe21b5c36f84c313ba1ff41ce8d9912aa20144ef8627127a36ac8318eff04f23c3a831c20103ee25b44909049869a4a2a6d5c2051e49201635e86391e4a3e347e6913920ce157443f848b100a481a6ccc3c306e9362e071840f13ca00340f9801108b6036c5c0cb2316e70cac4c1868713c227060a686b68cff0034008955509ce116c2a8d42501a5139e00680112aaa2e02207c2ed01c606d4009800d03e615447b2840f02d639cc90d84e70292230c86090eb1f8e19fc0e28d8b13821d141fa8b7317032ba44e24b73801a00442fc85f508b6117c0698fdf1513129c32649c183e63d940da800d00225554824467f81c6154476a44e78aa2038c76a80e305da15442078013001a05ac739867f1dba1af44c695631102215c4c195ad0bf607146c589c111b2064c4c286d113b6262c7e3859509e2139c1318fd108fe511451249c1836a0034008839b280206fc1ba896107c20f0c6d5847921f119fe4c195ad0bf6004c2fc86d90dbe25e44ed8fc709e23f4425f8ed5032223640969494881f038c2a88f9103e63d9417685fb002600342fc86bd065604f4591816306922a6c19386d90dbe0eac76a808520c60644006801302c6276c7e38b23027a3ca47c881f31eca3b742079563110a1e640e882770eb223546388abd2929103e006801302c62c8c7c881f31eca257c476827904ee52547ef8b811b1605f4236840e8aa30bb40718013001a154433f89c1157e0d6c00985fb097e3b740f986bd06562dcc4c68981130656b4ab188850f322a248e98d9909e212b44c289db1f3a2f147b649db801a17d44ed4d9983e63e9c5e28f7095133b7435e81f306562634ab1887f03b60efc4c18b732b5a26041ad80130bf612fc0f181b50bf217d48558085038a2a247b88f3f1b3240e4541900f04d609b432b8b8b08ea25840948397280226140c988d8951302141ad86bd095a0b4c4c287cb0da21e044c587df0345270600985fb0aa212fc17680e3001a07cc17b816b138220bc0a4830727e245cc1ff8449151145ce0718013001a0bdc0b581f326a942b604280371f071ce4a0d474782920c1c4cb836727e119fe07185510bf217ec36f8013036a19fc3a349db883a155474a474781c63e0a33fc745025115461768edd01c617ec009800d0bf21af44ed867f0db21d1c0b5898d1306558c4408885110e437442b8799215625e485695ad282625841c183bf0e32078c1b391d3016e154419783530bc61fac13795c28aa3504c4b085510d6e262429a833d1d520b8c35550ad9dce39923a3c5f90bf619fc36f855b13b6131417680e3002600340f986bd065604f459181630692154419386b707561d1c7c190ab06ce418e4d0894b04f209dc9b14f8383e62d0678586031f051d1e76e81e303e61d1c0e689e512be26844fb87930f2a1aec38e85350fb6215c41084ff0962205c3e682cf07060cf43f083730d5609b41718f0a8cff038c009800d0cfe2afe55f816a8cff0d6c4ed82ed1dba038c0f986bd06562634ab188850f322dcc33f91d3168242ac5e2c08120c52d060f98eb88cff276c07181f306560bb44c195ad282625848558b410cfe3c2a5a0c2ed038a038c0f9832b131a0efc76e81e30d7a021481c8a8304d609b45a04bb5944a2c0a5c5c2d705b62ce25a0c1f306560b4c8e887c5206a2d040068011067207ec59c8d6907020e341c580d1126242b4a144b739dba07cc195898d2ac622143cc83bf1cb239940e880b704ee0ecc4a449db85da038c009800d05ee05ac41781f30282052418388c31e16504c4b6867f85c63e0a1d9c1f3078649541ba42ed81c607cc35e8903121a0ecc480867f065623dc1dc868b271e22043b98bb516e6276c457921b0a6e0cd4a9581751cb23924084822b05c223bc47a834d072e0bb24edc0e3121a0ecc480867f176a2dcc48186bd03e60cac47b83b9271e221c3458719282623d44ed81f3065623dc1988b8b1cb2392416d87eb1cca09b412c822711e623c4477835322e5276e1838f0b05c6276a5b9c35b12061af40f9832b11ee0ee49c788850d161c642da8013178a39cc7c8921b115e15448758fc709e2139c5b98b03144a3b542ad86d108fe464c93b890aa1d707cc7b281b5001a17d48fc90498e8a0fd25dac9030d7a243407181f30cfe0cac47b83b9271e221c34583b312021c642fd8013001a00442fc86d9280a2ed490d88af282623d41c1833105922f147b28f911e521fac14f8259044e23c447786272092019448382b311193a560da800d0bea47e4875841e976b004c008800d280a39cc7328baf86ce38d233fc3b31202243438c89030b6a038c2fd8013001a07cc00885f90bea1af409e8b2302d6058c47982f7069215441de8a9b0db21b7ca0286b70ab62424342853529b222044438857104213fc33f8f651f2209e41278fdf11e22dd6313864e8cff07cc25888170f9a0b3c19e83830d562ebc17187eb1e1609b478d43b3921a240c07185fb002600340f985f9098a12fc33f83b30dbe24142568b7306562afe55f8a9a96e7240c009800d03e605ac47b868b1fa227067b883071d0519fe486890301c617ec009800d0bf21b6448589c1029a2a6c0b588f70d16276c33f928b11e92a6e0f995a89383) (ReplayFast.packedGroup 6 0x1fac4aa829f052d103e2fd85f525160bcc0a6834f069a042434f89e111862484724822d0ef10bb61bf925512a909860f9817f9c72180472940e3802617ec36a84c30d9a278c1ad81f3061238e47288e5705c641bc4b687cb251620540a684af0cee2782048c5fb03e617e4071840f012205fc4f282610656260c34389e1029a0bb44b6835125161b62176c1f30656260c18583091c720b8c72b426184c20bb40bf89e5077e024476e80e30bf6004c00685f90d7a04f4591816b02c625541a48a9b0db2265c1b3824f039a24f43cc8627110a277c31c86f684c30bb40bf89e5077e103c0488edd03c6038c2fd8013001a07cc2fc86bd27e20c244c1832b027a2c8c0b1895506922a6c19386df132e0f7c1f1855b13b61ae44b6838304c226dc7888191006e23949058abd025a090c25f89211e260a8c89b863d212d1ae60f9951e84c307cc071817f0122103c9f8830913060034009832b02c60d2419383e307be17e42fd8a9b0dbe1b64591895505da27941df8edd0bea1af435c82e30c4e277c32786391f6505fe20782ed01c617ec009800d03e617e435e89c116ae0cac591816306922a6c19386d90dbe0eac1ef83e302fe4fcc13046b9827a4fc400686b905b624cc4db81fd121e10540c88abd2416234a35cc2d70e32078c1c582a117161f8414093c084c30034009816313b604f49f88edd0bf2362c476887716e60e0c90580a1157a04b40478ad514161ae415082610f6a437435d81d1238a02dc1409539227222aa56ac95f0d0a256a4dbc1cd15aa0dca476cd8b136e0644476868511d1362e4d08685133926de75f84ef1d8105fe07181f316ae0cac591840f1b561a144af800d0026058c1a48a9b13421c742fd84bf0bf2511435b86df144a0c9c1f183ab13820bb40f186bd2a3e05fc4db8b73048604b41c1892b1b1623b26d5c0e3002617ec25f8b57001a07cc1958163069217e454d94450d6e1b7c512832707c60eac591840f13820bb40f186bd133a27dc4ad87192a3e05fc4db8b73048604b41c1892711d2362e151940303224f325abc091081e27049f8830905da038c009800d02d620143ed814d16ae2e062a786b696eb13bc2798e5c96af17ec00984bf13022d5c27784f3095a39741b8898496af397c9f995ac9383103c07181f313820cac40286b50fb52afe35d94028d6b053435a49c183e6038c009800d02d6058c1a4832707c60eac54d8b23027a024420782ed1dba078c9f9951f16e605fc1218abf0e321a144ce895b124e0d9c4e04abf83c626844af89f712560d9c38e89c18546541ca01417f881e038c006801302c64fcc0b581f32a3e2dcc1a485f90bf62a6c36f89db01222af40bf817d09de19fe33f82e105c6381a33fd3511b9d05fe0068abd0026058c0bf89b7144905f6707958105c2383a048c40f05da3b740f180e3002600340f986bd012205f4277867f164605ac0b1834915360c9c1f193f32a3e27045ab8f211f9e2afc55e8df705ce2dce4bb868512e52afe0f98f5d1e42090c6348abf045624aa5abc9c10026003407182ed081e02440be867f02d607cca8f816306920c9c2fc85fb1536078c76e8b2307c64fcc36f86bd097e511451289b7157a04b41218b571dfe3a7c55f89a1032223b25abc1f316ae180c7b14b5783c62afc4d088ed125606441158c2e957f1a144ce895b124e25cc13c826d226d27060f980e300260034207809102fa19fc0b5816306920c9c2fc85fb15360f8c9f986df09de4fc47c48f0f288a28944db8abd04863164115892b0d0a249a4dbc5fb001a004c25f93e9128b10dc5df46b9928a1a144a1467f89de13ec2fd801303e60cac7358805097e1f6c2a789c082fb024420782ed01c600340f985f502fa0cac35c841d100a19fc3ed48058d0a1a244c647db93ee1a2c4c446b983e60cac734843f2b5a263434293f3131105f6048840f01c617ec009800d0bf22c8c0b5816306922a6c36f855b13b605f44af868527e6256a0bec1f31eb63e1c0da85f90bea09e413b8fc31b06195c23a846d08b60fd40be817f0112111c6fa8c671546200a048c40f01c617ec009800d03e617e42fa80910d722c8c0b5816312aa0d2454d86d90dbe265c4ed8f871eb6093c13c893d16ea3f0a35cc9e5001a07cc2fa832b13061a1c21f89e1083a19fe0a686b8887f07cc73483111eb50dc600685f5083a154c74a432d802600341b8409193ca103c0718013001a02441968371a182058a196c1f30656260c34391a513c1024620780e303e602441968b230656260c1b881f316ae35b21b8c091065a17ec2fc8a6b0ab60ecc36f432d8122279420782ed1dba038c35e895506e20efc0f98d791ada09e489c88850f32074409e831106590dc607182ed081e25540da85fb002600342fc80bf01722714451849b07ea170436f8abf13ca07cc5b940918cfe02dc17689e5077e103c76e80e30bf607cc2fc86bd010e474c3c987970f321f6c39f88850dee18d421f8b230656260c34389e101220a5c1e195b5132e0d441b8838312d9024615c82b50576228c49e89df0122210a21fc2ed13ca0efc76e86bd016e474c3cc88850dee06d42fd800d002217e406d80d112aa126c31c83f513be170436b89dd0c4a10fc4db467f8cfe038c0da85fb002600340f980110bf2201406d80d108b6126c51e83f5006e00d42e08e4d157e)))) (q (q (ReplayFast.packedGroup 6 0x55540698921053e228c4ef89a708b60d04215853f00ba213411d41af84e207cc13940e3812207cc009800d00a205ac1e6816306920c9c37d80e312aa06bc0e5826104e209ce2738d6c84e307cc13b827f1ec109861b793f08397003400886e0835f0244009800d00a205ac1e681f302c60d2419386fb01c6255455e869313c204f448186bd035e09cc4cb81cb03222394a4a89e3138209820e5d3f103960bcc4b641cb87761c740f1833d07060dcc3ee87d90f321f8413881ca84e72784366955713c609864b6867925e63c620d7c9030122004c006805102d60f340f9816306920c9c37d80e312aa0eec55e869313c21af40d789970d9a1b54aab89e313ba25b42c3838f0cf216c4130833d05d906be027847f13c21c7448181e307620d9c1ae824f127a47dc4b6833d035e0dfc14f80f70e52228c39f94a6835f25b44f083a713c619e4a5e8dc481c707cc1b8829680a3240c0f18091036a17ec009800d03e617e42fa86bd00a2265c43680e30dfa1bfc37d942f13061a7c17881470282230c2ab914306ae54341fa810908fe09cc18382c90e8e4fc44b6835d06a2504ca1c86dd13c612fc4e888e50ab61c6c2c68eb11d5e06bc84a909321a216ecadd87e884e700340f9801104e64fc47b082fb052e255413f8d6d0dc303c406842fb83e63d849f8800d002203dc1b880d112aa09fc6b642739206050446183b103c6003400882fb0dc209cc07b837101a225541b7d3e51af109ce7c68bb903e62edc14b838112aa0dbc1398aca8dc300340f980110dc20a5c4aa820d04ee09e4490887b1b0d1b86006801101ee0dc44aa80d104ee139e13c8d8686e303dc00681f300220a6415b955500e10bc6436809101c61bfca1789830df6240c0288997076207cc1788e5b1c7a3934737827912aa0a5ca6982b705720aec49e89211146277c12d8333045a2022178c0e310da024437f942f130601444cb8903059225b4178819113822392178ce2b00a2265c2fa85fb01c621b404886ff285e1a7c4c182c912da0d444f183890e361bec48183b103c607cc35e8e2905f22704472959b0b2a09e44aa829705e20a7c08494b481c701444cb81f30656260c37089e110f2038c17e836710ed0bf69f883091cc9038e02886e113c2024407186cb10f2265c4f183890e360dc42ad81f30656260c43689030762078c7398e5b1c7a393473482fd1416139c35d87e1053e089c1228920941707cc05b827712aa0f4466382950572271405d88a289cf07cc72680371ce60cac4c18903036a17ec0098d3729fe271484b84e701465124735487983e60cac4c1890302824fcc46140e383e60cac4c18997120627740718a2f10f11b860f9832b130621b402889971206024450586e10d9627740718a2f83364dda370c1f30656260c4cb89e3145e25b416486790dc128be4f1890303e60cac4c181411186265ca0989c113a2239433b819126ee3b4a505c86d00a2265c481809110f21b2c5058a2f13824f0c4724a2f93c646a44b64a0b83e60cac4c1899712060b244b689c111ca064443b49c187420bba43cc1f30656260c4cb890313ba038c0cd88779c520c2471a486d920601444cb83b1012217ec00685f507c20fbc1f4814d13c221b4461887712da0d141a6898324361a7c49089b710f20e1c1c288e5127a09a4052806d29ad26de0f982a30562255451789de90f31c74a6787ce90ef21b4461814d13c21c741f783e1120601444cb83b1012207cc1c1887706560d1c34186fb12420a5c4aa82a300a6186430e89df2322269a43bc86d118605344f08051132e02442fd85f51306486c34f82c901c61b2c8d489e290db05344f08051132e02442fd81f30bea0d241a789830d3e25b416480e30d96278c33c8e710dc33d8c1888fe281c7265c48181f313ba066c76a8e2d06223ab2028c0910d9a278c07180511382486c46186e1029a0d3c4db46e181c6024436689e300a2270490d88c3251625b433c923d13c10146505890301220f1c36a89dd04c216c436689e30b0e1af402889e1029a50bc4c183b714ba25b41c7833105d9014650580e3120602441e386d513ba09842d886cd13c6161c35e80511306486c1db833711862d5c1768381071e0e544b6887711c90bb638d81e303e61b8443688790d761fac0e7829f016e09bc1764b578e36078c0f9834f06a625b4490838f0dc221b443c86bb0fd6073c15182a9016e2554916893c80a31b344f1871b078e078c0f9832b246a0c941a386830df64a0c14b832f069224844b6895511860e3c1dd82a300a2470a505c0e3120602441e386d513ba098436689e30b0e07cc35e93f114162d5c4f08b73130648d4192834725060cbc1a4892112da230c1c78f190a8652ea5b9d3f10bf617d417b830706221a7c7c84b57a7e20534a178983060e3af2505d3f101c6024436689e30bf617d44e0898324360c1c18888c31f2248f434f49c183e60cac91a8693250626de4f0867912d9038e07188ed9c761ed63008e6084c3064c1ba839b11c9038e048890304c2260c07186b99c7a103e3018e7084c31b544ee86cd13c6161c1e381e303e61af41959235064a1a4c37d9283052e0cbc4f0896d12aa19e41c783bb0d72395a071c3b705ee1b544ee86cd13c6161c1e381e30d7a038c13082f9081e25b4a72838f0df619f435cc71b03e61b84747887904f2) (q (ReplayFast.packedGroup 6 0x13fc2eb85350a6647544d68109086e4fa20f2c1e508fe2424485871d0a6a165490a85b311fe125424c849709360a7447e890711f6223405b8617012e0ba2114c1e511f226744cf85b70e3a14d42ca921481df0244009800d03e61a0c077816b229e058a077c6830bea00340e591f908fe014404885fb002607cc19580ef09562c0c25f855b0d961b54114827109f613e427484e509ea10fc76588f712f2064446c44f58d7a0c2c4c5871b29de2362272c12d24160fa45a242298d0611fc0f986bd045213f49f88e4f1c522e1c7268e3909ca13d4044941b06ce1e044cf94ef034513f618486b8886b17e424a84990c5908a60f9832b001a004447b8979045225fc663849b1292225c06880b924e508a647b83b103e608a493980bf0df908a647b85b7001a004405b955503a225ec3ca85330806208427e40ef8d0607cc19585f5001a072c8fc8051012200442fc83730d6a23dc21a822909de2dd4353897f0e02034c06d84a1094e03bc8fa470183e634e413b86fd8176252444b83d10dc30ae414a46a783e60cac0068011198e126c4a480d104ee34e2114c1f306e60cac00680111cbe39dc114897b080625fc663849b1292034413b8d3a845323dc00680112aaa129424b82291a7510d647b85f5001a072c8fc8051002256ac27d844d07f6555425284971b1a08a644b80bb12fd072e1148435152a072a1b9d12d0dc23db42788f70839700342fa8435083a004c0e5816b00a202440da85fb03e600441fa80a30dfa170c382870109860dc406d8373225a1a9c370c4f309f63d9a353c1f30d4e569a1b9c1b501220fd437e8745002617ec04881b507ea170c26180a3001a17d421a841d039605ac02886b511ee0dcc4bf46b586120c44a734373802206d404880a3001a0fd4382870106e2036c2e180130bf6130c2fa8435083a072c0b58051234e0c244bd894906e6100c05f95ab1b1910d61148013001a072c0b58051012206d40f980110bea1554273950d07ea028c37e87050e020dc406d843511ee25fc4a480bf1ade0dcc3a295ab09f6363221ac1f3086a052447f91a7060e0c2c9af86a789e23db221ac1f3225a53a44174373836a0fd4051897f11ee003400887050e020dc44a480db017e55bc69f4371801a07cc008829705320ae40694229839602440da85fb0bea08a435a86fd07ea4f2cabc432d801a07cc9d4422980a2072c1388013001a05ac2fd81f30bea1a7c114832d048e2454477892711620edc29a8689066e30a47398e651cb239241b8876f02e6042417082f312250dc62db86bb103e0744280808104ee1d62196c1cb00a209c4009800d02d607cc0bf85f50bf6072c34f8013001a05ac0288271065a3a2c3008370865b013c11485f50bf6072c34f805104e2004c006816b01220dcc273843529ce0c2447b88b9131224542db853706862fb40348a19065910d60da800d0bea10d4a8644e780262c0c76b8a2486e7072c1b8805104e2004c006816b012207cc2fa841d00e601bc1618245069a1ae40068011061223dc45c898912f6258417082e31032185c4c394090c8a190c4a480db12fe02fc93d43718bea17ec34f805104e2004c006816b1c9238f4721830913121a9c723432d91ee00340f98011112e47144a483d1198e0adc0698294845317d42fd81cb0d3e01441388013001a05ac0488011044a0bb40368073065a08a47248e3d1c76390c18489890c32261c16391b30c8619144a480db04ee34c2114c225001a004c0b5827105da01cc02785f50bf61a7c11682291d1639b418488f71172262429b8bed0eee217435782e312c20bcc1b984351dae0dc473c4373836a17ec00685f52a1a39e4a4c837189de39fa196c013001a072c0b58051012206d40f985f5065a54341fa912d0b862c0a196c1f3086a3b5c89642ed83e6307c1b882ec84e356b490d88ae8397014404881b5002600340f983cd03960fbc197814d068e0d141a4816306561a0c37e86fb07ea0a5c297800d0cda09c4029843900e5014e0f9832d2ada014c60f837184565352029c1f316c256e41b782a306e24fc413e83730286242447a89070c323d7c16d805286e756e40f988b71192231c30c949d1ebe217c16d87ea86e309e4ab9436f91e6050c45a432d83e60bb41b78143121223cc196890686df07cc46488c7116a0cb630c8f151e8609e478242ed83e6307c71c82351c8509c60f988ef116224440a182711c76391413c8e3884e322c44898927002609c42cf854d026e247cabd867b1b7509c673682e10ef1072e04883cd036a004c00681f3064a0c9c0b186fd01c743041fa4051812206d4009800d03e601440b58163079a0d2419386fd01c60cb41fa40e38122004c006805102d607cc1e6816306920c9c37d80e303964fc40f98247124255cc61b82351e29072e48183cd03e60c9c341869313c2072c4aa83bb08fe1c740f1800d00220bb41bf8243070224841a089b70e521fac39f885f06de277c138922f06e255544d3436fa812464445189a700ba529a176c95505da1684490836f06e307cc178827704fe1ea2178c1f305e208d411b8d5886df003400880f301a10bee13b827f1ee90bc60f98d63045635c2176c1f3048e2554335827084e7127c1fd4271924227840f989df0c32320c13c8c4e839711fc17b800d03e60044135829904360a5c15c82bb016e) (ReplayFast.packedGroup 6 0x34d469982791a7d02f607a88f3017a223207ac0bf0176224a028c051039603be0a685eb035902460a6823a80d708b46b24053801a129c251807080a303d407785f5001a072c8fc8051012217ec0f981e5070e01ac37f86fb0d3e0a64a178347065e0d141a4836f06ee03dc0a1853711de014c24c84a7094623fc118888d11f6100c05e8bf881ef0ddc45888c90a6a309c029406b870e079407a80ef0bea00340e591f90bd6014404881f3065609c407b835321f201ac03282b9029225ec44b833d0932364c4bf433d92f626240f98987048a185c15b8f791b423ebc13b8948857307cc47b890911f608ec483861705723de211dc1f32ae903de0f9832b067a10fc02780f711ee242419b8535072a23cc10682a304763de4483861d094623ea1cac33703e60f4414c82950c8a0a7c483861904760ae61838fd881ef013c0f98149131214d41ca80f712920f4414c8295198e18d432282b912fe261c44b86190176212a07bc341009e1784006826b0546135c1c080f70e2a0f8c8d989870c3208ec6d082771f5d03de00685f90bea1c0c1bf866901ee194424b807089af0a8c1dd83410e3a078c23f87290fd61cfc42f94a7293a225c2538986872b078c2f081f307c20fbc1f4834f0bc61c544b08395129110fe0f9832b067a17ac2f090f907c20fbc1f4834f0bc61c5411b81e3029225244c48961072b0eec1ca893103ea3c2c6b482771e350e5623f85f904d21144332862d130e1b34409838312f108de0f988f711e606cc1068f0b046e3de21c3c0f5001a072c2f080910022555410983d1070d0cf648a814911dd079607a80ef03961784048800d03e600440f2955504260f4419e916308da191406980f11d160bb4123859e83cb03d4077809103e607941e88299052a458c32582b70572392472c8d411d1608b4477891d0176223a0f2c1e501ea03bc1ca8e651ce6135c5d7894a872b079407a81cb00a202442fd85f50dfe1bec34f942f068e0cbc1a2834906ee0bb447788b1122e244c488839527e255bc731439583e606bc12783672a120b840878e3925be34c20f2c0f501de072c04885fb0bea0f1c1ca81e5087e256c26b869f285e0d1c1a4892706ee0bb226bc1f31cca396413b8d40887f0ecc1cac1cb002202441e380f5001a1784aaa8213070f0cf42368550867b17ec0f985f50e2a0a5c91a869e8427003400880d10936036a0f2c0f501de07cc0f2829922c620ba0f2c0510a6a07942d681cb0bf202442fd83c70d9a03d407785f5001a47e42f0847f03e6084c19e8495093a127c32884e50e2a161c34f9235285e0d1c941832f06920ddc02988b10b3e446219ec5350e3a16b44df88fd105e253c2c381e30df60eec14e8741017e26ca109c0510a6a1c740f281cb012217ec1e380f501de17d400691f90b0a20bc37d869f053a50bc1a3834906ee0bb4477891d0f3624420f2c0910daa0f1c36680ef039611fc028890513d227ac0f185b70e3a14d40f289b90b2220a442b914d14ba25ba0f2c05101221b5448285b713d2072c00883c701ea03bc2fa800d23f2125424e849f0942271c21f80d306e2458cacf40f581de17d400681cb23f217ac23f8051012206d42fd801303e617e435e813d02d6058c1e68349064e1bec34980f509860e1c36e81e514ba1c6c1ca890513d225bc0f185b70a6a453419e867910ba084c3de88e70b1a1fe44e943958bd611fc00681f3002216b42c384d7072a14d429884f909d255542528785053222a435d91c512b50e560f185870b5a1c6c0da85db105252943c7885709d245344b584df021204b446b83952a5113a62c381b513ae25cc26f838f021204b4a9488e889af242447a8535071e453433c8854870f0f3436684f5247213d4008847f001a0dc406d84fd094e128c31380b1070e24144e389a9114a26e449f84030176026464a43878022003406d838709ae242447e88fb11fe223438e858503d24e2a26bc4f909d21c744ce84d703362e5227ec38708fe13f429a89e9139610f44de44fdab7213f42ca8905138e279c4ab86110cc11656008800d01b613a447e843d11fd13a60f184e9132626cc0cd83b10b0a43b2274c4e9087a253a27ec011001a036c4f4890912b613a44e544f588fe125424e849f09420dc427a84f98a6a14cc4d644f5ab72004400680db070e13e44f4890909ea272a27cc011001a036c1c3843f09f223ec47f8907111a23cc30b8403017a363a27cc4f51326227c4a889c91346066c05c86171aa113d6274894b1126066c05d927489d3078c1dd80bf0e82158c93a443f920a271c4d489e7087e255a0f2c5eb0bc211fc4f589f50b5a1c7429a81e5092a127424f837109c9079648581e3036a26fc2c294a513b2137cac78371139a1e6c4ae40f5839603d40f244e5921627d44d789cd13e2257421fc6170cc10e1e2db85b311fd08a62c68591136907962f081b50aed03d604886d50d96004c006816b03e60f340b18349064e1a4c37d813d01de072c02884ab22ae079411480f5119e23ac0f185b711d21c742f585e108fe00340f984ff103e214c8a687e711ae16445d9812f244e237c50a84a1175903d6006801302c606d4008812d27d206ec07a844f22b508a60da80110a6a14cc47489ad025a129424e915b0375079609e85f5001a47e423f801304520e1c0f285b703220ec40e687951042))) (q (ReplayFast.packedGroup 6 0x24942cf890f093a0f5c48d44f9801a004406a84f88a5b07cc1e58b7889f317d400691f903e6369c7da8ffd1efe09dc2308950844f14b43ed89e083c349bc2fa85fb00ba1a642f08051002600342fc8227067e059c2d0806f092e19340e584f903c20f8432ec3e3288d14b640289e50d0e260a19fc3cb1fdd072e0f983cf0395089e02e86bd06ee089c24b865d067e24ac4478925124224742da86850c6e1bc426b8882867f01741bb8227092e19742fa85fb0d3207cc19f89f313be229c4638685055e01642968c45045a315219fc05d06ee089c24b865d0bf217d432684210bf61a6415886190d6e14b4466833f0d4e22fa296c0590a591ade45588a329a21a14353c637203519762fc85f50c9a27dc4f788a91192249c4e580590c6e1542113c37700ba197411386798cc227bc30d89ac8cc3186430e89aa844f01741bb865d046217d42fd8699190e089c19fc8c3119a1a144644227987e07cc627822718ba17d400691f918ee17ec02e8699190e527c23f80510a5a27bc4f088a9131213ec1e58327067e1afc13b8ad48a5b321c02e852d11561a14451452d98ba07cc6278c87293e11fc028866113be260c1e5832b064e04f435f852d04ee2552330c5f5001a47e463b805d0bc211fc028880509f60f2c29680b703bd19762fa85fb0d3224ac493888f124222c42cf89190d0a016c643455183e63104ab58c5089f300340f9801101aa125c2a8433f867e0abc074852d0eb627843b984f902e9139624a94dc86f71864895405da4de017437d805107a60034008837b29a611341fd849709c90dee1bd844d29b9196e02c852c8baf234c497810b116513a604c84e911a513d621b80708133026404a84f48133222c04c88de8b5b225c1648898867b07a421e833c870f227c0f483868b2b0a744e48987133625c416491a68b23249448a891712261c7c91544fd8bc206d4009800d03e6004424a80d5052e0fac32e829a89eb2274274d4b1013a2242215c89100b622ca1cac1f305860194121437b80ba1bec02883d3001a004424c84a709ca03ce0f982bb052d017602883d3001a178400893af072a13a4028842b01e6053402e89ef06f60fa41f785e100a24ebc31a84f5128609a4047857e89eb03cc0a6805d13de0dec02883d30bc24ebc1ca863507ae26f427a849d238e26b42c387210b3d0f5e04c857e80bb0dec1eb88470ebe01742c880b70bc201449d782b908da11242ca808f1086272421e84fc8b2b11242fc91f48b2346ac028405d87ae0dec079805107a617849d7839507d20fbc31a84f500ba24dc4dd8269011e15fc215c0b723550176423875f1082202c31a847f0bf217d424a849d0ca2178c05b805d0b0e10ac4904587801a07cc2c3405d87d20fbc15780e701d2023c02e8269126913d6423875f06f601442f093af01e60fa42fa847f036a07cc2fc82ab09ea125424e86510bc602dc07380e9011e02540278247037e234402e88dc88572474233891887af0dec02885e1275e18d41eb824913bd0f5e1bd805107a617849d7839501e60fa41f786350bd614d41eb842b0b2209a422c8249137516464a08937238e127430b8934885718d4155824908fe00340f985f90bea26ec24a849d0ca227244d585e3080602dc21589250b0f0d4c2a8c06f048d0f5e1bd80f3029a56e402885e1275e0fa41f7863507ae112412484fd8bf23b944f344f58bf24e821ebc44903d211fc2fc85ad0b0a20ac40393a10b0a11fc124894104d2023c225437b81e6053402883d30bc24ebc1ca83e907de18d42f5847f0bf2228c45388a909ea224413484590c5a227436588a50b5a16141bd8847105a196c4498617198e10f4a68437b829a22a429a95b908fe1ef462583d711120d241a9837b111d13d6453863508fe17e42fa8257055a18c432f8495093a2104328889f1136202c2f180b708cd0e56253839489d312643c484e581aa46aa19ec97d1376264419e8966872b17e42fa849b01ee031c328438792fe27244c98969067b1c7c182c3ad22a103ce02880f3235508ee30e8f7881ef07cc2fc85f509361b8432840f38bd61adc11d81f300a20f4c19385e1275e18d42fa800d23f211fc0e180b708da03cc122837f07020ae41358789018e03dc4c189e11242277c4518337136e18641ca81e9060903deadc847f03e60cf407b898913de22a419982b103d20e1c3098305a19e212c18292b689af0c3c1244387939607cc1c3861b135a12744de84d727e23d9475c8085087a0d9c39a44d783d20ac4199822d046a3ca4624843f8602484a1c3c1f3070d03de23f837b01ee25fc26b89c886f70d040f98897114e1a2430c82b1179a3de41bd8fd881ef11fc07b849d087e25ec4d584d78d120e5221fc2af080610aa1cac1f3072903de0f980f712fa10fc4dd40f783d216cc29a85e108fe06d435e843d09ae1b2c2bb84ab09ca1a244c380f71315139629a921509fe164440f89f110a6527226bc1f3130a279c21fc689072b18641c3cf791e8e08ac425433d88fe1af448a8927123a249444785350d1216cc0f4833d093a246c07b8929087a1b2c491433d9232167c2018ff6857311b400680110bf217d406a84a70ca103ce236800d002203ca11dc5e100a20f4cabe40f3851603cc06a41e5801a07cc00882b70486543c14a41cb856e0a5a07bc5910e3e41d437140f583e6) (q (ReplayFast.packedGroup 6 0x14f644f843d113907ae452857f13cd05c615382b31125042e0a680510a8e06b2072c0510b9606d42a383f5093a039425185f906a218b2072c051082a055c09e85cb036a151c1fa849d094611fc2f780ff001a00442fc862d0c620e8c1799517221207ac084826907c20cbc8e4808f015e077c09880b701aa042c31a91dd0b3a14f40b887750e7e03944548897111e229c30c949e8a7b14f436a459d919222c446388890c320ba229ec53d02e61dd4187859d111e0924492459d80b222a4453889f05621864ad8455981de1c1446b44f98d221c5220ac0510b9606d42f7800d00224a9c0ebd16900a1042e0f983cf052d03fe0af805080bb00342fa846b083501460da805d03ae0fd48d2810b00ba06d40eb83f501fe01448b184e70ab22a5420a81d700a206d42fd8013001a17e40b384f88ab3105402e81b503ae0fd402885fb002600342fc914509f34f9c98b931e882b042c02e81b503ae0fd407f80510bf6004c00680110bf217d425f944523ca153c8b184e702ce50ec9f3931707be0f3c32782270db21b6c32b86270c4a02cc9ff809919ba0fb63018d1a821701740da81d707ea17ec009810b09a212fa19dc67f1f8a280478f410b8f120cec085439780260dd41cd839702650cee02883d30bea17ec07f81d700ba06d41fa878509f2004c3c7869f28fe0cec2a6929486770f4ca3f81b507ea51342ac410b80a21e241e985f50bf603fc0eb805d036a0fd43c284f900261e3c34f947f23561a0c0f984150216232419d88bd065a16844588ddf0c3a0fb495b82e105ca3d121f6d4db28790cee46480b7036a004c2a688c1197a19ec42d86a70e7e0cec10d94ed116a231c31d88bf019222246248843009e023c2ce8ca10edd0cee464854d118219ec0f988b1087231bcab8957f046a3d12085c05107a617d42fd80ff03ae01740da83f50f0a13e4009878f0d3e51fc0858559087203fc02e81b503ae0fd43c2813d00a213e434191ab016e004c3c783d30bea17ec34f947f021615641f685f906761e6c077433b867614bc0f981730eee21742f48cbd1bbe247a2f4c1f31bbe249a1f6c1f329da091c19d852f036a07cc027806902ea09143b887750eee0fac15e90d10e7e217414d80ef07da32f44ea8c4911410fb64eb88e91152250c2c78a0482170f4c2fa85fb036a0fd427c80130f1e1a7ca3f91ab027a14bc2a6810b03930cb42d0410b8d0606d400681f300e6072448c8c6f1bbe08c408588dd05360fb41fd41c98392017c63741c9924e2484637805b111e032448e84030b661404412881f0392214c8a9914d11a25254494441580a21e241e985f50bf603fc0eb805d036a0fd43c284f900261e3c34f947f0d0604f429781f30f521f642a682f312e622dc4b28343082a05d43bb885d0d5a187419685e8882b013c02f805b1226225416184148fb30bcc4b547a980a21e241e985f50bf603fc0eb805d036a0fd43c284f900261e3c34f947f03e613142ac87a90872091a3d4c0ff002601440eb805d036a0fd43c284f90f121e3c17983d30bea17ec34f947f116e1564489843903ae06d42fd81f30bf2377cabb88d70f370a6ca4a839b26651e3e1e985570d2650ea3c4c05101fe075c02e81b507ea1e1427c85f5234a281a27cc013001a139c27c478580a24f9c2fd81d70bf24c5c36f805d036a0fd4009857709a204a23bcc8d9126225ec4c08897092204342c7805b21651dbe45688b3012a22223afc1e903ce22223adc00d00220afc15a80d48eb3003400885f90bea0a2c5984721850209fc9f845838b065292163c2c728111c160779577116d13e60b391451529139e0f993f483af01442fd85f90b8a174427c86d7078a4a120c0c1f303ae3dfa07fc0ff07d20f8402e8051036a2d9c27c83f50302077207fc14d07d20fbc1f0805d00a206d4009800d16ce13e41fa943b068a0d1c27380730ab244fca2680ff0e031afc37ec231111e537c45846bf98de25cc489896512c650f430e8c5d06ce30c2273c1b507d201441f0801316ce13e4a1d834500ba0fd41a384e70a9a0ffc31586be89cf01441f48b6709f206d402e84e70bf617e499946f18c064072371c5ff1ea11b56460891f00b2228235fc0130a9a04dc0a683e907de07cc1ff84392942115c07f91950d6e22dc48988d72aee377a35bc1f301de377c493891f111e234433d809519651a9e70d8fdd0cc30b847a545a9987e15463018c8489fb003403988b1122624642cf888f00b6524a125c14d065e249c48988d11252167c12544f98bf617e42e285d10dbd03be2d488e31181017661380ef00b913a6ab685511e0e08d47a14099813213a449b43d783e613e20f0c5f50bf2490c326405d80ba17d42f080510bf20784327864d08da2e5a0f0c05d00a217d42fd869903c214b411381f324de0f5c9219079079e0a5c1f583ef09fa10dc3304685939618644e4466180ba17ac2f081b50bf617e40c7949906ea4c7a27ec05100ba17d42fd869903c214b4113926f07ae490c83c81cb079e07cc14b83eb29a60a6400691f9002217e4254807106ea1b7c27e80ad0d0a1a9c2cf866113ee18dc4f746a783e63fdc7bc8faf1e8e321c68a822b04ba2ac2342c011015a238444f89a31396272449c80950c2e345227cc0cf05310f5e1eb924309f10f5e0f98f7f1e9a0f3c14c94d3039602dc80d822d111e) (ReplayFast.packedGroup 6 0x18ac18280ab05810e3633c8450815702ac04a430580a217ec2fc85bf28c90b0605e8095036a11341fa4231812a18ac0da85fb0bf20afc25083992b660fd20f7c051036a17ec2fc849d22f251941fa41eb83e6091c27e86fd078902f604a862900a2004c0f985eb0a8a15242a585470272156405e9203046102f6006832d00de0fa4a14409580a206d42fd85f9012a189c16094af073250ac1ef83e9073e56cc36c81eb017a129c8a383f50a96151c19641eb8c8a534a05ec5f90bf61b6436e95b300ba003400880d1002601440da81f30bea15dc06c8139159a02f419387150cca0fd4a23854b0a8e4be438040bd802604e40da800d0a0a14641fa81ef094601bc2ac85a10dfa0eb204ac0510bf617e431683a704d20f8c04a85bf0b922d5204bc0bd11fe227c05c8950812b17e431683a704d20fbc04a8051036a004c04b83f5287e15242a5854703d64a540e040978bf218b41d382692a2e0af414f83e300ba00348fa8011012a03440da847f0bd606740df84f50b26025c2eb83af060a223444988a7112a078c1d887210e3e197a182c05d017a01440da81e9060a0ec405c88d5128e25644a8838d067217bc404861b12990c1602e8051036a1af448388f511fe1c7c2f78415060a1d7447b43af8cf607a42f4890711e623d438f8721075e197e19c83830ed2197a33dc88d0322222a2f4c1912965175e47c88990172252a04bc5f90c5a0e9c0da81bf07c6067404a85a90bae323c6ae8d5b06ce236c44c80971321175ea8b82f117ee2fd45fe8367299516a60f98d4717de08ac6a2459391de223c488891b124a244c48b88d101720e0c0c88593012e44c227ac00d09e9167605e85258e422542274cda50c063592035c0bd1b3a01ac6b944e583e625a4342878d1e8512a60f984e888a30bc45fd42ab801a01c40f982ab0cf255b47a142ab801a004406888ef111e24442cf95ae83af17ac0bc84330a4903fe0f986e080bb01442e5805d0bd6151c56740e587d2511a04ac3a72851017602e80510b9606d493783f480bb03fc02885cb036a17ec2fa80e5012a055c2a583f50556075c02e852b27ce1a6a0ebc051012a055c0eb42ab80a2172c04a815701ca00340f9814d06ae01c40ee83e30489025604a82ab08a20e840da81310535114607283fc878b19e42d4437983e63244649830919390aee27284a885570aac04a83a9280e039489f42ab812a039415580510bf617e415d80d90dae1b741e98396857701440da85fb0bf206ec1f886dd291a0fea155c00d00de01440da85fb002607cc2fc813705360fc41f583e90db2090c5668700812b039402885cb0022025405780ad05760de43148559002604cc155437980a206d42a2844f07e90aee0088095015a02bc31582ba8217004c08542bb80a217ec00985f929461b7422893f7021704d4179409580a206d42fd80130bf20254a5182f32a26042c06c86dc821701442e581b50026025417995130a8a0fd4072835107460bbc1f081df021611340f5410b801a00442ce409581ca01440098133012a042c2ac82ab885609ce0a691848217039402885cb036a1514075cbbf07e9025607280510b9606d404a854504e60fd204ac09501d6095c07f80e50ef20cd400981330ab20aac085800d00de17ec0f985f905760f841e283d304861b64312809925ee0de215dc0510b9606d4006801103be0aec1fa859d8932035433280f285770144075809501ca15640098133001a01bc2a48c2b001a01bc0f98247002604cc006806f0d6e244a085c00d01ca01442e581b500220f8c0ef810b0576035429ec499087f06ac1fa410b80a2172c075825701ca01442fc862f02160ff2215c00d00de07cc118c5a11bbe13f2075c0e500a2172c11880eb07c60b040ef875b035610560da83f5092a56f40f543ad83e630146068c0b1bbe0d9c48b4231812a039407f80510b9624c4006806f046216844874231912224d42488541066a10ac02881b500260abc11882f30212544c3c881770a8a02643ba83f5061e127c392894084630034037801303e604cc2eb8dde81d7025400680e500de01442fd801303e617e40758269073204cc1f486e904861b6456686bf0462538204ac00d01ca01bc3af80ff03e61af445c88bd111222b404a88b301d622dc198838d082a09a41cc83e90dd222ec12188cb075a22c438d87df055e2dba20ac29f057a0ad416088b118464bd446340eb873e545c1344095917a222424888ad001a01bc3af80950b4222c4118833316ba03aa155cca91b9a09746f240eb83e60e44155809501d62f6421f8bdc84cb262430e897a83d707cc006806f048e014400985f90c5a18c437482692a2e04cc27e8ddf0ab2042e5df943e81cb039408580510b9606d42a383f5094617e400885ef093a17ec006826516ce1b7c0f591aa84cb172c0da854707ea127425185ef001a00442fc83df03be07ae8fa80d481cb042c0728051082a055c0da85cb0a8e0fd424e801303d6036465041eb836a004c09983ff096a1eb2085c0e500a210540ab85f9002206d42e5854707ea127425185fb002602bc05883a50c5a042ca4a8b67026e036436f410b802201442e581b50a8e0fd424e80b104ca128c2fc862d015e0e94047810b01ca10540ab85ef01fe00341e986cb06fe0d640ef80b701aa072c31a81eb0a7a15fc4e4843d1375)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x35f46b28da506ce0b8c4b1862f0dd20bba05ec5fb03e617d483c869b1aa6361c6be8d731792369a054c01100ba003406d8051029a2b3483c84e880d7014413981f10bea00340da8051012a060402e809703de106c1c4801101b601a400981f30bf202a41618247048a01941a68161017a0aac3188ba1094204cca1f80ef067a0b2433f899308be01aa155c0690bf218ba054c5f5001a106c1c480970022036c2fd8013055602a405e93a705e6545c0b09205293255820f8c0690bf207c41d1862e83e306d402880950302017404b81ef071201a405e827307d20fac2fa9447055602a20f7c547094a0fd20c0c0510bf617e42df93ee815307cc054872105f63eaa054c94b27620b24791409580ba01a402885f9015202543188011001a036c0c080b327fa025c04c8c9b0c06323a0c0c1b5002600441cd83f106ea06fc1f080b12516129c1fa854524ad025604a80510bc217241829079073a567207ec011001a036c05993fd012e02641bc40a9812a014405485c9060a189483c40a9812a017402881b5015203968ce83f4815317d4250849d093e41e41e384f906ea0b041f580e4812b02a400680950022017406d805109d2025c25080fd060a2b3a07ec011001a036c2748097073a0dd41f1913f01f502f64a38969017e23d2054c3fb012b01a402e80a907d60e741cd81ef012902a6028835b00ba01a41ba83e107c64a2c05480bd07ee004402e8069036a17e404a81bf01621294a3040bd8022017400680db00d206d40098139026e06fc22b80b1094a20ea054c5470022003406d84e1036a004c14d8095089212741fb83f510e602a404b80fd00ce05842ac806a8153354c87b8d96812b004400680db016607c404b8099193101ae6fd81f31bc237b46dc8ae51a5501a602e805109c206d42fd8013001a00442fc85f5012a01ac15f80a9014a0e1c2f78547094a0fd42df85c9060a1b7c31383a706ea2b6c32683e10786442406d907901fa019c034813307fe003400981610022036c0da81f30f5a1f8c5af833d030202f41c4838d86120c2c72a438991ee25fc05f8948870f025403580a907f50cf68d3817112a101ae028919d00d50aae33c859e84c3180c7cd41d79ab606be13c8d58833b35fc13c8d7482e306bc13040e78112417a055c037290101ae0558627012a023c02e8051036a17ec009800d03e600442fc85f50d7a01ac15e8247048a0d1c1f0814d0b0e0d4c1a6862b084217bc0b080d3245a194404b80e70d36172436686cb07ea10cc2ca838d224605c42bf819d0c760cf4479819b1295067647f899303360e1a073c5f50bf2194427081f3017a2c7c83c40bd9b3a35946b98da51a7e2d0c6d3406b81560e9c313809500a206d407382ab033a0f840d6910900d617bc89f406b80ba014400681f30022034c1c7829900e201b40eb907900d602f20cec2ab0156039c1c48095074e01741c7800d00e201b40eb8051036a17ec2fc84f507ea16fc0ce86de871b2254a6885ad234d075e02881b50bf6004c00885c90d960fd424e80af0536075c09684c0871301440da85ef0b8e0ba657483f48557039c05583a70c4e025412b805d00a206d42fd8013001a07cc00885f90bea0aac15a922d0ca2193ca8185ef0d96028c0388b4d092a28a405784c1053649740968679071a1bf4a4f8c5d28ae313a15ac0d308ea169a155c0ab0c4e01440da85fb0bf217d41f087030c9e193431583c3079217bc2e381ad0dbe1a6c5a691330a45039e0558627012a023c02e81f313f2223c49282b301ce0ad431582ab123618d49b5857f061e02dc91685e3265e0f0c884859081cf249424982b300ba23bc35e89110172039c3ab90dd0d760ba436686cb122e248c2d8819b283d0ba6844913912550aae0558627124a223c02e88ef012a023c02881b5001a07cc00882ab1222534c14c83e1016e034c0d682e90bde167a155c925111e06d405c82e90afe18ec48e85ef04e6167a055c095011e01740da800d03e6004435e830507ea02ac24f92970932128c05780d3074a199414c82ab07c2161c8d9838f06ea0e221c7c1f300220034069829909521674178845117e208b45f9438991de223c48889291236245c15280b907121232155c0ab012a00440da830507ea127c05795bd03e60174006849901a64a5c33282990946023c35e8267138209148d982ab0dfe0e7c477888f122224a448d8913054a02e41c7848c873f07cc008800d01a60a641cf42ab801a0254008929703e609148d9826700ba034c14c85f900a217ec2fa86d70db20f0406c869b05560e7e254859d05e216a45fb8bff17ea48345f942ab812a004405783a500ba17ec2fc85f513f21fb2055c30501560252085c5fb0bf22f0c36c40bd836a0aac2f784e4815717e422c862c812b01740da85fb001a07cc00885f90bea0254314862b060a02ac05e810b07ea10d406986512b6a48b2085c0bd012a18ac0f7862900a215142a582310216545ca154231801a01442a5806f0a9207aa05ec2bf285208c4a15839f017902ae04a862b03de014400680ab075e4e7c9338230875f02ac04a862b03de0c14028948f075d02ae88880aa875f07cc008805d001a034c14c80950c5607bc314805104e60eb20f7c0510a8e07ba1d6c2c105550e6628483f485830034038801101a216741c68911124a18ec48e40ab812a) (ReplayFast.packedGroup 6 0x22cc45d82a9070a2ce204cc00d00a6025c0da8051069e4724009805d04860584035814d05760cbc17981090c6a01a42fd85f50d7a23c44778909121a23dc45782a90d0e0ee40f385431672435c1c983850722220448588f9119e215c3b986d1026252740b984c1120e026411b417b8f2a1e643b98885227227dc4c688cd0282150c0b9409785e601ac02885f90bea171c2e481810496195c9d383c3072d014e0358051036a17e42fa80530bde025c2e4818101ef092c075cd990cad025e02880530a8e06d403485f907ea127417d405380d603ac333805300d601440da85f90bea03dc04b83f481ef171c2e4864c812f06ac028405381d60fbc1f1809700d6017402885fb002600342f085eb00a6093c5a681ad02c20aec0c794990a4503ae04b806b00a206d42fd81eb0a962d3407583df07d2092c1fa923d0576148c0299499031d014e006807100a603c407b40eb80a207ac2a5806b036a17e42fa80eb06fe1c0c0bd83f50b8e08c20bdc06b0e060b02077c64f0932195a075c09703d603bc028854b036a05ec14b80ea858301ac03485f90bea199432682bf892a18c214bc1b50a2621ba077c06b00a2152c5a6829707c2053415d80ef0a550aee2fd85f524c90a5e03580510bf217d4127837f0b8e1724118c1810786195a0f5c09700d601740288013001a17e42fa8161046207ac94a8545049e171c2e481810496212432b41eb812e0034009805d02c207ac1fe424f80d601442fd85f5169a483c295424b860a0e740c0410b8752042a118c14d06b107ae0358051036a004c2a284df169a0fec25a91652abe14ac2e48e228133191ca05409780d601442fd85f90bea025c38183c90782193c32b86df09324fdc1fe409780a2004c04b81eb282a026409b41eb801a07cc0398ac7233102660288545012e004c3ae8099026502a624d849509320aea04cc05100d602542fd85f90bea52641fd80990d2e042c312844d2a4a193204cc0510a4628a42e385bf1c45025e0288b1d00d606d4009800d03e6285c03983fd0a8a137c1fd84b522ca557c195851307ea128424f81ea812b07cc5a685090a160caa035c051036a17ec009800d03e617e40358243236e02641f083ef068e0d240548095060a042c36b91c907ea04cc9fb852f0a8e15646ef866d04950256054809907de0f840358349068e0fa404a81f3052e01a402e8051036a003400885f9012e036ca9c91c901df0dd40c04097836a466a04ac099036a02a41f781f307c20a5c0358349068e01448db824300d20174006806d01de189404a85ef0b8e08c41fa4095801a0044068809720f20e3c04a8d651b4a0b8c48940ef81320fbc05480690bf25182054c09907de07cc1f0829700d60d241a3824300a22c74034805d0bf20ddc109824f01de0afc31884a309321bf404b838f17e2244c0548910857f189424e84950759093e04c83e100a201ac1f491b721310266028806b236e02641f183eb06ea07cc0358051236e02641f18327246a147c0da850d07ea056458e806900ba17ec00685f90dbe19ac07783210c6201bc24a824706e20eb204cc06b00d201440da85fb002600342fc85f5049e0dfc1e081810db21b7c04c82bf058e0b04190841b092a12643184321a2f20bee2518630858f17ac121806900a206d40098011096a4a5409c81bf250e1d72160c5eb2ac20c8429142bf87ea50fc2a592948133093c2fc85fb00d60dfc1e086df0486014403486db01310aae17286608133036404c917907f902662fc8631142e156404c866c84e716f40e840998bf2004405980ef0131093e0358051036a17ec0f985f907be50bc193851f0a32093c1ce931e849f07cc03583df064e0144a17851f036a14341fa851902b2090c58e8013021604cc26f8559049e128424e849f0855093e0348364848701442fd81f30bf2545c1a2951f25060bbc34b83a30db107c60f980cb0531026604c812b9966180c651406b8256014403581b527f1075e0f982b704860f8414b419d87ea17bc0d541718282535a095c051036a01ac2f785c7092a10fa035c06900ba01440da800d03e600442fc806b05320dc406983c3030207bc56780ef894e509a054c17105c602a205ec1f303ae3592054c1f3033a369204acd5d02e24ec44a3406b80ba01ac04a82c7012d025603580950302004402e800d01b601440da80130bea02a40b88d4b11e6252c0cd8957067a03642bb841b09462c12054c0950022017400680db00d206d400984e9015202f449688f312a225242dd82c9128e03bc9f88d49060e064493988d528460582077c3b703c60e140f983671a8e35145b881cf05f2096456c40bd83e602f41b382791a8d02a64a580a904f202f66bf86031ab502a60f98a0e80d70254008805d001a036c034806b015202f413980ef09d207c4095893912a225fc12782c927e225a4106834d123909ce008805d001a036c03485f91b0e05c46a581f111e6066c4ab86cb0c5d03be04a806b0152004402e800d01b601a407781f1025624e44a888ff12fe093c1648d4912d2064417783a111c104aeadc812b120e27bc4a0898712b2078c2dd83b7066e0e14150824f07ba4fc43cc830703a104ae31d892d11e6256c4a48385055a078c2dd83b7066e0b241ee9211128e1e6445a82f3039e04ac0c888d483e3266c4a5863b132503be03485f91aa6)) (q (ReplayFast.packedGroup 6 0x490c5774305877a1f0a17dc08906250bb603d874a8597079c1ed42c78a62160a160c035246501de0178076857f183c52340638056018a054c49701510aee14e833c855b08c443b42a98b6a546a14bc0852b210a3e03f959684e70ce4a964265803a42c2128c42f2a45093e0418a38849700cc3504243810a1eca11dc07f15e508de09e940c846304f49bb4229806a29620f5c4310e9d0726043935c83831624a9441bb80fa519a0d9c0432295027e007809e83570efc139418380664d620c0c5bd2ac505ee0408aea82e7040c2694137879651fa099c03b157904c601f84108217022412840fd8c0e2c8207bc609051d03be305933681d7022452840e586ce0b2a031c427046a018c55740d98d461a6c95295610b9615241fa40a7884244fa04cc0891ab5025e005800f0522036a035c029264501a61e783c902c1017e04283670b02410a02ec637095101562e385c90cad014e1b3904080a301440da85f90bea01ac029805500d201742e4805f07ea0b1432885ef15d10176034805500a601ac02e80510bf217d409886570b8e03ba034c05500a601ac02e82b700be04c407b80ee80bf0154029806b00ba01440da85c90e061bec02f83f480ab025c08482f300a601ac02881b5001a07cc2a2854b0a8e156404c8703014e01bc1618055052a03b40dd405580d2025c08482f300a215142a580e500ba0364053804f0ab206d402a83810535039649788b3022624ea06cc1e303ce22ba053c5a100a5015603580990df6014c3818fef00a2152c2a4809702120bcc02e805511ea25844b988b7128e0edc0a0871d05421f3a02ac00d00260174028854b00d6026437d80530e063fbc0b0809702120bcc2a285590a8e152429785df0bd601a40da8c6f00de036428181bb292a40bc05381731036039445c88cb1182015445a40e5822624044c089a51386254c4ec83b70282120c05f822929350366161810905e6156400685f90bea502c294864308e603ec05386308133025c08482f300a215142a58559036a039414d4097812e0264072805300d6017402885f90bea036409880ef0b8e03aa072c3df0215036602885470a960264029806b001a07cc2fc85f5048e0364664832d00de455432740d983e6014c02881b5048e151404b8013058a09141a681830535026604b805300d6017402881b50026172438186fb01320fbc1f48353069a017c1fa8545026e0a6a04cc05100d61bec02985c9012e01a404c854b0a8e072204cc1b503e600442fc85f507ea10a4334824707d60adc16186510bde1254234832d016214ac0bc81c0812f014c035805103e60364072813301fa1c0c04b85490a8e0dd404c8b9281fb01ac028805d00a60364072813301ee03bc2a38549013207cc07e83e1048903f6029805100ba01ac06c80f701de151c09980e50a9202640f9872d048903be0da800d002217e42fa83f5026a03bc0f980fc826b11b454482b48267039406c805300d6017402881b5001a07cc00885f90bea152c1a9809723120ad43e9864f01fb0f0c77c40f780a217e42fa85c701ed039602980d92092014400980e5026603f404bc05300d601a402e8051036a172438186fb012e0fd207ec06900a60d4c0da806b00a203f409a817b0b7e1b449fb87d327da47742ba83fa82f717ec2fc85f50dae0e7456d9186826b004400681b500ba01ac009805101ca014c1a98395056a03f42fd85f90bea2a6c09a86d7073a0dd41d9865c826b07cc8ac8179048d03f6009813502720d3c94540e58a8a544206cc05101ca17e42fd86df030206d406c80fd0aed05c61a38244826306040da82c107e903f600985fb1745039602e818100a601ac0348051036a1c0c37d809701c9026617982c3058a10aa04bc5f90bea017c33482b7057e194202fc5eb1fde06d4009800d03e600442fc842906a605840988b4d0a55014e035806900ba01440da85fb002600342fc86bd00a60bcc1218109012e017c177928b07020e841d186dd0db21bec56680990a9604bc1fa8171120223bc48488f7121614ec2c68677066603f43bd8619120d05c62fc81710c5e03f63218645093e03f20b9c71b0e3a27d20b8c1e31262262448a897911b22604154871d06820ec42c794b6813305848ac929480bf014c04b82f30212090ca8b806b00d2017402881b5002600340f980110bf20f84197814d069e0aec0b091c9013204c402f81711262245413288b9270207e461f417183c601a41db81711232243c49388b10a7e1c740a081730eee05ec1ee8393070a24a4366891682f70ab415089250c8a24420b8c1f305da06cc0a092b7119222f418583070475017e0068013069e0584477805f11ed04c62f7854703de0fd429580d309460a548cb405f869e22bc47d82ed00be06ca04cc00d00a6025c0da8051069e4724009805d04860584035814d05760cbc17981090c6a1af404c85d5026223bc484890d11ee22bc34385b907721bcc47f88810bde1dccab288fa82630d3c2de892b131a05c4466409980a6025c0da805100d60f84a8b81f30bf217d404c80b7052a193c32b85ef0a79026635e806b0c6a014c12182f302120cbc0a6834f013205ec0068097036a01448e4801300ba05841f483e100d20dd416083f50a5e151c098892b131a23340a082ec8263078c1df913903a222043b9813102824e040bb41319162) (q (ReplayFast.packedGroup 6 0x17d432b83512ade25444a585eb08ca49ca1a8c07100a20bd41a88e931cc60da413b894a84e3486c183827115010d4602881f31b2236a46cb8d3f1afa35cc1b491d885d30034008926a85cf17ec2fa89ed0d321b044f5862b06a224fc101896e857715b44cc41b780a206d42e0857a80e301c402881b50bf6004c0db92a10b8e17bc2bd84c10a8a0ba20dbc05105ea15f4366843713320aec30086cd1f160db476741859326273c36089cc80e301c42d386cd00a206142be843703e6091c95b8922831306d41fe83ff0a8e4f720c2c0710d9a17ec00994991746134417981890576130c0c282e70db625bc4b486c5087a25dc4b385c9089a16a20c4c2f30d9a014417a81b5002600342bd85c50b7e19740c485d9036e23d44b688b7028638b41b68e5a836f1b5c36681b706da1b641be46d780a2177478745d985e6004c006801112c650144cb942d028636ccabd8e3c8b4f1b3402882f50bf630bc62c836306da15f4a4c8c6f28f510de2b4856f1d9901c603884370b4e1b3402882f50dae0d8c9ed42e7830a1b3402882f505ce3e3c1b185d88db71b3402882f51332258c2b786d985ce3b4a2d3c071086e01440da85fb0afa15ec2e285bf293220c42d382f300a20bd42f5833b12c5169e9ed86cd00a20bd42d3836d0daf180c76945a781120bcc00680111326265c4b18461080a362406d826b208110de366805105ea06d40f985f51d3e3c3c77f85dd0576021c2b789930afa15ec2df8831132e3c7c20291fd0d521ce44358f250f620952038c05105ea06d42fd8071086e15f4a4c88310b4e3c3c6e68f1f0bba00744c98cd108c2357436ac45722b9169e01086031bf910de03885df0d9a06d42fd800d002217d421b949903d60aec00f86d51d9a3b2c6618569138e117c2308ed11a9603b415a81d50b96169c71646d58bbe1b3402882f5036a003400883a11332271c1b685eb06723e2422f84611f1a35e407682b503aa172c72d85a789e2277215dc6cd00a20bd415d44378d9a014417a818500420aee74f83631e1d0616366805105ea370c1b18de480e301440da85fb002600340f980110bea15ec0c294991746130c2d48aef086e0fec24f84a100e201bc1a9944b02ae1464069824507c60adc38881c7057506160da80510af61b3402882f5036a003400885f50b4e3b3474f85690042007c4cc89c71b860ce40f58ecb08c206146a545a78d9a014417a81b5001a00442fa856f06c626644e38f0f0042007c6f2833903d617ac2308d79030b03b40c292a707ea05e42d346d1899a058a366c0511e561afe3008fda8d6f00dc21390bb00d51ab61e594c88d4f09fc82046819bd2008478945238a464102206c03709e6002c007903f15da40d4206845b221519f633e8681218d1a862b483690d624322216c69926321a8a070c049020a145c0f6841901c217cc21685c5225e12fa34bc517020a012432e4685831e06241a4865e827711bc09d467b989a31ec1168c3c8cf314840b5467789460fd2335c36b05a119a624b80a28cc30414289804103aa4fa232fc10521491976a3e816a897719c4305849521be12ec1fb95948b33175426c81030b321704094462f820a01049f4462987ea15242a78ab88c4f062488d85df07c20772312c0c7172d187601f84188c371bbc95745eb8bd63e1c9958ebe8bd717ac2d6836d1f9117ae76583691dbd17a60d482968bab136408184bc8b5b0dac1b38f9e8b53151489745a7807210dc078806e8b431364578459f89aa0e7a2cec4d5153d0e6628d83988b2b40dc10a4139a52204e22c9c43707e916461b6912521fe4e52285c50b07e9163622994f88b1319cc1fa8a250a26130a070d03b0a2e17cc0704587805e020c39b8ad281b3470406c45838ce252622c0c4f114d515fe04290408aef007400f8017180d15d62b6836d14c6290440886ed207a4ed432b455999b617fc66b453d86d22b9229dcc1900363762295c31126e9148e04080851a9d048601281208a3f1804805435581da29f20bac34302e90af615b902a84730af41aa41778a86215c3b99217047205da284c2e51c1d1416407861d143d13f622d8a1289f3020c39c40c582f200eca3880730586031412284f587c2077a274d1492342107a272c03108ca295c89d44df88c20012269c30906d2515225ac4d921f91236140932d090743a41d9445980a2439222ac1c32a9911462e594ea87cf14cc1f3443f8082036a032c35300ca43e221ac065286d10be2dd81cc81f3128407c43c187c60f0211fc23f20a110ae040827720ca1caa100c2a1071608043db40ad815a02bc12b9458882b118c13f90b8882317fc79e43f9805600dc61a43f1885e140c20e43db846a08521e3c3a322350f1654b89fe8787021403d8cc487830b0c97e43b380fe00b486943af8036007c5ee43a9885e4c9a1d3d16914ea173c20f43a386a6473a1d0c56b0ade3f4a194c22325b24ae41f18328872f09fc1cb439f88aa0fe21ced0910fc61384961439b804e496a1cbc02d26790dd6975836706ea1f1a1c9c45b012d0e4681987c925d50e3e9c287e4870f15ac98e4379973227fa1bbc2f725a90dd681e913a86cb0224982435b846a42821acd29302710d3e01f8521228204cc0bc83418b9e133219ec0cd16b50ce6a5f8ccb19ca0dac678432d8096183c190d09108620c4ca92841a8627) (ReplayFast.packedGroup 6 0x127c250849d288e0eb2097c1b50a960fd42fc85f5184e194207fc5c9002600440069405132601440f982990bc61914a7d83d10c6a266c34880ff03ca26741788898817703d433b854b00a20bd44cc89930026004400680d9280a16ec0da85fb03e617e42fa89a105520efc14c92550bc60bbc31a864d12f2064c43f888521a21e6405d85a903161304084812f025a1bac4b188db0dca07020c9c05105ea266403885fb002607cc86b868306121a1c7b9899d1702130205dc13d0bc607cc92a83bf00a20bd40da81ab085e02ec0c9889911b646b451383952a320a6a33bc0130022014417a800d01b250142fd84c30b5205ac33b82ef055119de35a805105ea264c4cb80130bf6130c4cc800d0bea107c76c8403131e03d406c85a902d60d24008940503e61a4c4ce8677053249548d693fb245218d444c899b05e3245c05d82f10c32212a33bc6b501ea014417a8993132e004c2fd84c3133200342fa841f1db2100c4c785550c5610dc0da85f9129609e437986510e0e19da35ac0f50026036400685fb098616a40b583490022014417a940503e62c8c19383cd0551036602882f5132603d403885fb001a17d43708351086e1b641d39169222e265c1e5897901b20c1c35a959e8db3014417a86e1133203d41a8862b235626844c985fb001a17d40ab8155083e265c35189791db21a2c36c83630ad6405a36cc4611aa90d462fd801306a2055c26140f580a20bd4009800d03e600442fc85f501ea1b7436d86df0cae1b644c994051296179c37089991d6a1bcc7db856f1d891bce02882f504ee354c1b18da88dc301440da85c50af51b7e009800d03e617e42fa829900d2492236cc0f50db617e42fa86d90cae1b5a36dc051002600348d581632292058236cc07100a21b6c9f886df06d6360443386d88dbb03d40388051002600342fc85f50386058c0b0863d22920bbc32b82a90dae1b6c36e836b0dbf352439086d88dbb4fc40288ec910ce066c4ab46db80e201440f9836706d23aec6ab82790db3118c4a846d780e2014436c836706d23bda177c1f30bf217d414c92550bc64fec32642a980a20bd44c985f90bea252c32b85e7017e354c6d483631af903d602882f5036a004c00681f3002217e42fa80f509560d44177942d1326501436b89990af618f441885c3132e26840a185370552252c32b80bf298d0aa60f982990a4a18d415489788daf004c008805105ea0d44006940513261b5c4a580bf0db636042b78d488db7014417a8993002600441a8800d280a1b5c2fd855b09861b7436f897902820d8c36d46df80a20bd44c9801300220d440069405129602fc2fd84c303e617e42fa832b2292437c32b836324e91b764c9894b017e01440f985f90bea350c6bb814104f225e4a4b8da88daf156c009801100a20bd41a8800d280a06d42fd81f324aa14944bc81410dae1b6e038801303e60ab4697846121be38ba36bc19511b6526414d438980a238ac2b78e6685df03d41a8807100a2004c177855b06de0e2429286c127e20c1c4bf88f70336352476484610d8a17ac4c6883121be53ea360c0130bf6156c26184c10a8a01c402881b503e60d9c1b48d571d760c1c4bf88f7087a118405d897d0bd6225c25093d08a4b07cc360438986de156c1a8807100a2004c0f986d706ce0da46ab8ebb060e09dc1c489510a4a0caa36bc36f002617ec2ad84c306a201c402885f90bea4fc418386d706d61b146a483892292195c4af87211d891b5e1b7807127e20c1c2ad835100a2004c0f98d811d920e240cd832b11fe149686f84610bd50dbe038805106de0d9c1b58e6686df01c40288e2b06d238da177c0f506a20dbc93985250c7a271c48280bb114a0bbc05f895685df07cc2fc85f505320bbc89e80fe85df178c0f9925500e2014417a93fb05de52aa31ec051036a54fa292d27301ea12ac0388051036a17ec009800d03e617e42fa84c3083e15ec2f585c30a4a0a6492a85e30c6a19349fd84610026003400889c5290e273c45f8537055114962fc85f50cae18f423285248c7b014474983691cc50dbe07a835100e201440da81f30bf217d431e857b1062170c2df85eb0dae4fc41389235265e195c1b786d910ce0a041b58d488db301c40288ec506d63eda1b7c36f12a91b5e07a835100e201440f9836706d2355c75d827708c209c44a886c1a46a4cba31ec0f506a201c402885fb002607cc2fc85f50986271c46289050282261419592352292437c99789ed0cae255c05f863d24ea0d9c6be43518bf6004c93c9169098503d6028800d0bf217d42be84370b520e9c8b491ab222e0f2c1e7865701ea169c31588c5130a27740a2835081eb10dc028857d05ea004c0068011133250b44cb8979129618ac0a2827701e916a6028857d05ea004c00680110b522664a0286c10ade1b362b58d9b038a3a12360c05105ea15f44cc862b086e01c43608e3715ca355a360c5691a9e14f4718462b80a21764a608ec88bb315bc02894c28b5301442be80710b4e16a41b58fa91cce36042b581c5120916a62d3843700a215f403881f329163b247158d490ad20c1c4e38905130a02fc91a94cc8b4f10dc03880510bea0d9c1b485dd291638dc6ab830704ee4ac400d80211866371c0f585eb09e2295221bc0510afa01c417a81f31ee64fc44cc836726b50d4602882f50bf2)))) (q (q (ReplayFast.packedGroup 6 0x8474094991b7102fe009800d0022062ca1640bb891e185c89540a9836a17ec2fa93cb02d21a7a04ac037214e41fa034c0bf0176025407f8069017606dc00680bf01fe125c24d806f012a07cca9086fd015217845cb80710a4a03d409084e104e102a602882f503e64fc462b8363185901a6009800d03e601a491680a8824302ec0f98095053203fc2348497093609ac0db80bf08b601c402882f50a4a03d41838979109a17aa07fc0bb036a466c07f843700a202ec04a927d017e01c417a85fb002600342fa81210b9e058c29282710d460dbc5d48744824303fc21b80510176025493e80bf00e206d4009800d03e617d423b8185099a1074591832b0b4609c4113882e812b02fc05d81b5002600340c880ff086e0254090834102c504862e3850b08ed03fe05d8051036a17ec00980d92542550c23b40958242064405d81b7017e01c402882f5036a04b418381b1028617bc2e3847707ea11ec281809501fd050e02882f5017602fc0c88121025a01c418381b1036e17ec00981f32542169c31588c5130a27741958143030a173c48241b1802600340f98011285a25e419581850b8e173c0c5c997028650120c2c1b50bf600342fa8477073251dc2d1841c825b02ec0db805105ea0dbc4a58999071209dc697856f1a85048605d8013001a06d40c880a31036004412840ff930a169c31540f5801a01bc02882f5002600441b78c1b285a263c02d8898817f02fc05d85cf036a490c07140bf81ea02ec02882f5036a17ec009800d03e600440db8121017e50144cc894b03c616c41dd80ff0316355c0e78d4716e215a42b086bb04f250446a980d9254204b40c285ef1a9a11fc24d8499131e1f9c44c899b084a108c425418b81fe048402882f5017e252c05d85d704ee126c21b80d9030903fe02882f5017606dc05f8999024203d46a4862b0bae036424d8184817f048405d80f501fe062c05d81b700a2036405f85eb08de1b5c0d88d490c560a044ab41b180a202ec0c5807101b2171c009800d06d217742d38d5702d60bdc2c3820528ad02fe05d80d90b9a171c05f82f7038210840d841c1831600dc05d845b00e20144529840903821fc431587fd253e111a0d8c18b006e01c402880bb01b2522c2e685c7036e116c1fd83fd098a426c8d784ef0362070474e8ec90c560b9c85541c186d209dc6ab41b180e2255c479895f1dce18aa090c0bb00a217ec0f985f5053249f4090812d0bd606440c285c701b202fc2928b23247a1a620c8d2430175062e038805103e64d6c9f8412d88de11a40c2412183e60a6431a80bb0c8e014493e81b705ea004c00680110bf250144cc89a11336078c1df812d0892161424581211132092442387bb089604be04791f4825b014417a80bb036e2664135845b132212540c280d9216e18aa090c05124fa26840f982990c6a178c92a849b235a4ab40c2898f12f2171c1f3899681eb02ec07a80ffa486061207ac0f500a20bd405d85c106c602ec06c84370026004402882f500e20d9c00685cf280a17044cc85c70d9a05ac17b8bc50ad6504207ac07102da02ec22d805105ea06d49f8812f177a06dc07a85d913320dac5e08d81253e490c0c285ab0b8e173c0ca890511ce0714a11836f01fe0b841718df3025a04cc4e98c650456006c9a7812110061b3c2204185836a00342fa83f508ee152c2aa841c817b170405e412f817606d42fd8013288a036418140ff92c623d40cd896e81eb01c402882f526a61c9c78e40d98bf6004c8be40bb80e201440da80f5017603fc0c5812f26a60d9c1b580d90afa1b8443988ff03222384a11812d12d20b846f9412f831603fc07a8051025e06142be862b138d06160288ec91d3a01c417a85fb002621cc0d88969236a504c0c2851327d506c61718ec6831702ec028818b0bd601c40d881c106d211846ab41c188c235220d8c05106ce0dac2308d80831703fc00685f51062107c2e5851d0b5103fe05d80f500e201440da800d0bea03fc0d8836706d636042308463031616b20d8c0ff017603d402881b5001a17d40978d4908c2118c2f5818b8dae105c07e83f4825f01c405d805106d217743008ef081ff06d4028857b017603d403881f3138e036407f8437281e18aca45836106ba0da42d38b9d1aae2e7c09e8277005e15942ae895105da0a645cb863511fe07343c9879921a222140d886f711c2273ca1183d112d20a5416b829f07b903fe0da80510af603644e380bb00e217ec00981f30bf217d426084c301fe16947648d571d7609dc4a882990bc604bc32695751de208b448e412f81ea06d4028857b06a2004c2fd84c301764524a7d86c10a320dba07fc0510026003400886c50d86273c4e69149236a521c164896881b3271c05d80f500e20d9c0cd862b06a223fa05fc07100a20bd42fd8013001a07cc2fa86a302d60dbc05f8983055a1d1c48140bf80e2014427884fb29160d9c7d340bd80a206d42fd80130af251141fa40bb80a20bd44c980f5036a17ec009800d002217d406c9405017615ec31e89db0b86265c4d080bd05de25e4351816b02921a2cacf40bd817606d4028857b0b86004c00882f5001a0364a0289930bf217d44a586570bce02fc05e86031b4902ee02882f501b2264c07a81b50bea266433b854b017617248a483f501fe04bc38687130d220f841f1843d1322) (q (ReplayFast.packedGroup 6 0x73c09e832b12f2050418381470e8e22ec9f88f0b0a9602140b082b504d60194820891703ee07eca0e405b80d2014417a8013001a17d402e899701ea016c4c9841f00da02a438689a1017a03fc4bc816b0d163a4422f8e7c817b014417a806d01521c344d0805d132e02f46c5868b029a139c4bc40bd80da0144054870d00b60bd44c98069017a074c06c80f39e9a180c81140d99342179c31b80f3133502f6036805101521c3417a805b132603d474881dd079e179a054c06d00b603d402882f500ba265c03480710bf6004c0f980a912f202f44d0868b01b217140ea84c313320ab474c856d1d05036602882f500ba265c02d80a912f201a403680bd13421a2c00685f5083e264c07a8071002607cc008816b280a0ab472482fd1d3239f4a808085080a410406ac205040e54f205ec051001a00442e8870f07a2036a036c05b00ba01a42fd800d002217d403680a90d461744385837101b502a603480ff03aa04ba036c68300a20bd402d899300ba01a405b85fb002600340f980110bea02a44d086a30d3203fc1e5812f02aa50b405e8625043603cc44c891700da266c02c863718a23104116884a817b014417a806900b602a44d0805d132e264c2d980b7036a0034008894b01aa179c1de90d711062034233898f094a154c1fa40a980a20034008871324da52a202dc05d00d201440da85fb0bea016c05e86a324fa17348c183d3042602a41fa40bd80a20bd402d897900ba265c0c289a10d1602f406c8745086d02f602882f500ba265c02d8979030a268434585b50e3205a405e8069016e06d42d1898f0a66059c1fa81b7028611fc24d8499092a26644a588991336264409081e9056616143a1416780a20bd44bc80f500ba01c40da85fb002600340f985570a9e059c25f82ad1d323a0c2bc82ba830b1734386416980a20eac1dc9183134102f602882f500b6267402e899712f21a240348013001a02f40b580cf1296050e02e805105ea17ec00981b7254210dc0a1899881d31c7417182db26fd02f602882f500ba265c02d89790d120cdc22d80f500e207cc1568e4905fa39647488e9924be09e43d587af129620dc836860103e218fc168889905b6202202dc0f500a20bd402e899700d201c4009800d03e6004405e80cf01920f2c097894b1132460c0aa82a5134250b438c83bd00b60c9c7f7814d068a245c036899d1b16258c02c87cf05b6311202dc05105ea01744cb800d0022004c05e812f02aa50b429b8069019e252c1e5918313420ef42da80c911320a942e780f5016e06d42fd85f50d064ca42d1898f0922016c07487570596437440f86f509fe12ac2af8579133102f617b80f500a20bd402e899700d202dc03881b50bf6004c00680110bea50142db80bd230626841df81ab0f3222140ab86832652435c0a6942f02c6155c23881b7254210dc4cc862b1db209e451d4157802600340f98ac1065502f602882f500ba265c0098011001a50142db80f500d202dc2fd81f307560f8c1e683c903a226844a582130f3222140ab832b02c602f42618999218201a402881b508e210dc3158ed9028609e427795b70ade3b8a0abc9a1132e16dc34190d70c7247cc4cd40f580a20bd402e899700d201c40da85fb002600340f980110bea04f407a830712f20cac91a812f017e03fc1a4845b036e4a84994942f1332155c1ab83df0792503c31584711296034476c827901da13c413481bf1a1624cc46d809d146504be0f9832b0bf617d49f383cb0d32053419240ff801a004406d83c906e103d602882f500ba265c03481b50bf6004c0068011086e4a84261857b0dc20ba4a02837102920f244bc405d80a20bd407a894b00ba17842e385cb0b92264c1b889a107c603fc31b866d133503fe02882f501ea252c02e85c70b960dc41e4897907c217244d0801300220034a0283bf0b7e26642d58069016e01c40f981931d6a221418380f18f3206aa02ec05105ea03d44a58069036a49b44d0812d07ea03fc4c9805d094e03c44cd81d70c6e12a448b405d80a20bd407f899301ea252c93689a100d206d40068011254e034c0e981cb02ae03cc8e4891700ba266a07fc1b5025a0fd423f805105ea03d44a5926d13421c6403480b70026003400885ef0936126424a83d70af6263c44c899b132250144cc81e9056616141df85bd01fe22ec0908743108614fc3ab899d0d7605340d581cf032a236c29c813d286a2652090c5f9025d03fe0f4854100b6176c1f98c4881eb03d4034800d04d600440af80db02c215140da85ef07f903d6135806900a20bd40da80ff1176152c07a81610b9611441fa83d3024105860da800d0022036c10985c707e903d602882f501fe22ec4bc826b00d201c40068011060e083407a891702ae0d4c1ca80d081ff014417a8979076a01a403881b50bf6004c00685f502da079c19a80ff02c244140e9937b13421c6409683f5024215ec184820d1332245c2d781430a321a6c315940f04f209b486b88870fd60e0412d82391265050e02890ab04f2409c2b78ef481ff014417a897900e206d4009800d002203fc0a08307280a4f9c2e5812107ea04b62a281888243014417a89a104d606d40f9857b13323ad42f38639132612644cd40ff83e605fc07ac4e1042203d413c88ec81eb01c402885fb1d2639147198e63010a506c40a873914c6) (ReplayFast.packedGroup 6 0x3400880a508a250b4308912a80cb014417a806d12f20164341805b0c6a01a42fd8013001a00442fc85f513421a8c34d871900ca0ee40a6894b05160a4c1bf83810146031c22880cf113250b44c9864d21b2024448b875f066a221c15787ea8147014417a89a100ca252c03685fb00b217d434d86a30a9225e41dc868300b618d403480b700e206d4009800d002217e4a0282b5026a16f406583f521ae264c28888850f3210dc18394fe80db0164341805b0c6a01a405b807100a20bd4009800d03e6004405183d507b201b44ce80a92292057c4d0940500ca16f44a590d70526220444288570f3206ac09e832504f60d241a28917285a258c0bb82e5238501b602c805105ea1a4c03689a08153028c02c805b00a20bd42fd85f50d4a1a64054927d0c86252c153899a8153016402d85f50bf61a9434c8709014601a402882f5001a07cc00880a9025e0c9406d83470c8a245c158899a8153014417a899300b2016c2fa85fb0d4a1a6438389970a6a028c341863500d202dc0da8013001a004409e831b0176263c05480a502c655542aa83f481530a7c0f9894b0546091448b40a580b601a402882f50c8a031c4cd82b31131028e02c868300b618d402882f50026003400880a3134245243498997133a029409b93e7285a0c6c054864b0c8a264c4cd84852256186415e891681530d0c0f393e7027a1c7429a805900b61c2438386830c6a01a405b805105ea06d44a582b907ea02a44c987590b660dfc1c080bb131e3b5c2a68579132a266421b84ad0c5613fc13a87eb104902ee2d9840308ce208c28040a983ce4f9c09e871d00b21a0c02d863500d2014417a8643019206dc4cd88991332124c05d82c7131e15344ca40a580a20bd402c80a313421a4c4ce9149132e14d4034805b0e121c1c0da8013001a0294a17816301520ae407140a980b21a0c02d863500d2014417a800d0022192c322899301a6266c1ca8485122e527430c9128814b004c008805105ea0034a02805901462684349899d0e3a45244cb868300b618d403480b700e20cbc1a48345068e50b405f8963122e02941dd894b0c9619144c9899b090a0dea052c5b703c607443ca86bb0ee61f8416e882681470164341805b0c6a01a405b807100a20bd42fd8013001a07cc00885f50dda1c64032894b052601b44ce869902be50140f185bd077e435c440888521ba215c3cc81ab027a0c941978349068a1f84a16896305be470a036c05b00d2014417a806512960a4c17b80590d0618d405b8013001a00440a68695285e265c09e85b500da0754a0283bf26c901b602881b50bf6004c036857b098501b6034805b14fe014417a899700ca1bb40da81f30af2266476c8f7320621e8c836806d07ea11b40f089930946100c4c7406d829a01c402882f50026155c2a78995252a12b40be82cc80cb1bb402d8069036a17e42fa826b0572195c23a83f51362016c03481b508ea01642fd85f5033a1a6202cc05b00d201c402882f5036a17ec00985f90bea01648f589a100ca252c8ba82b90cae0ef41fa80c90a5e06dc44c899903d20a94036897902be139c4cb92a1065e05341a2940f133a362c074896280db014417a805923d6268402d85f50bf2019432b8069036e26642d7894b0192226415281e9036a45d415c83f50a5e0ef432787190c6a01c40f9806d06120be410690d7122e22044438091058a215c3f5899d0d560b7c122834d12c501b602882f500b247ac4d0805b0bea17e4032865700d206dc4cc85af1296032444c82a5057245d431a80b7036a004c18284370d0e18a44ce406580b2016c034807100a20bd42fd801303e60f3c032813d065607744bc85cb0b8a0c1c4cb8a7f09860dca032c05105ea016403480cf1326031c44c8487016e004c006801100ca14b4273833f285a053448b899d055e196a032c05105ea016403480cf1326031c8f589a100b618d405b81b500260034008897900ca4a9c03683f5228a263c09689970df2412c233406d80a20bd402c91eb00d2033c4c9805b0bf217d4326849f13221b8421e899880cb014417a805923d6268402d80690bf6004c0f985cb0b8a07544cb8a7f09861a2c3a2837280b301c402882f5036a17ec009800d03e617d402c89a100ca53ec1e885df0b92170ca86899702ae2c8c261897906e60c243a2406580a20bd402c89a100260044006940500b601a403881b503e6252c06d80d1042611d432180a3036e467c388899b0a5e26644bc83e107c60a9c2d8805d046205043a3854b1175017602882f512f2252c1dd805b0c6a01a405b80710026003400881d10f2a1e5c3b987bf05060be41068917072a0934a56942c80b3004c008805105ea003402d8069036a07cc376805d00ca25e4195805901b6084c23a83f500da265c0b185571b1501b60da805b00d211d40ce40598026004402882f5001a501403480b703e601740328979065604f40d587950ee61e641df871903c6016c1e48b2305160c9c7f7815907d205341a28917285a26744b1854302ea09cc3e880591266236c44c80a504d10196009801100a20bd40069405077e16f4376805b0c6a01a405b8071036a17e42fa830b0d161a1c0d58997133a1e642a4814d110a04d41fa85bf03250176009801100a20bd40069405077e16f402d863500d202dc03881b503e6435c44287990356))) (q (ReplayFast.packedGroup 6 0xeac64b83c9076a00bc39c87cb248a13145788231079e49641f643cf8bfe33da118c7390f4a08c467d43c99a0a17fc68143ab87560b1630182c4877f180c6cf43ab805e4bc43d283ab076a0edc92284c515e2180c118c601203a08c464243b78c0618047eb43b58cde182c09643ad845a56221d5c087005e1cec40192f10f4a518c3018fc51ff63fd422c822d2b123ffa1cac4c524890e26300900686f7375422c8dd886e70c1c9ba43718c023612040c081005e09dc3a9436f81021a9a1b1d20d1c910d86721835d8bfe391a1abcd670bfe358a1a9c46509ca54cca44435188ca0a0452990f105ee11521a6c3351e5d0d1e79a84591e610d169f08f2e8683005c66e433f85fe30fa19bcccf003a372a19ac5ff1e650cbe669801d1b9d025618884fb01290c96804845920090c860828c688273131425681388163099c058429b9a4637ac14d8dec8637180465743138c02382a182c4591c310c0e3008dea85fb180468442f18c0233da177c4591fb10ba63008d7a85cf180c68942df8c063eb2065c0cb2a890b6e27d852a859b18047d041b58c0a06d20c6c4ef03190b2e03f9338858f021439c87a504290b163008d9e858331746bd82731f550ad600f82b4857b37e46948deb28be386215dc6030c023fd215cc03918ed0ad612e92de8567180468142af84ba0b84a0e42ad805249c20fcc7390f4a1ec410a81f920f90aa673c829b1a710a9e01792df03f210aa152cfc11b063e1c11682a3805e10aa14fc603200d0a6e03f934a852b4014804920d1f4100e601c801485273f0c7fe8d9128be3e62145c6011fe509ee3018fce84e708ac55393bc84e318046ca4269a0e22b0a127c281049d094682d9388849340dc82a42458c2618fa11cc1050b1108c61159588844f09e451b421b80fa02246604213a07e4c4a108c45f2136131487141f3a4620c8c0238165228219e42e78b9a83a30da400d81d083e3062c74e41ef8086055a0f4c47d141a424a0f3c02703ad079633980e283c315a452841d794a203640c641d1804e07420eac36903a1074e270855b2b2507460449391152e41020e7ca3d16122942054c519015107362b88b0c83973bac2ff8ef2838320049c441bf804e2a920dbc021251906d681a903f0df6188c01b907f24820bdc13590e1146a195a051c67109b243348ab84bf06b2144405141b18ce204b20c9c5150ce2437c25f84d103262e920cec5150ce20fc420e91f9083e10b451284bb29f219a20cac9451746135426883f50a222d7c0c9c5c308590646268842c80b7008402d418b8c063b1a0c3c089030e037a006c00d2a9106260068a6e82fb00348774177801a1c5a0bac00d2b0505c6006905682d300345304167801a48620b0c00d208d057e006922482b300348424157801a411200ac00d002904d600685fc818b04d475140bd817a03120aad11f0a2e16640f640c5aa9a104c2e580c4829b13bc55b880f2315001622f8004828f003486a41438c023bba090c121028318043018eec826f00fc19041358c023b82097c7372b1104860908ea4825b003488941218bfe3a9a07fc1fd154902ee00680bb017a298207ac8390f4103a675986011d35038e0248517207604142cb40d988b64a72067c60b086200fc067406389e2018a069c60b0016033e20e83130a362b3a05fc431017d032e55d8ad0819313cc1889399217e060a063caf71576211205ed471017a546205fd4712a3202ec05ec2c302e102ee0068a610826553428e80c4815300343068671020a455c19195930d46170c5d286d30bf9029618582c08147166c2bd4063803205bc0314091805e41da038c4390b2501be22f82790d6d01b6547818c80d348ec03740658ce61d2202ec517020a12f202dc2e106d2517202cc2e128b9014601b801380f6097400f8b6a80230974816400d801a1804008400d801a01c4028935328821692008c00d00e20144008836706d23bc2008c00d00e20144761836b1f610036034805105ea06d42fd8013001a004402d805900da0194383870901220ae41fa805d1336190c06d93e70a1a1e3c861405d80a20bd402c85f50bf601b40da805b00ca1c1c034809105720fd49e589950a5e25e44a583b50d0602dc0388013001a00442fc8659054e19440db8999098210dc183820d122e028c44c80c9058650142d881d100ba1e540a6834d10ae267465e89628147014417a806d12f201c402d80690bea02442fc86590ca217ec02c81b500ca1c1c15c83f52796004c0db84c1086e0c1c4cc871f132a1c24341800d002203740f4849325fa0b1c28689968123016402d80650e121c1c02882f500da25e403480710bf6004c322828b13361c7c04890c3029a0dfc1c080a3014a031c44c81e9015210a448b83330e520c0437084c3086d02a602882f500d2028c063889900b60194322899b0c6a135a051c05105ea016c032864b132602444cb85b300b21c1c2fd806d0e12430c4bc863500d202dc0da8013001a0044a0283b7029207443cb880d08ce263c2a9955507e9024602882f500b6019432589930c8a266c242871f00b21c1c03689790d0601a405b81b5002600340088691133a0cdc048940501a6078c2dd83b703de263c917853f10a6217435d87bd039e158c2bd89988123014417a805900ca1a444ce805b0c96264c322899b090a1c2434186350026) (q (ReplayFast.packedGroup 6 0x2c12109c2132a9e0202109c0ab00fe00bc0408213067a08c403f8601053619cc160862304e6181c09a427388b23fda109c07f005e020419e8081042609cc300828b1f8109ce03f827305e718047ea42138156020410983d918ce0a2e3038188842701fc9a58c6a81570204aa780aa81ff1cac81a830901fe5622055c0ab010219cc1458351069e0bcc13b836707ba41542ad87ab0426130a179c08101560a2c1a8834f08c21004010820b1fca11646f68299053a0bcc979828116510d3e010834f06e60ecc13b8b2c86e736d41b98dbc87673f941b98de6869f00bc1a7827706ce41543d59035179604c470243518042517c18483511b620e7e6f592ef1bdd0d461a78deb257e1e8c97984e2869f04c46f342a988c61232145c0ab00fe00bc040833d00fe19cc14d828b069e0aa41b9860106a10dce28a860b21210d4622c8ff2855301fc017872b206a4d14401932d22ee0aa42ad90de869f01fc1a786011fee406c745803f0c0e0dcc270952e869f00bc395903526964cb4745428b84620a2a14dc02f0e5640d41849589154a08b45e3428b807600bc03f87330ec619cc1458fe50a32455c22c84c3098a0a6c2b982e125821b42118c07f005e08c2145c07f005e1cac81a945f06125624552822d03ef0b846f540ab83ee0204339916b0ce60a2c0108de504ee0f74230855b09861384055822d1bf10cf623081ce854b13ec18891668517118403f802f039d08ee2d08ca883ef0f5c0fb8021010219cca4c8df4833b182c0ce41f787ae0a920efc6011c09073633981cc82f713bc0fd885882d30814103941c8103020416240bda6161e7c0c140bb88620fec57e8af0813f071497340818516020400d8001013e02ec62d827706ce41543d59035179631ea05dc09f051602040108003000202ec05e827728be0d9c1ee90550ace158c3d587b1206a0e7c5e58e0a817b0a2c16640bb81020a2c04f8001017a02ec13b945f06ce41543d590351796116480440bb84163e5434084311f4202ec7d292ef1cbd02f6000833d080602f413b836720aa1eac3d7903520da2f2c1e440bd9f2a3e9c7d1834f02f5027e1458081003631a4040828b013e0084001800102d202f40ef827707ba159c2b183b3082d077e22c8fa6817b0a2c04f808102d202f413b953703ed02f6230840104161a047d0822d012a397c0ac81df017a0bdc210907f21462a720b4c0810516027c001800104760d4413b83dd0ace158c0b483b3873e07de3d287b103ee51421cfc4610fea1d5482d8767153a0ecc061947309c2122429981c303c648540998b8886a30a2c7c441f783ee042a11dc4610006082c0b4839f04ee08ec7e68e6b079e0d421cfcfa31f420a0491b83d31cbd05a60108df6813f0a2c040801b07da31a401083cb082e3efc01f843102d2181c07e841b011a4244237809f07ea51341cf441788b238421e5c683067a0f2cad1803f086205a43038527011a027c84843ed81020a2c00d8c6904160cf4211841702f70004140846307da0ecc87387510f421eac8508bcb03ee05ec7d0442382b202fc7df44038796100c20bc3d71fd5100e231828f07db0f5c73b43cb8416056405f95a4867b00841eb8e0285170204145856b07ba16040008461212e06d4200801b0042082c1f6909509c2100c22c8c631be239940ac81df0266547c7dc83cb0d5a0cf45394403803600846f68c5f1cc6104c7d982f71f562b0c83892be87db0204145856b07ba16040008461212e06d400d802107da0fcc20b840308b2318a1f6c3ed18bd0f76230827707b9105e22c8e6488071184200820b02b2077c17b80bd08422a7452987f704ee1e9c95f8f8a87e711646ff43ed8ad616041058dfb1cde11840ac80bd08422a743f887fd2775077e0ac84132a9a023404f91ab0b96077c93f83e10cde18148c3430d840a07fc18643dd81ce4e240fb87fb206a5142149c01b003e2f8c5ea92ef17c907ee40b87cd101e40d4000958903f62d2a145c28b0102006c01083dd08b20a4a15ecc5d18c24bbc61042938ad60edc1f6827706ce017c30090b5034e0a4c15e43ed87ae55721f3c6031fad0f7622c94f704c2517c1e8c6011fed0a4e81e91ec8517020400d8293036a0f4414542938102006c0da829307ae0f663008c8287af00fc2188015227e02321e8c60b0c020f4464143d58c02321a1e8c03f08622a32131ca7b24c506d6a3187fb206a07fc850419b886244fa040c3d104e2098c03b83d108c2021c01b8081006e1cac34186bd1f4206d43f791cb0a6600dc395875123fa20fc2308fa323de4c04140819a879f10847e5842718d202f40af426387a20f3c03b803707a2021c39590350e6641b41319589061208b4561900684c70f4413d419b81861904244856304c5020613b80eb0102066c29143d3845a00dc5e586b701561e9462d84e10eaa4f8c09943d1858a0eb403b41b5845a06d21d6c56b23dd01de1d6807704e10eb603b808707590f268379006875b00bc166827700a609ea03bc07705890e5692284c528a60ffa118c367268d01de03b802f08ae0e541ff4077846209c41188087005e568c1da80771a1e33d41848aa505c6343203bc3b5010e00bc39c80770f4a09ec1d68607026e0f24ac483cf8c0240221e4c20b045619ea1d6d005075a403a03bd34b00ee3f2c18490088757180c1c44231810e) (ReplayFast.packedGroup 6 0xa7c7cb8c5d02623982085c1f5021604a430083b70242021c0b98103058206041db81290c020b8c7d641f582e6042c0948601076e048404381f5058207dc0c0d4f3030107d61db808702e604a4300810503ea0edc09492f2821718041db8073021605cc090860307ba021c07f81030ce60114a98901c82e7180401c829e821705cc33981290c020edc0398121010e37ac17081f5020a042a0fad3431cc105ce094860100723e82094c3b7057204a430083b7007201cc09086030186008c014803303ea401c33981cd02e608e47fa851708e210642198c8483eb309473f85a11cf104a60fa8601007201cc3019007020a19cc085c6031fea40ec28b85710ae6042c09441f58c0207d4019832483eb0edc300812101120d9c39c87b104a60b9c17081f522c236da173c0890e721f2c940427782c2303a131c0ed205e0f7c951406182de0182116ccaf02c2304a058c4570161084e0ab8ca8832f17fc7e7410b8ce640ec2b8851723d20cf201cc601045a042c0cb803900e604842788033010e15ac1eb827720a606020cbc121045a042c01c819700e506d682d881504c5065e007800b060e07ec2b58197006618040da818083f715ac043836727be21f498692ec832f13cc0cb81fb096506d60da83d300360e52085c601021507e627981830f3e2162085c22d007201cc005800f1d9e3e2c109830f006609e404381f9040a07fc2ca810a845b04841f980390c0200dc11682e687e7048401c860105ce0084301839500523fd405d8c8487af05a485643d39f2e02ec62e42e78c064b3206dd0af01b500e630080390036007c1db807305ce0f4a01cc60100720edc16f82b9a15a04820c0cfab08b23eba01cc60100e60ae401c8603030200a46424181876e180c7d680bf81123e0c090403980e60edc105804f0072058403a812107ae00cc05d8e7907e602fc170818087e73e5c68183ed84ba50720c0c1811c0a37ac90683b51c3102fe05f83dd8c063fd21ebcf8320d62d247cb42e782d2048215cc01b05ce022c0b882b885cf007c17343d399d6058462e439f872a04821b9c08702410c963018e88860b1df484542ef8ad6048216dc7f520b60a6a165c03707290a966fd8b271bfd0a6e22f909f16ed09de2069420845b00841ca421389e62164545880f08b62bb481a910a836b02140b481f882f745840fe934282ef13c406341518052022439c87b10f4a08ac12e80e502a2094a0b6c04500290546164821681cb097439c8aa50f3a0bb410682088187021c7c1409f811605da04ac01f004232b2040c01f004232a203bc6011f5501ce090808100ee12ac082810302a202540398021049200843008461260e0aa404f83051c2901ce01b800b010e1ce43d287cb00e609dc30082e11a7a0c1c0728d7a80e718043f78421046200dc043872b15da1af410580c31cc20b6c18381c522c25314112822b02da01ccab68459190d02560bd80211a4a4c5497f8461045a100c04a83f31bf505ee1b882cb0c024c6c7ea82db05dd05460408077020604140a8817b0042006c12481030956108c154818104260e7a0c0ce0518260f6470a417b820604140bd80870c0234a469e82e1006653cc0c090391af505ee300810300fe0a6c11886bd01863eac22c81890c0e3fda0a8c08100ee040c25581510042006c6928c0d1bea4c5497f8137045a100c3038dfa82a30dc416586011f820a2c7ea4077810201dc0a882a5036a09c4010856b02f618049b3928f030106d6152802102a206d43008461260e0aa404f8324836b00842b581b50b0205ec1ee83d2854b00dc04391fd10060a943008d95243e0f2c2778180854b05441d683d682a305441b8802108c20dcc97f9315038a08b415284031f9a11647e8437388c2008401b856b036a160484b837282a3054416241819b3a11646d0415184f61fbc2108461010e47f4401856b1412110203bc15104e2054403b801b0c020fb46c7415180ee006c01080010102002c0c0841708460c1c0e282a9084a42a497787a50ed605442708fed201a181c20e843118fd10967f48c7b07b24012211c601260d105e30081b50ad6006c0008087082e04f418381c5020e54d497683671f5611646438ff70c0e07aa20bc1b500424acc22c936f28be4b3a0c0c077003600840408181262a4bfc11684031f9a3efc303813718d1100e2318281090642820c0c0770036008404081b5080608b420b813d038a060421184250c164882212cfdf0c0e041c0f58c7088473f0c22c8fc6882f4f6495d8607026e4f12201c077010206d401092bd038a0c3c2798af5211e21621f6c0bb17f50f66303813687af18041188fa087a74d2422c939a879f180498d430f85de3f52165c087005e1cec40194632696118c1408a2d2635060696981828187021c017872f21ce1cec40184f9107a1e94140846305964e740de80c30c7e19040c0848b11060c3c33143cb88be4eea1e4c45f14a10ece01b824116950dce95d845926e10d4639d8803277506f623181bc8103020416240ab97fa02ac5ff434f8ce625142c68ba3067b134411c42c188be073a13bcd1f1a4a42a469442698ce6012481d85170ae612fc36893e916c60f84a6442499a5a34a49778d1e81570c24134958881030204aa780aa842700bc13b836704922f2a055c0ab0426008400d8603182d09ce26c8861089e))))) (q (q (q (ReplayFast.packedGroup 6 0x1b440aa868509ea063a144c03301060244144435b9ea217fc7a34347868e3c8a144cfdf2046552c7a6423f86fe0a2411f4359a932179426880e10cb900b6173802d06a3183c339812c81971734324847a805b00b419280ca869f116c12a43258bfe18046b3402d864a0b9c0658025005a04c42ff8601188500b6012802d0c1e04dc3008c1c864b0c9406583478bfe1804793432585ce032c025860f064a075419ec5ff0c023c62192c6010bfe3d4a187c5ff0c023d2a17fcf5f0bfe3d8a175c13718a909a633981050262526413442e783320b762ff86011e110b2e22d8a4c8147040c0514061804e018215bc2b707810afe24d91068573012c15f429f820a0d3a12fc4d12ab1086e043821a848b182c1d441e383c6526a11bc1e30e8108ce025910e845b040c1ac4053810a014a065c0cb022108561df8d6283f30dac4388a4c83ef0dac0e8c56f0c35044616f8f148197044406585170332463422d812103ea07447a441f5949a1d843ff826b20da0de20e8c603203d066678281738c063dda065c111024205cc0cc8f491ac6032c7214199864a012c30781991b46074409b8bfa83330d9c016933124a2407a0b9c11102420d9c7298d7126623dea0a7c2e110e904461f38f2281970db499840c98c164cd202ac0450c46181c53f865700aa1beca0540bd810e0d4205ad46d04a502be154812080e730f400b8cd480c709e422f80370f4a20f41228214800f001c0318073013202bc090810100720ed41ae856b0212000401c830702e607e427991db046608d442c835f101e205c576869d0f9a053c52f868d02222d2a057c0730132001c00080af020200e41ae81210ad600e405a85ff1e6613c49df40b580723cc42788b131e2d02be04c8073024204040318039015e15ac1848a9910b241ec4078367156e3c42057c4590c6a00e41a38e4904be2c4c78d407380e600e4ab34073800e01cc0578039024202ec06440af80e6001c01c80bd1ba101ce01c800700e602d409080010ad60cd405783cb08be1fec3ff903f2102102455d84b08193006417f40b580c601cc003803908b202d40648dcf1bb2032c71340c9800e018c0398039033218d40648ea1156e0ecc40781eb82365512064c06300e60324065cab709de032a064c0390192357ca2f8f10833311640b9c0390dc5052e55b84ef0242032e4078858816b000409e8307046e14a405a804f021e373c6ec8ab7101e0c1c1d98241211a0e0c06587f3217a213c1258a5f0d1a0d0c088c54305d5043e00081110caa12bc0879260816b082c09e832b046e0c1c1238b07046a377c61d8c4502222adc9d2407380c6001c001800100723cb49d9931100e63cec16d87b120661a02039c039000e018c22c8f3f00e6517c340407380c600e422c8f3f0612188c0038dd1003a335400c8c3d00063584076868106ce2a1412b84570169018e003803900e6018c74f8f2102e63c940a5810925963a7c0058235002e07e42018cd11e52357430580ef289e06062358aee82e700e408492cb1d3e11643038f2903d607e411a8c3880c701cc003803900c63a7c99092cb0032052e05d8c3880c701cc01c806302963a7c05d80390416377c0fc83b51bb1052e03980630242001c00c85ff017600e46214125803230e205ec019003a30f40cd8cd480e7001c000803900c601cc05e8e9f259600740928f250796117c3fd903f0812108489f8cd0824b00e474f84591e5213bc5898f0e817b018c03980bd0241034e87184c5235d02f600380390ad602f406984590dc502f62b584f1062202f442c85052125034e00084f10006414c057c5ff1e9501ce01c8f1e80d70ffc09280ae800f00e400381090202048403980d300d6042c60e82cb01764f4a085c029072901ae0438039006606648b093ab046a30dc0358f1081a715ac0438039259600cc9e3946b0e723c7c79487a500d6116461c8f2507b63c3a039c0070242040401c8f211c8200cc0398f3b20723c4a003c0070132042c069411f8f9a4232085c0bb0241034e04c80d3006e0e7a069c03906690326005800f00720d1c18481fb1e21026601c841080e700e422c8f3f24963c4a035d4531039018e01c8f20800f00e4105800700c637446908c071bbe01ac01784f90f4a0d6cac4837a80c7001c01c8063187a2fc401780830e76205c09083871885018e01c86bd0052018c08f823500520c1c0b7916114b6020c04480870f4a1e8c6b0876b20da4e640a582d3059e13b416e91e280c7018c014810a80c708d4014803900e6018c06481731e52034c21091810e9a1cac041809882e7357c1a391f10241001e01c80071ba2301c01493b3072a389a035c03900523a7c965808703f21ce46ec87a508b201ac6ea82791b95001e01c800705fd044e279830700664d0c554811315ed001e00380292766047e1cf8235005200e498880870e721e94a8e8f3f08b23cec10a8f12800f00a4003810b80723a7c1ca9320800f01cc0b7813d046a00a410582470016003c090856b010e1ce400387a5023e01ac8c0806104d6108406e80d129060fec31395a1148501ce11a8029007204840438739000e1e9408f818323024c9479f842101a63cb201cc6010216006c010801f007201cc14f81732a9e08b20b9c29f0036008400f8103195e304c094c59d0da9042e0858033005200dc09486010072) (ReplayFast.packedGroup 6 0x60c5a38615064d05fe0328123007204ee7a585ff1e85048e032813b02fe0664091882e83334834090417f8072048481c8362827704ec47690ab02fe3ec40fb8ec282ff17fc76381f71f7504ee032812580720af2032c09100ca3dd42ff8f7c80cb02440bf80911eb201945a0813b1d6604947bd413b8bfe3adc7c2812586ce0742032cb41033202240c780650bfe3adc6f1812518a5019609d8064831f00b42188af1103a1354268844d08e2097c30e4123a07241cc77d40ab8dde45c2048c0910c1e00b40228473231e062414884e914250246091809102460794091819301e60224307832d005a01141858351015606f401381c5031e075455282e51c3d063e00c818e838b409470d8019272106f664185ff1915064e7d585ff1f65048e0918120830301140c0412382460d4417a88ed0d7220bc0c98e8d0bfe3a5a0c9c23306ce021431a86ef03ea15bc22d93b7231a45bc31d93b929da2d4a091c02d008a0444192819306b902ae307802d008a0fc408185a1051e02ac0914111867a04420c9c0850c1e0d9c1858a8304d604dc19440db84d6116c06d419184d61d82095cd1d055e3892092c36714d1048e19491e1050e0a3489a941681f71bbc1a540cb87c21c4a055c3a321f101a61b3836e809b0da41b7403f803236b2016c02d0a2a182c0268673033a002c09a8ba321be1b4c0c8402d809a00b41348069015600fc03280cb003200745ee40cb981a005c65440ab805a0134034813b033602860508c0d00363732050c021024901a60268269005a01a4050803f037a019409540a1809a09a4034813b005a066c1a880a10042006460e40a19b5a00e46d74069805a0134055803f04d20304032c6730206073426c90cd00ca08b4a89850301420fa487c403f84d200fc2d0843115e21344034954709a209a43398a2501f6556c1f782c302461f8a055c04d0196066c145802d02760d2409080ab032614ea055c349024202ac0c9c021003231041548c348277040c139413185ca3c22071cdc905c6378a065c351009902ae055945f055237b2055cde11bba118c1cb404d809a19c428a860b0326002c12291f9083e04d4065842c809b0134098804d0092041428b80e30275013602680ab08620cb4507913f005a16840e28c8f003a34820e2c02d0042092411d40ab809a00b400081c506ae006c94c80ab17ed07160168349051207fc0e2860f07e20a3a1a4c34917e200845f5434980360064690428fa23e2c2c22791bb07ea143c2ea41c5838a3562144c2890036007c5e8428997e2005c64741ff80962cbc0e2c01b17e506f600c801d17a904ae6018017193d0306060812b003a2f8c2ff8be48257304c2ff8c168183005c00c812a809b01341bc40af80020c240ff82070bda5622026c02d038a0a3c1ae8003000202bc1448f4f08c60a0499687a50eaa416c06081bd009a112440e8c468557311400c8dd8815f0a2414980af204d0a4e18381ff040e17b40c1428f851e0d7211dc021003e08ec1d7428f851e0dec016835906b50a3e14782ab005a006c00f819b05250aae016801b05d50a4e155860f19c50a3e0168003051e0c920e2c02d038a0d74149837b05130c1c0018288857b3c642ff8f148527181c00d829306920af464492ef19190af600d853d05790a4e09b8292838b0d740e2837706f73d4c2ff8f4886ef181c01683591e163c6c025837706920ca4090826b0ade16421bbcf0b009600b466e801d011a3764081801486b3000c14741c5805a181c00d801f038a0aac17583498c0e00fc21883f10836167c6e042eb8c023222155c13717d10716016801b0c0e000c14782eb0096048417a83a7038a0dac2b790cb15c6116c8dd91ff29f10a3e1858289824207140f6c36b0ade4bb20f2ce8f0bfe3a1a0c7c5ff1c2904ee0c785f309860d645d140f58be65262071c607027502467ee85ff1fa900b601680e300720d5c041802d005e0d2407180390ce603d4305851503ca04840f68e452402118c1408091107e0dda0f6c1210a2a182c041802f0072071427c872f0f4a439c0f68f25060e424414441ed810600bc231934081eb0d2401680e3007203d40f682691c7907b601680e3069203d401c808304d207b207ac039010603d41558f2508c60a3c09042ab8622020c0178039012253ccaa782ab1ba903d679480f51e990d2614580e2864b0d6c30086f08513310452d8f4283db39247228309012103d61408a3681c70d74071802d042a182c30381ed0c0217fc7a58f5301ea3d42113c3091c9107b630581ed21b63d1c7a480f588c60a0407a939c83db020c017860301fe4072071c35d03da00b414482150ce2038c0418325064e17fc7a58e47044e3c62193ce431e923d0c8398f14864b180c300835f25623eb2144c17503db00b4105832503da0d7410a828906f107b628b81050092038cacc929b03da17dca7e847b237201742e7865f02c60d2419383df07c61bac59f83f70c590c96192835d876e0d1a192c13b005a0d7410ac32504290d761ae837986c20d7e30186011d110d76041802f060e4d0c8b084f90e5608940fe87a515da0d742ff839d06bd0d768e8835d1e910d7e7a88c432a3a3d12144c3070066020c144809101fe47447a7835d86d604820c7c5172b3207b423d85df0b9e055409886968277145c024813b0092041428b813107e2)) (q (ReplayFast.packedGroup 6 0x4c6090836b008a0a541238b15026206a45278ac50f0606e4a4a933507d60e948b642958c1e0ae499a8ccf0f06293a08cc11903450a4e62382331e563d04755828f1e3a4d4c13c82b91e1909fe2b693a304fe1ec43d7805f102a41b42588119823219aa13cc279005215fa147c03b1e3e373c750803b1e6e3cb4146d1b11e65089e1838226851710541a442899b96006461b406f9e423cac61c93831ab901362b4808906d21054026806f00522fc213ec02902fe15a4022872b00da3c5481a860b2a3a3c6a134cdcf003230ea119c233188d098e01a925a84bf01f40e9403f807e30720e9ca3d03a62942124c661174908f679c80991e05084600e8dda826304c4666420180fa005c52841ff88be02f20fbc4c521f906bea2f812081f31bbc2b780f8809b01340d7904083eb02140ff41e98ad6160205ac56b0056022400b950b2b1641ac3bf87b101690766278856903d100ee09d803b068d064e28c959282f31fdc4018a1081f30db40e040d386823112037cd591e1a15a420a404f8e761fdc401829a80770af401d804f024201bc069803506f1034e1b3808908be03ac069800f05b60a1c3d887cb259244ec821825704d655a40c992eb04c6359a069c08901d6117c108956903260584069837506ad034e72383971acd01be09081f7011203ac1b3845f05b60a1c3d887cb0aee4b24821827d00de2dec5bf8dd705a20b64100406f80324bac621403b8112013c08280f902420d9c069803b02f200340fa80eb00de34846e4827f25ca0d4a037c10500760d9c044825f04f20e44541806f1acd05e60bc81d91b9200dc12441d986ce022411e825f006e51e20bcc10509b205e450e81d92a25097e78492eb0f96416c14f946f1e190926044845f01d60a1c11e8dc904f21d84124423d803a33341c88cda81a704841b3810501120fe407580d3001a117c143825f069107d601880371ab103e622f804701f2048405481f5047a04841b381050112117c0758287069209fc2728af909c2070c9f490fc84930a7c6ed423d806200ac5f8421188be0a1a07cc45f01f2048405481f583ea0a7c1bd41f594960c920c9c01d0ab103e6082800d01a600ac19f40d38112034c075c4d908860ffa069c1210112117c06080eb0e660b042b7906d1bb64bac7a9406f85ee0d4a031c2f72a65013e0278f1308be034c781827900ba09a2027c11101a601bc044804f03ea0a2c71c812106ce15ac354404f8112117c027823b01f20b9c01b827904224e34275835704f2117c12495370f4a20f4031945115a6190419982b106021bd4a18823c81f3117c035812107960d9c545856b10fa1ffc27086a905ee1dfc6668413149e3722037c0d301120fe414580f91c7230740378e4281f3034c1fc808908be1004144829d05320b9c13c938d03260a3412495370cb21e943d8806315a641f489d830105f2095c1c28809223a27ec22b80f8851b2fc40378d628327064c7a4428b89e20842144c041027a022422f821109c20a1c09083670ad621f486586a905ee070c61a816b00324dca069c11101a6058a035c457013e022c076835500d50a1e0449069141a2e32139ce1d1e71097ea9b87b12275034e0699115064a08ee044845f09de438c2629545101e204481f87fd224e101a069c08908be034c11d825f06f64e34135923106f109a6a079541024108ee22f823a84bf02247aa86a11ea1092622f9537107a4822069c4f101a508ee8bd8120846700646ed40c789de031a116c4c514cd07fe03d8cbe83ef00ac01a8c1c83eb00dc97041ed9bb23aa403c8cdc83cb13445da41bd9bb23d547548cdd037a15b403c41d1803a336a0decf5506da3aa20c9cd6b188e119414086b6828700ac2138844823f047c0de817f0326021c0a14193807210040e8801b045600a439d8817100618045e68bcf204215a48c580df14a2111429885b30902162c8b09222823f06f408f80230325047e0de811f0052064e1b980ae823f06f4032811f0c0e064c090836b211a18043e38c8310ca02aa0c9c03905d5047e0bf81bd032604841b5811f2669064e01c819283a301941ea41cd84ba2c6a0e5d0fb07fd071658b8a30837b06740b9c60102e506b603e8089194d067630086031f5a06660c2817e832f18042a8419380ca0baa0c7c36b272d01b60368a5081b315a4377910301b207020c2c2b9024103fe03e808917b502be05780fe8307416ca0d417f8012044c0b1c4111e71044e30186010012401a070c0e11f410196032812081770c24279810f02250156239805480cb02ec1ec800900ca032e0cb8fca80cb10c400480cf00ca0a542ff8163019640320b1c4310012033c032829501c317fc7d240cb801248348094065801243cc016405d813200e479c402d9e0618047b74009805a01140328105031e032c02e801500ca145c01680cd01c213440044155810e07b202ec065020a145c016804502c61a5c3178bbb00b903d60148c648197019407a815480cb00b402280650c16145420e8a7f267603bc338817f2652154c065417f805a01140ce40cb885a032c0d6413199ae08d45eb41239a26180c66b40e381c60b8409840f3a772061420f40918dda284a032c065005a29fc2878503008a03f412f94b907e901961ae806501220cac091819302fe0bd4079838d039607941b38b1127561f1414990350d66) (q (ReplayFast.packedGroup 6 0x79e00a8199007617ac78f8ea11e623c441e1856d05f613141ff844903921ffc3fe877f033f4a448f640fb83320bd407d8f0f1e363c4474e84ef00764ba492640fb802a0664021944303ea15f4a0780fb0c12463c09082f7025607747948a2325da067c27081c301a604cc7c041dda2f613bc22d81cd8c120aa207dc03b1e3e3cc479a86ef220603ec5a884e102d747ac387831d02d506660218f2b1e6e3aac01d8609231e3c7451182bd09de0c8c7aa419380763cb20b7ce3d187207d40cc413fa1723c7207dc63500763cdc79a8e3f153203ea086c03b009503e62b7836d0dde03e49db845b0c7609ac8b78b5929da5632036c02702de2c0200ac01500da05fa06cc2e100f60732036c2d9002a010c03281210afa03640f9806d021a3034050856b010e079c6d9410d8c1e0ae46058db10ad6021c00d819280db0c7c07781f303ba010c3078065078e0bd409081b3004206742b5808700da31640c98e5a80db021c2b58021063e03bc389868300ca183c02182eb06da4cd40368b5115222b8c3c1873d027e068c8929501021a2bfa175c02118e6079c73a40d9802a0b640d982eb023e37946fd8dff1c020df406c42eb8242047c9ed856b03de18047ed828b19ed0b6600a81b30c1e010c0eb8f171e9e37542b4812106da4cd43c18a4f02e23362161c2e106d22c641b24015802a569400a82c304c23c42161c01505860b640908ed903be0a2c30081ef1a050b6600a82c3058f18047fc42c39e6e012c2b48609231e0bdc095cf1f00f302241b489ff0f961f1c82d903d10ca0d3c22340158256048400a80791e2637a47d48f89010e09f43e5905b036e51bc72f91fb1f4501e600a80788307060ca3742c18ade00841b681d504fa506c01a87c70f02416c81e8865034a293489295010d9100560958121002a064414cc1a10606008410987cb04fa4f6a109c08720b6205439c9303149906863008fb0832300ec78e8f0f231e47ec17b924f1c750056021812b0242022400a819123f6068414782991b664f3c00f8212853315b4010828b279e07bc65d41a1851e38040d08e74832304ac00a808902420a6414781911bf6117c9e4876125ba36ca0c8c56d00420a2c9e782c102c233e465d845f032248c2160d3cf06da0b0422f8c6d1cde00ac918826b0afd0b063b080bd04d648c495a429981120a3c35f41ff9fc207fc63940158112010c30681210076463c8fd82f7057a0b0400a808b053200740ec8dac8533334414c8cb685834f3c0cf8e3c857b3cac725829989e2288a095c12b01c204ac03cc121011201e414c851f02c20c4c2b7828b05f90a6615e831303de15bc145802117c20a6467a42bd9c263204010802b0e72506c7e942b19c1a0a2c685429588be03e203cc03b1d46503c6e88f41231e0bdc03c8ea31e820db479089ff02c21f2ca348cd480f30db46e88043187a0054015808b00f23352095c12b052a04841588291231e3f9430482a085633f94157d17b00ef117c03b42a185ee024214ac12b00763a7478d8f1d231e13bc17b924d1e1d04ae0958294853b007c9e741a180424f3a0c6c56b05ee18d4277917b0342216459a8ab308b6117440788110d3a40f4347868d0c0618043768719077a150c1a181c70d5e5414429885f070243743f586f705421f92095c08902560a44304918f02420bdc0c6856b051e0a74048c4ef22f6216422d880f0d3a0244347418d8c1215ac14780a1031a3f9c6ff828b03de33f20c6c56b09de06348bd802b08b631cc154c61f0ae904ae044812b024215ac147829b053b3f9c6ff828b02c233f214dd17b08be0bca147d41b20b620549dd885902d2101439c412b8112048409580a1051e31c47ef81ff805607fa095c56b00860a6c0ab80c102563e0c0158be70516306214dc4ef1592506a147c56b22f6063422f828e853300ac7c14295807618248c782f70242022414a41bd808607ec04581bc852b010c0f781bd1e5237347958cd109de11f41b68a7916f906f643e8a23080a13bc0de425189f628fc56b936c833f15a44ff81d5033e1f2c202825085273f8473a845f14890a3e0158c6c851709742f4427f80f6292213ec2e10cd5012e0258f3084f318047464233806a13c488041d78c6a012a0dcc36d23bd06662b48193804e01b2098c027072901a608281928097012c0328068823308d4151407f8ad601e2037c02900663072025c06f009630e40508e9f1e1e3bfc01492b7058d012e037806902fe012c6e58e9d186e0a2477e8029248a132c78c404b80de01a4025812106ce0ed49d6920d055609e4622406f868e04440cc806980760d32025c04b007601360048f2f00120cd2025c28f00ca04c402580a100dd012e147817f0242503c098806926a606e4025807f009a47c46ad407f85160a22025c12126a60bd4147817f281e15f4307804b03520e9c57191cd003201fc15c8d5a80ff01fc1b5856d004a4d3c39c8733102e1f2c3bf811914cd06e661b8c0704fe2fc2034cc4704663aac6b58f1d004a01a2098c28f052604c47908c3901423c3c74f80870ada510c13c8eff03ae03640138f2903e638f2098c28f02fe0bd4149828f008a15f4a0781210262055c08381a9010e115c1ff84c505f630dc144827d1df906a6090836b0c1e07cc0798b510dde0ae478d413182420dac06081311b96301c13c82b91b91) (ReplayFast.packedGroup 6 0x200c3bf873d03461f9413f81a704ae33d422b80b281b7036c0f382cd0202003c021808906ce04e4a0d878120b6054c73b8ed9150e29340d28c7508b629da0a9d41b20b61e041b381831d0215bc0e48a87034611240c581f2827304047f88e85202200d416d941a81b7036c6f48fa91f2a3e8c13e886328dd036e083800f008602241b3851f28361e0482d81391c063b6452680db058504e6a0d905b0ade51bc0b482b11f0601ac0158c7c81f300140d540f382aa1f2c0e1905b0596025a048c02108be00d414340058122005400281b3065a183c0c0804301e6067407c816501de0484083944f02d6103c0988c5881f306742b4860f0242021c549860110d23e2c7ea8fd906da02aa079c015000a03cc0b28107000a010c07982450c1e060407783f5043a513c07c40f3812200140d9860f008615a42be8121010e03cc7878f1b031e3c5a048c005012205bc7554079a61e4182002c0790272098409c8005231e0bdc03c8015001e010c09081fb29ed04e6002807902724f6c090918f05ee054c2b6836b05a61f2c82d8815033e12c20a9d18f05ee0a4400a800f008615ac0a981011cce13c49e7823320f6007c00d81c318ca11e419c41538c124de41508fbc827300148c782f700f2005409080850afa06841d086bf0c02054c08081391cd9054e532918f0522041c9bc80f702ba054c0c68fd88343463c17b800f008607ea09cc4f122fe08cc0e18392800b01e40028261000a04e403c8121035253da098c01b0261064616890830f96131482d81ca8317069c96b4005827201e400a800503160a64080808703b21ed20c5c005031601e2002c13900f20054090856d010a04ac0028109020207340ec92bb197651bc3ff88030efe1cf422b8254800b005408381cd000a0084050806b1951001610983950f6200ac892826b2462001414d806b18e104e603c82c700f2068403c80150242021409c812b0796117c3fd880322f640fc39e8fe7255239d49b09231004209ac0ff81bb00d633fa095c085051d01e600a81b90c12463c17b825b02563c7c788856900f104ae00a81b9231e0bdc12d812102563c3c0c893d7249904ae2b6918f05ee00540078043037a04040fd81dd02563ca20ded18f05ee182400a9379037a077479442838112076212dc00f00863cac78e81fb1d5506e600a800f0086043401d8f3102023c7c79b8f111c7e048476c82fb03f606e42628f3507fe18342248a23029225d212cc01f004232aa12ac00f06da02143f292470345076e00f80211961066600f8021196903c600f8021194d005600a817f002a04840ed857d05ea09540f78011a31e0bdc1488635016e082c043825900223e247ca8ce906d6055400f856f05a62cac3e587c707764a3443282850d9203c43e0401185ee18241b6801119ea15bc16981992835004617b860100223f2a12ccfa91a223f4c12e8a2084ab07bc0f3c1e7059a09547df8d0126123fb212ac25519ea060c685425586da09fc3d8905b045a4c241c4422da8de3f320f9d46f18f9079e7d48d111fa64c2480a41db802a04840d5c193281e18248c782f71e823c4c1b680871e420b4c3e581998f8e416c81e886502ef0b2c12a40f381e604820b7c1991e3904e61478fe081f700d40bb401581f6005409c81210c1e05c4021819d27b605ae1c7825d05e104e600a80fb0123067435f401582de005407d857d021202dc10582f503de04e431a82910c12463c09082f7010e05ac0d58f8719ca007c9e78e5b246202447c841ab8ada0dac169924d25da2cac3e583bb050a1e0440a87c10346299c3c3858f0a62180c267416b8242021c2b6918f05ee0a4431a82f502120db4595816b29ee463c3048291039a06ac8fd81d9197506ae17b809119f905ae1b6856d016e082ca0d92ed150a00443c088150776096c12c81a314ce0a0c2c7878a8273005407d81ef05ea05bc0f38121010e4f6c2be804302720984341816b0c0633b20b5c36b0ada02dc105801f04264f3c3e5886905a20b4c36486c705ae0ee418a87d70faa1e640ed81ab1406329209cc36b0ada04e47cc8f9d22061bbc8ef84e116a205ac72e41398272007c1578cee82730dac10987cb05a20b5409c82af1f6904e61b5856d08be51bc5388aff0ffe1dfc09c41e7824215b41b681a903ce07cc679825d04fe28c43d88449102a08b41ff41f3839a33e422f93c90ec24b7465d41e786da00147e38fc319e602ac862827e800b073467c800519f907361b6801f04fe084c3d841a9a836416c40a8a67033f131458b81c882df03ec0d0801501f607bc044816f0522463c09082f7035247ec0cf8fc919fe0a7473a41a98c12067c7e480911fcd067e1b382d30f8e40f41b3827f051e341a0b7c121011205bc0cf83a11f9233fc7f0801f04ba117c14992dd01cd067e0448601051e3fe20b7c12102de3f247f393d51fc105be090808906ce506c3c0905b02de09fc81e82ef033d05be68c83cb1a0d03ee07d81710afa03e6a0781b30c1e0484032804305ea03e47878f1d199e3c5c61b81a9266a005c1cd8e3a81f306cc307812100ca010c0fa819901e607cc15c8cd11872005c0b740f38332183c07982b91e5203e4792419985723caa07dc1ef033203ec0f3918f23f60bdca07812102560644788412b8c1a048409581cd08b621f454584f11c7907360e684f106f1)))) (q (q (ReplayFast.packedGroup 6 0x2063d887cb01010246010801b181d0206168820304a501f6170819080c71ce45b587cb283101862aa843a809f42041b5856d14c60b4c03181a48027004c1ae402b9b825452009c013069a05fc0c281108027067415d4011813a4454008809d063e0014021802b001e040c08280130162013c090808700fa0a4453292fd1cb63794672822501ba00d4010902f0e56018462c407d800a00ac0908013016204140818011010e3e4c72d8de51f1a15bc01a80210791013e002809d0146004c058801f000a00ac08280110242396c131880302a5004e04e800502ea004c002802b00220484044803b020a040c03e859d08ae1b5495a80a10e721cbc02787b10efa3f842b7825480fb33e465d80911951004e04e80050056041400884ab024205d403d808f0076007c03e8035009e004a03ed2ff1cea15bc145402b816602040588005013a00440f78ce500fa007c0548e5b006a00ac7c640b180223c3a040c005013a1834338814703de0224002809d0152004401d840f006a020407580131da10206002809d002202a40f7803b081e00d40908013010202c2009cfe119f20db400940b1806a0224015c45f03a50046008809d000a18340d84011813a00140ba800500560484008836b0162040c09c82f501b2115c25c928925e62cf206cc103020a03640788087251a1f2c979866a81b30dac6d891d702561f2a008c005005604840588105020604e47db8df31cce0084043801081630274015813905ea00140448121020602c4a0d905b01b22a1c94681b701e6167436a946f182903cea3781da81b3010c306941b20b6022434184ab058251bc92940b1800a04841b380890c1a19c40828103001e0c7c0218279006a004c06c859d227e115c36a83ff078e4a240a784b714da2b7459d814527ce2cdc34c8319247e50cc05840d98332013c68c402b805602ce079809c81471834059402b80560274002860d0ce2065203bc6011a2d00ae04e813901b20014051807703de0304002809d03de02a4015803503a601f407f81ad20ba33aa015cc21197200ac12f40d982920da400280a90c1a010c0f780a30182075401a802b17aa036460140618e9a018209cc09d007603ce3068005016719c40a3409d800a002404e813901e6040c05982bb009502ce0598005013a04e4079803b000a040c0ae801f0042163436a831a82bb0014079812102ba021c082804f006a0d7a059c005013a04e4079803b0242021c08181650142041495a872b0e9a40fc0798103095602cc02782a518da4aac7ea4165800a027409c80f3007600140798121020605940908087020a180c0ae92e3009d05ae010801b18310596010801b02d2302a09cc13906b9056e00482608273056c0b2813900090596026800482b7001404e80f3013a056c0b280050242058410d803b02d6506c088416b88be1fd482d8b7720b211242ad8b0309c24274573415b82b6059601d815d8c06180480c415b800a027409080870076065c22f801b0056073a04ec09d06b9054e7c9946f1f1904ae043905b28de398c0db8dec813b0444095918f05ee182404e812128360d9c169905b0f8e40f443280ab0293180c300901e82570274002812b0273002415d412b82220274300860302420c9480c8295203d0276002800900860274081810503ae048409582910c12463c9a98aa105ee0f3427e8138813b02748c782f702424d4c16987cb0f8e416c81e8865022218241bd80ab810e15bc0bb409d800a0024021803b02563cd479b8f1102ae334c090808906d202ac2b7886910d61e0482d873d0346072404e92c882730b4c3e5905b149a3d5479b88331c9504ae01d8f3081f300ec079c60903110016002817f02220d740c2800481c30aec1a640d1803e006c5ef40b3809e2da204bc02100363042002c0050756058a008c035009d00161ae8011000a04448c782f7001e010c0fd8120800b001404b80b31f0e3e3488a8f9109de117c5458ebc8167025c05994f7012e02cc00291150c023f5411d8fd8812f025c0688261000a44543018121055e3ee2068c03b1e21025e00880d1012e048206dd05b102a498c2b58a7a81a3003c021803b1e62075c0848ea127a602141b3856b03f6476c17b8f350c1a288c111814904d61cd2008c0110196004407080db01a20044044918f05ee07bc0908367150a097417e40db8022058a068c0110756064a008c01106b902ce01d8f1e80230484008834d04c2025e2b581b528350046008812102560442008c0050076182404b80050076004478a918f05ee3c6c277812110b2203c34e8a5f1e3100463048011012f19bc0a34011a31e0bdc3048097024202241b382d30f96416c3c0804302c215ac5119061034613bc0088a84812f463c17b80430c120a4496c862314ca093433381210ca2116c43e4011813a3372002c00502fe004200ac03504a100460028015001e010c17a81210afa03e405982910c12299400880db1f123efc04b8101056e115c1ff92b9024e4b5a04bd18f0522003c02181071bee056c010809701a2116c076828700560c8206dc015000a048407c80b3231e0bdc06d8fa906d603cc16940db802a001409080f90166463c17b857d05ea004406d89ff28361f1c3c0905b207a15bc0e4844904a9036e00281210a3e03e2059c00f01b63e247e98fbf045a02241d0836d0ffe) (q (ReplayFast.packedGroup 6 0x15ac0d240678052022400c8aa300cd01c61b6903d0ffa21940554067830e200c2628b170091017605292fb0495015670285ff1c0d00be01780291801011e3d28b0e8057011caa7835d008e017401c8031024201940bf80f1076a019c53f802b00aa1384037826b10b2203c81a82270431019e0888325241a04ea02ec05d008e00e41a640619626048202ec35d008e0484030805d006e0444192824116210186023803901a501460e488630cd5011e02384d9001201440338061013e2c2c038911f089e0ff42a3843a80e3136408180092aa2447c55c844f0e610186033804709b2040c00480f1223e11341fe80612a25019e02384d907fa040c028816101e2544c03394990ce201c409080c90bde172c05a40c9808e13641fe810300a20584078951300ce526433880710242175407385c5016b035c135811106ba2b841924051808e13640188009057643f416240478222011c1d5804700a202d40a4856906ba03ac07f836904ba13140e240b599c213140a480ff06b9014607980c9008e03c405a814906ba03ac15d836900a1032630f80f1227e338422b84db0e4602d4332843b0192049c06e40f3808e03dc07940ff8ad20da430082fb21060b8c80c40f7808e03dc16282b501d503de02380f7024203e61eb835c81ef03c467084db0c3e115c391866507ea13140a48569057602242be817d08de048433a836d0e0e0e6465281c30ba503be07780450c1609140c083f481e718043018149058a050480c856b06da1052064c17102c210ea05ac04514fe05f407e83990ce901262b490608057012430380fd005646f45c74047808e0dec05a8163022202241bc81d9069902d61bd940f02c604440908031008a032430f860708e629fc2708574808f0deca0780f101e6058c08881210062027c1a6803716260e5427080470266104c1ae81c305ee0552023c0b50bfe3c9c66d8047188503ce0188121008203cc0b180c9822204ec92f82430e7a032419240f3808211cc07e9514807b0da401e40e78b32447a01ec0350079037e0b582aa81bb022c96b40d9800a00b202ac00900a9028e12c832e8143001478140118022004a04ec09d00250016002801280e7007c0a8403186ae00c4050807302fe3cb2039c01300e60b9a049ca7901bd01ce050834d00e604841da811106ba517c192407386f6028c06e8073010633842628aff08c604ea039c0a10ad2020c01780d9061e17fc19e828108c6336c07381e1012601ca06ec0a300260374088845707fe131406f8811024240f49be40dd8c0e03cc78c8cdb026e310c00b811901b903ce2ff80dc81e3114c26e83fe80e701cc9c440dd8c0e04dc08880b5187e0a8c9c392b681b315a401780d91e8604dc127834481b33d0c0918c3f08c60802051c34d014302840188013014608f2069c4590075028e050803b08b2037419240a18142020c051837a814300c40b1404b8ce200240b38583009500c6018804c811b19c430281348063004c1ae80d305ce0284aa7803108c2020c06c8f1b1e32372c04682e5053e0a24a7940d9835e0c92050c0d91e363c640508309267e54dc3e540d9864a134c1bd40d38ce2059c01d40b99c82002471f40b5987e005c66b40738ff61d44886401386ba03640098356808f0d9c05a403d89f6286c5b2401381b201cc009803b0c12011c01e837b02f2044439e87cd078a0d92051d0fd08c25612047c21119bd01ce023801301b200ec304862308b2062404780f7062e08fc374807304ce115c319408faa6e0c941bc885101ba0c2c27d8f3914be3cf2046cf1b1e323c541148e3a80e7011c00980d900761164304818902420234039815f011e0cdc1b39537064a1f2c06e82d10a123cf2047c46100620eb41438f1280e701cc1b39537064a51d41bc40739e2607a471d40478026036401d8401008e01cc0478457227e187c1ff84d10e46199421d40a1896a372a047c073008e004c06c8121011e4b6c98091ef0f9611242b7911f1ea6376c9758f1c811f12d40604073808e004c06c80f8808f004c06c803b0c12028c06980731e8211847898369011e011c09081f9152e1d82047c0d91c82004c23080d90242503c9ab407381a6028c0018073011e004c06c803b0c120284090857d05ea503c9a984612776432c5a787ff057e1dfc836908113fa068c16982d1096202e408b858f066204fc35883e48143036406980a30006004c01d863508c202847258b851c7645fc2b48369271a4e240e0826f0ffe200c836873d05a60b44129838b10690376230803101b9034e06c81630026036401d80730062116422b921d064902860f4812080e7004c06c80a100e603c423080ff002e337ca4284df09e2034c65b923101e6333a07fc461188e521426f84f101a630749188c3701e709ac9c640f18142004c06c8461006200ec22c80d301bb13bc0fb909a8143004c230808301b202841398c3c81b3036406e837081b3037406c812102d20ba206ec35d002603c406c802101b903c607880d901e603c406c801308c2000cac3814881e7180410382051f4254f480540f181b2004c0788457222a0c94000921d075503c606c801f01d7180409140dd896a180c3008e1681b3028c16240b38fee205c05940a38026028c09040b388162aecaa240b18c020b7a051d2d102f1028609083ad0025013e3bf906d009d) (ReplayFast.packedGroup 6 0x652006c00300190296001865c8133000c21a4097800650da048c00302e10216001816080fb000c8df407980062c0a039c00302ad01b604b80d280d70244134405f84620d7202ed24b06b901569d5835c808f4e1c1ae402f823200ba012c53d06b9003e05b8030800f01cc1ae4003808e003c16e8047000612ac0028f05004a01547bc80cf189e001c0988eb280ab0094023800306ba12ac3418005023e3c12012c02500aa000c2558047000a3da202ac047004a000c2558005013100960078025008f001c00184ab027a041a012c003000e03a4278803527262ab2007c00309560012001c35d004a011c00781030006015202cc0af1c41009601286010c06003c0818e1680ab375c2ff904e808f003c02380550022011c9d6405580aa002406540558206002409f810c808f05cc09a800f020605cc008804700120094704404786e605cc09083b70026004400781030012001c0128de728362a1c7038c0f261201e4655402d82d2030a007c005001e00b200ac2051509003e01593b3000d002e00c8307155601b48e8916109ee538c1d8822f157d000e0848009000619fc1728109001204340188121010e001c005800f02ea3d4400a8b33019204a46374003821200240038307006604f416780470f8a000c00e801915da40d402a8217044a016461d8bd7188a029c0524059800e002c1a6805d0649015600481750219011e0908007010e4d0a012c025076e011c0108121000e4eac0884047808e0b840048109000e032c00981350bd6048416887cb0eca1e0402a82b30b3a338436a84c50c06047463c405585c20fb4527856f1f3d011e0088172804b09ec06c80070c020b8401081172685001e02a800706f204040828059004a04847968dd1032600c401b8f1300be011c00e806b19a9011e04380370062001c1bc81051e42003c8fe804680bf021c0188379020204140038dd11e42003c61e80d31546011e397924b10061df481e8f3f008e11647a0405980b205240b94059800e0de408280c500be01540038379020204141898087007218047f4900b006e016202fc007079d0156003817e804b05240038379020a00b2003c00702920bfc012800702924eb2012c055000e01f40a483790202002c0328085023e0e543059141266a116c3e693bb0ffe420493484c507fe0ed422980ed01de00945074055800e01f40a483790202008400d80651811001e1ae837901b602240a4807d00ca091c082800b001e04842b583670322038c01881fb0612015400382f50afa2c5410780e7041a017a02ac031020201549a68f4681c7038c30082e126d101661b5805881c7006c08540db82920de403e8065048e0404082812503e20bd42be856b01b630dc9a98f15046a2c5206dc56b024a03acab9839501ea2c5203ec07d022102160a480e880fb01f4042814902e601f4042814906f202240808e9b1dfe0d9c2b580e3032102161bc810506ba0484042836701f200ec06d80f308b2046c7a882e50ad6064208dc03704824232079c03715be0e540c8811502360c140d1405f86ce410c029805f0f5e045457d40db86f2048406d80f900760d741b381010ad6421c6ec8459258e19f46eb40db86ba0d9c16880db0f9501f603e94f106ba0de4080856b06ce021419d819080fb53c41bc814b00fa3c7c9e98125051a3cda03ed4f70202077c043856b00fa0dac30080f282973d5c0a4c379020a001205cce39002202e2025c04b0139051601b80ae828704d401c8172828312ac0048e7b017104fe04e81750009041e01581068273001471c41378142002478040438086004a09ad115013904ce61a8f0502863c02052c03729e6029401f412b9e1218047bb4127a66a1cf49644119807200c207fc0191649018608282390a0e018207bc3c319cd0166010805880c319cc0f284be80ab075c7a14051805636fa01ec605007a03dc028805506ba018430086f105c20eca030c03d01ee014402a835d00c2022407f81190c0a0c9208cc037156e1f14407872b03d62d2a07fc35d00aa014407b803d0c0a3d1c277830914563d12030cf1501ee00f41ae80510c0a052c78d405580a203dc015803d0c0a0d7402a8dcb00c2376202ac03900aa00e401b808901fe02bc71240ff8c0215a41b490871c3101566f98df1029a37aa028c0f70056181c02a80f7007a181c30280ff07a2181c01c811905c218045a58ff90f9615a440a84b1098a0ffc0288eda8233181ca7b40ff8c0e0d3207bc60905cd032e7b480998bfe3daa01ec609005a181401e90090c023cfa01ec02b0c0e032c07f80f71e5a00c479c80991ba2034c7a0801d19aa44fc0358681084200f472040ff805603fc3008fe91c1600dc17094f3022f021c77040ff86123cb479c8099006e3d049c88f1281ef008418940f39e5e00e47fc40f19e8a00e480f4049a0b6205402440ed9812315c13e8c2c81d7006caa9408b8056025a03cc0ed011615bc1b6807881cf00ac1058dde81bb09dc69340ad861a0a9a03cc0ad034e068c14b877f04ae1ffc03c406189de018205acdd11c8230f404480b51e71034e61e80191ba1011e2b7836d149a44940d2845b04d6070c21f4015806e0c449468047002903260e88dd680d3455c1248068811f06640474093811254ea024c093009101462248050816b0064014945b264902ae36581c6813f))) (q (ReplayFast.packedGroup 6 0xb240fe915e800f0444000800b000e180401b80e100ca304a006c00102220d7400580050112001c300825d0126003401b80e100ca3222006c11106ba002c000801f01c90016005803900030444001800b00560d74018801101c200dc0008005001a0214090805506ce39046d6807f196d0036001811100020044070800b005602d4000800b00220384006801b002e392a006c111000a0044070808901f50016001811100160d74008801b0056043401e80e10242503c1b38005060e47640108f4100e21f1a002c11100160d741b3800100220384015803101a636b40428265196d0006005802b00220434000800508b204440018031001a002c1ae812106ce07d409e802b001e023ca0780190ffe1ebc0e48a4d224a1f94240826d04ea026c3dc8cd519462db48f390f5098e13240f140198222000c005835d06ce00c4020802b0efe41b402781a30cd604546e84005800604440088031001a0014005835d02420d9c0fa80e1006e00ac39980530efe41b4135801b281e006401081a505ee070c04c807d012e035c5c894908037002c015810d08b20002002c111001604840fa80e1006e00ac086800506ba000412380c10e66014c836845900330444001800b06ba04841b3940f0afa0bd4010820d16290046005802b0062000402280c5048a019400891410a42033405240118062002c090802b00ca00440bf806f0729005e0888283183a019c07340018006044400080e100620114039800b06ba00ac0eb9569064a05fc0fa80bb06f204ec01e80fd028e187c23995150cea114c37381210c66095c093400b800a0b9a000c003022200c400080850242005c01580191ba23cfc66a801d00150066088803100020d7400b8037005604841b380850ad6421c0f64017800a4eb2000c00306ba005c0158001187a3114603830909de28ac62140018222000c00b800100323cfc0058120803300141fc800100760d7400b802b001e18d400c8bb10035006608880890e7221443e587a5061204bca79951d211a13bc9c8868f045e2e0c51e85b9226d005e00283f900023c2c0018111004a0282000c35d0006000401880170056006403680df001a0c2427780b3007e043c3b687a7258a092c02b8c06802f000c0188001000a02847858c350166005c3e68ccd001a3a6c09c830b0041009604480c6800b000c0024021a09a044200dc12102220d741b380890e66015483580bd248a487c029877f0902162c29885b304ea08dc04f40198056030200ac02d0241004e1b4808900920202008c0910181002e01b805c80130c3402340038022009c06c8009003200dc005835d000602dc03a860301aa016a005c0b10031002600880190012002c0b9815b015a0b12005c35d0012004400c8173042a02b400580370106118405780cb1fc900261ae80090022006400a80030036008401980250112004a019c011004f05cc00c4025800600340158037028a0304009945d0c060da4814402185c60b8409580db005600dc04480588013004400c801500120d74001800d0036008401282e3067600ac0954025801203440b98009055a02bca2e900306d23e72010c00901ed006e00a858300d1004600c8009013a0044054800329ed006600c80110099006606c801505ce00ac088835d006e00c401d8003001a187c046812126a60c9402e80c9211a1f2c2ff8123156a55a200ac0090c42553c2c68121026a050c018810d010e04441ae836700060a7c0308015001a11343328079018218c4270813304ae2dac01b80e0802b15c4339861f008201cc0968061089a199423691f5015617c2009c003005600e4034955d1fca53d430180da801700ac075400380060044005804b0005002e0ad8003013a1834021801300a200240678019002a089410f822104d60bdc0fe800b01a2006c0df8bde80370bb4301802718f10056001809d0ce2002400a949906750056001801302b6033c02880090016034400a82b280170274306800a803300241e1401580f60974104879d150e49c2005c671014d000e004800b00063c040b98003802a002c02883070066006401a8003007200249c882c6800700e4004801b004200ac00180251c1100d600c800b001200c4042803501c601aa01ac00900160054044805100660c1c39c93910f9600d499f80a2803301440198307002a002c00483c300321ce43e589ff006a4cfc89080a381c6373a01ac009006a00e479940358012400200cc0090056028a00ac00b00120372005c11100160b9c0288307006a005404480b9188600c40428cdb0032007402a812081730c1c00a80310bfe02e461f82e5154a021400e8122802b180c02d808906d200549c8405b8c0203c2005c05105ce0c1c01a81110112002c07f805b0222002c2ff80b98056374a005c08900b6003c5d58ba7001600660158dd680170c1c01a8019154a0154005405b860e00d400d822b0c0605ec329808901b50146088805101720d840a08037011200e4301805b1d2d02e60a08011095602e2028c141002212ac02880b982e602e2028c089006e039c01c805101ab0da406a806281cf00ac6d640e3895600ac09b40dd82b63c4206dc02b1bdd036600480e081a700ac01f405f810a366c7d4805f0241000e00180dc809f000c02740cf800607ba065c00303a50316001816c816f000c0ac40a78006) (q (ReplayFast.packedGroup 3 0xc002835d000204440048007005602540618ee906d2022403140098222000400580050006001c006830d00be00040888009001500360008003010a09c2003c00706ba000400a8110800f001c000811106ba002c01b80e10336008c0398013005d001e0058001000e003401b802901c218040328be2801b0d740888001001a0224007836901260814031400f800200140038076801b00041ae8111000a002c003808905c200340078369005632d2007c35d022200041038062801b0d74005800105c200dc01480e100ca00ac5e9400786ba0444000800b01120034170800f0056001a007c11106ba0004005801f00c6) (ReplayFast.packedGroup 1 0x20d740058111000600240038005011602fa002c0050013002c0008007006e044c07040058016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39208 : (runProg 6 (evenMask 217) (s39208,get4 s39208 0) p39208).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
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
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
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
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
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
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1379 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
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
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1646 := (m.upC 31 1 [30, 15] (by decide))
  have Z1647 := (m.upC 31 1 [30, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1650 := (m.upC 31 1 [29, 15] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1653 := (m.upC 31 1 [27, 15] (by decide))
  have Z1654 := (m.upC 31 1 [27, 63] (by decide))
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
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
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
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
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
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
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
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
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
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2482 := (m.upC 47 1 [43, 63] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2641 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2643 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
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
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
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
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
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
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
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
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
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
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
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
  have Z3443 := (m.bitC 12 1 (by decide))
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
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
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
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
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
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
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
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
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
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 62] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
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
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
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
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [63] 0 0 (by decide))
  have Z5973 := (m.poolC false [3, 17] [15] 0 0 (by decide))
  have Z5977 := (m.poolC false [3, 18] [15] 0 0 (by decide))
  have Z6005 := (m.poolC false [3, 51] [15] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 12] [63] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [63] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6111 := (m.poolC false [6, 12] [63] 0 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [63] 0 0 (by decide))
  have Z6153 := (m.poolC false [6, 54] [15] 0 0 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 12] [63] 0 1 (by decide))
  have Z6177 := (m.poolC false [9, 17] [15] 0 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6179 := (m.poolC false [9, 17] [63] 0 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6209 := (m.poolC false [9, 51] [15] 0 0 (by decide))
  have Z6237 := (m.poolC false [10, 17] [15] 0 0 (by decide))
  have Z6243 := (m.poolC false [10, 18] [63] 0 0 (by decide))
  have Z6267 := (m.poolC false [10, 40] [63] 0 0 (by decide))
  have Z6285 := (m.poolC false [10, 58] [15] 0 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6295 := (m.poolC false [12, 17] [63] 0 0 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6307 := (m.poolC false [12, 24] [63] 0 0 (by decide))
  have Z6315 := (m.poolC false [12, 34] [63] 0 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6345 := (m.poolC false [12, 60] [15] 0 0 (by decide))
  have Z6347 := (m.poolC false [12, 60] [63] 0 0 (by decide))
  have Z6377 := (m.poolC false [17, 51] [15] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6389 := (m.poolC false [17, 57] [15] 0 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6391 := (m.poolC false [17, 57] [63] 0 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6393 := (m.poolC false [17, 58] [15] 0 0 (by decide))
  have Z6395 := (m.poolC false [17, 58] [63] 0 0 (by decide))
  have Z6425 := (m.poolC false [18, 51] [15] 0 0 (by decide))
  have Z6433 := (m.poolC false [18, 54] [15] 0 0 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6451 := (m.poolC false [20, 24] [63] 0 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6469 := (m.poolC false [20, 51] [15] 0 0 (by decide))
  have Z6481 := (m.poolC false [20, 57] [15] 0 0 (by decide))
  have Z6491 := (m.poolC false [20, 60] [63] 0 0 (by decide))
  have Z6509 := (m.poolC false [24, 51] [15] 0 0 (by decide))
  have Z6525 := (m.poolC false [24, 58] [15] 0 0 (by decide))
  have Z6529 := (m.poolC false [24, 60] [15] 0 0 (by decide))
  have Z6662 := (m.poolC false [51, 57] [15] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6665 := (m.poolC false [51, 58] [15] 0 0 (by decide))
  have Z6667 := (m.poolC false [51, 58] [63] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 60] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 60] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 60] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 51, 60] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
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
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 60] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h9 h37 h50 h66 h77 h82 h85 h89 h98 h101 h116 h118 h122
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u37 := posOk (f:=f) (i:=37) ((cell (p:=z) (x:=36) (s:=0) (by decide) (by decide)).mpr h37)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u101 := negOk (f:=f) (i:=101) (fun eq => h101 ((cell (p:=z) (x:=36) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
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
  have u54 := (R u118 Z2734 118)
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have good : Claims4 f s39208 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3668,(R Z7795 u122 122),(R u1 Z3 1)⟩,⟨Z900,Z4905,Z900,Z900⟩,⟨Z1765,Z6747,Z1765,Z1765⟩,⟨(R u50 (R u49 Z2526 49) 50),(R Z7247 u89 89),(R u50 (R u49 Z2526 49) 50),(R u50 (R u49 Z2526 49) 50)⟩⟩,⟨⟨(R u1 Z206 1),Z3883,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1167,Z4996,Z1167,Z1167⟩,⟨(R u48 Z2032 48),Z6868,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R u50 Z2966 50),Z7379,(R u50 Z2966 50),(R u50 Z2966 50)⟩⟩,⟨⟨(R u65 Z434 65),Z4226,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1371,Z5353,Z1371,Z1371⟩,⟨Z2214,Z7002,Z2214,Z2214⟩,⟨Z3251,(R Z7492 u82 82),Z3251,Z3251⟩⟩,⟨⟨Z601,Z4486,Z601,Z601⟩,⟨Z1519,(R Z6180 u82 82),Z1519,Z1519⟩,⟨Z2348,(R Z7117 u85 85),Z2348,Z2348⟩,⟨Z3447,Z7629,Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3719,(R Z7842 u116 116),(R u1 Z43 1)⟩,⟨Z986,Z4930,Z986,Z986⟩,⟨Z1818,(R Z6767 u85 85),Z1818,Z1818⟩,⟨(R u118 (R u113 Z2712 113) 118),(R Z7290 u122 122),(R u118 (R u113 Z2712 113) 118),(R u118 (R u113 Z2712 113) 118)⟩⟩,⟨⟨Z282,Z4022,Z282,Z282⟩,⟨(R u32 Z1203 32),Z5020,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R u112 Z2071 112),(R Z6902 u77 77),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z3050,(R (R Z7402 u77 77) u82 82),Z3050,Z3050⟩⟩,⟨⟨Z488,Z4290,Z488,Z488⟩,⟨Z1405,Z5394,Z1405,Z1405⟩,⟨Z2235,(R Z7039 u82 82),Z2235,Z2235⟩,⟨(R u112 (R u96 Z3300 96) 112),(R (R Z7515 u82 82) u89 89),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨(R Z640 u9 9),Z4550,(R Z640 u9 9),(R Z640 u9 9)⟩,⟨(R u96 Z1557 96),(R (R Z6377 u82 82) u116 116),(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u112 Z2387 112),(R Z7161 u116 116),(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3501,(R (R Z7667 u85 85) u116 116),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3826,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1023,Z4946,Z1023,Z1023⟩,⟨(R u37 (R Z1893 u33 33) 37),(R Z6802 u82 82),(R u37 (R Z1893 u33 33) 37),(R u37 (R Z1893 u33 33) 37)⟩,⟨(R (R Z2813 u51 51) u53 53),(R Z7313 u82 82),(R (R Z2813 u51 51) u53 53),(R (R Z2813 u51 51) u53 53)⟩⟩,⟨⟨Z323,Z4094,Z323,Z323⟩,⟨(R u96 Z1242 96),Z5078,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R Z2134 u97 97),(R (R Z6934 u77 77) u85 85),(R Z2134 u97 97),(R Z2134 u97 97)⟩,⟨Z3109,(R (R Z7427 u77 77) u85 85),Z3109,Z3109⟩⟩,⟨⟨Z518,Z4354,Z518,Z518⟩,⟨(R u32 Z1431 32),Z5611,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u48 Z2260 48),Z7066,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3333,(R Z7551 u82 82),Z3333,Z3333⟩⟩,⟨⟨Z723,Z4618,Z723,Z723⟩,⟨(R u96 Z1599 96),(R Z6491 u85 85),(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2429 112),(R (R Z7188 u77 77) u82 82),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3542,(R (R Z7699 u89 89) u116 116),Z3542,Z3542⟩⟩⟩,⟨⟨⟨Z162,Z3866,Z162,Z162⟩,⟨(R Z1119 u54 54),Z4973,(R Z1119 u54 54),(R Z1119 u54 54)⟩,⟨(R u37 Z1990 37),(R (R Z6826 u85 85) u122 122),(R u37 Z1990 37),(R u37 Z1990 37)⟩,⟨Z2865,(R (R Z7337 u85 85) u116 116),Z2865,Z2865⟩⟩,⟨⟨Z360,Z4158,Z360,Z360⟩,⟨Z1315,Z5258,Z1315,Z1315⟩,⟨Z2189,(R Z6968 u122 122),Z2189,Z2189⟩,⟨Z3181,(R (R Z7468 u77 77) u116 116),Z3181,Z3181⟩⟩,⟨⟨Z559,Z4422,Z559,Z559⟩,⟨Z1477,Z5977,Z1477,Z1477⟩,⟨(R u37 Z2303 37),(R Z7088 u82 82),(R u37 Z2303 37),(R u37 Z2303 37)⟩,⟨Z3399,(R Z7584 u89 89),Z3399,Z3399⟩⟩,⟨⟨Z775,Z4682,Z775,Z775⟩,⟨(R u96 Z1644 96),Z6724,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2474 112),Z7223,(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3614,(R Z7729 u89 89),Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3677,(R Z7821 u116 116),(R u65 Z24 65)⟩,⟨(R Z904 u17 17),Z4910,(R Z904 u17 17),(R Z904 u17 17)⟩,⟨(R (R Z1788 u33 33) u51 51),Z6751,(R (R Z1788 u33 33) u51 51),(R (R Z1788 u33 33) u51 51)⟩,⟨(R u113 Z2614 113),Z7264,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u37 (R u1 Z213 1) 37),Z3974,(R u37 (R u1 Z213 1) 37),(R u37 (R u1 Z213 1) 37)⟩,⟨Z1181,Z5001,Z1181,Z1181⟩,⟨(R u48 Z2041 48),(R Z6873 u116 116),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z3009,(R (R Z7385 u116 116) u122 122),Z3009,Z3009⟩⟩,⟨⟨Z459,Z4242,Z459,Z459⟩,⟨Z1375,Z5358,Z1375,Z1375⟩,⟨Z2223,(R Z7016 u116 116),Z2223,Z2223⟩,⟨Z3255,(R (R Z7498 u82 82) u122 122),Z3255,Z3255⟩⟩,⟨⟨Z613,Z4502,Z613,Z613⟩,⟨(R u32 Z1523 32),Z6267,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u48 Z2352 48),(R (R Z7125 u89 89) u122 122),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3454,(R (R Z7636 u85 85) u89 89),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3758,(R Z7852 u122 122),(R u1 Z91 1)⟩,⟨Z991,Z4934,Z991,Z991⟩,⟨(R Z1840 u34 34),Z6777,(R Z1840 u34 34),(R Z1840 u34 34)⟩,⟨(R u118 Z2776 118),(R Z7294 u77 77),(R u118 Z2776 118),(R u118 Z2776 118)⟩⟩,⟨⟨Z289,Z4038,Z289,Z289⟩,⟨(R u32 Z1212 32),Z5031,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z2079,(R Z6906 u89 89),Z2079,Z2079⟩,⟨Z3068,(R (R Z7409 u77 77) u82 82),Z3068,Z3068⟩⟩,⟨⟨Z495,Z4306,Z495,Z495⟩,⟨(R Z1409 u89 89),Z5513,(R Z1409 u89 89),(R Z1409 u89 89)⟩,⟨Z2239,(R Z7047 u116 116),Z2239,Z2239⟩,⟨Z3317,(R (R Z7520 u82 82) u89 89),Z3317,Z3317⟩⟩,⟨⟨Z676,Z4570,Z676,Z676⟩,⟨(R u96 Z1561 96),(R (R Z6390 u82 82) u122 122),(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2399,Z7169,Z2399,Z2399⟩,⟨Z3515,(R Z7672 u85 85),Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3832,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R (R Z1039 u82 82) u116 116),Z4950,(R (R Z1039 u82 82) u116 116),(R (R Z1039 u82 82) u116 116)⟩,⟨Z1924,(R Z6807 u89 89),Z1924,Z1924⟩,⟨Z2827,(R Z7318 u82 82),Z2827,Z2827⟩⟩,⟨⟨Z335,Z4110,Z335,Z335⟩,⟨Z1255,Z5194,Z1255,Z1255⟩,⟨Z2143,(R (R Z6943 u77 77) u122 122),Z2143,Z2143⟩,⟨(R (R Z3131 u53 53) u57 57),(R (R Z7433 u77 77) u85 85),(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩⟩,⟨⟨Z531,Z4374,Z531,Z531⟩,⟨(R u96 Z1445 96),Z5665,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u112 Z2274 112),(R (R Z7070 u77 77) u85 85),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3341,(R (R Z7556 u82 82) u116 116),Z3341,Z3341⟩⟩,⟨⟨Z742,Z4634,Z742,Z742⟩,⟨(R u96 Z1603 96),(R (R Z6662 u116 116) u122 122),(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2433 112),(R Z7202 u82 82),(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3559,(R Z7704 u89 89),Z3559,Z3559⟩⟩⟩,⟨⟨⟨Z186,Z3871,Z186,Z186⟩,⟨(R (R Z1142 u82 82) u85 85),Z4978,(R (R Z1142 u82 82) u85 85),(R (R Z1142 u82 82) u85 85)⟩,⟨Z2009,(R Z6832 u89 89),Z2009,Z2009⟩,⟨Z2876,(R Z7344 u89 89),Z2876,Z2876⟩⟩,⟨⟨Z378,Z4178,Z378,Z378⟩,⟨Z1328,Z5271,Z1328,Z1328⟩,⟨Z2199,(R Z6975 u85 85),Z2199,Z2199⟩,⟨(R u118 Z3193 118),(R Z7473 u77 77),(R u118 Z3193 118),(R u118 Z3193 118)⟩⟩,⟨⟨Z563,Z4438,Z563,Z563⟩,⟨Z1484,(R Z6044 u77 77),Z1484,Z1484⟩,⟨(R u37 Z2312 37),(R Z7093 u82 82),(R u37 Z2312 37),(R u37 Z2312 37)⟩,⟨Z3427,(R Z7599 u116 116),Z3427,Z3427⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4698,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u96 Z1648 96),Z6730,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2478 112),(R Z7231 u85 85),(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3618,(R Z7776 u116 116),Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3701,Z7829,(R u65 Z29 65)⟩,⟨Z953,Z4922,Z953,Z953⟩,⟨Z1797,Z6757,Z1797,Z1797⟩,⟨(R u50 Z2639 50),Z7276,(R u50 Z2639 50),(R u50 Z2639 50)⟩⟩,⟨⟨Z250,Z3990,Z250,Z250⟩,⟨Z1193,Z5007,Z1193,Z1193⟩,⟨(R u48 Z2048 48),Z6888,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z3031,Z7393,Z3031,Z3031⟩⟩,⟨⟨Z474,Z4258,Z474,Z474⟩,⟨Z1380,Z5366,Z1380,Z1380⟩,⟨Z2227,Z7021,Z2227,Z2227⟩,⟨Z3260,(R (R Z7503 u82 82) u85 85),Z3260,Z3260⟩⟩,⟨⟨Z621,Z4518,Z621,Z621⟩,⟨(R u32 Z1533 32),(R (R Z6296 u77 77) u82 82),(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u48 Z2362 48),Z7141,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3460,(R (R Z7641 u85 85) u89 89),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3762,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z996,Z4938,Z996,Z996⟩,⟨(R u98 Z1848 98),(R (R Z6787 u77 77) u116 116),(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨(R u118 (R Z2783 u114 114) 118),(R Z7300 u77 77),(R u118 (R Z2783 u114 114) 118),(R u118 (R Z2783 u114 114) 118)⟩⟩,⟨⟨(R Z296 u66 66),Z4058,(R Z296 u66 66),(R Z296 u66 66)⟩,⟨(R u32 Z1219 32),Z5036,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),Z6913,(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨Z3088,(R Z7416 u77 77),Z3088,Z3088⟩⟩,⟨⟨Z504,Z4322,Z504,Z504⟩,⟨(R u32 Z1414 32),Z5546,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u48 Z2243 48),(R Z7054 u82 82),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3322,(R Z7535 u82 82),Z3322,Z3322⟩⟩,⟨⟨Z695,Z4586,Z695,Z695⟩,⟨(R u32 Z1575 32),(R Z6395 u82 82),(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2405 48),(R Z7176 u85 85),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3524,(R (R Z7677 u85 85) u116 116),Z3524,Z3524⟩⟩⟩,⟨⟨⟨Z152,Z3856,Z152,Z152⟩,⟨(R (R Z1065 u17 17) u53 53),Z4958,(R (R Z1065 u17 17) u53 53),(R (R Z1065 u17 17) u53 53)⟩,⟨(R u118 Z1966 118),Z6814,(R u118 Z1966 118),(R u118 Z1966 118)⟩,⟨Z2836,Z7325,Z2836,Z2836⟩⟩,⟨⟨Z347,Z4126,Z347,Z347⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z5198,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨(R u98 Z2164 98),(R (R Z6948 u82 82) u89 89),(R u98 Z2164 98),(R u98 Z2164 98)⟩,⟨Z3141,(R (R Z7440 u77 77) u89 89),Z3141,Z3141⟩⟩,⟨⟨(R Z538 u9 9),Z4390,(R Z538 u9 9),(R Z538 u9 9)⟩,⟨(R u96 Z1452 96),Z5746,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u112 Z2281 112),(R (R Z7076 u77 77) u116 116),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3384,(R (R Z7564 u82 82) u122 122),Z3384,Z3384⟩⟩,⟨⟨Z749,Z4650,Z749,Z749⟩,⟨(R u96 Z1607 96),Z6713,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2437 112),(R Z7208 u82 82),(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3566,(R Z7716 u89 89),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3875,(R Z190 u66 66),(R Z190 u66 66)⟩,⟨Z1154,Z4983,Z1154,Z1154⟩,⟨Z2021,(R Z6837 u89 89),Z2021,Z2021⟩,⟨(R u113 Z2933 113),(R (R Z7350 u89 89) u122 122),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z386,Z4194,Z386,Z386⟩,⟨(R (R Z1356 u89 89) u122 122),Z5327,(R (R Z1356 u89 89) u122 122),(R (R Z1356 u89 89) u122 122)⟩,⟨Z2204,(R Z6981 u85 85),Z2204,Z2204⟩,⟨Z3232,(R (R Z7478 u77 77) u116 116),Z3232,Z3232⟩⟩,⟨⟨Z586,Z4454,Z586,Z586⟩,⟨Z1489,(R Z6111 u77 77),Z1489,Z1489⟩,⟨Z2327,(R Z7101 u116 116),Z2327,Z2327⟩,⟨Z3433,Z7616,Z3433,Z3433⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4714,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u96 Z1653 96),(R Z6734 u82 82),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u113 Z2511 113),(R Z7236 u85 85),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3645,Z7781,Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3708,(R (R Z7837 u116 116) u122 122),(R u1 Z37 1)⟩,⟨(R (R Z962 u17 17) u51 51),Z4926,(R (R Z962 u17 17) u51 51),(R (R Z962 u17 17) u51 51)⟩,⟨(R Z1813 u97 97),Z6762,(R Z1813 u97 97),(R Z1813 u97 97)⟩,⟨Z2646,(R Z7281 u116 116),Z2646,Z2646⟩⟩,⟨⟨Z263,Z4006,Z263,Z263⟩,⟨(R Z1197 u85 85),Z5013,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R u112 Z2064 112),Z6897,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z3046,Z7397,Z3046,Z3046⟩⟩,⟨⟨Z478,Z4274,Z478,Z478⟩,⟨Z1395,Z5376,Z1395,Z1395⟩,⟨Z2231,Z7033,Z2231,Z2231⟩,⟨(R u48 (R u32 Z3274 32) 48),(R (R (R Z7509 u82 82) u85 85) u122 122),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z633,Z4534,Z633,Z633⟩,⟨(R u96 Z1547 96),(R (R Z6340 u77 77) u122 122),(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u112 Z2376 112),Z7156,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3465,(R Z7656 u85 85),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3821,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1008,Z4942,Z1008,Z1008⟩,⟨(R u98 Z1859 98),(R (R Z6795 u82 82) u89 89),(R u98 Z1859 98),(R u98 Z1859 98)⟩,⟨Z2796,(R Z7307 u82 82),Z2796,Z2796⟩⟩,⟨⟨Z308,Z4074,Z308,Z308⟩,⟨(R u96 Z1235 96),Z5055,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2116,(R Z6920 u85 85),Z2116,Z2116⟩,⟨(R Z3103 u116 116),(R Z7421 u77 77),(R Z3103 u116 116),(R Z3103 u116 116)⟩⟩,⟨⟨(R Z510 u66 66),Z4338,(R Z510 u66 66),(R Z510 u66 66)⟩,⟨(R u32 Z1424 32),Z5588,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R u48 Z2253 48),Z7059,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3326,(R (R Z7546 u82 82) u116 116),Z3326,Z3326⟩⟩,⟨⟨(R Z718 u77 77),Z4602,(R Z718 u77 77),(R Z718 u77 77)⟩,⟨(R u32 Z1579 32),(R (R Z6451 u85 85) u89 89),(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u48 Z2409 48),Z7184,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3530,(R (R Z7685 u85 85) u122 122),Z3530,Z3530⟩⟩⟩,⟨⟨⟨Z158,Z3861,Z158,Z158⟩,⟨Z1096,Z4968,Z1096,Z1096⟩,⟨(R u118 Z1970 118),(R (R Z6818 u85 85) u89 89),(R u118 Z1970 118),(R u118 Z1970 118)⟩,⟨Z2840,Z7330,Z2840,Z2840⟩⟩,⟨⟨Z351,Z4142,Z351,Z351⟩,⟨Z1311,Z5212,Z1311,Z1311⟩,⟨(R u98 Z2171 98),(R Z6955 u82 82),(R u98 Z2171 98),(R u98 Z2171 98)⟩,⟨Z3153,(R Z7454 u77 77),Z3153,Z3153⟩⟩,⟨⟨Z548,Z4406,Z548,Z548⟩,⟨Z1463,Z5865,Z1463,Z1463⟩,⟨Z2292,(R Z7082 u82 82),Z2292,Z2292⟩,⟨Z3393,(R (R Z7572 u85 85) u116 116),Z3393,Z3393⟩⟩,⟨⟨(R Z771 u77 77),Z4666,(R Z771 u77 77),(R Z771 u77 77)⟩,⟨(R u32 Z1636 32),Z6718,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u48 Z2463 48),(R Z7213 u82 82),(R u48 Z2463 48),(R u48 Z2463 48)⟩,⟨Z3589,(R (R Z7721 u89 89) u116 116),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3879,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1161,Z4991,Z1161,Z1161⟩,⟨(R Z2026 u101 101),(R Z6853 u122 122),(R Z2026 u101 101),(R Z2026 u101 101)⟩,⟨Z2959,(R Z7364 u116 116),Z2959,Z2959⟩⟩,⟨⟨Z401,Z4210,Z401,Z401⟩,⟨Z1362,Z5344,Z1362,Z1362⟩,⟨Z2208,(R Z6988 u89 89),Z2208,Z2208⟩,⟨Z3236,(R (R Z7487 u77 77) u122 122),Z3236,Z3236⟩⟩,⟨⟨Z593,Z4470,Z593,Z593⟩,⟨(R (R Z1515 u77 77) u89 89),(R Z6176 u77 77),(R (R Z1515 u77 77) u89 89),(R (R Z1515 u77 77) u89 89)⟩,⟨(R Z2344 u77 77),(R (R Z7107 u85 85) u89 89),(R Z2344 u77 77),(R Z2344 u77 77)⟩,⟨Z3439,(R Z7621 u116 116),Z3439,Z3439⟩⟩,⟨⟨(R u50 Z896 50),Z4768,(R u50 Z896 50),(R u50 Z896 50)⟩,⟨(R (R u98 (R Z1759 u97 97) 98) u114 114),Z6739,(R (R u98 (R Z1759 u97 97) 98) u114 114),(R (R u98 (R Z1759 u97 97) 98) u114 114)⟩,⟨(R u113 Z2517 113),(R (R Z7242 u89 89) u116 116),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3660,(R Z7786 u116 116),Z3660,Z3660⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3670,Z7796,(R u1 Z4 1)⟩,⟨(R u50 Z901 50),Z4907,(R u50 Z901 50),(R u50 Z901 50)⟩,⟨Z1770,Z6748,Z1770,Z1770⟩,⟨(R u50 (R u49 Z2531 49) 50),Z7258,(R u50 (R u49 Z2531 49) 50),(R u50 (R u49 Z2531 49) 50)⟩⟩,⟨⟨(R u37 (R u1 Z207 1) 37),Z3884,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨Z1173,Z4997,Z1173,Z1173⟩,⟨(R u48 Z2035 48),(R Z6870 u116 116),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z2999,Z7381,Z2999,Z2999⟩⟩,⟨⟨(R u65 Z441 65),Z4230,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1372,Z5355,Z1372,Z1372⟩,⟨Z2217,(R Z7003 u116 116),Z2217,Z2217⟩,⟨Z3252,(R Z7494 u82 82),Z3252,Z3252⟩⟩,⟨⟨Z605,Z4490,Z605,Z605⟩,⟨(R u32 Z1520 32),(R Z6209 u116 116),(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u48 Z2349 48),(R Z7119 u89 89),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3449,(R Z7630 u122 122),Z3449,Z3449⟩⟩⟩,⟨⟨⟨Z88,Z3721,(R Z7849 u122 122),Z88⟩,⟨Z988,Z4931,Z988,Z988⟩,⟨Z1826,(R Z6768 u89 89),Z1826,Z1826⟩,⟨(R u113 Z2718 113),(R Z7291 u122 122),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z283,Z4026,Z283,Z283⟩,⟨(R u32 Z1206 32),Z5021,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R u112 Z2073 112),(R Z6903 u82 82),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z3051,(R (R Z7404 u77 77) u82 82),Z3051,Z3051⟩⟩,⟨⟨Z489,Z4294,Z489,Z489⟩,⟨Z1406,Z5397,Z1406,Z1406⟩,⟨Z2236,(R Z7041 u85 85),Z2236,Z2236⟩,⟨(R u112 (R u96 Z3306 96) 112),(R (R (R Z7516 u82 82) u89 89) u116 116),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨(R Z643 u9 9),Z4558,(R Z643 u9 9),(R Z643 u9 9)⟩,⟨(R u96 Z1558 96),(R (R Z6378 u82 82) u116 116),(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u112 Z2388 112),(R Z7162 u116 116),(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3503,(R Z7669 u85 85),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3829,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1036 u82 82),Z4947,(R Z1036 u82 82),(R Z1036 u82 82)⟩,⟨(R (R u37 (R Z1894 u33 33) 37) u53 53),(R (R Z6803 u82 82) u122 122),(R (R u37 (R Z1894 u33 33) 37) u53 53),(R (R u37 (R Z1894 u33 33) 37) u53 53)⟩,⟨Z2821,(R (R Z7314 u82 82) u116 116),Z2821,Z2821⟩⟩,⟨⟨Z326,Z4098,Z326,Z326⟩,⟨(R u96 Z1244 96),Z5080,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R Z2135 u97 97),(R (R Z6935 u77 77) u89 89),(R Z2135 u97 97),(R Z2135 u97 97)⟩,⟨Z3115,(R (R (R Z7428 u77 77) u85 85) u116 116),Z3115,Z3115⟩⟩,⟨⟨Z519,Z4358,Z519,Z519⟩,⟨(R u32 Z1432 32),Z5627,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u48 Z2261 48),Z7067,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3335,(R (R Z7553 u82 82) u116 116),Z3335,Z3335⟩⟩,⟨⟨Z724,Z4622,Z724,Z724⟩,⟨(R u96 Z1600 96),(R (R Z6509 u89 89) u116 116),(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2430 112),(R (R Z7191 u77 77) u89 89),(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3543,(R Z7701 u89 89),Z3543,Z3543⟩⟩⟩,⟨⟨⟨Z165,Z3868,Z165,Z165⟩,⟨(R Z1121 u54 54),Z4974,(R Z1121 u54 54),(R Z1121 u54 54)⟩,⟨(R u37 Z1993 37),(R Z6827 u85 85),(R u37 Z1993 37),(R u37 Z1993 37)⟩,⟨(R Z2866 u54 54),(R Z7339 u85 85),(R Z2866 u54 54),(R Z2866 u54 54)⟩⟩,⟨⟨Z374,Z4162,Z374,Z374⟩,⟨Z1316,Z5263,Z1316,Z1316⟩,⟨Z2193,Z6970,Z2193,Z2193⟩,⟨(R Z3182 u54 54),(R Z7470 u77 77),(R Z3182 u54 54),(R Z3182 u54 54)⟩⟩,⟨⟨Z560,Z4426,Z560,Z560⟩,⟨Z1480,(R Z6005 u116 116),Z1480,Z1480⟩,⟨(R u37 Z2304 37),(R (R Z7089 u82 82) u116 116),(R u37 Z2304 37),(R u37 Z2304 37)⟩,⟨Z3417,(R (R Z7585 u89 89) u122 122),Z3417,Z3417⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4686,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u96 Z1645 96),(R Z6725 u116 116),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2475 112),(R Z7224 u122 122),(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3615,(R (R Z7730 u89 89) u122 122),Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3680,(R Z7822 u116 116),(R u65 Z25 65)⟩,⟨Z936,Z4911,Z936,Z936⟩,⟨(R (R Z1789 u33 33) u51 51),(R Z6752 u85 85),(R (R Z1789 u33 33) u51 51),(R (R Z1789 u33 33) u51 51)⟩,⟨(R u113 Z2615 113),(R Z7272 u116 116),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3978,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1184,Z5002,Z1184,Z1184⟩,⟨(R u48 Z2044 48),(R Z6878 u122 122),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z3018,(R Z7386 u116 116),Z3018,Z3018⟩⟩,⟨⟨Z471,Z4246,Z471,Z471⟩,⟨Z1376,Z5360,Z1376,Z1376⟩,⟨Z2224,Z7018,Z2224,Z2224⟩,⟨Z3256,(R Z7499 u82 82),Z3256,Z3256⟩⟩,⟨⟨Z614,Z4506,Z614,Z614⟩,⟨(R u32 Z1530 32),Z6285,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u48 Z2359 48),(R Z7126 u89 89),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3455,(R (R (R Z7637 u85 85) u89 89) u116 116),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3759,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z992,Z4935,Z992,Z992⟩,⟨Z1843,Z6778,Z1843,Z1843⟩,⟨(R u118 Z2780 118),(R (R Z7295 u77 77) u85 85),(R u118 Z2780 118),(R u118 Z2780 118)⟩⟩,⟨⟨Z293,Z4046,Z293,Z293⟩,⟨(R u32 Z1215 32),Z5033,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2083,Z6908,Z2083,Z2083⟩,⟨Z3075,(R (R Z7410 u77 77) u82 82),Z3075,Z3075⟩⟩,⟨⟨Z497,Z4310,Z497,Z497⟩,⟨(R Z1410 u89 89),Z5537,(R Z1410 u89 89),(R Z1410 u89 89)⟩,⟨Z2240,Z7049,Z2240,Z2240⟩,⟨Z3319,(R (R Z7521 u82 82) u89 89),Z3319,Z3319⟩⟩,⟨⟨Z692,Z4574,Z692,Z692⟩,⟨Z1572,(R (R Z6391 u82 82) u122 122),Z1572,Z1572⟩,⟨Z2401,Z7172,Z2401,Z2401⟩,⟨Z3519,(R (R Z7674 u85 85) u116 116),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3852,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1040 u116 116),Z4951,(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨(R (R Z1950 u34 34) u54 54),Z6809,(R (R Z1950 u34 34) u54 54),(R (R Z1950 u34 34) u54 54)⟩,⟨Z2833,(R Z7319 u82 82),Z2833,Z2833⟩⟩,⟨⟨Z336,Z4114,Z336,Z336⟩,⟨(R (R Z1275 u9 9) u17 17),Z5195,(R (R Z1275 u9 9) u17 17),(R (R Z1275 u9 9) u17 17)⟩,⟨Z2146,(R Z6945 u77 77),Z2146,Z2146⟩,⟨Z3134,(R (R Z7435 u77 77) u89 89),Z3134,Z3134⟩⟩,⟨⟨(R Z533 u9 9),Z4378,(R Z533 u9 9),(R Z533 u9 9)⟩,⟨(R u96 Z1446 96),Z5669,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u112 Z2275 112),(R (R Z7071 u77 77) u89 89),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3351,(R (R Z7561 u82 82) u122 122),Z3351,Z3351⟩⟩,⟨⟨Z745,Z4638,Z745,Z745⟩,⟨(R u96 Z1604 96),(R (R Z6664 u116 116) u122 122),(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2434 112),(R (R Z7203 u82 82) u85 85),(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3560,(R (R Z7712 u89 89) u116 116),Z3560,Z3560⟩⟩⟩,⟨⟨⟨Z187,Z3872,Z187,Z187⟩,⟨Z1148,Z4979,Z1148,Z1148⟩,⟨Z2010,(R (R Z6833 u89 89) u116 116),Z2010,Z2010⟩,⟨(R u118 Z2882 118),(R Z7346 u89 89),(R u118 Z2882 118),(R u118 Z2882 118)⟩⟩,⟨⟨Z379,Z4182,Z379,Z379⟩,⟨Z1333,Z5272,Z1333,Z1333⟩,⟨Z2200,(R (R Z6976 u85 85) u116 116),Z2200,Z2200⟩,⟨(R Z3207 u122 122),(R (R Z7475 u77 77) u116 116),(R Z3207 u122 122),(R Z3207 u122 122)⟩⟩,⟨⟨Z564,Z4442,Z564,Z564⟩,⟨Z1485,(R Z6046 u82 82),Z1485,Z1485⟩,⟨(R u37 Z2313 37),(R Z7094 u82 82),(R u37 Z2313 37),(R u37 Z2313 37)⟩,⟨Z3428,(R Z7602 u122 122),Z3428,Z3428⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4702,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u96 Z1649 96),Z6731,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2481 112),(R (R Z7232 u85 85) u116 116),(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3619,Z7778,Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3703,(R Z7830 u122 122),(R u65 Z31 65)⟩,⟨(R Z957 u17 17),Z4923,(R Z957 u17 17),(R Z957 u17 17)⟩,⟨Z1798,(R Z6758 u116 116),Z1798,Z1798⟩,⟨(R u50 Z2641 50),Z7277,(R u50 Z2641 50),(R u50 Z2641 50)⟩⟩,⟨⟨Z259,Z3994,Z259,Z259⟩,⟨Z1194,Z5009,Z1194,Z1194⟩,⟨(R u48 Z2050 48),(R Z6890 u89 89),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z3032,Z7394,Z3032,Z3032⟩⟩,⟨⟨Z475,Z4262,Z475,Z475⟩,⟨Z1383,Z5367,Z1383,Z1383⟩,⟨Z2228,(R (R Z7024 u116 116) u122 122),Z2228,Z2228⟩,⟨Z3261,(R (R Z7505 u82 82) u85 85),Z3261,Z3261⟩⟩,⟨⟨Z622,Z4522,Z622,Z622⟩,⟨(R u32 Z1534 32),(R (R Z6307 u77 77) u89 89),(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u48 Z2363 48),Z7143,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3462,(R (R Z7642 u85 85) u89 89),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3763,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z998,Z4939,Z998,Z998⟩,⟨Z1851,(R Z6792 u77 77),Z1851,Z1851⟩,⟨(R u118 (R Z2785 u114 114) 118),(R Z7303 u77 77),(R u118 (R Z2785 u114 114) 118),(R u118 (R Z2785 u114 114) 118)⟩⟩,⟨⟨(R Z298 u66 66),Z4062,(R Z298 u66 66),(R Z298 u66 66)⟩,⟨(R u32 Z1221 32),Z5042,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),(R Z6914 u122 122),(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨(R (R Z3099 u116 116) u122 122),(R (R Z7417 u77 77) u116 116),(R (R Z3099 u116 116) u122 122),(R (R Z3099 u116 116) u122 122)⟩⟩,⟨⟨(R Z506 u66 66),Z4326,(R Z506 u66 66),(R Z506 u66 66)⟩,⟨(R u32 Z1418 32),Z5548,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R u48 Z2247 48),Z7055,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3323,(R (R Z7536 u82 82) u122 122),Z3323,Z3323⟩⟩,⟨⟨Z697,Z4590,Z697,Z697⟩,⟨(R u32 Z1576 32),(R Z6425 u116 116),(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u48 Z2406 48),(R Z7177 u89 89),(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3525,(R (R Z7682 u85 85) u122 122),Z3525,Z3525⟩⟩⟩,⟨⟨⟨Z153,Z3858,Z153,Z153⟩,⟨(R (R Z1067 u17 17) u53 53),Z4960,(R (R Z1067 u17 17) u53 53),(R (R Z1067 u17 17) u53 53)⟩,⟨(R u118 (R u98 Z1967 98) 118),(R Z6815 u122 122),(R u118 (R u98 Z1967 98) 118),(R u118 (R u98 Z1967 98) 118)⟩,⟨Z2837,(R Z7326 u116 116),Z2837,Z2837⟩⟩,⟨⟨Z348,Z4130,Z348,Z348⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z5199,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨Z2166,(R Z6950 u82 82),Z2166,Z2166⟩,⟨Z3145,(R (R (R Z7441 u77 77) u89 89) u122 122),Z3145,Z3145⟩⟩,⟨⟨Z541,Z4394,Z541,Z541⟩,⟨(R u96 Z1456 96),Z5749,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u112 Z2285 112),(R Z7078 u77 77),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3385,(R (R Z7565 u82 82) u122 122),Z3385,Z3385⟩⟩,⟨⟨Z767,Z4654,Z767,Z767⟩,⟨(R u96 Z1608 96),Z6714,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨Z2453,(R (R Z7209 u82 82) u116 116),Z2453,Z2453⟩,⟨Z3572,(R Z7717 u89 89),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3876,(R Z191 u66 66),(R Z191 u66 66)⟩,⟨Z1155,Z4985,Z1155,Z1155⟩,⟨Z2022,(R Z6838 u89 89),Z2022,Z2022⟩,⟨(R u113 Z2936 113),(R Z7351 u89 89),(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨Z389,Z4198,Z389,Z389⟩,⟨(R (R (R Z1357 u82 82) u89 89) u122 122),Z5337,(R (R (R Z1357 u82 82) u89 89) u122 122),(R (R (R Z1357 u82 82) u89 89) u122 122)⟩,⟨Z2205,(R Z6983 u89 89),Z2205,Z2205⟩,⟨Z3233,(R (R Z7483 u77 77) u122 122),Z3233,Z3233⟩⟩,⟨⟨Z588,Z4458,Z588,Z588⟩,⟨Z1490,(R Z6115 u82 82),Z1490,Z1490⟩,⟨Z2333,Z7103,Z2333,Z2333⟩,⟨Z3434,Z7617,Z3434,Z3434⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4718,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u96 Z1654 96),Z6735,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u113 Z2512 113),(R Z7237 u85 85),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3647,(R Z7783 u116 116),Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3710,(R Z7838 u116 116),(R u1 Z38 1)⟩,⟨Z967,Z4927,Z967,Z967⟩,⟨(R Z1814 u97 97),(R Z6764 u77 77),(R Z1814 u97 97),(R Z1814 u97 97)⟩,⟨Z2647,(R Z7287 u122 122),Z2647,Z2647⟩⟩,⟨⟨Z266,Z4010,Z266,Z266⟩,⟨(R Z1198 u85 85),Z5017,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u112 Z2065 112),(R Z6898 u122 122),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z3047,(R (R Z7398 u77 77) u82 82),Z3047,Z3047⟩⟩,⟨⟨Z479,Z4278,Z479,Z479⟩,⟨Z1396,Z5377,Z1396,Z1396⟩,⟨Z2232,(R Z7034 u122 122),Z2232,Z2232⟩,⟨(R u48 (R u32 Z3280 32) 48),(R (R Z7510 u82 82) u85 85),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z634,Z4538,Z634,Z634⟩,⟨(R u96 Z1548 96),(R Z6344 u77 77),(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u112 Z2378 112),Z7157,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3467,(R (R Z7657 u85 85) u122 122),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3823,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1014,Z4943,Z1014,Z1014⟩,⟨(R Z1869 u116 116),(R Z6797 u82 82),(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨Z2797,(R (R Z7308 u82 82) u85 85),Z2797,Z2797⟩⟩,⟨⟨Z309,Z4078,Z309,Z309⟩,⟨(R u96 Z1236 96),Z5057,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R Z2130 u97 97),(R Z6921 u89 89),(R Z2130 u97 97),(R Z2130 u97 97)⟩,⟨(R (R Z3104 u116 116) u122 122),(R Z7422 u77 77),(R (R Z3104 u116 116) u122 122),(R (R Z3104 u116 116) u122 122)⟩⟩,⟨⟨(R Z511 u66 66),Z4342,(R Z511 u66 66),(R Z511 u66 66)⟩,⟨(R u32 Z1425 32),Z5602,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u48 Z2254 48),Z7061,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3327,(R Z7548 u82 82),Z3327,Z3327⟩⟩,⟨⟨(R Z719 u77 77),Z4606,(R Z719 u77 77),(R Z719 u77 77)⟩,⟨(R u32 Z1580 32),(R (R Z6452 u85 85) u89 89),(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2410 48),(R Z7185 u122 122),(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3531,(R (R Z7686 u85 85) u122 122),Z3531,Z3531⟩⟩⟩,⟨⟨⟨Z159,Z3862,Z159,Z159⟩,⟨Z1100,Z4969,Z1100,Z1100⟩,⟨Z1977,(R Z6822 u85 85),Z1977,Z1977⟩,⟨(R Z2861 u54 54),(R (R Z7332 u85 85) u89 89),(R Z2861 u54 54),(R Z2861 u54 54)⟩⟩,⟨⟨Z352,Z4146,Z352,Z352⟩,⟨Z1312,Z5225,Z1312,Z1312⟩,⟨(R u98 Z2177 98),(R (R Z6956 u82 82) u122 122),(R u98 Z2177 98),(R u98 Z2177 98)⟩,⟨Z3155,(R (R Z7455 u77 77) u116 116),Z3155,Z3155⟩⟩,⟨⟨Z550,Z4410,Z550,Z550⟩,⟨Z1466,(R Z5895 u77 77),Z1466,Z1466⟩,⟨Z2295,(R (R Z7083 u82 82) u85 85),Z2295,Z2295⟩,⟨Z3394,(R Z7579 u89 89),Z3394,Z3394⟩⟩,⟨⟨(R Z772 u77 77),Z4670,(R Z772 u77 77),(R Z772 u77 77)⟩,⟨(R u32 Z1638 32),(R Z6719 u85 85),(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u48 Z2471 48),(R Z7214 u82 82),(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3591,(R (R Z7722 u89 89) u116 116),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3880,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1162,Z4992,Z1162,Z1162⟩,⟨(R Z2027 u101 101),(R Z6863 u116 116),(R Z2027 u101 101),(R Z2027 u101 101)⟩,⟨Z2962,(R Z7367 u122 122),Z2962,Z2962⟩⟩,⟨⟨Z403,Z4214,Z403,Z403⟩,⟨Z1368,Z5345,Z1368,Z1368⟩,⟨Z2209,(R (R Z6989 u89 89) u122 122),Z2209,Z2209⟩,⟨Z3248,(R Z7488 u77 77),Z3248,Z3248⟩⟩,⟨⟨Z594,Z4474,Z594,Z594⟩,⟨(R (R Z1516 u77 77) u85 85),(R Z6177 u82 82),(R (R Z1516 u77 77) u85 85),(R (R Z1516 u77 77) u85 85)⟩,⟨(R (R Z2345 u77 77) u101 101),(R (R Z7112 u85 85) u116 116),(R (R Z2345 u77 77) u101 101),(R (R Z2345 u77 77) u101 101)⟩,⟨Z3443,(R Z7622 u116 116),Z3443,Z3443⟩⟩,⟨⟨Z897,Z4818,Z897,Z897⟩,⟨(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114),(R Z6742 u116 116),(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114)⟩,⟨(R u113 Z2519 113),(R Z7244 u89 89),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3663,(R Z7791 u122 122),Z3663,Z3663⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3672,(R Z7819 u116 116),(R u1 Z8 1)⟩,⟨(R u50 Z902 50),Z4908,(R u50 Z902 50),(R u50 Z902 50)⟩,⟨Z1783,(R Z6749 u77 77),Z1783,Z1783⟩,⟨(R u113 Z2612 113),(R Z7259 u116 116),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u1 Z211 1),Z3885,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1174,Z4999,Z1174,Z1174⟩,⟨(R u48 Z2038 48),(R (R Z6871 u116 116) u122 122),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z3005,Z7382,Z3005,Z3005⟩⟩,⟨⟨(R u65 Z447 65),Z4234,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1373,Z5356,Z1373,Z1373⟩,⟨Z2218,(R Z7006 u122 122),Z2218,Z2218⟩,⟨Z3253,(R (R Z7495 u82 82) u116 116),Z3253,Z3253⟩⟩,⟨⟨Z606,Z4494,Z606,Z606⟩,⟨(R u32 Z1521 32),(R Z6237 u82 82),(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u48 Z2350 48),(R (R Z7122 u89 89) u116 116),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3451,(R Z7631 u122 122),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3724,(R Z7850 u122 122),(R u1 Z89 1)⟩,⟨Z989,Z4932,Z989,Z989⟩,⟨Z1827,(R Z6773 u116 116),Z1827,Z1827⟩,⟨(R u118 Z2774 118),Z7292,(R u118 Z2774 118),(R u118 Z2774 118)⟩⟩,⟨⟨Z287,Z4030,Z287,Z287⟩,⟨(R u32 Z1209 32),Z5029,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u112 Z2074 112),Z6904,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z3052,(R (R (R Z7405 u77 77) u82 82) u116 116),Z3052,Z3052⟩⟩,⟨⟨Z491,Z4298,Z491,Z491⟩,⟨(R Z1407 u89 89),Z5403,(R Z1407 u89 89),(R Z1407 u89 89)⟩,⟨Z2237,(R Z7042 u89 89),Z2237,Z2237⟩,⟨(R u112 (R u96 Z3309 96) 112),(R (R Z7518 u82 82) u89 89),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨(R Z644 u9 9),Z4562,(R Z644 u9 9),(R Z644 u9 9)⟩,⟨(R u96 Z1559 96),(R (R Z6380 u82 82) u116 116),(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u112 Z2389 112),(R Z7167 u122 122),(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3505,(R (R Z7670 u85 85) u122 122),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3830,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R (R Z1037 u82 82) u116 116),Z4948,(R (R Z1037 u82 82) u116 116),(R (R Z1037 u82 82) u116 116)⟩,⟨(R (R u37 (R Z1896 u33 33) 37) u53 53),(R Z6804 u82 82),(R (R u37 (R Z1896 u33 33) 37) u53 53),(R (R u37 (R Z1896 u33 33) 37) u53 53)⟩,⟨Z2822,(R Z7316 u82 82),Z2822,Z2822⟩⟩,⟨⟨Z328,Z4102,Z328,Z328⟩,⟨(R u96 Z1245 96),Z5143,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2136,(R Z6937 u77 77),Z2136,Z2136⟩,⟨Z3121,(R (R Z7430 u77 77) u85 85),Z3121,Z3121⟩⟩,⟨⟨Z522,Z4366,Z522,Z522⟩,⟨(R u96 Z1440 96),Z5653,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u112 Z2269 112),(R (R Z7068 u77 77) u82 82),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3337,(R (R (R Z7554 u82 82) u116 116) u122 122),Z3337,Z3337⟩⟩,⟨⟨Z735,Z4626,Z735,Z735⟩,⟨(R u96 Z1601 96),(R Z6525 u89 89),(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2431 112),(R (R Z7199 u77 77) u122 122),(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3555,(R (R Z7702 u89 89) u122 122),Z3555,Z3555⟩⟩⟩,⟨⟨⟨Z184,Z3869,Z184,Z184⟩,⟨(R u118 Z1137 118),Z4976,(R u118 Z1137 118),(R u118 Z1137 118)⟩,⟨Z1996,(R Z6828 u85 85),Z1996,Z1996⟩,⟨(R u118 Z2869 118),(R Z7341 u85 85),(R u118 Z2869 118),(R u118 Z2869 118)⟩⟩,⟨⟨Z375,Z4166,Z375,Z375⟩,⟨Z1317,Z5268,Z1317,Z1317⟩,⟨Z2197,(R (R Z6971 u85 85) u89 89),Z2197,Z2197⟩,⟨(R Z3184 u54 54),(R (R Z7471 u77 77) u122 122),(R Z3184 u54 54),(R Z3184 u54 54)⟩⟩,⟨⟨Z561,Z4430,Z561,Z561⟩,⟨Z1481,(R Z6042 u77 77),Z1481,Z1481⟩,⟨(R u37 Z2306 37),(R Z7091 u82 82),(R u37 Z2306 37),(R u37 Z2306 37)⟩,⟨Z3418,(R Z7586 u89 89),Z3418,Z3418⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4690,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1646 96),(R Z6728 u122 122),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2476 112),(R (R Z7227 u85 85) u89 89),(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3616,(R (R Z7731 u89 89) u122 122),Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3684,(R Z7827 u122 122),(R u65 Z26 65)⟩,⟨Z941,Z4913,Z941,Z941⟩,⟨(R (R Z1791 u33 33) u51 51),(R Z6753 u89 89),(R (R Z1791 u33 33) u51 51),(R (R Z1791 u33 33) u51 51)⟩,⟨(R u113 Z2616 113),Z7274,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R (R (R Z244 u77 77) u85 85) u101 101),Z3982,(R (R (R Z244 u77 77) u85 85) u101 101),(R (R (R Z244 u77 77) u85 85) u101 101)⟩,⟨Z1191,Z5004,Z1191,Z1191⟩,⟨(R u48 Z2045 48),(R Z6882 u122 122),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R (R Z3023 u51 51) u57 57),(R Z7387 u116 116),(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨Z472,Z4250,Z472,Z472⟩,⟨Z1377,Z5363,Z1377,Z1377⟩,⟨Z2225,(R Z7019 u122 122),Z2225,Z2225⟩,⟨Z3258,(R Z7500 u82 82),Z3258,Z3258⟩⟩,⟨⟨Z616,Z4510,Z616,Z616⟩,⟨(R u32 Z1531 32),(R (R Z6294 u77 77) u82 82),(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u48 Z2360 48),Z7138,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3456,(R (R Z7639 u85 85) u89 89),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3760,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z993,Z4936,Z993,Z993⟩,⟨(R u98 Z1845 98),(R Z6780 u77 77),(R u98 Z1845 98),(R u98 Z1845 98)⟩,⟨(R u118 (R Z2781 u114 114) 118),(R (R Z7296 u77 77) u89 89),(R u118 (R Z2781 u114 114) 118),(R u118 (R Z2781 u114 114) 118)⟩⟩,⟨⟨(R Z294 u66 66),Z4050,(R Z294 u66 66),(R Z294 u66 66)⟩,⟨(R u32 Z1216 32),Z5034,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2084,Z6910,Z2084,Z2084⟩,⟨Z3077,(R (R Z7412 u77 77) u89 89),Z3077,Z3077⟩⟩,⟨⟨Z498,Z4314,Z498,Z498⟩,⟨(R Z1412 u89 89),Z5544,(R Z1412 u89 89),(R Z1412 u89 89)⟩,⟨Z2241,(R Z7050 u122 122),Z2241,Z2241⟩,⟨Z3320,(R Z7532 u82 82),Z3320,Z3320⟩⟩,⟨⟨Z693,Z4578,Z693,Z693⟩,⟨(R u32 Z1573 32),(R (R Z6392 u82 82) u122 122),(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u48 Z2402 48),(R Z7174 u82 82),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3521,(R (R (R Z7675 u85 85) u116 116) u122 122),Z3521,Z3521⟩⟩⟩,⟨⟨⟨Z139,Z3854,Z139,Z139⟩,⟨(R (R Z1041 u82 82) u116 116),Z4952,(R (R Z1041 u82 82) u116 116),(R (R Z1041 u82 82) u116 116)⟩,⟨(R u118 (R u98 Z1962 98) 118),Z6811,(R u118 (R u98 Z1962 98) 118),(R u118 (R u98 Z1962 98) 118)⟩,⟨Z2834,(R Z7321 u89 89),Z2834,Z2834⟩⟩,⟨⟨Z341,Z4118,Z341,Z341⟩,⟨(R (R Z1276 u17 17) u57 57),Z5196,(R (R Z1276 u17 17) u57 57),(R (R Z1276 u17 17) u57 57)⟩,⟨(R Z2158 u34 34),(R Z6946 u82 82),(R Z2158 u34 34),(R Z2158 u34 34)⟩,⟨Z3135,(R (R Z7437 u77 77) u89 89),Z3135,Z3135⟩⟩,⟨⟨(R Z534 u9 9),Z4382,(R Z534 u9 9),(R Z534 u9 9)⟩,⟨(R u96 Z1450 96),Z5711,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u112 Z2279 112),(R Z7073 u77 77),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3352,(R Z7562 u82 82),Z3352,Z3352⟩⟩,⟨⟨Z747,Z4642,Z747,Z747⟩,⟨(R u96 Z1605 96),(R Z6665 u116 116),(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2435 112),(R (R Z7204 u82 82) u89 89),(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3561,(R Z7714 u89 89),Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R Z188 u66 66),Z3873,(R Z188 u66 66),(R Z188 u66 66)⟩,⟨Z1149,Z4980,Z1149,Z1149⟩,⟨Z2013,(R Z6835 u89 89),Z2013,Z2013⟩,⟨(R Z2891 u116 116),(R (R Z7347 u89 89) u116 116),(R Z2891 u116 116),(R Z2891 u116 116)⟩⟩,⟨⟨Z380,Z4186,Z380,Z380⟩,⟨(R (R Z1354 u82 82) u89 89),Z5274,(R (R Z1354 u82 82) u89 89),(R (R Z1354 u82 82) u89 89)⟩,⟨Z2202,(R (R Z6979 u85 85) u122 122),Z2202,Z2202⟩,⟨Z3211,(R (R (R Z7476 u77 77) u116 116) u122 122),Z3211,Z3211⟩⟩,⟨⟨Z565,Z4446,Z565,Z565⟩,⟨Z1486,(R Z6047 u82 82),Z1486,Z1486⟩,⟨Z2314,(R Z7096 u89 89),Z2314,Z2314⟩,⟨Z3430,Z7603,Z3430,Z3430⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4706,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u96 Z1650 96),Z6732,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2482 112),(R Z7234 u85 85),(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3620,(R Z7779 u122 122),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z3704,(R Z7831 u122 122),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,⟨(R (R Z959 u17 17) u51 51),Z4924,(R (R Z959 u17 17) u51 51),(R (R Z959 u17 17) u51 51)⟩,⟨Z1800,Z6760,Z1800,Z1800⟩,⟨(R u50 Z2643 50),(R Z7279 u116 116),(R u50 Z2643 50),(R u50 Z2643 50)⟩⟩,⟨⟨Z261,Z3998,Z261,Z261⟩,⟨(R Z1195 u85 85),Z5010,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u112 Z2058 112),Z6892,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z3035,(R Z7395 u122 122),Z3035,Z3035⟩⟩,⟨⟨Z476,Z4266,Z476,Z476⟩,⟨Z1385,Z5368,Z1385,Z1385⟩,⟨Z2229,(R Z7025 u116 116),Z2229,Z2229⟩,⟨Z3262,(R (R (R Z7506 u82 82) u85 85) u116 116),Z3262,Z3262⟩⟩,⟨⟨Z628,Z4526,Z628,Z628⟩,⟨(R u32 Z1535 32),(R Z6315 u77 77),(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2364 48),(R Z7152 u116 116),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3463,(R Z7653 u85 85),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3764,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z999,Z4940,Z999,Z999⟩,⟨Z1853,(R Z6793 u82 82),Z1853,Z1853⟩,⟨Z2787,(R Z7305 u77 77),Z2787,Z2787⟩⟩,⟨⟨(R Z299 u66 66),Z4066,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨(R u96 Z1229 96),Z5044,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2110,Z6916,Z2110,Z2110⟩,⟨(R (R Z3100 u116 116) u122 122),(R Z7419 u77 77),(R (R Z3100 u116 116) u122 122),(R (R Z3100 u116 116) u122 122)⟩⟩,⟨⟨(R Z507 u66 66),Z4330,(R Z507 u66 66),(R Z507 u66 66)⟩,⟨(R u32 Z1419 32),Z5572,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u48 Z2248 48),(R Z7056 u85 85),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3324,(R Z7537 u82 82),Z3324,Z3324⟩⟩,⟨⟨Z715,Z4594,Z715,Z715⟩,⟨(R u32 Z1577 32),Z6433,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u48 Z2407 48),Z7179,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3527,(R Z7683 u85 85),Z3527,Z3527⟩⟩⟩,⟨⟨⟨Z154,Z3859,Z154,Z154⟩,⟨(R (R Z1068 u17 17) u53 53),Z4966,(R (R Z1068 u17 17) u53 53),(R (R Z1068 u17 17) u53 53)⟩,⟨(R u98 Z1968 98),Z6816,(R u98 Z1968 98),(R u98 Z1968 98)⟩,⟨Z2838,Z7328,Z2838,Z2838⟩⟩,⟨⟨Z349,Z4134,Z349,Z349⟩,⟨Z1307,Z5201,Z1307,Z1307⟩,⟨(R u98 Z2167 98),(R Z6952 u82 82),(R u98 Z2167 98),(R u98 Z2167 98)⟩,⟨Z3147,(R (R Z7442 u77 77) u89 89),Z3147,Z3147⟩⟩,⟨⟨Z544,Z4398,Z544,Z544⟩,⟨(R u96 Z1457 96),Z5771,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u112 Z2286 112),(R Z7080 u77 77),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3388,(R Z7566 u82 82),Z3388,Z3388⟩⟩,⟨⟨Z768,Z4658,Z768,Z768⟩,⟨(R u32 Z1629 32),Z6715,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2457 48),(R Z7211 u82 82),(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3574,(R (R Z7719 u89 89) u116 116),Z3574,Z3574⟩⟩⟩,⟨⟨⟨Z194,Z3877,Z194,Z194⟩,⟨Z1159,Z4986,Z1159,Z1159⟩,⟨Z2023,Z6849,Z2023,Z2023⟩,⟨(R (R Z2942 u89 89) u122 122),(R Z7352 u89 89),(R (R Z2942 u89 89) u122 122),(R (R Z2942 u89 89) u122 122)⟩⟩,⟨⟨Z392,Z4202,Z392,Z392⟩,⟨(R (R (R Z1358 u82 82) u89 89) u122 122),Z5340,(R (R (R Z1358 u82 82) u89 89) u122 122),(R (R (R Z1358 u82 82) u89 89) u122 122)⟩,⟨Z2206,(R Z6985 u89 89),Z2206,Z2206⟩,⟨Z3234,(R Z7484 u77 77),Z3234,Z3234⟩⟩,⟨⟨Z590,Z4462,Z590,Z590⟩,⟨(R (R (R Z1513 u77 77) u85 85) u89 89),Z6153,(R (R (R Z1513 u77 77) u85 85) u89 89),(R (R (R Z1513 u77 77) u85 85) u89 89)⟩,⟨(R Z2342 u101 101),(R Z7104 u122 122),(R Z2342 u101 101),(R Z2342 u101 101)⟩,⟨Z3436,(R Z7619 u116 116),Z3436,Z3436⟩⟩,⟨⟨Z894,Z4722,Z894,Z894⟩,⟨(R u96 Z1658 96),(R Z6736 u85 85),(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u113 Z2514 113),(R Z7239 u89 89),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3649,(R (R Z7784 u116 116) u122 122),Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3713,(R (R Z7840 u116 116) u122 122),(R u1 Z40 1)⟩,⟨Z969,Z4928,Z969,Z969⟩,⟨(R Z1815 u97 97),(R Z6765 u82 82),(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨Z2648,Z7288,Z2648,Z2648⟩⟩,⟨⟨Z267,Z4014,Z267,Z267⟩,⟨(R Z1200 u85 85),Z5018,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u112 Z2067 112),Z6899,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z3048,(R (R (R Z7399 u77 77) u82 82) u85 85),Z3048,Z3048⟩⟩,⟨⟨(R Z483 u9 9),Z4282,(R Z483 u9 9),(R Z483 u9 9)⟩,⟨Z1403,Z5379,Z1403,Z1403⟩,⟨Z2233,Z7036,Z2233,Z2233⟩,⟨(R u48 (R u32 Z3283 32) 48),(R (R Z7511 u82 82) u85 85),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z638,Z4542,Z638,Z638⟩,⟨(R u96 Z1549 96),(R Z6345 u77 77),(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u112 Z2385 112),(R Z7159 u116 116),(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3495,(R Z7658 u85 85),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3824,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1015,Z4944,Z1015,Z1015⟩,⟨(R u37 Z1873 37),(R Z6799 u82 82),(R u37 Z1873 37),(R u37 Z1873 37)⟩,⟨Z2807,(R (R Z7309 u82 82) u89 89),Z2807,Z2807⟩⟩,⟨⟨Z310,Z4082,Z310,Z310⟩,⟨(R u96 Z1238 96),Z5063,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R Z2131 u97 97),Z6930,(R Z2131 u97 97),(R Z2131 u97 97)⟩,⟨Z3105,(R (R (R Z7423 u77 77) u85 85) u89 89),Z3105,Z3105⟩⟩,⟨⟨Z512,Z4346,Z512,Z512⟩,⟨(R u32 Z1426 32),Z5603,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u48 Z2255 48),(R Z7062 u116 116),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3328,(R (R Z7549 u82 82) u122 122),Z3328,Z3328⟩⟩,⟨⟨(R Z720 u77 77),Z4610,(R Z720 u77 77),(R Z720 u77 77)⟩,⟨(R u32 Z1581 32),(R (R Z6469 u85 85) u116 116),(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u48 Z2411 48),Z7186,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3533,(R Z7687 u85 85),Z3533,Z3533⟩⟩⟩,⟨⟨⟨Z160,Z3863,Z160,Z160⟩,⟨Z1101,Z4971,Z1101,Z1101⟩,⟨(R u37 Z1988 37),(R (R Z6823 u85 85) u116 116),(R u37 Z1988 37),(R u37 Z1988 37)⟩,⟨(R Z2862 u54 54),(R Z7334 u85 85),(R Z2862 u54 54),(R Z2862 u54 54)⟩⟩,⟨⟨Z353,Z4150,Z353,Z353⟩,⟨Z1313,Z5236,Z1313,Z1313⟩,⟨(R u98 Z2180 98),(R Z6957 u82 82),(R u98 Z2180 98),(R u98 Z2180 98)⟩,⟨Z3156,(R Z7459 u77 77),Z3156,Z3156⟩⟩,⟨⟨Z554,Z4414,Z554,Z554⟩,⟨Z1471,Z5955,Z1471,Z1471⟩,⟨(R u37 Z2300 37),(R (R Z7084 u82 82) u89 89),(R u37 Z2300 37),(R u37 Z2300 37)⟩,⟨Z3395,(R Z7581 u89 89),Z3395,Z3395⟩⟩,⟨⟨(R Z773 u77 77),Z4674,(R Z773 u77 77),(R Z773 u77 77)⟩,⟨(R u32 Z1642 32),(R Z6720 u89 89),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2472 112),(R Z7215 u85 85),(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3595,(R (R Z7727 u89 89) u122 122),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z3881,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨Z1163,Z4994,Z1163,Z1163⟩,⟨(R Z2029 u101 101),Z6865,(R Z2029 u101 101),(R Z2029 u101 101)⟩,⟨(R u50 Z2964 50),Z7368,(R u50 Z2964 50),(R u50 Z2964 50)⟩⟩,⟨⟨Z404,Z4218,Z404,Z404⟩,⟨Z1369,Z5346,Z1369,Z1369⟩,⟨Z2211,(R Z6990 u89 89),Z2211,Z2211⟩,⟨Z3249,(R (R Z7489 u82 82) u85 85),Z3249,Z3249⟩⟩,⟨⟨Z595,Z4478,Z595,Z595⟩,⟨(R (R (R Z1517 u77 77) u85 85) u89 89),(R Z6178 u82 82),(R (R (R Z1517 u77 77) u85 85) u89 89),(R (R (R Z1517 u77 77) u85 85) u89 89)⟩,⟨(R (R Z2346 u77 77) u101 101),(R Z7114 u85 85),(R (R Z2346 u77 77) u101 101),(R (R Z2346 u77 77) u101 101)⟩,⟨Z3445,(R Z7627 u122 122),Z3445,Z3445⟩⟩,⟨⟨(R u50 Z898 50),Z4854,(R u50 Z898 50),(R u50 Z898 50)⟩,⟨(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114),(R Z6745 u122 122),(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114)⟩,⟨(R (R u113 (R Z2521 u97 97) 113) u114 114),(R (R Z7245 u89 89) u122 122),(R (R u113 (R Z2521 u97 97) 113) u114 114),(R (R u113 (R Z2521 u97 97) 113) u114 114)⟩,⟨Z3665,Z7792,Z3665,Z3665⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),Z3675,(R (R Z7820 u116 116) u122 122),(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33)⟩,⟨(R u50 Z903 50),Z4909,(R u50 Z903 50),(R u50 Z903 50)⟩,⟨(R (R Z1786 u33 33) u51 51),(R Z6750 u82 82),(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨(R u113 Z2613 113),(R Z7262 u122 122),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),Z3886,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨Z1180,Z5000,Z1180,Z1180⟩,⟨(R u48 Z2039 48),(R Z6872 u116 116),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z3006,(R Z7384 u116 116),Z3006,Z3006⟩⟩,⟨⟨(R (R Z455 u77 77) u89 89),Z4238,(R (R Z455 u77 77) u89 89),(R (R Z455 u77 77) u89 89)⟩,⟨Z1374,Z5357,Z1374,Z1374⟩,⟨Z2219,Z7008,Z2219,Z2219⟩,⟨Z3254,(R Z7497 u82 82),Z3254,Z3254⟩⟩,⟨⟨Z612,Z4498,Z612,Z612⟩,⟨(R u32 Z1522 32),Z6243,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u48 Z2351 48),(R Z7124 u89 89),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3452,(R (R Z7634 u85 85) u89 89),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3756,Z7851,(R u1 Z90 1)⟩,⟨Z990,Z4933,Z990,Z990⟩,⟨Z1828,(R Z6776 u122 122),Z1828,Z1828⟩,⟨(R u118 Z2775 118),(R (R Z7293 u77 77) u82 82),(R u118 Z2775 118),(R u118 Z2775 118)⟩⟩,⟨⟨Z288,Z4034,Z288,Z288⟩,⟨(R u32 Z1210 32),Z5030,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u112 Z2076 112),(R Z6905 u85 85),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z3054,(R (R (R Z7408 u77 77) u82 82) u122 122),Z3054,Z3054⟩⟩,⟨⟨Z492,Z4302,Z492,Z492⟩,⟨(R Z1408 u89 89),Z5405,(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨Z2238,Z7044,Z2238,Z2238⟩,⟨(R u112 (R u96 Z3310 96) 112),(R (R (R Z7519 u82 82) u89 89) u122 122),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨Z671,Z4566,Z671,Z671⟩,⟨(R u96 Z1560 96),(R (R Z6389 u82 82) u122 122),(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u112 Z2390 112),Z7168,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3506,(R Z7671 u85 85),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3831,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R (R Z1038 u82 82) u116 116),Z4949,(R (R Z1038 u82 82) u116 116),(R (R Z1038 u82 82) u116 116)⟩,⟨(R (R u37 (R Z1897 u33 33) 37) u53 53),(R Z6805 u82 82),(R (R u37 (R Z1897 u33 33) 37) u53 53),(R (R u37 (R Z1897 u33 33) 37) u53 53)⟩,⟨Z2823,(R (R Z7317 u82 82) u122 122),Z2823,Z2823⟩⟩,⟨⟨Z334,Z4106,Z334,Z334⟩,⟨(R u96 Z1247 96),Z5193,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2140,(R Z6939 u77 77),Z2140,Z2140⟩,⟨(R (R Z3130 u53 53) u57 57),(R (R (R Z7431 u77 77) u85 85) u122 122),(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩⟩,⟨⟨Z529,Z4370,Z529,Z529⟩,⟨(R u96 Z1444 96),Z5660,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u112 Z2273 112),(R Z7069 u77 77),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3339,(R (R Z7555 u82 82) u116 116),Z3339,Z3339⟩⟩,⟨⟨Z741,Z4630,Z741,Z741⟩,⟨(R u96 Z1602 96),(R Z6529 u89 89),(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2432 112),(R Z7201 u77 77),(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3557,(R Z7703 u89 89),Z3557,Z3557⟩⟩⟩,⟨⟨⟨Z185,Z3870,Z185,Z185⟩,⟨(R u118 Z1141 118),Z4977,(R u118 Z1141 118),(R u118 Z1141 118)⟩,⟨Z2002,(R Z6830 u89 89),Z2002,Z2002⟩,⟨(R u118 Z2870 118),(R Z7342 u85 85),(R u118 Z2870 118),(R u118 Z2870 118)⟩⟩,⟨⟨Z377,Z4170,Z377,Z377⟩,⟨Z1327,Z5270,Z1327,Z1327⟩,⟨Z2198,(R Z6973 u85 85),Z2198,Z2198⟩,⟨(R u118 Z3192 118),(R Z7472 u77 77),(R u118 Z3192 118),(R u118 Z3192 118)⟩⟩,⟨⟨Z562,Z4434,Z562,Z562⟩,⟨Z1483,(R Z6043 u77 77),Z1483,Z1483⟩,⟨(R u37 Z2310 37),(R (R Z7092 u82 82) u122 122),(R u37 Z2310 37),(R u37 Z2310 37)⟩,⟨Z3424,Z7598,Z3424,Z3424⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4694,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u96 Z1647 96),Z6729,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2477 112),(R Z7229 u85 85),(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3617,(R Z7732 u89 89),Z3617,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3699,Z7828,(R u65 Z28 65)⟩,⟨Z944,Z4921,Z944,Z944⟩,⟨Z1796,Z6755,Z1796,Z1796⟩,⟨(R u113 Z2617 113),(R Z7275 u122 122),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z247,Z3986,Z247,Z247⟩,⟨Z1192,Z5006,Z1192,Z1192⟩,⟨(R u48 Z2047 48),(R Z6887 u82 82),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R (R Z3025 u51 51) u57 57),(R Z7392 u122 122),(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨Z473,Z4254,Z473,Z473⟩,⟨Z1379,Z5365,Z1379,Z1379⟩,⟨Z2226,Z7020,Z2226,Z2226⟩,⟨Z3259,(R (R (R Z7501 u82 82) u85 85) u89 89),Z3259,Z3259⟩⟩,⟨⟨Z617,Z4514,Z617,Z617⟩,⟨(R u32 Z1532 32),(R (R Z6295 u77 77) u82 82),(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u48 Z2361 48),(R Z7139 u116 116),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3458,(R (R (R Z7640 u85 85) u89 89) u122 122),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3761,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z995,Z4937,Z995,Z995⟩,⟨(R u98 Z1846 98),(R (R Z6782 u77 77) u89 89),(R u98 Z1846 98),(R u98 Z1846 98)⟩,⟨(R u118 (R Z2782 u114 114) 118),(R Z7298 u77 77),(R u118 (R Z2782 u114 114) 118),(R u118 (R Z2782 u114 114) 118)⟩⟩,⟨⟨(R Z295 u66 66),Z4054,(R Z295 u66 66),(R Z295 u66 66)⟩,⟨(R u32 Z1218 32),Z5035,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),(R Z6911 u116 116),(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨Z3078,(R Z7414 u77 77),Z3078,Z3078⟩⟩,⟨⟨Z501,Z4318,Z501,Z501⟩,⟨Z1413,Z5545,Z1413,Z1413⟩,⟨Z2242,(R Z7053 u77 77),Z2242,Z2242⟩,⟨Z3321,(R (R Z7533 u82 82) u116 116),Z3321,Z3321⟩⟩,⟨⟨Z694,Z4582,Z694,Z694⟩,⟨(R u32 Z1574 32),(R Z6393 u82 82),(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u48 Z2404 48),Z7175,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3522,(R (R Z7676 u85 85) u116 116),Z3522,Z3522⟩⟩⟩,⟨⟨⟨Z141,Z3855,Z141,Z141⟩,⟨Z1044,Z4956,Z1044,Z1044⟩,⟨(R u98 Z1963 98),(R Z6812 u116 116),(R u98 Z1963 98),(R u98 Z1963 98)⟩,⟨Z2835,Z7323,Z2835,Z2835⟩⟩,⟨⟨Z346,Z4122,Z346,Z346⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z5197,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨(R Z2162 u34 34),(R (R Z6947 u82 82) u85 85),(R Z2162 u34 34),(R Z2162 u34 34)⟩,⟨Z3138,(R (R (R Z7438 u77 77) u89 89) u116 116),Z3138,Z3138⟩⟩,⟨⟨(R Z536 u9 9),Z4386,(R Z536 u9 9),(R Z536 u9 9)⟩,⟨(R u96 Z1451 96),Z5727,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u112 Z2280 112),(R Z7075 u77 77),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3359,(R Z7563 u82 82),Z3359,Z3359⟩⟩,⟨⟨Z748,Z4646,Z748,Z748⟩,⟨(R u96 Z1606 96),(R Z6667 u116 116),(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2436 112),(R Z7206 u82 82),(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3564,(R (R Z7715 u89 89) u122 122),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R Z189 u66 66),Z3874,(R Z189 u66 66),(R Z189 u66 66)⟩,⟨Z1151,Z4981,Z1151,Z1151⟩,⟨Z2020,(R (R Z6836 u89 89) u122 122),Z2020,Z2020⟩,⟨(R u113 Z2930 113),(R Z7349 u89 89),(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨Z383,Z4190,Z383,Z383⟩,⟨(R (R (R Z1355 u82 82) u89 89) u122 122),Z5275,(R (R (R Z1355 u82 82) u89 89) u122 122),(R (R (R Z1355 u82 82) u89 89) u122 122)⟩,⟨Z2203,(R Z6980 u85 85),Z2203,Z2203⟩,⟨Z3222,(R (R Z7477 u77 77) u116 116),Z3222,Z3222⟩⟩,⟨⟨Z567,Z4450,Z567,Z567⟩,⟨Z1488,(R Z6048 u82 82),Z1488,Z1488⟩,⟨(R u37 Z2315 37),Z7098,(R u37 Z2315 37),(R u37 Z2315 37)⟩,⟨Z3432,(R Z7612 u116 116),Z3432,Z3432⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4710,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u96 Z1652 96),(R Z6733 u77 77),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2487 112),(R (R Z7235 u85 85) u122 122),(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3644,Z7780,Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3706,Z7832,(R u1 Z36 1)⟩,⟨(R (R Z960 u17 17) u51 51),Z4925,(R (R Z960 u17 17) u51 51),(R (R Z960 u17 17) u51 51)⟩,⟨(R Z1812 u97 97),(R Z6761 u122 122),(R Z1812 u97 97),(R Z1812 u97 97)⟩,⟨Z2645,(R (R Z7280 u116 116) u122 122),Z2645,Z2645⟩⟩,⟨⟨Z262,Z4002,Z262,Z262⟩,⟨(R Z1196 u85 85),Z5011,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u112 Z2061 112),(R Z6895 u116 116),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z3044,(R Z7396 u122 122),Z3044,Z3044⟩⟩,⟨⟨Z477,Z4270,Z477,Z477⟩,⟨Z1394,Z5375,Z1394,Z1394⟩,⟨Z2230,(R Z7026 u116 116),Z2230,Z2230⟩,⟨Z3264,(R (R Z7508 u82 82) u85 85),Z3264,Z3264⟩⟩,⟨⟨Z632,Z4530,Z632,Z632⟩,⟨(R u96 Z1546 96),(R Z6322 u77 77),(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u112 Z2375 112),Z7154,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3464,(R (R Z7654 u85 85) u116 116),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3820,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1005,Z4941,Z1005,Z1005⟩,⟨(R u98 Z1857 98),(R (R Z6794 u82 82) u85 85),(R u98 Z1857 98),(R u98 Z1857 98)⟩,⟨Z2795,(R Z7306 u77 77),Z2795,Z2795⟩⟩,⟨⟨Z300,Z4070,Z300,Z300⟩,⟨(R u96 Z1232 96),Z5046,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2113,(R Z6918 u82 82),Z2113,Z2113⟩,⟨(R Z3101 u122 122),(R (R Z7420 u77 77) u122 122),(R Z3101 u122 122),(R Z3101 u122 122)⟩⟩,⟨⟨(R Z509 u66 66),Z4334,(R Z509 u66 66),(R Z509 u66 66)⟩,⟨(R u32 Z1420 32),Z5587,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u48 Z2249 48),(R Z7057 u89 89),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3325,(R Z7538 u82 82),Z3325,Z3325⟩⟩,⟨⟨Z716,Z4598,Z716,Z716⟩,⟨(R u32 Z1578 32),(R (R Z6450 u85 85) u89 89),(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2408 48),(R Z7182 u116 116),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3528,(R Z7684 u85 85),Z3528,Z3528⟩⟩⟩,⟨⟨⟨Z155,Z3860,Z155,Z155⟩,⟨Z1095,Z4967,Z1095,Z1095⟩,⟨(R u118 (R u98 Z1969 98) 118),Z6817,(R u118 (R u98 Z1969 98) 118),(R u118 (R u98 Z1969 98) 118)⟩,⟨Z2839,(R Z7329 u122 122),Z2839,Z2839⟩⟩,⟨⟨Z350,Z4138,Z350,Z350⟩,⟨Z1309,Z5205,Z1309,Z1309⟩,⟨Z2169,(R (R Z6953 u82 82) u116 116),Z2169,Z2169⟩,⟨Z3152,(R (R Z7443 u77 77) u89 89),Z3152,Z3152⟩⟩,⟨⟨Z545,Z4402,Z545,Z545⟩,⟨(R u96 Z1458 96),Z5776,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u112 Z2287 112),(R Z7081 u77 77),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3392,(R Z7569 u85 85),Z3392,Z3392⟩⟩,⟨⟨Z769,Z4662,Z769,Z769⟩,⟨(R u32 Z1634 32),(R Z6717 u82 82),(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨(R u48 Z2461 48),(R (R Z7212 u82 82) u122 122),(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3578,(R (R (R Z7720 u89 89) u116 116) u122 122),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3878,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1160,Z4988,Z1160,Z1160⟩,⟨(R Z2025 u101 101),(R Z6850 u116 116),(R Z2025 u101 101),(R Z2025 u101 101)⟩,⟨Z2958,Z7363,Z2958,Z2958⟩⟩,⟨⟨Z398,Z4206,Z398,Z398⟩,⟨Z1360,Z5342,Z1360,Z1360⟩,⟨Z2207,(R (R Z6986 u89 89) u116 116),Z2207,Z2207⟩,⟨Z3235,(R Z7485 u77 77),Z3235,Z3235⟩⟩,⟨⟨Z591,Z4466,Z591,Z591⟩,⟨(R (R Z1514 u85 85) u89 89),(R Z6174 u77 77),(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨(R (R Z2343 u77 77) u101 101),Z7106,(R (R Z2343 u77 77) u101 101),(R (R Z2343 u77 77) u101 101)⟩,⟨Z3437,(R (R Z7620 u116 116) u122 122),Z3437,Z3437⟩⟩,⟨⟨Z895,Z4726,Z895,Z895⟩,⟨(R u98 Z1749 98),(R Z6737 u89 89),(R u98 Z1749 98),(R u98 Z1749 98)⟩,⟨(R u113 Z2515 113),(R Z7241 u89 89),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3651,(R Z7785 u116 116),Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3716,(R (R Z7841 u116 116) u122 122),(R u1 Z41 1)⟩,⟨Z985,Z4929,Z985,Z985⟩,⟨(R Z1817 u97 97),Z6766,(R Z1817 u97 97),(R Z1817 u97 97)⟩,⟨(R u118 (R u113 Z2708 113) 118),Z7289,(R u118 (R u113 Z2708 113) 118),(R u118 (R u113 Z2708 113) 118)⟩⟩,⟨⟨Z275,Z4018,Z275,Z275⟩,⟨Z1201,Z5019,Z1201,Z1201⟩,⟨(R u112 Z2070 112),Z6901,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z3049,(R (R (R Z7400 u77 77) u82 82) u89 89),Z3049,Z3049⟩⟩,⟨⟨Z486,Z4286,Z486,Z486⟩,⟨Z1404,Z5380,Z1404,Z1404⟩,⟨Z2234,Z7037,Z2234,Z2234⟩,⟨(R u48 (R u32 Z3284 32) 48),(R (R Z7513 u82 82) u89 89),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨(R Z639 u9 9),Z4546,(R Z639 u9 9),(R Z639 u9 9)⟩,⟨(R u96 Z1556 96),(R Z6347 u77 77),(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u112 Z2386 112),(R (R Z7160 u116 116) u122 122),(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3500,(R Z7659 u85 85),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3825,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1021,Z4945,Z1021,Z1021⟩,⟨(R u37 Z1880 37),(R (R Z6800 u82 82) u116 116),(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R (R Z2810 u51 51) u53 53),(R Z7311 u82 82),(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩⟩,⟨⟨Z320,Z4090,Z320,Z320⟩,⟨(R u96 Z1241 96),Z5074,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R Z2133 u97 97),(R (R Z6932 u77 77) u82 82),(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨Z3108,(R (R Z7425 u77 77) u85 85),Z3108,Z3108⟩⟩,⟨⟨Z517,Z4350,Z517,Z517⟩,⟨(R u32 Z1430 32),Z5610,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u48 Z2259 48),Z7064,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3331,(R Z7550 u82 82),Z3331,Z3331⟩⟩,⟨⟨(R Z721 u77 77),Z4614,(R Z721 u77 77),(R Z721 u77 77)⟩,⟨(R u32 Z1582 32),(R (R Z6481 u85 85) u122 122),(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2428 112),Z7187,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3540,(R Z7698 u89 89),Z3540,Z3540⟩⟩⟩,⟨⟨⟨Z161,Z3864,Z161,Z161⟩,⟨Z1116,Z4972,Z1116,Z1116⟩,⟨(R u37 Z1989 37),(R Z6825 u85 85),(R u37 Z1989 37),(R u37 Z1989 37)⟩,⟨(R Z2864 u54 54),(R Z7336 u85 85),(R Z2864 u54 54),(R Z2864 u54 54)⟩⟩,⟨⟨Z359,Z4154,Z359,Z359⟩,⟨Z1314,Z5237,Z1314,Z1314⟩,⟨(R Z2185 u122 122),(R Z6958 u82 82),(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨Z3157,(R Z7460 u77 77),Z3157,Z3157⟩⟩,⟨⟨Z557,Z4418,Z557,Z557⟩,⟨Z1472,(R Z5973 u82 82),Z1472,Z1472⟩,⟨Z2301,(R Z7086 u82 82),Z2301,Z2301⟩,⟨Z3397,(R (R Z7582 u89 89) u116 116),Z3397,Z3397⟩⟩,⟨⟨(R Z774 u77 77),Z4678,(R Z774 u77 77),(R Z774 u77 77)⟩,⟨(R u96 Z1643 96),Z6722,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2473 112),(R Z7221 u116 116),(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3613,(R Z7728 u89 89),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3882,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨Z1164,Z4995,Z1164,Z1164⟩,⟨Z2030,(R Z6866 u122 122),Z2030,Z2030⟩,⟨Z2965,(R Z7377 u116 116),Z2965,Z2965⟩⟩,⟨⟨Z405,Z4222,Z405,Z405⟩,⟨Z1370,Z5347,Z1370,Z1370⟩,⟨Z2212,(R Z6991 u89 89),Z2212,Z2212⟩,⟨Z3250,(R (R Z7490 u82 82) u89 89),Z3250,Z3250⟩⟩,⟨⟨Z600,Z4482,Z600,Z600⟩,⟨(R (R (R Z1518 u77 77) u85 85) u89 89),(R Z6179 u82 82),(R (R (R Z1518 u77 77) u85 85) u89 89),(R (R (R Z1518 u77 77) u85 85) u89 89)⟩,⟨(R (R Z2347 u77 77) u101 101),(R (R Z7115 u85 85) u122 122),(R (R Z2347 u77 77) u101 101),(R (R Z2347 u77 77) u101 101)⟩,⟨Z3446,Z7628,Z3446,Z3446⟩⟩,⟨⟨(R u50 Z899 50),Z4904,(R u50 Z899 50),(R u50 Z899 50)⟩,⟨(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114),Z6746,(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114)⟩,⟨(R u50 (R u49 Z2524 49) 50),(R Z7246 u89 89),(R u50 (R u49 Z2524 49) 50),(R u50 (R u49 Z2524 49) 50)⟩,⟨Z3666,(R Z7794 u122 122),Z3666,Z3666⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39208 ok39208)
