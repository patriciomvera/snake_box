import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1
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
private def s34051 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 3293515) (lf 1108016364310675566) (lf 548869)) (node (lf 129754989961380) (lf 7895909108658213191704) (lf 129754989961380) (lf 129754989961380)) (node (lf 1062970472298815690) (lf 9371900852629469298742) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 138554371571884) (lf 1108016361022341230) (lf 138554371571884) (lf 138554371571884))) (node (node (lf 783713206245908618) (lf 3539321) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 134702591025317) (lf 9371729701549977747484) (lf 134702591025317) (lf 134702591025317)) (node (lf 16443416787) (lf 9372063002007264231514) (lf 16443416787) (lf 16443416787)) (node (lf 16712130743) (lf 8781388847497343172622) (lf 16712130743) (lf 16712130743))) (node (node (lf 84628054252200188107210760) (lf 783720897659125804) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 1126004373065261210) (lf 9150422816960100646942) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 138003542139083) (lf 141301338259478) (lf 138003542139083) (lf 138003542139083)) (node (lf 115457138711704186634747966) (lf 9076545766473557393434) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 1319071) (lf 6346382602065745772560) (lf 1319071) (lf 1319071)) (node (lf 1450145) (lf 8855364991469339918380) (lf 1450145) (lf 1450145)) (node (lf 1056849) (lf 1157533967831318578) (lf 1056849) (lf 1056849)) (node (lf 3277083) (lf 9224434976534976888868) (lf 3277083) (lf 3277083)))) (node (node (node (lf 40134926016521) (lf 3539291) (lf 40134926016521) (lf 40134926016521)) (node (lf 855780697969049742) (lf 8855256894083166552088) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 131405532717255) (lf 8043708259921224646714) (lf 131405532717255) (lf 131405532717255)) (node (lf 132507191861423) (lf 9076437670186895654920) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 792721505079378056) (lf 3441023) (lf 792721505079378056) (lf 792721505079378056)) (node (lf 105015642841255) (lf 9371783744745506291740) (lf 105015642841255) (lf 105015642841255)) (node (lf 135804250415303) (lf 801729253485199368) (lf 135804250415303) (lf 135804250415303)) (node (lf 9445854497302812360920) (lf 8781541969884674048014) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 102815008792731) (lf 1080959575597277230) (lf 102815008792731) (lf 102815008792731)) (node (lf 12685058221) (lf 8855419026968287068190) (lf 12685058221) (lf 12685058221)) (node (lf 9224371956382669815962) (lf 1157522971104264218) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1056889) (lf 945866982757580826) (lf 1056889) (lf 1056889))) (node (node (lf 161631833538599) (lf 8855148803294062952464) (lf 161631833538599) (lf 161631833538599)) (node (lf 1468216364308684866) (lf 8855274920576303972398) (lf 1468216364308684866) (lf 1468216364308684866)) (node (lf 9445732885817342951584) (lf 115462009790534) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3162407) (lf 1098993768940339238) (lf 3162407) (lf 3162407)))) (node (node (node (lf 13624369291) (lf 3228009) (lf 13624369291) (lf 13624369291)) (node (lf 11879686313) (lf 9372080980121890029592) (lf 11879686313) (lf 11879686313)) (node (lf 7583965261) (lf 9372080998813587701818) (lf 7583965261) (lf 7583965261)) (node (lf 9445818464107209818288) (lf 7305658325498614562824) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 14295441555) (lf 1080943082922860560) (lf 14295441555) (lf 14295441555)) (node (lf 8120639529) (lf 9372080982320913285148) (lf 8120639529) (lf 8120639529)) (node (lf 9076770979996205891734) (lf 738678859104550926) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 139654890217658) (lf 9224065673668950442006) (lf 139654890217658) (lf 139654890217658))) (node (node (lf 6241361947) (lf 954876376337989699) (lf 6241361947) (lf 6241361947)) (node (lf 12819325111) (lf 7379517376979811090472) (lf 12819325111) (lf 12819325111)) (node (lf 16980353229) (lf 1107974029354909722) (lf 16980353229) (lf 16980353229)) (node (lf 3350935) (lf 7453232293481722200100) (lf 3350935) (lf 3350935))) (node (node (lf 92919941079177) (lf 7379481334988652527632) (lf 92919941079177) (lf 92919941079177)) (node (lf 13490512009) (lf 8855401021365870575662) (lf 13490512009) (lf 13490512009)) (node (lf 62129453998121) (lf 1157552661139882058) (lf 62129453998121) (lf 62129453998121)) (node (lf 3506479) (lf 9224434984231558283314) (lf 3506479) (lf 3506479)))) (node (node (node (lf 43432789811215) (lf 3457393) (lf 43432789811215) (lf 43432789811215)) (node (lf 102266796662930) (lf 9371657643955939688476) (lf 102266796662930) (lf 102266796662930)) (node (lf 120410953375891) (lf 9371909873022863589454) (lf 120410953375891) (lf 120410953375891)) (node (lf 138555110105268) (lf 7453160223793056235534) (lf 138555110105268) (lf 138555110105268))) (node (node (lf 1252047979033067543) (lf 1144000075715338268) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 4228341787) (lf 9371729702649489375262) (lf 4228341787) (lf 4228341787)) (node (lf 14564368585) (lf 1157555955648282638) (lf 14564368585) (lf 14564368585)) (node (lf 139105067245805) (lf 1098993767866597398) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 86441664369572614550765582) (lf 1135039055815114819) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 499745) (lf 8855220876281263800364) (lf 499745) (lf 499745)) (node (lf 17114587355) (lf 1157533967026012198) (lf 17114587355) (lf 17114587355)) (node (lf 3326223) (lf 8707755005684329529380) (lf 3326223) (lf 3326223))) (node (node (lf 163831125229612) (lf 7600959357463881646096) (lf 163831125229612) (lf 163831125229612)) (node (lf 113813212455051) (lf 9372026952319524274228) (lf 113813212455051) (lf 113813212455051)) (node (lf 1941613) (lf 137453047652474) (lf 1941613) (lf 1941613)) (node (lf 3506497) (lf 9076870049835984470086) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 73733) (lf 3391829) (lf 73733) (lf 73733)) (node (lf 61026184060967) (lf 7379409281792660979736) (lf 61026184060967) (lf 61026184060967)) (node (lf 61028197556295) (lf 9298122883533751631926) (lf 61028197556295) (lf 61028197556295)) (node (lf 69826572574767) (lf 1157560360539963508) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 927837191354310794) (lf 3277179) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 16443154597) (lf 7896026204447548293148) (lf 16443154597) (lf 16443154597)) (node (lf 1810645) (lf 9372081032898448162936) (lf 1810645) (lf 1810645)) (node (lf 140204310192311) (lf 945847190742679566) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 14563877015) (lf 927836086473351212) (lf 14563877015) (lf 14563877015)) (node (lf 4094124077) (lf 8043681222930297585694) (lf 4094124077) (lf 4094124077)) (node (lf 138003676356811) (lf 1071945232067444758) (lf 138003676356811) (lf 138003676356811)) (node (lf 140204578889967) (lf 8560090975604278968346) (lf 140204578889967) (lf 140204578889967))) (node (node (lf 1351717) (lf 7600761199080276983824) (lf 1351717) (lf 1351717)) (node (lf 581699) (lf 9372026947921477763116) (lf 581699) (lf 581699)) (node (lf 1827025) (lf 141301338488882) (lf 1827025) (lf 1827025)) (node (lf 3490077) (lf 7305712385186817523750) (lf 3490077) (lf 3490077)))) (node (node (node (lf 92919001391241) (lf 3440993) (lf 92919001391241) (lf 92919001391241)) (node (lf 8781505959783715618958) (lf 8855274908481676066840) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 131405532717199) (lf 8043735281518988918842) (lf 131405532717199) (lf 131405532717199)) (node (lf 140203773255855) (lf 6125012661583527231496) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 936845490254913672) (lf 684626312694005776) (lf 936845490254913672) (lf 936845490254913672)) (node (lf 135801968320663) (lf 8043699236229295472668) (lf 135801968320663) (lf 135801968320663)) (node (lf 135804653068499) (lf 1157552656710696968) (lf 135804653068499) (lf 135804653068499)) (node (lf 2056315) (lf 8707773007988211138574) (lf 2056315) (lf 2056315))) (node (node (lf 120407194820755) (lf 927841584031490102) (lf 120407194820755) (lf 120407194820755)) (node (lf 16980091053) (lf 9298239963929923944478) (lf 16980091053) (lf 16980091053)) (node (lf 6241869853) (lf 1157536165243994138) (lf 6241869853) (lf 6241869853)) (node (lf 2105593) (lf 1098993768135032858) (lf 2105593) (lf 2105593))) (node (node (lf 12282355879) (lf 6715371526736136437776) (lf 12282355879) (lf 12282355879)) (node (lf 13893181639) (lf 7600959373956556062766) (lf 13893181639) (lf 13893181639)) (node (lf 1908935) (lf 1062958374515998790) (lf 1908935) (lf 1908935)) (node (lf 3309863) (lf 7453376416366379712562) (lf 3309863) (lf 3309863)))) (node (node (node (lf 5167521797) (lf 3260781) (lf 5167521797) (lf 5167521797)) (node (lf 16174686377) (lf 6641539521041959993372) (lf 16174686377) (lf 16174686377)) (node (lf 7583965201) (lf 9372026963314640552008) (lf 7583965201) (lf 7583965201)) (node (lf 68727597867093) (lf 945853787409891336) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 14295670937) (lf 783709902542848024) (lf 14295670937) (lf 14295670937)) (node (lf 16711622839) (lf 6420241643651337650206) (lf 16711622839) (lf 16711622839)) (node (lf 5973401685) (lf 801729253887852558) (lf 5973401685) (lf 5973401685)) (node (lf 2072701) (lf 8781388851895389683734) (lf 2072701) (lf 2072701))) (node (node (lf 1302559) (lf 1117005965339246659) (lf 1302559) (lf 1302559)) (node (lf 12819292335) (lf 9371765736944066543656) (lf 12819292335) (lf 12819292335)) (node (lf 6376087639) (lf 747687708901818404) (lf 6376087639) (lf 6376087639)) (node (lf 3514795) (lf 8781397866791225835556) (lf 3514795) (lf 3514795))) (node (node (lf 128104984289445) (lf 8855220860888101011472) (lf 128104984289445) (lf 128104984289445)) (node (lf 14027399305) (lf 9150566940944269787182) (lf 14027399305) (lf 14027399305)) (node (lf 1621357445551554600) (lf 1157559258209747018) (lf 1621357445551554600) (lf 1621357445551554600)) (node (lf 3277107) (lf 8781560015069509140550) (lf 3277107) (lf 3277107)))) (node (node (node (lf 1216014782356914191) (lf 3178869) (lf 1216014782356914191) (lf 1216014782356914191)) (node (lf 64324987412517) (lf 6862963500321660567580) (lf 64324987412517) (lf 64324987412517)) (node (lf 119860996235410) (lf 9372062995410194464846) (lf 119860996235410) (lf 119860996235410)) (node (lf 2023543) (lf 6051225688587089690638) (lf 2023543) (lf 2023543))) (node (node (lf 118208171548823) (lf 900806791725080606) (lf 118208171548823) (lf 118208171548823)) (node (lf 8254873651) (lf 7896026205547059920926) (lf 8254873651) (lf 8254873651)) (node (lf 14564270233) (lf 1157562552718147598) (lf 14564270233) (lf 14564270233)) (node (lf 139105067180221) (lf 6567779565245240213530) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 105014031999119) (lf 1144052852273938499) (lf 105014031999119) (lf 105014031999119)) (node (lf 1564861) (lf 9371765739143089799212) (lf 1564861) (lf 1564861)) (node (lf 14967038111) (lf 141301338390566) (lf 14967038111) (lf 14967038111)) (node (lf 3457297) (lf 8707773020082839044132) (lf 3457297) (lf 3457297))) (node (node (lf 19998916654) (lf 8043699229632225706000) (lf 19998916654) (lf 19998916654)) (node (lf 113263389532298) (lf 7896044233139708969014) (lf 113263389532298) (lf 113263389532298)) (node (lf 68726792233005) (lf 1157555961688080488) (lf 68726792233005) (lf 68726792233005)) (node (lf 3227975) (lf 1071972173591986250) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 13745036271621) (lf 3359063) (lf 13745036271621) (lf 13745036271621)) (node (lf 7449468943) (lf 9371657641756916432920) (lf 7449468943) (lf 7449468943)) (node (lf 100949364644900102929465414) (lf 9150666024534118629430) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1648386740367253550) (lf 5534662808028219293704) (lf 1648386740367253550) (lf 1648386740367253550))) (node (node (lf 5435957263) (lf 3416479) (lf 5435957263) (lf 5435957263)) (node (lf 30239992635415) (lf 7527109337371195686940) (lf 30239992635415) (lf 30239992635415)) (node (lf 65426780905495) (lf 134151224172660) (lf 65426780905495) (lf 65426780905495)) (node (lf 66528440393833) (lf 8560090969007209201678) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 32437673631771) (lf 1116987273641484332) (lf 32437673631771) (lf 32437673631771)) (node (lf 8389107765) (lf 7896134291938117009438) (lf 8389107765) (lf 8389107765)) (node (lf 120410684874907) (lf 1107974029086474262) (lf 120410684874907) (lf 120410684874907)) (node (lf 140204578693311) (lf 7453376403172240179226) (lf 140204578693311) (lf 140204578693311))) (node (node (lf 1315079681447600132) (lf 6346391609265000529936) (lf 1315079681447600132) (lf 1315079681447600132)) (node (lf 14228750536) (lf 7896026214343152943150) (lf 14228750536) (lf 14228750536)) (node (lf 1810641) (lf 1071954578654478386) (lf 1810641) (lf 1810641)) (node (lf 3473695) (lf 945864784539598886) (lf 3473695) (lf 3473695)))) (node (node (node (lf 92369178460297) (lf 3539297) (lf 92369178460297) (lf 92369178460297)) (node (lf 7583703085) (lf 7896125281440327368728) (lf 7583703085) (lf 7583703085)) (node (lf 8781650092566125297862) (lf 9150566947541339553850) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 111225898279995991998988336) (lf 9076491713382424199176) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 1728659) (lf 774698305241579536) (lf 1728659) (lf 1728659)) (node (lf 9076626847213796245654) (lf 8043735265026314502172) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 135804116164759) (lf 1157559253780561928) (lf 135804116164759) (lf 135804116164759)) (node (lf 69827243499579) (lf 1071972169565454350) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 120409073868939) (lf 1080966172667043898) (lf 120409073868939) (lf 120409073868939)) (node (lf 4228341807) (lf 6862972514117985091624) (lf 4228341807) (lf 4228341807)) (node (lf 8389369885) (lf 1044923634571608090) (lf 8389369885) (lf 8389369885)) (node (lf 3195139) (lf 8781695098869074690074) (lf 3195139) (lf 3195139))) (node (node (lf 57727112241189) (lf 7379472327789397770256) (lf 57727112241189) (lf 57727112241189)) (node (lf 1646665) (lf 9298077843139431333934) (lf 1646665) (lf 1646665)) (node (lf 1958055) (lf 1157559257941311558) (lf 1958055) (lf 1958055)) (node (lf 3522857) (lf 945866984368193586) (lf 3522857) (lf 3522857)))) (node (node (node (lf 5167620101) (lf 3211631) (lf 5167620101) (lf 5167620101)) (node (lf 168228903354419) (lf 7526983236581629083676) (lf 168228903354419) (lf 168228903354419)) (node (lf 14027448465) (lf 9298086866831360507980) (lf 14027448465) (lf 14027448465)) (node (lf 1675407239156768820) (lf 9076689871766028861448) (lf 1675407239156768820) (lf 1675407239156768820))) (node (node (lf 116560313385106) (lf 783712101566103580) (lf 116560313385106) (lf 116560313385106)) (node (lf 12416524441) (lf 8043555122140730982430) (lf 12416524441) (lf 12416524441)) (node (lf 8120901717) (lf 909815644944941070) (lf 8120901717) (lf 8120901717)) (node (lf 68727732019261) (lf 945853788349415446) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 34636696870927) (lf 1144030862041055299) (lf 34636696870927) (lf 34636696870927)) (node (lf 17114325167) (lf 9371864816135868874792) (lf 17114325167) (lf 17114325167)) (node (lf 6376054863) (lf 909817295487451172) (lf 6376054863) (lf 6376054863)) (node (lf 3211529) (lf 7453286336677250744356) (lf 3211529) (lf 3211529))) (node (node (lf 128104984289417) (lf 7600878292670588829712) (lf 128104984289417) (lf 128104984289417)) (node (lf 128107132035209) (lf 9298239972726016966702) (lf 128107132035209) (lf 128107132035209)) (node (lf 16175145129) (lf 141302815146088) (lf 16175145129) (lf 16175145129)) (node (lf 3424565) (lf 1044950575559278662) (lf 3424565) (lf 3424565)))) (node (node (node (lf 96216999387275) (lf 3277175) (lf 96216999387275) (lf 96216999387275)) (node (lf 11363716799950966136868) (lf 8043555121041219354652) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 1531287651155116117) (lf 8855419057754612645974) (lf 1531287651155116117) (lf 1531287651155116117)) (node (lf 69826975031351) (lf 8781343811501069385742) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 118209782210711) (lf 1080950779504255006) (lf 118209782210711) (lf 118209782210711)) (node (lf 138001394393243) (lf 9371765731446508404766) (lf 138001394393243) (lf 138001394393243)) (node (lf 52232909840411) (lf 1157516373765963798) (lf 52232909840411) (lf 52232909840411)) (node (lf 9445872513899808129212) (lf 9224110711864247484442) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 8191210140627843104918) (lf 6420151563962208682000) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 2105535) (lf 9297996777246626889772) (lf 2105535) (lf 2105535)) (node (lf 9371950412022486253726) (lf 1071947981584711718) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 3326231) (lf 1044950573277577252) (lf 3326231) (lf 3326231))) (node (node (lf 892973) (lf 9372026932528314974224) (lf 892973) (lf 892973)) (node (lf 7315497035) (lf 9297996782744185028662) (lf 7315497035) (lf 7315497035)) (node (lf 1639378441399271468) (lf 1126027460996972648) (lf 1639378441399271468) (lf 1639378441399271468)) (node (lf 3408201) (lf 1062977069502005352) (lf 3408201) (lf 3408201))))) (node (node (node (node (lf 40133852209157) (lf 3359067) (lf 40133852209157) (lf 40133852209157)) (node (lf 131403519221903) (lf 7600842268271616311320) (lf 131403519221903) (lf 131403519221903)) (node (lf 131405666967755) (lf 8043681238323460374586) (lf 131405666967755) (lf 131405666967755)) (node (lf 16175194319) (lf 7453124191697502322696) (lf 16175194319) (lf 16175194319))) (node (node (lf 82209907429036952849072136) (lf 3539325) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 93696104730989123407855654) (lf 8043618171436002656284) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 12618104422856248573974) (lf 725162012505718792) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 113643749955257345633878072) (lf 9224173755661961019406) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 1270046982769180699) (lf 837765192699297838) (lf 1270046982769180699) (lf 1270046982769180699)) (node (lf 12685107381) (lf 8043735266125826129950) (lf 12685107381) (lf 12685107381)) (node (lf 8191345281055680184474) (lf 738678859909857306) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 9445881518900173848766) (lf 8781541976481743814682) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 12081004709) (lf 7526983229984559317008) (lf 12081004709) (lf 12081004709)) (node (lf 1630279) (lf 7527109347266800336942) (lf 1630279) (lf 1630279)) (node (lf 2105561) (lf 1157562555134066738) (lf 2105561) (lf 2105561)) (node (lf 3195173) (lf 8781559997477323096102) (lf 3195173) (lf 3195173)))) (node (node (node (lf 900812294652559497) (lf 3260771) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 11879702701) (lf 9298140881439586730008) (lf 11879702701) (lf 11879702701)) (node (lf 8781650092566125265038) (lf 9298239979323086733370) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 132507192107185) (lf 7453223270889304653832) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 12013756563) (lf 927820693310562320) (lf 12013756563) (lf 12013756563)) (node (lf 8120639543) (lf 9298140883638609985564) (lf 8120639543) (lf 8120639543)) (node (lf 135804116066455) (lf 725162012908371982) (lf 135804116066455) (lf 135804116066455)) (node (lf 1702429936633724986) (lf 9224480000436622770190) (lf 1702429936633724986) (lf 1702429936633724986))) (node (node (lf 8043618172539944263818) (lf 1117002666804314179) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 8523341879) (lf 8855220874082240544808) (lf 8523341879) (lf 8523341879)) (node (lf 14832853149) (lf 1071945232335880218) (lf 14832853149) (lf 14832853149)) (node (lf 3260675) (lf 9076870025646728658970) (lf 3260675) (lf 3260675))) (node (node (lf 89464347826477860678582280) (lf 8043555114444149587984) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 12101532535098593320968) (lf 8855364992568851546158) (lf 12101532535098593320968) (lf 12101532535098593320968)) (node (lf 1108016365787725990) (lf 1157562556476244038) (lf 1108016365787725990) (lf 1108016365787725990)) (node (lf 3260715) (lf 1071972171981373490) (lf 3260715) (lf 3260715)))) (node (node (node (lf 1207006484530069508) (lf 3342703) (lf 1207006484530069508) (lf 1207006484530069508)) (node (lf 102816619585683) (lf 8043492070646436053020) (lf 102816619585683) (lf 102816619585683)) (node (lf 16174948553) (lf 9372062994310682837068) (lf 16174948553) (lf 16174948553)) (node (lf 139104933028021) (lf 1071972169162801160) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 30238650343447) (lf 963856087936163868) (lf 30238650343447) (lf 30238650343447)) (node (lf 33539064487963) (lf 7600842271570151194654) (lf 33539064487963) (lf 33539064487963)) (node (lf 8120901657) (lf 1044923633766301710) (lf 8120901657) (lf 8120901657)) (node (lf 114852675792889672658419772) (lf 945866982489145366) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 52228882882575) (lf 1144031961552699459) (lf 52228882882575) (lf 52228882882575)) (node (lf 516145) (lf 6862972516317008347180) (lf 516145) (lf 516145)) (node (lf 6375989279) (lf 1157554857613033508) (lf 6375989279) (lf 6375989279)) (node (lf 3162383) (lf 8781451909986754379812) (lf 3162383) (lf 3162383))) (node (node (lf 8560118005452542083208) (lf 8043618164838932889616) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 1486230763086635074) (lf 9371765743541136310324) (lf 1486230763086635074) (lf 1486230763086635074)) (node (lf 136905372803241) (lf 141303217799278) (lf 136905372803241) (lf 136905372803241)) (node (lf 3375425) (lf 1108000970342580294) (lf 3375425) (lf 3375425)))) (node (node (node (lf 96217938911371) (lf 3424633) (lf 96217938911371) (lf 96217938911371)) (node (lf 12148170917) (lf 7527055294175667142684) (lf 12148170917) (lf 12148170917)) (node (lf 14832804051) (lf 9150666044325327929434) (lf 14832804051) (lf 14832804051)) (node (lf 17114800375) (lf 7305649321597894688782) (lf 17114800375) (lf 17114800375))) (node (node (lf 963870386419859607) (lf 783718698635870248) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 138001260109979) (lf 7822257243650597011486) (lf 138001260109979) (lf 138001260109979)) (node (lf 12765696389844770185242) (lf 1157533965952270358) (lf 12765696389844770185242) (lf 12765696389844770185242)) (node (lf 69827243728991) (lf 8560036932408750424090) (lf 69827243728991) (lf 69827243728991))) (node (node (lf 270367) (lf 7600743184681767469072) (lf 270367) (lf 270367)) (node (lf 2105533) (lf 8043699245025388494892) (lf 2105533) (lf 2105533)) (node (lf 761945) (lf 1157560355305472038) (lf 761945) (lf 761945)) (node (lf 3473689) (lf 1108000968060878884) (lf 3473689) (lf 3473689))) (node (node (lf 103365905588388) (lf 6346382606463792283672) (lf 103365905588388) (lf 103365905588388)) (node (lf 15906480331) (lf 9371846809433940754486) (lf 15906480331) (lf 15906480331)) (node (lf 139104127393965) (lf 1157560360003092588) (lf 139104127393965) (lf 139104127393965)) (node (lf 3539273) (lf 1071986467780018284) (lf 3539273) (lf 3539273)))))) (node (node (node (node (node (lf 17314627588) (lf 3342667) (lf 1126030762820190318) (lf 17314627588)) (node (lf 1062952877965025444) (lf 8043483061248158040088) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 1695823) (lf 8043744286519220420662) (lf 1695823) (lf 1695823)) (node (lf 1135039063399170220) (lf 1157560360137310318) (lf 1135039063399170220) (lf 1135039063399170220))) (node (node (lf 927828394321764490) (lf 3187075) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 12685058213) (lf 6862999529118679597084) (lf 12685058213) (lf 12685058213)) (node (lf 16443449557) (lf 9372081016405773746266) (lf 16443449557) (lf 16443449557)) (node (lf 136905775308983) (lf 9076536752677232869390) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 10330573028833030774792) (lf 837764093187670060) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 1126003273486450842) (lf 9297996769550045495326) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 121510733373595) (lf 1044923634303172630) (lf 121510733373595) (lf 121510733373595)) (node (lf 115457138711704186634616894) (lf 9224119719063502241818) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 1319069) (lf 6420169578360718196752) (lf 1319069) (lf 1319069)) (node (lf 2105521) (lf 9371873825534146887724) (lf 2105521) (lf 2105521)) (node (lf 106390194915959185433296928) (lf 909824992068845618) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3375389) (lf 9224443983734231646244) (lf 3375389) (lf 3375389)))) (node (node (node (lf 40134926082057) (lf 3318163) (lf 40134926082057) (lf 40134926082057)) (node (lf 1071961176731410598) (lf 9150404799263056248856) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 113813078204559) (lf 8855364999165921312826) (lf 113813078204559) (lf 113813078204559)) (node (lf 17114718415) (lf 9224011622776840503304) (lf 17114718415) (lf 17114718415))) (node (node (lf 936836693155233928) (lf 3473791) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 105015642841239) (lf 7527172387765978988572) (lf 105015642841239) (lf 105015642841239)) (node (lf 119311441649815) (lf 909815644542287880) (lf 119311441649815) (lf 119311441649815)) (node (lf 9445854497302812229816) (lf 9076689875064563744782) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 102814874558611) (lf 1116988373153112110) (lf 102814874558611) (lf 102814874558611)) (node (lf 12685058205) (lf 9150566932148176764958) (lf 12685058205) (lf 12685058205)) (node (lf 6241869909) (lf 891801247240732698) (lf 6241869909) (lf 6241869909)) (node (lf 1056881) (lf 1044950572606488602) (lf 1056881) (lf 1056881))) (node (node (lf 100617059377319) (lf 9297870661063897497616) (lf 100617059377319) (lf 100617059377319)) (node (lf 1468220762355195970) (lf 9150422825756193669166) (lf 1468220762355195970) (lf 1468220762355195970)) (node (lf 2900034) (lf 115462009528390) (lf 2900034) (lf 2900034)) (node (lf 3211559) (lf 1108000968195096614) (lf 3211559) (lf 3211559)))) (node (node (node (lf 111061010333835) (lf 3342697) (lf 111061010333835) (lf 111061010333835)) (node (lf 11879686289) (lf 6198817663272125448220) (lf 11879686289) (lf 11879686289)) (node (lf 5436448785) (lf 9371864833728054919240) (lf 5436448785) (lf 5436448785)) (node (lf 9445818464106941382832) (lf 945847190340026376) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 14295670931) (lf 1116971880478695440) (lf 14295670931) (lf 14295670931)) (node (lf 8120639513) (lf 6862945487022662680606) (lf 8120639513) (lf 8120639513)) (node (lf 9076798002144061472918) (lf 1157515273717448718) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1144052860663316666) (lf 7305649325995941199894) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 10478164998020239958042) (lf 963883575726948419) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 12819325103) (lf 7896026211044618059816) (lf 12819325103) (lf 12819325103)) (node (lf 14832738461) (lf 1157560354500165658) (lf 14832738461) (lf 14832738461)) (node (lf 3416479) (lf 945847192219074596) (lf 3416479) (lf 3416479))) (node (node (lf 128104447402149) (lf 7527055287578597376016) (lf 128104447402149) (lf 128104447402149)) (node (lf 114912455614601) (lf 9150548926545760272430) (lf 114912455614601) (lf 114912455614601)) (node (lf 66527500509225) (lf 1157554860163170378) (lf 66527500509225) (lf 66527500509225)) (node (lf 3162419) (lf 945866985710370886) (lf 3162419) (lf 3162419)))) (node (node (node (lf 43433863553039) (lf 3482023) (lf 43433863553039) (lf 43433863553039)) (node (lf 1482805) (lf 6862945485923151052828) (lf 1482805) (lf 1482805)) (node (lf 119861130461395) (lf 9298140911126400680014) (lf 119861130461395) (lf 119861130461395)) (node (lf 136355885252788) (lf 945838394649526286) (lf 136355885252788) (lf 136355885252788))) (node (node (lf 1252047979033116695) (lf 774706001822973982) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 8254906427) (lf 8043591150937750011934) (lf 8254906427) (lf 8254906427)) (node (lf 16711885013) (lf 1157559254183215118) (lf 16711885013) (lf 16711885013)) (node (lf 139105067245789) (lf 1108000967121354774) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 87421577519247) (lf 1144046255204073539) (lf 87421577519247) (lf 87421577519247)) (node (lf 466993) (lf 9297942734051098345516) (lf 466993) (lf 466993)) (node (lf 14967070879) (lf 909818394999078950) (lf 14967070879) (lf 14967070879)) (node (lf 3375377) (lf 9224263839749136498724) (lf 3375377) (lf 3375377))) (node (node (lf 163831125229612) (lf 8043681215233716191248) (lf 163831125229612) (lf 163831125229612)) (node (lf 120410282221707) (lf 9372080995515052818484) (lf 120410282221707) (lf 120410282221707)) (node (lf 68727060930637) (lf 141304023105658) (lf 68727060930637) (lf 68727060930637)) (node (lf 3522881) (lf 9224444002425929318470) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 2483101701) (lf 3424597) (lf 2483101701) (lf 2483101701)) (node (lf 4228243495) (lf 7600770210677578252312) (lf 4228243495) (lf 4228243495)) (node (lf 43435743043599) (lf 9371909859828724056118) (lf 43435743043599) (lf 43435743043599)) (node (lf 62129856700463) (lf 1157562559563251828) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 1187857) (lf 3309947) (lf 1187857) (lf 1187857)) (node (lf 9002857885867424759972) (lf 8043600157037493141532) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 2007253) (lf 88520216551438) (lf 2007253) (lf 2007253)) (node (lf 16577650871) (lf 7305712371992677990414) (lf 16577650871) (lf 16577650871))) (node (node (lf 14563877001) (lf 963864884029186092) (lf 14563877001) (lf 14563877001)) (node (lf 4094124061) (lf 7600977379558972555294) (lf 4094124061) (lf 4094124061)) (node (lf 122610245001371) (lf 1157555956185153558) (lf 122610245001371) (lf 122610245001371)) (node (lf 140204578889951) (lf 8707664928194223816730) (lf 140204578889951) (lf 140204578889951))) (node (node (lf 29140078338053) (lf 7895909104260166680592) (lf 29140078338053) (lf 29140078338053)) (node (lf 614467) (lf 9372080991117006307372) (lf 614467) (lf 614467)) (node (lf 2105567) (lf 1044932980890206258) (lf 2105567) (lf 2105567)) (node (lf 3359007) (lf 945853789423157286) (lf 3359007) (lf 3359007)))) (node (node (node (lf 110511187435657) (lf 3473761) (lf 110511187435657) (lf 110511187435657)) (node (lf 1071961176664227982) (lf 9150422813661565763608) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 122609439662223) (lf 8043744288718243676218) (lf 122609439662223) (lf 122609439662223)) (node (lf 1144046262788145326) (lf 7305604282303086018568) (lf 1144046262788145326) (lf 1144046262788145326))) (node (node (lf 1237139) (lf 702640711203520528) (lf 1237139) (lf 1237139)) (node (lf 7010591510958326464662) (lf 9371864809538799108124) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 122609976631447) (lf 1157554855733985288) (lf 122609976631447) (lf 122609976631447)) (node (lf 69827377979483) (lf 8781559984283183562766) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 102815008776331) (lf 1080963973643788342) (lf 102815008776331) (lf 102815008776331)) (node (lf 16980091037) (lf 9372026940224896368670) (lf 16980091037) (lf 16980091037)) (node (lf 8389369941) (lf 115459055951898) (lf 8389369941) (lf 8389369941)) (node (lf 2105585) (lf 1108000967389790234) (lf 2105585) (lf 2105585))) (node (node (lf 100067236446375) (lf 6420241635954756255760) (lf 100067236446375) (lf 100067236446375)) (node (lf 14430052551) (lf 7896107279136445759534) (lf 14430052551) (lf 14430052551)) (node (lf 1908903) (lf 1157554859894734918) (lf 1908903) (lf 1908903)) (node (lf 3326247) (lf 945864785344905266) (lf 3326247) (lf 3326247)))) (node (node (node (lf 3020136465) (lf 3309933) (lf 3020136465) (lf 3020136465)) (node (lf 16174686353) (lf 6715326497336932417564) (lf 16174686353) (lf 16174686353)) (node (lf 14027448525) (lf 9372081006510169096264) (lf 14027448525) (lf 14027448525)) (node (lf 68727597867061) (lf 8781451894593591590920) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 14295670941) (lf 1080947480969371672) (lf 14295670941) (lf 14295670941)) (node (lf 12416622761) (lf 6862963501421172195358) (lf 12416622761) (lf 12416622761)) (node (lf 5973401673) (lf 1157522970298957838) (lf 5973401673) (lf 5973401673)) (node (lf 68727732084845) (lf 9076536757075279380502) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 17044242358287) (lf 1135020364117164099) (lf 17044242358287) (lf 17044242358287)) (node (lf 12819292319) (lf 8043618178033072422952) (lf 12819292319) (lf 12819292319)) (node (lf 6376087631) (lf 1157516374705487908) (lf 6376087631) (lf 6376087631)) (node (lf 3547567) (lf 9002758795676143108132) (lf 3547567) (lf 3547567))) (node (node (lf 101716168319113) (lf 9371729694952907980816) (lf 101716168319113) (lf 101716168319113)) (node (lf 15638143177) (lf 9298140893534214635566) (lf 15638143177) (lf 15638143177)) (node (lf 1621361843598065704) (lf 1107996569813041226) (lf 1621361843598065704) (lf 1621361843598065704)) (node (lf 3309875) (lf 9002920943954426413126) (lf 3309875) (lf 3309875)))) (node (node (node (lf 1216014783430656015) (lf 3277173) (lf 1216014783430656015) (lf 1216014783430656015)) (node (lf 64325524299813) (lf 7379472334386467536924) (lf 64325524299813) (lf 64325524299813)) (node (lf 119861130453138) (lf 9372081009808703979598) (lf 119861130453138) (lf 119861130453138)) (node (lf 69827109511255) (lf 6567734522651896659982) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 118209782161559) (lf 954849988058832926) (lf 118209782161559) (lf 118209782161559)) (node (lf 67623924949019) (lf 8043600158137004769310) (lf 67623924949019) (lf 67623924949019)) (node (lf 16711884953) (lf 725164212468531222) (lf 16711884953) (lf 16711884953)) (node (lf 9445872513900345131228) (lf 945846092036341786) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 122606218043535) (lf 5756068777307456864272) (lf 122606218043535) (lf 122606218043535)) (node (lf 1564857) (lf 7527109346167288709164) (lf 1564857) (lf 1564857)) (node (lf 17114587343) (lf 1044926383820439590) (lf 17114587343) (lf 17114587343)) (node (lf 3490065) (lf 8781559996377811468324) (lf 3490065) (lf 3490065))) (node (node (lf 1417261) (lf 9371864802941729341456) (lf 1417261) (lf 1417261)) (node (lf 119860459298954) (lf 8043618185729653817398) (lf 119860459298954) (lf 119860459298954)) (node (lf 1639378441600868428) (lf 1157559260223012968) (lf 1639378441600868428) (lf 1639378441600868428)) (node (lf 3260743) (lf 1098993771356258378) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 22541129293829) (lf 3424599) (lf 22541129293829) (lf 22541129293829)) (node (lf 61026049777679) (lf 6715371531134182948888) (lf 61026049777679) (lf 61026049777679)) (node (lf 100949364644900102929465358) (lf 9372026953419035902006) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1648379043718479918) (lf 6051171642093026263048) (lf 1648379043718479918) (lf 1648379043718479918))) (node (node (lf 3288473609) (lf 3441021) (lf 3288473609) (lf 3288473609)) (node (lf 65424633258023) (lf 7600896313666168111132) (lf 65424633258023) (lf 65424633258023)) (node (lf 12618104422856315822150) (lf 137449759055994) (lf 12618104422856315822150) (lf 12618104422856315822150)) (node (lf 66528440295513) (lf 8707664921597154050062) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 50029859676187) (lf 1135001672419401772) (lf 50029859676187) (lf 50029859676187)) (node (lf 4094009373) (lf 8043708244528061857822) (lf 4094009373) (lf 4094009373)) (node (lf 138003407855771) (lf 1157560354231730198) (lf 138003407855771) (lf 138003407855771)) (node (lf 9445881521099734106334) (lf 945864783734292506) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 99517413531813) (lf 6420178585559972954128) (lf 99517413531813) (lf 99517413531813)) (node (lf 1671368) (lf 8855256906177794457646) (lf 1671368) (lf 1671368)) (node (lf 2105565) (lf 1157555958064201778) (lf 2105565) (lf 2105565)) (node (lf 3490079) (lf 8707755006783841157158) (lf 3490079) (lf 3490079)))) (node (node (node (lf 109961364504713) (lf 3162467) (lf 109961364504713) (lf 109961364504713)) (node (lf 3288670225) (lf 8043744270026546003992) (lf 3288670225) (lf 3288670225)) (node (lf 8191291231262545068174) (lf 9298140900131284402234) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 111225898279995991730552880) (lf 6125057697579801018376) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 10403111059) (lf 783705504496336912) (lf 10403111059) (lf 10403111059)) (node (lf 9076653869361651826838) (lf 8043744272225569259548) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 135804653068487) (lf 1107974028146950152) (lf 135804653068487) (lf 135804653068487)) (node (lf 1702429936701104218) (lf 1098993767329726478) (lf 1702429936701104218) (lf 1702429936701104218))) (node (node (lf 6862900449933387776138) (lf 1135009369000796218) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 4228341791) (lf 7379481348182792060968) (lf 4228341791) (lf 4228341791)) (node (lf 14832853205) (lf 1157552657918656538) (lf 14832853205) (lf 14832853205)) (node (lf 3219847) (lf 9003056027753991962650) (lf 3219847) (lf 3219847))) (node (node (lf 57727649128487) (lf 7527046280379342618640) (lf 57727649128487) (lf 57727649128487)) (node (lf 57729259986953) (lf 9371864819434403758126) (lf 57729259986953) (lf 57729259986953)) (node (lf 2023623) (lf 1107994370789785670) (lf 2023623) (lf 2023623)) (node (lf 3162411) (lf 8781560004074392862770) (lf 3162411) (lf 3162411)))) (node (node (node (lf 5167751173) (lf 3244399) (lf 5167751173) (lf 5167751173)) (node (lf 168229171789875) (lf 7600770212876601507868) (lf 168229171789875) (lf 168229171789875)) (node (lf 14027432137) (lf 9371900864724097204300) (lf 14027432137) (lf 14027432137)) (node (lf 1675405039931916340) (lf 945866981549621256) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 116560313417874) (lf 819740898585133084) (lf 116560313417874) (lf 116560313417874)) (node (lf 16711622825) (lf 6715398556030482104350) (lf 16711622825) (lf 16711622825)) (node (lf 5973385241) (lf 1157536164438687758) (lf 5973385241) (lf 5973385241)) (node (lf 68727329366109) (lf 8560090973405255712790) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 52228882915343) (lf 981902372551442499) (lf 52228882915343) (lf 52228882915343)) (node (lf 17114325151) (lf 7896134297435675148328) (lf 17114325151) (lf 17114325151)) (node (lf 8523604055) (lf 115459728089124) (lf 8523604055) (lf 8523604055)) (node (lf 3293449) (lf 945853789288939556) (lf 3293449) (lf 3293449))) (node (node (lf 6789194545579406164104) (lf 7896026197850478526480) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 8560262142083443769480) (lf 9372026949020989390894) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16712016073) (lf 129756466258028) (lf 16712016073) (lf 16712016073)) (node (lf 3359031) (lf 1062964974068793414) (lf 3359031) (lf 3359031)))) (node (node (node (lf 113809185431691) (lf 3342711) (lf 113809185431691) (lf 113809185431691)) (node (lf 101716973740197) (lf 9297933718055750565916) (lf 101716973740197) (lf 101716973740197)) (node (lf 1531287651155116117) (lf 9372026971011221946454) (lf 1531287651155116117) (lf 1531287651155116117)) (node (lf 1684415537923153974) (lf 9224065669270903930894) (lf 1684415537923153974) (lf 1684415537923153974))) (node (node (lf 819742003801809042) (lf 1116979577060089886) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 105015911276699) (lf 7379535385880762466334) (lf 105015911276699) (lf 105015911276699)) (node (lf 67626341195803) (lf 801729254424723478) (lf 67626341195803) (lf 67626341195803)) (node (lf 9445872510601273245884) (lf 6567788572444494970906) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 8191210140627843104910) (lf 6715299469142098378768) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 1548473) (lf 9371783753541599313964) (lf 1548473) (lf 1548473)) (node (lf 778333) (lf 1157555957258895398) (lf 778333) (lf 778333)) (node (lf 3375385) (lf 1062964971787092004) (lf 3375385) (lf 3375385))) (node (node (lf 7315234853) (lf 9372062961325334003728) (lf 7315234853) (lf 7315234853)) (node (lf 14027432139) (lf 9371783759039157452854) (lf 14027432139) (lf 14027432139)) (node (lf 139104396091597) (lf 1157562558757945448) (lf 139104396091597) (lf 139104396091597)) (node (lf 3424585) (lf 1071984268756762728) (lf 3424585) (lf 3424585))))) (node (node (node (node (lf 40134925950981) (lf 3391835) (lf 40134925950981) (lf 40134925950981)) (node (lf 105015105872015) (lf 7895990173451506008088) (lf 105015105872015) (lf 105015105872015)) (node (lf 114912858300559) (lf 9371846811632964010042) (lf 114912858300559) (lf 114912858300559)) (node (lf 16175194287) (lf 945833996200296456) (lf 16175194287) (lf 16175194287))) (node (node (lf 97316511015049) (lf 3359103) (lf 97316511015049) (lf 97316511015049)) (node (lf 93696104730989123407855638) (lf 8855274910680699322396) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 119311441748167) (lf 725164211529007112) (lf 119311441748167) (lf 119311441748167)) (node (lf 136905775554793) (lf 7453376396575170412558) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 1270064574955225115) (lf 918829986596020270) (lf 1270064574955225115) (lf 1270064574955225115)) (node (lf 12685107373) (lf 8043744273325080887326) (lf 12685107373) (lf 12685107373)) (node (lf 9224371956933029675162) (lf 747686059164614682) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2105473) (lf 9002902905366661087258) (lf 2105473) (lf 2105473))) (node (node (lf 1368103) (lf 7600770206279531741200) (lf 1368103) (lf 1368103)) (node (lf 47834058006599) (lf 7600896323561772761134) (lf 47834058006599) (lf 47834058006599)) (node (lf 1777825) (lf 909835987185123398) (lf 1777825) (lf 1777825)) (node (lf 3227941) (lf 1044950573411794982) (lf 3227941) (lf 3227941)))) (node (node (node (lf 900812294652559497) (lf 3309923) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 11879702697) (lf 9371927857734559154200) (lf 11879702697) (lf 11879702697)) (node (lf 8781650092016033906830) (lf 9372026955618059157562) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 132507057856689) (lf 945846090828382216) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 14161240211) (lf 954842291477438480) (lf 14161240211) (lf 14161240211)) (node (lf 3825639449) (lf 9371927859933582409756) (lf 3825639449) (lf 3825639449)) (node (lf 9076798002144061571270) (lf 1157507577135939598) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 140204713140443) (lf 6051225692985136201750) (lf 140204713140443) (lf 140204713140443))) (node (node (lf 8043618172539877081226) (lf 1080976068271767619) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 4228243487) (lf 9150368779262130241576) (lf 4228243487) (lf 4228243487)) (node (lf 14832804045) (lf 1157555956453589018) (lf 14832804045) (lf 14832804045)) (node (lf 3293443) (lf 9076897047244492931098) (lf 3293443) (lf 3293443))) (node (node (lf 89464347826477860678565896) (lf 9297933711458680799248) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 14027399367) (lf 9150512897748741242926) (lf 14027399367) (lf 14027399367)) (node (lf 1908841) (lf 115462278225994) (lf 1908841) (lf 1908841)) (node (lf 3309867) (lf 1098993769745645618) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1207006484530167812) (lf 3375473) (lf 1207006484530167812) (lf 1207006484530167812)) (node (lf 837769598330101906) (lf 8855148809891132719132) (lf 837769598330101906) (lf 837769598330101906)) (node (lf 14027399313) (lf 9372081008709192351820) (lf 14027399313) (lf 14027399313)) (node (lf 136905641074869) (lf 1108000966181830664) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 47830836387863) (lf 981870486714081308) (lf 47830836387863) (lf 47830836387863)) (node (lf 8254890043) (lf 7895990176750040891422) (lf 8254890043) (lf 8254890043)) (node (lf 14564384981) (lf 1157552657113350158) (lf 14564384981) (lf 14564384981)) (node (lf 114852675792889672658288700) (lf 1044950572338053142) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 86441664234464075638292494) (lf 1080983764853276739) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 1056831) (lf 7527055302971760164908) (lf 1056831) (lf 1056831)) (node (lf 8523603999) (lf 801732003941990438) (lf 8523603999) (lf 8523603999)) (node (lf 3211535) (lf 9002812838871671652388) (lf 3211535) (lf 3211535))) (node (node (lf 8560118009301034123400) (lf 9297996761853464100880) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 1486237360156401730) (lf 8043618184630142189620) (lf 1486237360156401730) (lf 1486237360156401730)) (node (lf 132506789159081) (lf 141303620452468) (lf 132506789159081) (lf 132506789159081)) (node (lf 3408193) (lf 1126015368852095046) (lf 3408193) (lf 3408193)))) (node (node (node (lf 113810124955787) (lf 3449251) (lf 113810124955787) (lf 113810124955787)) (node (lf 134702322573477) (lf 7600842270470639566876) (lf 134702322573477) (lf 134702322573477)) (node (lf 14832804051) (lf 9298239996915272777818) (lf 14832804051) (lf 14832804051)) (node (lf 140204444672215) (lf 945846091231035406) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 963870386419851410) (lf 900812289283219496) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 855787295844221082) (lf 7896044219945569435678) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 104576584825608357357895706) (lf 909815645481811990) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 69827243663455) (lf 8707610884998695272474) (lf 69827243663455) (lf 69827243663455))) (node (node (lf 270365) (lf 7895891089861657165840) (lf 270365) (lf 270365)) (node (lf 1515697) (lf 8855355984270085161004) (lf 1515697) (lf 1515697)) (node (lf 761937) (lf 1125991177113255974) (lf 761937) (lf 761937)) (node (lf 3490073) (lf 1126015366570393636) (lf 3490073) (lf 3490073))) (node (node (lf 1062952877965025444) (lf 6715317487938654404632) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 130306960629963) (lf 9371864823832450269238) (lf 130306960629963) (lf 130306960629963)) (node (lf 138554573168844) (lf 1126029660020228204) (lf 138554573168844) (lf 138554573168844)) (node (lf 3195211) (lf 1108015264799047788) (lf 3195211) (lf 3195211)))))) (node (node (node (node (node (lf 1204363) (lf 3359055) (lf 1126034061355073652) (lf 1204363)) (node (lf 1433647) (lf 6420178589958019465240) (lf 1433647) (lf 1433647)) (node (lf 44535523139655) (lf 8855401025763917086774) (lf 44535523139655) (lf 44535523139655)) (node (lf 1957999) (lf 1126030759531855982) (lf 1957999) (lf 1957999))) (node (node (lf 927837190414786698) (lf 3219847) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 134702859460773) (lf 8043591149838238384156) (lf 134702859460773) (lf 134702859460773)) (node (lf 1777877) (lf 9372063014101892137072) (lf 1777877) (lf 1777877)) (node (lf 17114783959) (lf 9224110705267177717774) (lf 17114783959) (lf 17114783959))) (node (node (lf 10268893321) (lf 900814488306475052) (lf 10268893321) (lf 10268893321)) (node (lf 1126004372998078618) (lf 9371783745845017919518) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 122610245066955) (lf 1157552657650221078) (lf 122610245066955) (lf 122610245066955)) (node (lf 115457138711704186097745982) (lf 7305712378589747757082) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 1319065) (lf 6862891436130552741904) (lf 1319065) (lf 1319065)) (node (lf 2105505) (lf 8855419034664868462636) (lf 2105505) (lf 2105505)) (node (lf 1827037) (lf 1157536166854606898) (lf 1827037) (lf 1827037)) (node (lf 3391773) (lf 9224471005331995918372) (lf 3391773) (lf 3391773)))) (node (node (node (lf 9740205152083120300036) (lf 3375457) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 1071953480082833550) (lf 9371765728147973521432) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 131406606491851) (lf 9298086856935755857978) (lf 131406606491851) (lf 131406606491851)) (node (lf 17114718383) (lf 945838394246873096) (lf 17114718383) (lf 17114718383))) (node (node (lf 936845490254913678) (lf 3506559) (lf 936845490254913678) (lf 936845490254913678)) (node (lf 100617327796375) (lf 8043681221830785957916) (lf 100617327796375) (lf 100617327796375)) (node (lf 135804250415255) (lf 115459526557704) (lf 135804250415255) (lf 135804250415255)) (node (lf 9445854497302006923448) (lf 9224263827654508593166) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 102814874558603) (lf 1135002771931029550) (lf 102814874558603) (lf 102814874558603)) (node (lf 16980091061) (lf 9298140884738121613342) (lf 16980091061) (lf 16980091061)) (node (lf 6241869901) (lf 1157533966220705818) (lf 6241869901) (lf 6241869901)) (node (lf 2105599) (lf 1062964971116003354) (lf 2105599) (lf 2105599))) (node (node (lf 11745435815) (lf 6346436645261274316816) (lf 11745435815) (lf 11745435815)) (node (lf 1468220762757849154) (lf 9297996778346138517550) (lf 1468220762757849154) (lf 1468220762757849154)) (node (lf 1958121) (lf 141301338652742) (lf 1958121) (lf 1958121)) (node (lf 3227943) (lf 1126015366704611366) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1946296325) (lf 3178861) (lf 1946296325) (lf 1946296325)) (node (lf 16174686381) (lf 6346391615862070296604) (lf 16174686381) (lf 16174686381)) (node (lf 7583965257) (lf 7896134315027861192776) (lf 7583965257) (lf 7583965257)) (node (lf 9445818463007429755056) (lf 7305712368694143107080) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 12147990681) (lf 1134986279256612880) (lf 12147990681) (lf 12147990681)) (node (lf 12416639157) (lf 7379454321087469649950) (lf 12416639157) (lf 12416639157)) (node (lf 9076798001593970114710) (lf 747686058359308302) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 138555311210682) (lf 7453223278585886048278) (lf 138555311210682) (lf 138555311210682))) (node (node (lf 12684861595) (lf 981897974504865859) (lf 12684861595) (lf 12684861595)) (node (lf 12819325087) (lf 8855256902879259574312) (lf 12819325087) (lf 12819325087)) (node (lf 16980353181) (lf 1125988427864424474) (lf 16980353181) (lf 16980353181)) (node (lf 3449251) (lf 8560036937906308562980) (lf 3449251) (lf 3449251))) (node (node (lf 128104447402121) (lf 7600842263873569800208) (lf 128104447402121) (lf 128104447402121)) (node (lf 119310502125705) (lf 9371909855430677545006) (lf 119310502125705) (lf 119310502125705)) (node (lf 1621361844068098120) (lf 1071967772794011722) (lf 1621361844068098120) (lf 1621361844068098120)) (node (lf 3195187) (lf 8560199086184591867974) (lf 3195187) (lf 3195187)))) (node (node (node (lf 43433863667727) (lf 3506545) (lf 43433863667727) (lf 43433863667727)) (node (lf 64325255864371) (lf 8043537106642709839900) (lf 64325255864371) (lf 64325255864371)) (node (lf 981902380739747986) (lf 9371927887421373104206) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 138554908508340) (lf 8781325797102559870990) (lf 138554908508340) (lf 138554908508340))) (node (node (lf 100615582834835) (lf 819741998096760862) (lf 100615582834835) (lf 100615582834835)) (node (lf 67624193450011) (lf 6863008537417445982238) (lf 67624193450011) (lf 67624193450011)) (node (lf 14564368537) (lf 1107974028549603342) (lf 14564368537) (lf 14564368537)) (node (lf 139105067245757) (lf 1126015365630869526) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 122606218076303) (lf 1135043453861691459) (lf 122606218076303) (lf 122606218076303)) (node (lf 1056825) (lf 9371729710346070769708) (lf 1056825) (lf 1056825)) (node (lf 14967038159) (lf 1157536166049300518) (lf 14967038159) (lf 14967038159)) (node (lf 3408145) (lf 945866983428669476) (lf 3408145) (lf 3408145))) (node (node (lf 19998818348) (lf 7600977371862391160848) (lf 19998818348) (lf 19998818348)) (node (lf 120410416439435) (lf 7379535399074901999670) (lf 120410416439435) (lf 120410416439435)) (node (lf 68727060930605) (lf 1157554862176436328) (lf 68727060930605) (lf 68727060930605)) (node (lf 3547567) (lf 1044950575827714122) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 303109) (lf 3473749) (lf 303109) (lf 303109)) (node (lf 3154436111) (lf 8043492068447412797464) (lf 3154436111) (lf 3154436111)) (node (lf 61028197556239) (lf 9298140897932261146678) (lf 61028197556239) (lf 61028197556239)) (node (lf 69826438094895) (lf 1126035157578367094) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 1140973577) (lf 3375485) (lf 1140973577) (lf 1140973577)) (node (lf 1499191) (lf 9371765730346996776988) (lf 1499191) (lf 1499191)) (node (lf 1761367) (lf 88521021857818) (lf 1761367) (lf 1761367)) (node (lf 1144050661371592886) (lf 7453286324582622838798) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 7969822190145161576584) (lf 981879282807103532) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 8389107771) (lf 7896125284738862252062) (lf 8389107771) (lf 8389107771)) (node (lf 138003676356763) (lf 1098966829831716886) (lf 138003676356763) (lf 138003676356763)) (node (lf 140204578889919) (lf 8781451904489196240922) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 1315075283132653572) (lf 8043483056850111528976) (lf 1315075283132653572) (lf 1315075283132653572)) (node (lf 14295867593) (lf 6863008546213539004462) (lf 14295867593) (lf 14295867593)) (node (lf 1826977) (lf 1157552659529269298) (lf 1826977) (lf 1826977)) (node (lf 3408159) (lf 8781451911086266007590) (lf 3408159) (lf 3408159)))) (node (node (node (lf 110512261177481) (lf 3490145) (lf 110512261177481) (lf 110512261177481)) (node (lf 3288719377) (lf 9297996766251510611992) (lf 3288719377) (lf 3288719377)) (node (lf 131405532684431) (lf 9371909862027747311674) (lf 131405532684431) (lf 131405532684431)) (node (lf 1974385) (lf 945840593270161416) (lf 1974385) (lf 1974385))) (node (node (lf 1269907) (lf 711647910458277904) (lf 1269907) (lf 1269907)) (node (lf 9076653869361651925158) (lf 8043708243428550230044) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 135804116164807) (lf 1071945231127920648) (lf 135804116164807) (lf 135804116164807)) (node (lf 69827377979451) (lf 1044950571801182222) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 120407194820747) (lf 927843783054745658) (lf 120407194820747) (lf 120407194820747)) (node (lf 9298010295745849426076) (lf 9372062969021915398174) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 6241820701) (lf 115459526705178) (lf 6241820701) (lf 6241820701)) (node (lf 3162371) (lf 1126015365899304986) (lf 3162371) (lf 3162371))) (node (node (lf 1384489) (lf 6715389541134645952528) (lf 1384489) (lf 1384489)) (node (lf 14430101703) (lf 8855337970971087274030) (lf 14430101703) (lf 14430101703)) (node (lf 2023663) (lf 1071965573770756166) (lf 2023663) (lf 2023663)) (node (lf 3424553) (lf 8781541989675883348018) (lf 3424553) (lf 3424553)))) (node (node (node (lf 5167620113) (lf 3342701) (lf 5167620113) (lf 5167620113)) (node (lf 1466419) (lf 6862900449926877265948) (lf 1466419) (lf 1466419)) (node (lf 14027448521) (lf 8043708269816829296716) (lf 14027448521) (lf 14027448521)) (node (lf 68727329169461) (lf 945864782526332936) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 98966516727954) (lf 711654507528044572) (lf 98966516727954) (lf 98966516727954)) (node (lf 12416622745) (lf 7527046288075924013086) (lf 12416622745) (lf 12416622745)) (node (lf 8120901719) (lf 891801246435426318) (lf 8120901719) (lf 8120901719)) (node (lf 68727732084829) (lf 9224110709665224228886) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 34636696870935) (lf 1144027563506122819) (lf 34636696870935) (lf 34636696870935)) (node (lf 17114325175) (lf 9371783751342576058408) (lf 17114325175) (lf 17114325175)) (node (lf 8523604059) (lf 801730904430362660) (lf 8523604059) (lf 8523604059)) (node (lf 3383707) (lf 9224119724561060380708) (lf 3383707) (lf 3383707))) (node (node (lf 128105521160357) (lf 6862999522521609830416) (lf 128105521160357) (lf 128105521160357)) (node (lf 14564270217) (lf 9371927869829187059758) (lf 14564270217) (lf 14564270217)) (node (lf 16712081641) (lf 1157560357721391178) (lf 16712081641) (lf 16712081641)) (node (lf 3326259) (lf 9076707920249398837318) (lf 3326259) (lf 3326259)))) (node (node (node (lf 1216014783430770703) (lf 3211639) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 93091568025198314593337380) (lf 7527046286976412385308) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1744981) (lf 9372026969911710318676) (lf 1744981) (lf 1744981)) (node (lf 69827109511223) (lf 7305604285601620901902) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 100615985488019) (lf 963857187447791646) (lf 100615985488019) (lf 100615985488019)) (node (lf 8254873627) (lf 8855256897381701435422) (lf 8254873627) (lf 8254873627)) (node (lf 1794139) (lf 738678859641421846) (lf 1794139) (lf 1794139)) (node (lf 9445872513900345131196) (lf 8560027925209495666714) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 122608365592727) (lf 5829855753602429288464) (lf 122608365592727) (lf 122608365592727)) (node (lf 1564849) (lf 7600896322462261133356) (lf 1564849) (lf 1564849)) (node (lf 14966972575) (lf 1157552658723962918) (lf 14966972575) (lf 14966972575)) (node (lf 3522833) (lf 9002920925262728740900) (lf 3522833) (lf 3522833))) (node (node (lf 368677) (lf 9298140877041540218896) (lf 368677) (lf 368677)) (node (lf 119860593516682) (lf 8855274924974350483510) (lf 119860593516682) (lf 119860593516682)) (node (lf 1639378441600868396) (lf 1108013062487457896) (lf 1639378441600868396) (lf 1639378441600868396)) (node (lf 3293511) (lf 1108000970611015754) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 40133315338245) (lf 3490135) (lf 40133315338245) (lf 40133315338245)) (node (lf 91277957943850287122137102) (lf 7379454317788934766616) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 100949364644900102929432590) (lf 9372062982216054931510) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1648386740299874350) (lf 6567680476157833232392) (lf 1648386740299874350) (lf 1648386740299874350))) (node (node (lf 5435957257) (lf 3473789) (lf 5435957257) (lf 5435957257)) (node (lf 65424633258007) (lf 7822257242551085383708) (lf 65424633258007) (lf 65424633258007)) (node (lf 12618104422856315822102) (lf 725157614459142152) (lf 12618104422856315822102) (lf 12618104422856315822102)) (node (lf 113643749955258445950812216) (lf 8781451897892126474254) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 50031738724379) (lf 1144008871808360492) (lf 50031738724379) (lf 50031738724379)) (node (lf 8389107757) (lf 8855364983772758523934) (lf 8389107757) (lf 8389107757)) (node (lf 138003407790235) (lf 1125988427595989014) (lf 138003407790235) (lf 138003407790235)) (node (lf 9445881521099733975230) (lf 8560181047596826542106) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 11544101029) (lf 6862900443329807499280) (lf 11544101029) (lf 11544101029)) (node (lf 1736904) (lf 9150404811357684154414) (lf 1736904) (lf 1736904)) (node (lf 1810593) (lf 1107983375673507890) (lf 1810593) (lf 1810593)) (node (lf 3522847) (lf 8781541983078813581350) (lf 3522847) (lf 3522847)))) (node (node (node (lf 109962438246537) (lf 3195235) (lf 109962438246537) (lf 109962438246537)) (node (lf 7583703081) (lf 8855401009271242670104) (lf 7583703081) (lf 7583703081)) (node (lf 8781587041621250719886) (lf 9371927876426256826426) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 111225898279994892218925104) (lf 6567779555349635563528) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 12013723795) (lf 900799095143686160) (lf 12013723795) (lf 12013723795)) (node (lf 9076653868811560468630) (lf 8855419025868775440412) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 122609976533143) (lf 1157560353292206088) (lf 122609976533143) (lf 122609976533143)) (node (lf 1702429936701104186) (lf 1108000966584483854) (lf 1702429936701104186) (lf 1702429936701104186))) (node (node (lf 8043492070650799079562) (lf 1144016568389754938) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 8523341883) (lf 7600842277067709333544) (lf 8523341883) (lf 8523341883)) (node (lf 14832853197) (lf 1062938033081122842) (lf 14832853197) (lf 14832853197)) (node (lf 3227907) (lf 9076843004048964386842) (lf 3227907) (lf 3227907))) (node (node (lf 57727112241161) (lf 7600833256674315042832) (lf 57727112241161) (lf 57727112241161)) (node (lf 12101532535098593321030) (lf 7896134300734210031662) (lf 12101532535098593321030) (lf 12101532535098593321030)) (node (lf 2023591) (lf 1157560357452955718) (lf 2023591) (lf 2023591)) (node (lf 3195179) (lf 1044950574217101362) (lf 3195179) (lf 3195179)))) (node (node (node (lf 5167751197) (lf 3285391) (lf 5167751197) (lf 5167751197)) (node (lf 168229171806259) (lf 7822131141761518780444) (lf 168229171806259) (lf 168229171806259)) (node (lf 16174948557) (lf 8855419052257054507084) (lf 16174948557) (lf 16174948557)) (node (lf 1675407238955171892) (lf 1044950571398529032) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 116560313417880) (lf 837755297094647836) (lf 116560313417880) (lf 116560313417880)) (node (lf 16711622809) (lf 6862972508620426952734) (lf 16711622809) (lf 16711622809)) (node (lf 8120901705) (lf 115459526606862) (lf 8120901705) (lf 8120901705)) (node (lf 68727329366077) (lf 945864783465857046) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 52231030431771) (lf 1080981565829988419) (lf 52231030431771) (lf 52231030431771)) (node (lf 9371806279240076607646) (lf 9372026945722454507560) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 6376054815) (lf 1044925284308811812) (lf 6376054815) (lf 6376054815)) (node (lf 3178765) (lf 8560090981101837107236) (lf 3178765) (lf 3178765))) (node (node (lf 8560118009301034123428) (lf 9371765723749927010320) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 1663051) (lf 9372062977818008420398) (lf 1663051) (lf 1663051)) (node (lf 15638012073) (lf 141303083581548) (lf 15638012073) (lf 15638012073)) (node (lf 3424567) (lf 1071972173323550790) (lf 3424567) (lf 3424567)))) (node (node (node (lf 113810124972175) (lf 3375481) (lf 113810124972175) (lf 113810124972175)) (node (lf 12416622771) (lf 9371720694350722990108) (lf 12416622771) (lf 12416622771)) (node (lf 14564368595) (lf 9372062999808240975958) (lf 14564368595) (lf 14564368595)) (node (lf 1684412239320891446) (lf 6125057700878335901710) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 963857191877664914) (lf 1134993975838007326) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 138001528610995) (lf 7527109338470707314718) (lf 138001528610995) (lf 138001528610995)) (node (lf 67626072629275) (lf 1157522970835828758) (lf 67626072629275) (lf 67626072629275)) (node (lf 2089087) (lf 7305658335394219212826) (lf 2089087) (lf 2089087))) (node (node (lf 8191210140627843072142) (lf 6862873421732043227152) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 1548465) (lf 7527172396562072010796) (lf 1548465) (lf 1548465)) (node (lf 778329) (lf 1157559255793827878) (lf 778329) (lf 778329)) (node (lf 3408153) (lf 1071972171041849380) (lf 3408153) (lf 3408153))) (node (node (lf 130304007577765) (lf 9372080975723843518480) (lf 130304007577765) (lf 130304007577765)) (node (lf 130306155323595) (lf 8855337975369133785142) (lf 130306155323595) (lf 130306155323595)) (node (lf 139104396091565) (lf 1157555961956515948) (lf 139104396091565) (lf 139104396091565)) (node (lf 3457353) (lf 1108013065775792232) (lf 3457353) (lf 3457353))))) (node (node (node (node (lf 22541666230281) (lf 3440987) (lf 22541666230281) (lf 22541666230281)) (node (lf 131403384938639) (lf 7379517368183718068248) (lf 131403384938639) (lf 131403384938639)) (node (lf 114912858267791) (lf 8043699252721969889338) (lf 114912858267791) (lf 114912858267791)) (node (lf 140203907735759) (lf 8781289765007005958152) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 114908697059465) (lf 3383707) (lf 114908697059465) (lf 114908697059465)) (node (lf 93696104730989123407757334) (lf 9150422815860589019164) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 135804250415315) (lf 738678858701897736) (lf 135804250415315) (lf 135804250415315)) (node (lf 136905775554777) (lf 945864782928986126) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 87421711769747) (lf 927837185984978990) (lf 87421711769747) (lf 87421711769747)) (node (lf 12685107357) (lf 8855401012569777553438) (lf 12685107357) (lf 12685107357)) (node (lf 9224371956933029609626) (lf 1157516374034399258) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1056895) (lf 9076689881661633511450) (lf 1056895) (lf 1056895))) (node (node (lf 161631296618535) (lf 7895918111459421437968) (lf 161631296618535) (lf 161631296618535)) (node (lf 12027664488512367419458) (lf 7896044228741662457902) (lf 12027664488512367419458) (lf 12027664488512367419458)) (node (lf 2105553) (lf 1157536168196784198) (lf 2105553) (lf 2105553)) (node (lf 3309861) (lf 1062964971921309734) (lf 3309861) (lf 3309861)))) (node (node (node (lf 10403045515) (lf 3342691) (lf 10403045515) (lf 10403045515)) (node (lf 11879702673) (lf 9372026936926361485336) (lf 11879702673) (lf 11879702673)) (node (lf 7583965263) (lf 9298276008120105762874) (lf 7583965263) (lf 7583965263)) (node (lf 9445818464107210014928) (lf 9076536749378697986056) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 14161436819) (lf 963849490866397200) (lf 14161436819) (lf 14161436819)) (node (lf 8120639541) (lf 9372026939125384740892) (lf 8120639541) (lf 8120639541)) (node (lf 8191327264458147414166) (lf 725164211931660302) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 140204578660539) (lf 7305604289999667413014) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 1286173) (lf 1135019264605519939) (lf 1286173) (lf 1286173)) (node (lf 8523341871) (lf 9371729708147047514152) (lf 8523341871) (lf 8523341871)) (node (lf 16980353237) (lf 1098966830100152346) (lf 16980353237) (lf 16980353237)) (node (lf 3318163) (lf 6567788577942053109796) (lf 3318163) (lf 3318163))) (node (node (lf 97318121824421) (lf 9371720687753653223440) (lf 97318121824421) (lf 97318121824421)) (node (lf 14564270279) (lf 9298086850338686091310) (lf 14564270279) (lf 14564270279)) (node (lf 66528037642313) (lf 141301338685514) (lf 66528037642313) (lf 66528037642313)) (node (lf 3326251) (lf 1108000969000402994) (lf 3326251) (lf 3326251)))) (node (node (node (lf 1171471) (lf 3408241) (lf 1171471) (lf 1171471)) (node (lf 100067639189650) (lf 9150296715071022415900) (lf 100067639189650) (lf 100067639189650)) (node (lf 16174948497) (lf 8855401038958056620110) (lf 16174948497) (lf 16174948497)) (node (lf 139104664330421) (lf 1126015364691345416) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 47832447000599) (lf 1080949679992627228) (lf 47832447000599) (lf 47832447000599)) (node (lf 67624059232283) (lf 8043564129339985739806) (lf 67624059232283) (lf 67624059232283)) (node (lf 14564384969) (lf 1157554856136638478) (lf 14564384969) (lf 14564384969)) (node (lf 114852675792889672121417788) (lf 1062964970847567894) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 86441664369572614550798358) (lf 1144034160575987779) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 499769) (lf 7600842279266732589100) (lf 499769) (lf 499769)) (node (lf 14967070935) (lf 1157522971909570598) (lf 14967070935) (lf 14967070935)) (node (lf 3244303) (lf 9224173767756588924964) (lf 3244303) (lf 3244303))) (node (node (lf 8560118009301034107016) (lf 9371783738148436525072) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 1486237360290619458) (lf 9371783757939645825076) (lf 1486237360290619458) (lf 1486237360290619458)) (node (lf 136904835670185) (lf 135254024396918) (lf 136904835670185) (lf 136904835670185)) (node (lf 3440961) (lf 8781695123058330501190) (lf 3440961) (lf 3440961)))) (node (node (node (lf 113811198697611) (lf 3473785) (lf 113811198697611) (lf 113811198697611)) (node (lf 16443154611) (lf 8043564128240474112028) (lf 16443154611) (lf 16443154611)) (node (lf 16443416787) (lf 9372026973210245202010) (lf 16443416787) (lf 16443416787)) (node (lf 140204444672183) (lf 8560027918612425900046) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 1253401) (lf 1080956277062393896) (lf 1253401) (lf 1253401)) (node (lf 1126004373065261234) (lf 8043618172535514284062) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 121510733439179) (lf 1157536164975558678) (lf 121510733439179) (lf 121510733439179)) (node (lf 69827243663423) (lf 8781397861293667696666) (lf 69827243663423) (lf 69827243663423))) (node (node (lf 270361) (lf 8043465042451602014224) (lf 270361) (lf 270361)) (node (lf 1515681) (lf 9298077842039919706156) (lf 1515681) (lf 1515681)) (node (lf 729169) (lf 1157562554328760358) (lf 729169) (lf 729169)) (node (lf 3522841) (lf 9224416962136467374116) (lf 3522841) (lf 3522841))) (node (node (lf 129754184655012) (lf 6862891440528599253016) (lf 129754184655012) (lf 129754184655012)) (node (lf 15906513101) (lf 7896134305132256542774) (lf 15906513101) (lf 15906513101)) (node (lf 138554573168812) (lf 1157562559026380908) (lf 138554573168812) (lf 138554573168812)) (node (lf 3244363) (lf 1126029663308562540) (lf 3244363) (lf 3244363)))))) (node (node (node (node (node (lf 1196170) (lf 3457359) (lf 1126035160866701430) (lf 1196170)) (node (lf 3288719399) (lf 6862900447727854010392) (lf 3288719399) (lf 3288719399)) (node (lf 52232104534087) (lf 9150548930943806783542) (lf 52232104534087) (lf 52232104534087)) (node (lf 69826572574799) (lf 1157562559160598638) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 927837191354318991) (lf 3244411) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 16443220149) (lf 6863008536317934354460) (lf 16443220149) (lf 16443220149)) (node (lf 16443482325) (lf 9372081028500401651824) (lf 16443482325) (lf 16443482325)) (node (lf 17114783927) (lf 7305658328797149446158) (lf 17114783927) (lf 17114783927))) (node (node (lf 12416393367) (lf 918828887084392492) (lf 12416393367) (lf 12416393367)) (node (lf 4094124085) (lf 7600959365160463040542) (lf 4094124085) (lf 4094124085)) (node (lf 138003676356819) (lf 1062938032812687382) (lf 138003676356819) (lf 138003676356819)) (node (lf 115457138711701987074490430) (lf 945853788617850906) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 1319057) (lf 7379400270195359711248) (lf 1319057) (lf 1319057)) (node (lf 9445588753034933305504) (lf 9298140892434703007788) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 1827033) (lf 115460667613234) (lf 1827033) (lf 1827033)) (node (lf 3440925) (lf 9224480012531250675748) (lf 3440925) (lf 3440925)))) (node (node (node (lf 9740205152083657170948) (lf 3408225) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 1071961176731410574) (lf 8043618169236979400728) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 122609439694991) (lf 9371873833230728282170) (lf 122609439694991) (lf 122609439694991)) (node (lf 16040714415) (lf 6051225685288554807304) (lf 16040714415) (lf 16040714415))) (node (node (lf 7674638256168252850312) (lf 3539327) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 135801968418983) (lf 7600977378459460927516) (lf 135801968418983) (lf 135801968418983)) (node (lf 122609976631495) (lf 141301338144776) (lf 122609976631495) (lf 122609976631495)) (node (lf 9445854496202495295672) (lf 945866981952274446) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 120407060603019) (lf 1144009971319988270) (lf 120407060603019) (lf 120407060603019)) (node (lf 12684992669) (lf 9371927861033094037534) (lf 12684992669) (lf 12684992669)) (node (lf 8389369947) (lf 909815645750247450) (lf 8389369947) (lf 8389369947)) (node (lf 2105597) (lf 1071972170370760730) (lf 2105597) (lf 2105597))) (node (node (lf 12282306727) (lf 6420223621556246741008) (lf 12282306727) (lf 12282306727)) (node (lf 118211393167559) (lf 9371783754641110941742) (lf 118211393167559) (lf 118211393167559)) (node (lf 2023657) (lf 1157552660871446598) (lf 2023657) (lf 2023657)) (node (lf 3260711) (lf 8781695105466144456742) (lf 3260711) (lf 3260711)))) (node (node (node (lf 3020038149) (lf 3244397) (lf 3020038149) (lf 3020038149)) (node (lf 11879653521) (lf 6420178592157042720796) (lf 11879653521) (lf 11879653521)) (node (lf 5436416017) (lf 9371873840927309676616) (lf 5436416017) (lf 5436416017)) (node (lf 2007157) (lf 7453286321284087955464) (lf 2007157) (lf 2007157))) (node (node (lf 14295474329) (lf 1143993478645571600) (lf 14295474329) (lf 14295474329)) (node (lf 12416639145) (lf 8043537107742221467678) (lf 12416639145) (lf 12416639145)) (node (lf 1777753) (lf 1157516373229092878) (lf 1777753) (lf 1777753)) (node (lf 139654822838458) (lf 945846091767906326) (lf 139654822838458) (lf 139654822838458))) (node (node (lf 990895282853224602) (lf 1080977167783411779) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 17114325179) (lf 9150404808059149271080) (lf 17114325179) (lf 17114325179)) (node (lf 1826911) (lf 1157562553523453978) (lf 1826911) (lf 1826911)) (node (lf 3482023) (lf 8707610890496253411364) (lf 3482023) (lf 3482023))) (node (node (lf 97318121808009) (lf 7895990169053459496976) (lf 97318121808009) (lf 97318121808009)) (node (lf 15638077641) (lf 8855419035764380090414) (lf 15638077641) (lf 15638077641)) (node (lf 1621361844068098088) (lf 1157555959674814538) (lf 1621361844068098088) (lf 1621361844068098088)) (node (lf 3227955) (lf 8707773038774536716358) (lf 3227955) (lf 3227955)))) (node (node (node (lf 1215997190170869775) (lf 3539313) (lf 1215997190170869775) (lf 1215997190170869775)) (node (lf 64325524299827) (lf 6420241642551826022428) (lf 64325524299827) (lf 64325524299827)) (node (lf 117661972979858) (lf 9298239990318203011150) (lf 117661972979858) (lf 117661972979858)) (node (lf 1135043461982617780) (lf 9224047654872394416142) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 100615985504407) (lf 837756396606275614) (lf 100615985504407) (lf 100615985504407)) (node (lf 3959840795) (lf 7600878300367170224158) (lf 3959840795) (lf 3959840795)) (node (lf 16711885001) (lf 1157560353694859278) (lf 16711885001) (lf 16711885001)) (node (lf 139105067180253) (lf 6125057707475405668378) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 122608365592731) (lf 1144050653250650179) (lf 122608365592731) (lf 122608365592731)) (node (lf 96718788214909369626001440) (lf 7896026213243641315372) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 17114587351) (lf 115459862306854) (lf 17114587351) (lf 17114587351)) (node (lf 3440913) (lf 8560199067492894195748) (lf 3440913) (lf 3440913))) (node (node (lf 19998916652) (lf 7896125277042280857616) (lf 19998916652) (lf 19998916652)) (node (lf 119860593524939) (lf 7600896327959819272246) (lf 119860593524939) (lf 119860593524939)) (node (lf 62129722466349) (lf 1071984265468428392) (lf 62129722466349) (lf 62129722466349)) (node (lf 3211591) (lf 1062964974337228874) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 1122313) (lf 3539285) (lf 1122313) (lf 1122313)) (node (lf 7449468967) (lf 8855148807692109463576) (lf 7449468967) (lf 7449468967)) (node (lf 61028197523471) (lf 9371927874227233570870) (lf 61028197523471) (lf 61028197523471)) (node (lf 1648386740367253582) (lf 1157562559697469558) (lf 1648386740367253582) (lf 1648386740367253582))) (node (node (lf 3288473615) (lf 3391869) (lf 3288473615) (lf 3288473615)) (node (lf 34638307680295) (lf 7379535384781250838556) (lf 34638307680295) (lf 34638307680295)) (node (lf 65427317907479) (lf 141302814277665) (lf 65427317907479) (lf 65427317907479)) (node (lf 2039929) (lf 945853787812544526) (lf 2039929) (lf 2039929))) (node (node (lf 1269787) (lf 1080958476085649452) (lf 1269787) (lf 1269787)) (node (lf 4094074909) (lf 8043699237328807100446) (lf 4094074909) (lf 4094074909)) (node (lf 138003407855819) (lf 1157559254720086038) (lf 138003407855819) (lf 138003407855819)) (node (lf 140204578824415) (lf 9076599809669085937690) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 1315079681179164676) (lf 9371648630159615164432) (lf 1315079681179164676) (lf 1315079681179164676)) (node (lf 14228750536) (lf 7600878309163263246382) (lf 14228750536) (lf 14228750536)) (node (lf 1810649) (lf 1157554858552557618) (lf 1810649) (lf 1810649)) (node (lf 3440927) (lf 7453376409769309945894) (lf 3440927) (lf 3440927)))) (node (node (node (lf 110512261243017) (lf 3514795) (lf 110512261243017) (lf 110512261243017)) (node (lf 3288702993) (lf 9371783742546483036184) (lf 3288702993) (lf 3288702993)) (node (lf 131406606491791) (lf 8855419042361449857082) (lf 131406606491791) (lf 131406606491791)) (node (lf 62129856946281) (lf 8781343808202534502408) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1466515) (lf 756683906732064784) (lf 1466515) (lf 1466515)) (node (lf 9076653869361651925142) (lf 8855364982673246896156) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 118211661586583) (lf 1098966828892192776) (lf 118211661586583) (lf 118211661586583)) (node (lf 68727731871803) (lf 1062964970310696974) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 120409073868947) (lf 981886979388497978) (lf 120409073868947) (lf 120409073868947)) (node (lf 4228341815) (lf 9372080983420424912926) (lf 4228341815) (lf 4228341815)) (node (lf 8389369933) (lf 141301338292250) (lf 8389369933) (lf 8389369933)) (node (lf 3187075) (lf 8707908122574102265882) (lf 3187075) (lf 3187075))) (node (node (lf 22542605918217) (lf 6862963493724590800912) (lf 22542605918217) (lf 22542605918217)) (node (lf 117661570236615) (lf 9150485876150976970798) (lf 117661570236615) (lf 117661570236615)) (node (lf 1958087) (lf 1157555959406379078) (lf 1958087) (lf 1958087)) (node (lf 3457321) (lf 9224263847445717893170) (lf 3457321) (lf 3457321)))) (node (node (node (lf 5167751185) (lf 3162479) (lf 5167751185) (lf 5167751185)) (node (lf 1378133375436881971) (lf 7379409283991684235292) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 16174948559) (lf 8855365009061525962828) (lf 16174948559) (lf 16174948559)) (node (lf 1675407239156768852) (lf 8781541966586139164680) (lf 1675407239156768852) (lf 1675407239156768852))) (node (node (lf 116558702772370) (lf 774704902311346204) (lf 116558702772370) (lf 116558702772370)) (node (lf 16711622837) (lf 7895981169550786134046) (lf 16711622837) (lf 16711622837)) (node (lf 5973401625) (lf 1157533965415399438) (lf 5973401625) (lf 5973401625)) (node (lf 68727732084797) (lf 945847191279550486) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 52228882915351) (lf 1117009263874179139) (lf 52228882915351) (lf 52228882915351)) (node (lf 12819226783) (lf 9371846801737359360040) (lf 12819226783) (lf 12819226783)) (node (lf 6376087583) (lf 891802896977936420) (lf 6376087583) (lf 6376087583)) (node (lf 3178761) (lf 7305712384087305895972) (lf 3178761) (lf 3178761))) (node (node (lf 128104447385737) (lf 7379517363785671557136) (lf 128104447385737) (lf 128104447385737)) (node (lf 15638012041) (lf 9150666020136072118318) (lf 15638012041) (lf 15638012041)) (node (lf 16175145161) (lf 1157562556744679498) (lf 16175145161) (lf 16175145161)) (node (lf 3391797) (lf 9224281872839343685702) (lf 3391797) (lf 3391797)))) (node (node (node (lf 87420906365067) (lf 3252619) (lf 87420906365067) (lf 87420906365067)) (node (lf 11363716799950966136882) (lf 7600833263271384809500) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 186923151458389) (lf 9372081013107238862932) (lf 186923151458389) (lf 186923151458389)) (node (lf 66528440148023) (lf 945840593672814606) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 118209782145171) (lf 981871586225709086) (lf 118209782145171) (lf 118209782145171)) (node (lf 138001394393267) (lf 9150404802561591132190) (lf 138001394393267) (lf 138001394393267)) (node (lf 67626206978075) (lf 747686058896179222) (lf 67626206978075) (lf 67626206978075)) (node (lf 9445872513900345000124) (lf 9076536759274302636058) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 8191075032088930599054) (lf 6346364587667236257808) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 1564833) (lf 8043618180232095678508) (lf 1564833) (lf 1564833)) (node (lf 17114587295) (lf 1157554857747251238) (lf 17114587295) (lf 17114587295)) (node (lf 3277079) (lf 9076707901557701165092) (lf 3277079) (lf 3277079))) (node (node (lf 7315234853) (lf 9371927853336512643088) (lf 7315234853) (lf 7315234853)) (node (lf 1679437) (lf 9150422830154240180278) (lf 1679437) (lf 1679437)) (node (lf 1639371844329504812) (lf 1157560359734657128) (lf 1639371844329504812) (lf 1639371844329504812)) (node (lf 3342663) (lf 1126015369120530506) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 22541666164741) (lf 3539287) (lf 22541666164741) (lf 22541666164741)) (node (lf 97318524477583) (lf 7527046284777389129752) (lf 97318524477583) (lf 97318524477583)) (node (lf 114912858300615) (lf 9372080996614564446262) (lf 114912858300615) (lf 114912858300615)) (node (lf 17114734831) (lf 7305550239107557474312) (lf 17114734831) (lf 17114734831))) (node (node (lf 44533509398537) (lf 3506557) (lf 44533509398537) (lf 44533509398537)) (node (lf 65424633159703) (lf 7896044218846057807900) (lf 65424633159703) (lf 65424633159703)) (node (lf 103367511432038939215052822) (lf 1157503178686709768) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 113643749955258445145505848) (lf 9002812826777043746830) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 50031738740763) (lf 819750794189783086) (lf 50031738740763) (lf 50031738740763)) (node (lf 8389107741) (lf 9371873817837565493278) (lf 8389107741) (lf 8389107741)) (node (lf 9224371956933029675210) (lf 1157562553255018518) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 9445881521099197104318) (lf 8707755000186771390490) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 12080971941) (lf 7379409277394614468624) (lf 12080971941) (lf 12080971941)) (node (lf 1736908) (lf 9371765740242601426990) (lf 1736908) (lf 1736908)) (node (lf 1777873) (lf 1157560356110778418) (lf 1777873) (lf 1777873)) (node (lf 3178789) (lf 945866983562887206) (lf 3178789) (lf 3178789)))) (node (node (node (lf 109962438312073) (lf 3228003) (lf 109962438312073) (lf 109962438312073)) (node (lf 7583703057) (lf 9371909843336049639448) (lf 7583703057) (lf 7583703057)) (node (lf 8781650092566125297806) (lf 9150666026733141884986) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 132507192107241) (lf 7305649318299359805448) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 14161207443) (lf 918813493921603600) (lf 14161207443) (lf 14161207443)) (node (lf 3825655833) (lf 9150566931048665137180) (lf 3825655833) (lf 3825655833)) (node (lf 135804653068439) (lf 1125988426656464904) (lf 135804653068439) (lf 135804653068439)) (node (lf 1702428837122097210) (lf 1126015365093998606) (lf 1702428837122097210) (lf 1702428837122097210))) (node (node (lf 8043618172539944263826) (lf 1080973869248479299) (lf 8043618172539944263826) (lf 8043618172539944263826)) (node (lf 4228309023) (lf 7895990182247599030312) (lf 4228309023) (lf 4228309023)) (node (lf 16980353243) (lf 1157554856941944858) (lf 16980353243) (lf 16980353243)) (node (lf 3252619) (lf 9224434971037418749978) (lf 3252619) (lf 3252619))) (node (node (lf 57727112224777) (lf 7895981161854204739600) (lf 57727112224777) (lf 57727112224777)) (node (lf 99135754527527676485877768) (lf 8043708253324154880046) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1630375) (lf 1126008769299300422) (lf 1630375) (lf 1630375)) (node (lf 3244331) (lf 1062964972726616114) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1206988891270283268) (lf 3309935) (lf 1206988891270283268) (lf 1206988891270283268)) (node (lf 102816619602099) (lf 7895918118056491204636) (lf 102816619602099) (lf 102816619602099)) (node (lf 14027432081) (lf 9372026965513663807564) (lf 14027432081) (lf 14027432081)) (node (lf 139104933028053) (lf 1062964969908043784) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 1237015) (lf 918820090991370268) (lf 1237015) (lf 1237015)) (node (lf 1531963) (lf 7379481342685233922078) (lf 1531963) (lf 1531963)) (node (lf 5973286937) (lf 141301338193934) (lf 5973286937) (lf 5973286937)) (node (lf 114852675792889672658419804) (lf 8781541974282720559126) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 34636696838159) (lf 1135024762163740739) (lf 34636696838159) (lf 34636696838159)) (node (lf 516153) (lf 9372080988917983051816) (lf 516153) (lf 516153)) (node (lf 8523604047) (lf 1157552658589745188) (lf 8523604047) (lf 8523604047)) (node (lf 3293453) (lf 8707664933691781955620) (lf 3293453) (lf 3293453))) (node (node (lf 8560081976655523119240) (lf 7527109330774125920272) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 50033081294923) (lf 9372080992216517935150) (lf 50033081294923) (lf 50033081294923)) (node (lf 136905372803273) (lf 130855977885806) (lf 136905372803273) (lf 136905372803273)) (node (lf 3350935) (lf 1098993771087822918) (lf 3350935) (lf 3350935)))) (node (node (node (lf 113811198713999) (lf 3408249) (lf 113811198713999) (lf 113811198713999)) (node (lf 12685058227) (lf 6862972507520915324956) (lf 12685058227) (lf 12685058227)) (node (lf 14564368595) (lf 9372081014206750490710) (lf 14564368595) (lf 14564368595)) (node (lf 1684415537855774774) (lf 6567779558648170446862) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 963870386017198226) (lf 1144001175226966046) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 138001528610971) (lf 7600896314765679738910) (lf 138001528610971) (lf 138001528610971)) (node (lf 12765696389844770185290) (lf 891801246972297238) (lf 12765696389844770185290) (lf 12765696389844770185290)) (node (lf 69827243729007) (lf 945847191547985946) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 1318945) (lf 7526956208386795044880) (lf 1318945) (lf 1318945)) (node (lf 1548449) (lf 7600977387255553949740) (lf 1548449) (lf 1548449)) (node (lf 778321) (lf 1107976778603741222) (lf 778321) (lf 778321)) (node (lf 3424537) (lf 1098993768806121508) (lf 3424537) (lf 3424537))) (node (node (lf 130304812884133) (lf 5829873772398985314328) (lf 130304812884133) (lf 130304812884133)) (node (lf 14832738507) (lf 9150485880549023481910) (lf 14832738507) (lf 14832738507)) (node (lf 132507057627309) (lf 1157559260491448428) (lf 132507057627309) (lf 132507057627309)) (node (lf 3490121) (lf 1126027464285306984) (lf 3490121) (lf 3490121))))) (node (node (node (node (lf 40133852274697) (lf 3490139) (lf 40133852274697) (lf 40133852274697)) (node (lf 131404458745999) (lf 7896026202248525037592) (lf 131404458745999) (lf 131404458745999)) (node (lf 122609439695047) (lf 9298077849736501100602) (lf 122609439695047) (lf 122609439695047)) (node (lf 140203907735727) (lf 9002650693891923230728) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 114910844559497) (lf 3408255) (lf 114910844559497) (lf 114910844559497)) (node (lf 101717107957911) (lf 9297996768450533867548) (lf 101717107957911) (lf 101717107957911)) (node (lf 119311441748119) (lf 747686057956655112) (lf 119311441748119) (lf 119311441748119)) (node (lf 136905641107641) (lf 8560181040999756775438) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 87421711769739) (lf 963865983540813870) (lf 87421711769739) (lf 87421711769739)) (node (lf 16980091067) (lf 9371909846634584522782) (lf 16980091067) (lf 16980091067)) (node (lf 9224362949183415074970) (lf 801729254693158938) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 1056893) (lf 9224263834251578359834) (lf 1056893) (lf 1056893))) (node (node (lf 161631833489447) (lf 8043492064049366286352) (lf 161631833489447) (lf 161631833489447)) (node (lf 12027664488512367419458) (lf 8043618181331607306286) (lf 12027664488512367419458) (lf 12027664488512367419458)) (node (lf 1712289) (lf 115462009045025) (lf 1712289) (lf 1712289)) (node (lf 3326245) (lf 1071972171176067110) (lf 3326245) (lf 3326245)))) (node (node (node (lf 13624270987) (lf 3211625) (lf 13624270987) (lf 13624270987)) (node (lf 16174686383) (lf 9372062965723380514840) (lf 16174686383) (lf 16174686383)) (node (lf 5436465169) (lf 9372062984415078187066) (lf 5436465169) (lf 5436465169)) (node (lf 9445818464107210014896) (lf 6567788562548890320904) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 12147957907) (lf 981863889644314640) (lf 12147957907) (lf 12147957907)) (node (lf 3825541145) (lf 9372062967922403770396) (lf 3825541145) (lf 3825541145)) (node (lf 9076798002144061571222) (lf 1157509776159227918) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 139654890217690) (lf 945840594209685526) (lf 139654890217690) (lf 139654890217690))) (node (node (lf 4093878299) (lf 1144026463994478659) (lf 4093878299) (lf 4093878299)) (node (lf 8523341855) (lf 6863008542915004121128) (lf 8523341855) (lf 8523341855)) (node (lf 14832803997) (lf 1157559254988521498) (lf 14832803997) (lf 14832803997)) (node (lf 3326211) (lf 7305658340891777351716) (lf 3326211) (lf 3326211))) (node (node (lf 101716168335525) (lf 6862972500923845558288) (lf 101716168335525) (lf 101716168335525)) (node (lf 15638012103) (lf 9371873826633658515502) (lf 15638012103) (lf 15638012103)) (node (lf 66528037642281) (lf 1044946175029739594) (lf 66528037642281) (lf 66528037642281)) (node (lf 3359023) (lf 1126015367509917746) (lf 3359023) (lf 3359023)))) (node (node (node (lf 25840603766799) (lf 3441009) (lf 25840603766799) (lf 25840603766799)) (node (lf 102266662445202) (lf 9297870667660967264284) (lf 102266662445202) (lf 102266662445202)) (node (lf 120410953392339) (lf 9150548944137946316878) (lf 120410953392339) (lf 120410953392339)) (node (lf 138555110105300) (lf 6567716508253387145230) (lf 138555110105300) (lf 138555110105300))) (node (node (lf 47832447049751) (lf 1116978477548462108) (lf 47832447049751) (lf 47832447049751)) (node (lf 4228341811) (lf 8855220868584682405918) (lf 4228341811) (lf 4228341811)) (node (lf 16711885015) (lf 1071945231530573838) (lf 16711885015) (lf 16711885015)) (node (lf 114852675792886373586534460) (lf 1071972170102325270) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 86441664369572614550798350) (lf 1117024657037197379) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 499761) (lf 8043564137036567134252) (lf 499761) (lf 499761)) (node (lf 14967070927) (lf 891803996489564198) (lf 14967070927) (lf 14967070927)) (node (lf 3293455) (lf 945864784405381156) (lf 3293455) (lf 3293455))) (node (node (lf 3959808045) (lf 7527172381168909221904) (lf 3959808045) (lf 3959808045)) (node (lf 120410416455883) (lf 9371864822732938641460) (lf 120410416455883) (lf 120410416455883)) (node (lf 1117024664621220008) (lf 141303754670198) (lf 1117024664621220008) (lf 1117024664621220008)) (node (lf 3473729) (lf 9003083073541012045894) (lf 3473729) (lf 3473729)))) (node (node (node (lf 113811198828687) (lf 3506553) (lf 113811198828687) (lf 113811198828687)) (node (lf 12416622757) (lf 8855220867485170778140) (lf 12416622757) (lf 12416622757)) (node (lf 1745107) (lf 9298276025712291807322) (lf 1745107) (lf 1745107)) (node (lf 16712130775) (lf 8707601871202370748430) (lf 16712130775) (lf 16712130775))) (node (node (lf 10330573028833030774806) (lf 1116985074618228776) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 9224227824150620029082) (lf 8855274911780210950174) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 138003542139091) (lf 115459526672406) (lf 138003542139091) (lf 138003542139091)) (node (lf 69826975227999) (lf 9002758790178584969242) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 270353) (lf 5829873768000938803216) (lf 270353) (lf 270353)) (node (lf 2105529) (lf 9371864818334892130348) (lf 2105529) (lf 2105529)) (node (lf 1056857) (lf 891810593559330866) (lf 1056857) (lf 1056857)) (node (lf 3244315) (lf 8781713118765142343716) (lf 3244315) (lf 3244315))) (node (node (lf 129754989985965) (lf 7526974227183351070744) (lf 129754989985965) (lf 129754989985965)) (node (lf 15906611405) (lf 9150512902146787754038) (lf 15906611405) (lf 15906611405)) (node (lf 131957301805228) (lf 1157559260625666158) (lf 131957301805228) (lf 131957301805228)) (node (lf 3260747) (lf 1099009165055918190) (lf 3260747) (lf 3260747)))))))
set_option maxRecDepth 524288 in
private def p34051 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1ca460a85bd17f216fc5a485e10e4e305c38d837f0bfa17ec8758bd90c960c441c68c0109a214ac36f915b912645663a2880b08e5455e06a914901a14556394872707060dfc33085b7032607528a9c72b0e4e17ec3928c130e5230542de8bf922a30e3432f514f822a1abc6a3514d83f217f26acc1ed1ab1452e0588ddaa293164c1c28379015a051a8a3c0bb000d451617c9143817209828a0c38b07b144fe6fa820f1add44f66dc84091c0d44ee01e813aa2731cac39385faa26f0be4099474f91061d3a89ad0890341426639387250d7e144c3fe50438f5642641d1473783ca1edc39b8837208544ce05d9131807a001a897c1eb203914e6392856b0b41049e29c8127028d04ae1a2812b02e529ce2ec86a6862b0c54186830914e50c565348315153d04961b8858b02e5048e0928123000d44b62c1870311362092895c1a503b544a63e7827086930d2411d81a30441449e0c18146827308e40ff41378272001409b5115889a157c88e91150b420f7c892c4e1072d191639584590c89448e2d78432a24302b4003511f8e56191288ec5330a6a0e5a88dc7db06cd40762d1901d03c944663178612a22b113488a85a0960f16bc21b4ad7960e018c0308ad6960f2c1c02f8ba8a1f743ec1b351178326077288ac3bd0865444e05680cca2230abc2da82aaa21f1d2c418510d83460aaa885c2210b62089a884c74510f1441e2918549220d43fe0c190fea20f13242c1910588de209c881c891101120b63a4882d0b0544060c1853f028d43fe2a18146a1fb16b47bc50fb8fb2226e44e889aa1f322443e750f789ce1a923bfc86f0efd43d62688472a1e70bd41508260a1e3177435350ef84820c840c981f8a1db061486a8599070d43ae0c98321051543a613f8198a1cf0b440cb50e58a821bca871c27f21c306fc0cb50df90aa1ee286ec27904bd436e27290d4a1b309e4066505387b2414c0f350d7830a13a408650d5830a0432445c8231115434e03687e921a321bc3ae50cf8162001a383c71d0e0d43364488784a1971c8c31990c986ce218443187dea18f11fc23450c590de221a861c89d1021430642d8805913a201285fc7b3108b220c42250bda0a60f6a85dc1e50e5f1ecc39788450be142e639788450bd542de844819c97a720d42d1476f90aa1dba094c5930b160e141b881290a3602dc0b84bb38e561c9c3928bd717a6178c5d950b58b26162c05e80b90a3542ce84983a0a163208c3f650afa0c60f72852d0a703d11cd639a8002a06720dc39b9032922f08340f447fda14a245c39387250d820b5c1c4872b0ffa18ac1029030a15716642c5847f08ce033c08284c28ffb42ac20187270e4a1afc27686c105ae42941c4872b215e1cdc3db87fd03ce0f740f585fd03e2370a857c389204d42b601f87bd815e001a3a0c7410f7942ae48b87270e4a1afc28790a50d820b5c39590a9040a0834315842919ad42a61c49030a14b245c2d787270e4a1afc852900d0a1e3692852c7270e4a1b0416b86bf09da429481850a78f761cf6001873b8e7a1cea852c5af0e561c94102820d0c56333c201842916c63672851c3dd2143414c0f4509f97a20e8284ec7410f55426e3d583a521331d043f7475b910a1d6a84bc38908162d8a399c733034141ee149907b20e942560ce90938fda208c3d4509187620e4a608c72b0e5217042e18c10a04321bc3fe49178e4e1c9448b86be8e5b1cb4001479f8e821e7a48bc5930b16245c28c819b0e4e1c941c183710d820b5c1118dd9041e403c3db8737106e423c6ea9021209e3742810c5a920420e246d2508f8e561c9c842508da0e61eca81dc00320760642845c20f03c942262d187a3110a20d2843c0ab000d42161fc85faa1070f8c00350818426068248bc7270e4a143c48b86c0a0ff380c2048db4a0fb0a4c833c5a320ce0952399c7a30e661f1412a507b834240443e2507984a21f1439987a3033d41de1488d12a0eb0a4c12a48399072168a3e1c7c320e7220c3cb506fa0de41c683385a2a0df09a4129475591061d52826c38b209941b680d87fca0d71ca439384810cbd41a62d1825320cf20e4832c8550f91418e00187fd20b721bc39a491785ae13b43958727122e371c82d85fb20be37d2830d01f03cd417e0f881e70f761cf440083f107b5417623f8396a0b7371c1c5905987de413282bc5a71c05245e16b8916a04719c45ea43db87160f6a48bc917204620da48bc9170b66415680685a2a09f18bc827491783360dc41c182230b460e2c107891696c741241ee491f8e561c9c48f8b62a0a71eec828c8231001413e39589210b45413682483daa0971ed439987a30339412681487fca08f0984822c28d03412f4681a87fa923f1cac39385e70bd22f4248bc19b0e521c941bf83711b9a168c80689271246245c33582b3095e247a5b1cb630bc62d8248bc7290e4a245c493866d1245410e1c585a2a08302d4003503f84fa198281ec00320771e5c441872ca073168c1d29037906a40d644287e6a0671edc0f350318b4640740f4502f90de1eda816d01503d140ae0d087370f4940a639b9027906e168a812c1f107e22de2811c7370f6e403a810cdd9201e407e2d1901d8f6e406e4378836a033083c80bd00f202b0684809c7b5202322143d1500f841e07a2806c38907163672805c20f1bd140266ec820f1ad1) (ReplayFast.packedGroup 6 0x310e08280ab01ed300639587270e4a30046218c869bef1ca4393903e995702a44f84c598b862d525a7c5bf169d315e3948727018e03143334c538e521c9c3928c890cde31da621c5e71715300639587251801305639587290bbe1c946428a3d16aa31242e180231951304e6cb90771af130062f185e917112fee245839697f30aa43464bdf879e0e4a3b6c74b0ed92f660d78d6c96a3007465446618cc22d4489c81fa96ff0b0c8754b518cc244e4392872718b61cac62b8b7f0bca3562555c39d13d740dc2d14661a2720e0c1bc81ff0cc21c943958c5722721c9c62d8b7f0bca37dc3fcc28903311986392872918b21cac62b86610b7a310c2df8b51155627ac3938c5b0c9619245ef8c5303262dfc02587f8955716741c28383005a02a2330d1390e521c9462c872718b61cac62b866117be2fe45fd819317b22dfc55585e51bee032c3248c5297f744e41c1837903fe06525fcc7250cc20a245ef4bd98e4a19845ef8bf90b3a0e141c18193039e2dfc054804b13d5198689c87290e4a31643938c5b04c6192c5ec86611bed2f66392872718b644e43958c5707060de45ec4bf986f244e41c187250e56315c3938c5b1bca2f662f281ff16fd2da641985a29693168c83683d893ab00f4890485f8772180a3fcc0cb15551ec63c288910ee911c63a3886087730e0c1bc81f884630e0c1bc81fe83f70e0c1bc81fa84131cac39487270e4a1c6c60b8c13182a11c45fc844509aa16f45fd8a2502fa0b0c1048b690462179431a885f0e8a1ddc4ea8102841327543928729182a1c9c60b8c010c962f645fd8a2505861cac609847117f216f426a844504120e0c1bc82030312064c1dc8b490ff208d40dd874b0f6130063928729182a2fec51282c30e56304c2388bf90b7a1354222871b0d3221f43a387f5077227563928bfb144a11c45fc800f003e454c4ea4bfb97f61c943958c130e5230542388bf90b7a13541048727182e1c6c1c18379180232ac0648bd906220af434c887704061d0c0c4912899572fec3928729182a1c9c6558c16980330045fd87250e56304c3948c1504121c9c60b8b690bca37dc655c64b01922f62600c48b17f711c41ca48798c1637d2238c72508e22fec43c800f0b3a0e141c180a922962752238c38d0e4a1cac6098729182a11c45a485bf05821c9c60b871b1bfe3002238c471041232ac8a88df6a1df1ca4393865e99571c943948c150e4e305c324838d180111c63928727182e45a43948c150e360e34600864909a214ac65585bb08e132ae43c800f0b3a16641c1837f21dd2a362db81da90f308243928729182a1cac6098727182e0e0c1bf88790b7616fc5a48a8d195607742f285e316d22fec0c9838d17b2199c3258cb0951b1c943958c130e52305443c85bf169200b44ea8a8d17f6452e392820907060de402781ff16d12a36392872b18261ca460a88790b7e2d2401689d5041216742c9838506f210041c6914b16d2012c546914922d7051c8b0c041000d452e392872b18261ca460a85bf16920824393838306f2080c8a581930ccd43ae3b387450eee040a43cc87922d243ac8b051698e4a1cac6098727182e17945b482090e5230541c1837905820af45a48bd922cb064c10151618e4a1ca460a8c010e4e305c32491610cbe32c28b0c7250e52305460084d10e4e305c324871b0d3221f43a387af0e56304c43c85e516d208241c1837922c2080c1e781891bd606ec3338193169121e61048878a2c308d411b8b49005a2752875c2090e4a1cac6098727182e0e345fd85e310f332ac1e78de48fe31aa418042098e4a1ca460a872b0e4e17ec10484d109aa43ac600426d846e18d2104c2090e561c9c2fd826d0bc21c943948c15182e1c6c2c9858b10f219243258c0117b2032406583f9071a28945468bf902fa14c418b87f10e861e1444781430dba043c28c8c0f09ea36f23f8c7250e56304c2228729182a0b0c0be871b0b32162c3ba87f110ee03fc1da869701ae124433484bf181521e613685e10e4a1ca460a872b18261c9c60b871b0b3a0e141c18879151a14c418b915f0dbe0d8c16082c3111e2d24512874310ba18d4222844917f2275401780a890f31cac13685e10e4a1ca460a8c130e36458434c887710f221fc3a187450e92223c42f877b22ca28940be8103001e454c4ea9167846e112431a51658e4e1c9460b871b018e03146008bd90a56458e18886dea2c30b0c15e8a25018a2f628afc3170a621a6436f88771aeb224444742098e4a1ca460a820916920b04393826d182e1c6c6ff8d74a2a716741c28383015143ae1c68bf89bff1924268852b08e31a64238910310ed35d623f8c00841341ac392915321d61c943948c1517f213543958c13088a1c9c13685e1182e1c6c1c183710c960af46f586990b56169443c8d751bfe1d1442f86350412088c5cb51538baa1c9439587270bf645441368729182a305c6f5864b21d743ac5ec51518e521c9c8a850ef83b616dc1e950eb8e561c9c87785fc84db1c943958c130e5230542de8bf90b7e2d242dd85e10e4e305c38d838306fe454c875824d0bfa17ec1c68c010c9214ac8a581dd0312064c5ec8311057a09b436f87d122bb21ec449514b8e4e1c9460b8729182a3004324872b182616f45fc85bf169200bc8a590ef01a11df63a5877ca1d7454c392872b1826)) (q (ReplayFast.packedGroup 6 0x14c438d80e70bc21b7435489f317c21e140bd837906e209e417e814305da30ea073c0eb011e1d0c40487270e4a1cac64385310e5232143e7838d01ce31b23e7c7250e5619841c1837900aa07fc5c440eb81d60e52266c5e10b3a164c1c18379008207fc15cc401180219820adc7270e5616742c9803f0bfa1002075c0eb0312023c3a187cf0f0a1c9c392872b190e0c5c298817b0e5232142ce838507060de41b88143021e09c45f0815b13e2029413c80c3000e01bc17d91171655056e39587250116012c0ad8b8884e3192c15e827082b7064c01dc0c9007503ae04787430e4e1c943958c870e5232142ce8385070602a44f880eb18da056c3258be100962e240c982b90192305215cc7250e5616741c18385015227c40478743009a1984075838d18d9056e3958725011e1d0c0758c6d091611fc6ed40eb8e4a1cac4048727190e14c43948c8501cf192487a4091809a1982047c7250e5605ec3948c850eea023c51e84d9058603fa047c7250e56023c5f087290e4e024463a80c90cbe343a048c7250e5616741c28383012227c408280a881231c94394872b190a03ac63984cd104e1e343938c870a6205ec38d815b06ae0ae410480e7165615542c1809102c1056e43b87250e56023c5f08729190a03ac63984cd10421f6c3938c87062e05ec38d837906e20d9c63a86950cde08240738b2b066630ec12b82fb021e056a410c72b0e4a0d8c119822f16aa2e2439287290e56321438d8c75020a208434c40eb8e4a1cac0478be110ee1f6c3938c87062e05ec3948c850e3616741c2838301d203ac595820905720cdc1b38c75020a03240548c6d13e21344119822f0d322d545c488218b761e2a047c7db0f1a1dd439387250e56321c18b817b0e52321438d859d070a0e0c32582bd225228f44108575099a134426a8c7318da31248a580e901d62cac104833706ce058402e80a5011e27c28a5c48b1a1d023e39587250b320dfc1ac8233011e2d540b0802f165603a486a415b904e1e3439387250e56321c298817b0e52321438d859d070a0e0c337820901ce2cac2aa858302b6017404880a513e1208639287290e56321415e8727190e192c38d88770d321dd48948a3d104e1c9c392872b190e1ca4642864b04c62084687909f8916199a410c5bb0e4a1ca43958c85057a1c9c643864b04c60c5c298817b027a1c6c2ce85930b160e141c1837f020a02ac05489f1009a198489c8c491042111c0ee85830312034c13887d108fe1d143c3889302861b6c08784f3213d44e61c680d2a2530af40bd84d901fd445e0888c3a8f5f218c3d7510786ce04043ee910590f61dda855c7dd06cd427e354851b18f941de1bf8379015e0a2a805c77710f61d9a6e4cc6d01962f8263ac7270e4a1cac6438729190a19243258c6d01922f8262cc2111ae51f4e44e87d296a3146c35486da969f20bc3bd4b2da01635b255fcd61041e36ba51fc03f000d27ce325916290bb1d240be877b020520863958725104216f462c48218e561c945a78c488f170e0c1bf91168ed316fc5a847478b06057c6d888248afb164c1c2837922d6033a203c583080b1ddc43d882886c31d1c3b4426d8e962082015c46d0e521c942ce838507060e541b0826d02fa05fc51f89f3005602a2136c7290e4a0d84236839522720fe4295859d0b32162c1c2837f06f210142ba857d0992134c63a8a3f080e09b4087885d097a43540158469000e27cc84f8127026200f45968abf187e10cc1998317028631a43c180610e9a1e2c0af485d8e4a1ca43958c850e3616742cc83850706035c08280eb01d202a41e98209165a27cc2dd83371b9109b639283610e5210142648c75080e134c51f857d0aea1cac642846d072a44e41fc852b0e3616742cc85930b160e141c18379028e2afc18b90770a32147435487fd0dba223c3a1885d220a42ac05483d313e616ec13651058e521c942ce858b0b5a16d42188d731ac235942048c68a0ef101c39487250b32162c640907708d212f283bc7250e521cac642871b0b3a16641c2838301ae041407580e901520f4c1048b2d13e616ec19b81131b9308dc31a815d10b7216c6d8c89d0f15101e2cc858b016202ac25e44058e521c941b0872b190a44e41fc852b0e3616742c584071b6230fc2028583087a112463489f3086601cc03a8007165a02b40589149157e04446974405a2720fe41b084050b260e141bc85771b92051c83b4dc98e521c942ce858b015a3724640909f165a156463491310865427e056812d000d372639487250b3a162c2a5854f18d22cb4219807b000d36c689c83f906c21014203852b0e521c9438d8db1157e37242c19077021e050c3c38745101611ba83bc52b0e521c9438d85930b1641dc640851d0d5211bc36e915d101541de23687290e4a1c6c2c5838506e2441c2a78c75165a05c407480ab019d372639487250e563214393859d0b26162c1bc8371087a112463489f3086601cc00380ad016202bc17f85190d7d36c62c9838506f2048c0a344078a564412202c7290e4a0de418b830d157e30fc09190fe86c311b41ca83b122720fe41f7852b0e521c9c38d864909a211cc404880b0e861d1441388930dbe0d8432f900d0e3636c46e48405213e0f62202c405080e160a836c6770f8a21b6442886ca07f07040cb47398e72000a6ffc2950411) (ReplayFast.packedGroup 6 0x3f40fd4029805207ee01981c58b3a0e0c1c280a480531c9c392858b06e20e140ba8b2f02f200ac6258445001e1cac394871b18ae177c0e281cf005227d411b8c7301321dac417886503f617848b341fb99861c9c39281fb171607bc66e4c738e4e1c941c1837100be08845eb4c578e4e1c942c58371070a05d4597859d19b6369c682814b1a6602b4003804118ad312621c8229189131b61148bd698af3704219840b18d53126393872518d600ac5eb860b0e4e1c94635872b17ae18ac0318ce0982b20bc3b54be1898631da5c4c10514812d56245839496a3145c28d83e3224102fe05f8006957b05c459785a715792cae0308b2e957b1c9c3928729191216642c5837f06e212fc1578c77041219bc06f8d12950312bc07a4a7580561c9c39285e500962b02530c3c1072528f61e0803693e31cac39385b70b5216bc2fe89f08187030c00349f19ae635b43178d6e937b1f3c55d8aa1022e29823e7c7cf160a044c61a498f9a7618bc699488f80561c9c3928ac115762a8435785e31bf921de13e825e90bf108c1f646038c060bb41738d989043045c6a348198e4e1c9436148098e4e1c942c9858b0d8214723a5c74b0f29180e6a382e91a41123e39587270cc2180c24747f1a19218d23edc3c100691f4601587290e4a30fc2df8b4c8f9f04540888b268f131c943c48a808f6335f468e878b85da079a3c4c7270e4a2f5c5e6914f174d1e1e08a8d468e870bb45d3448f8e4a0e0c1bc81ff05730ae44c7805513790ae6026804f14e903066b68def05263632048c48b21dd023e14481f880571cac392859d0b260e141c18379011e2af48a481470182024462b802b000e00f40528271878200ca015c3790b260e14392872b011e2af40488bfb028e45243938c870b3a001c26680410802122c0158c6c81230de42c983850e4a1cac0478abd0122051c8a48727190e001c0918127187631f435786c31c15030606087270e52427c392872b011e2af406590ee81831c94395859d07060e1405489f1012232c40468ce30e4a1cac1c2859306f2023c55e8147007a452400340918e4a1cac0478abd0e4e321c3948c850c92192c6e4408f8e4a1cac2ce8385070609c405489f101221c94394872b190a0e0c1b8837906fe023c06b827121da28f416184d90b3a0e1405489f10e4e321c18b85310182192463687db071a312400f82b88183123c2ce80c10b2610042f087250e521cac642838306e20de41bf808f01ae09c48768a3d058613641c280a913e204f43938c870e3632c48af801f003a16ec0258c4916aa2e241c6878b01a9123e2ce80c10b2610042f087250e521cac642838306e20de41bf808f01ae09c48768a3d058613641c280a913e21c9c64383170a6205ec38d85990b16191c83586df111e1d0c41388770d2a19a425f8c73091e329c04a858284e31c9c392872b190e0c5c2988729190a003c3e78c6d0fb609c451e84d90fe11d263c281aa8e8b0fc469442b982f61ec2138c7db01821c9c392872b190e0c5c298817b0e52321438d859d0b260e0c1bc8c7501922f840a187870f121d143a487d1112e09c436f81890bc2080c15c47db8182023c06b872b0e4a164c2c5838506e2043c0b88b2b022631f423f85188f9f030404780d70e4e1c943958c87062e14c43948c850e36164c2c5838506e2192426887db021e05c4595811318fa147435487ce8fb71c94394872b190a13443938c870c920c5c298817b0fb51fc60bd82c30f63040c3d8814281830304056916101811e161bf83712221039e0bd80e68e9b05ec35480e789f620643a68783028503061ea808f01ae1cac392858b070a0dc40b88b2b018231f4089854f01ce28f439287290e56321416184d90e4e321c18b853102f61c6c2ce83850706050c3c287430eea209c0818583001e025465540e78e4a1cac1b8858b011e035c1c281711656153c0898727190e0c5c298817b06f231d40a18d3f0f061d3440c84fb0d521abc61d8df705fd030639387250e56321c18b853102f603043f88a3d18ea050c69f87890e92225c07347f18e4a1cac3948c8509b203043938c87062e14c40bd880918da19243edc14322b21e1a060c7250e560dc42c5808f01ae0e140b88b2b06f2044461d80c118da1fc43ed40c18e4a1cac1b8858b011e035c1c281711656202451e814b18ea030401f83e317f6338a060c0c1000d2026392872b06e2162c04780d7070a05c4595859901b60364639820908be1a2c25f40c18e4a1cac1b8858b011e035c1c281711656044461d8727190e0c5c2988729190a1c6c2cc8379015e0bfc354850f0fb631b406180c117c228f432582bd09b2036c36d8c73111e12fc3a1866910ee1a523edc7270e4a1cac64383170a621ca4642871b0c9213443e7d15b0db5056e1bc838303f21cac39386610c0630046ac40e7862e14c438d85930b16191c8358b50811f1c94395838306f2039c04781f91711023e39387250e56321c298808f0e86039c38d8729190a223c3ed85e113e62f8418b86df0c8e41dc3e7859d070a0e0c0f5804b13e202940ad80068fb71f6c392872b06f20e0c073820303e22e223edc7250e560de41c180e7040635645c447cf81ce1cac392838306f219843e7820300aa2e223e7c0e70e4e1cac42f40eb817a001a073c72b0e4a1c9c6438729190a0c5c0478743111e))) (q (q (ReplayFast.packedGroup 6 0x17e41cb426b8162082e240846883f70b0c26c8583080a03fa0e2c5fb03fd04362db8222805300a40fd40918b3a164c1c1837903fe1004247402980561c94393859d07060e14014810d06f2164c394872b012200fc0e280a913ea112411b803d028e2b040bd85a90b7632242c583710b5616942ea822308622d5c5eb8c6b0582182c69d8d73027e082c86541fb8052043401f80910b521c9c392859d0b32162c1c1837118960e5423f85a70b56169425d8223086231dc5eb8c6b07362afa0e2c3cf0bbe0e4c0e7914d08010436086800682b3410c0cf410d81221c9c39283850b160dc405780ab016202b455e40918052017439387250e523224015859d0b3204340ac8c6f09a202442de85bf18962d5c1e9802d005e003c0fd89f5148205fc2248b7f013105660ac8091838a024400341c5816237420acc10d0052017439387250e523224015859d0b3216f42df8c4b16ae0f4c1c6802d001e07ec0178c5b13ea2904220817f02b10246086802900ba1c9c3928729191200ac1c2859d0b32164c1bc803d028e2b040bd80910b7a16fc6258b5707a600b400781fb005e27d4520844902b30b0c26c90eb0131024639387250b2600a41bc8385007a051c0028383038a374423f80d304f20242086c0290e4e1c943948c8900561c6c1c285930b160de41cc810d189611142de84d5076a323c3f987f510f6218c414880d02b2001c01e803f1a66051c6e08ac10282160c2788c830a3211fc2378c6e82b302bc01587270e4a1ca4644810d189616f40e2912100561c9c39287291912312c2de8d331b1a1c9c392837906e20562086c7270e4a1ca4644802b07060dfc1e0810d0b7e2a345ab415790122062086c0290782055c3938725070a16742c9838306f209ac5ab810d015e09e400380a9007a27d40a38ac1227215f2086c37f191e1c9c39283850b32162c1b881c5000e448405581711a0a0af40868a40857b1c9c3928b2f00520e641bf837101b2125c60b83a7221a02220e2cd8d00521c9c392837906e200f40e2415985f60562135c1570e4e1c943948c8900560e142ce8383035a065c1358a410ed202a44fa426b80521c9c392837906e202fc13c803d1b1a071617d8d3302b30b9c62041578e4e1c943948c8900560e0c1bf837903ba2d5c2df80919aae07e40f68b8a8053055c01480910e4e1c943948c890b6621843b34157805216a439387250e52322401581570b7e2d5c0e2838306fe00a42db81d482af0714393872507060dfc6ab8157195207744088bd916ad055e3b5802907321c9c3928729191200ac62584450b7a135426683b70fea218c3bc8861191e055c52082c30205055e392872702ae2f8c01587291912312c2de84cd10c2323c654844509aa00a41cc83b70fe621ec414871b070a162c1b88105019203140ba8d0518de2b0459781590a5a160a0abc4cd00561c9c39287291912312c2de88611952071464780911bd6355c22284d500520e641db87f510c61de43fb882f0fc21c6c1c2859d0b160e0c1b882bd04d6040c520810502ea34145978157014a0d9c11b89f490c316a401444cd8e4e1c9462581c500520e142ce838306fe003c05389f500422d5c2d481dc838b00a42d488110e4e1c94266859d07060e140e280a713ea1ca4644802b06fe076c5ab85bf011a336a408c5b700511d9e6718cdb0d22339a24bc7270e4a1ca464484d9058602441bf837118ee036c2aa8d0f01fe1dcc44e8811092e19a43488c531a0a305c2d582b2899b071401487270e4a0e142cc837f0ece04342668a408ecf16a43b3477ba112067a3bbc83d0b451d9e0488cb10e4e1c943948c8900560e0c1bf8ca90b7e1a445ab8cb503b612e45fc44cd80561c94393859d07060e140e280a713ea08dc3948c8906e203f43bb85bd0b7e312c5ab84cd0c0a089c64b87250e4e1d9a3bbc1c5005216a465441c5838a1dae1e080288ecf08445eb457d809a316a11ac2c103750716007802907321c9c3928729191200ac38d838306e2312c22285bd09aa0edc3fb882f10ca16a466d81c513ea00d411b81c10c6635b4302821318d900a639287270b3a0e0c1c28029014e27d42cc857d046a0f4a2bec7250e4e16741c183850052029c4fa8729191200ac62585bd0afa336c0468ca88afb1c94393859d07060e1401480a713ea08d62d5886080531c94393802b0e52322401485bd189616fc5ab802d13ea00bc0fd800f046a07043b58605099b00ac22487270e4a1ca46448a4109b20b0c0be871b02061dec41788650c6213345608a75009a2e2c62d8193071a455a266c3850b260de48a48147099a001a11ac02b0e4a1c9c3948c89005216f462585bf16ae00b44fa8449005e290426c82c302fa16740fd800f01220e142c9858b06f2040c3bb887b0ece026411a915720ee001c067857d028e10cc08f8b2b18d508d6393872507060de41c68c5b009e07e45c5402980520f3c11a48618b4a1daa11ac02903f600ac39387250e360e142ce838319b6369c62482350c66112405289f4846b003c393872510c2218c11a8a41020a315a11ac77910fa323c6d387270e4a1ca4644871b0b32162c16184d90d2e0404334849101ae2f820fdc02b0e4e1c9411a823716ae00b44fa40298e4e1c9401481fb1711312639387250b3a162c302840f087231aa3b5c59d0b160e0c1b88c4883f7) (ReplayFast.packedGroup 6 0x35cc2db90971b5d01f6206840b1ae616dc6d7407b870601741b8822707aa164c2c583790602147403d807d173630841088bf880fb0f542c9858b0a3a0e1402e8125081a2fe457e8065173d01ee1ea85930b1614741c2805d024a1c9c3928be30422103455e8bbf177a2edc356882080e31cac3938725070a164c2c5837906e201c4039815b007a00fc03d81471a5229fc6b287fd060214746e78861137a0bb42fe8dc303e201f253fc59d0b1616c44ebc5b7086121860ad803f0b3a164c1bc81eb007a01c40398d29070a051c03d87250b160dc4180851d1b9e26f417681e70f6e21bc41b87b11b8e10c437b85b31b991ec62d7905482b701c4039872b0e4e1c941c2859d0b260e0c1bc837119a601041f083e5014a051c65f85fb0d7e07fc66e8ce90602123c0f8815785da01f65c386ab16e101ce201872b0e4e16742c9858b07aa01e401e807300f601f40ad84310b6e0ea40ab85fd08020e4a0abc38b07aa1cac393838306f207ac0ff85fb07de0f6440088230f76079c0f282d702ae1ec20adc72b0e4e1c942d8815b0bfa21843fe86c10d7e35bc16b84ed20bd21861ea859306f20e140a380910b3a10042c58371060214744308a7f17c22abc4eb8b6580962a42557c3d50e8a13d45ca4a7f90c216741ea859308021c9c0ef881917621ab4629486187aa164c2c5851d0e4e21843a28b9509ea2e1a430c3d50b26162c28e859d0802315c629481987aa1d141768b9482b70e2c395872707060de40ff85fb07de2d2203cc59d0b16204421b40718e561c9c392807102b600f401f88190bfa370c0f88078903300fc01e87270e4a07ac03cc81900f21ff43608d6505ae16dc0f3900d203d01e601f8dc7007a34a42c98379070a051c392858b07060dc4180851d1b9e2184111807916fd21866948dcf05da164c2c5851d0e4e218437b8dcd0b6a359410789e9973e1aac5d248618e4a00ac3c4860b184d206669480050e561c941bc83710b6216b43158d651b9a08143fe83011b9e0bb40f4857d0f6a361415cc88504c21e8c822415b80e21cac3938725070a16742c9838306f20dc43fb822719c2334c02080a5028e056c2fe8cdd03e20ae443086bf07c6123c40c8b7a90c332fc392837906e233a418082ed16b22dcc3068b6c85731cac39282b9123e18343048b8082b70de43958727070642140ff40718e561c9c392859d0b260f545c585fd10c200f420089e900e21ff436086bf05ae13b40ad866107b6200441187bb03ce07a439b860d0c12313a39bc1f11be9056e2c98379070a051c39587270bfa0e0c1b8887902b6081411188090b6e10241f88daa82b71cac39385fd10f20f5439b815b155e2024303805514fd2abe395860d0c120154557415b8e561c9c2fe859d0b2610041c28383012230040ad80a91ade2a360e081948e6f0e2c39581e70f76208c40083dd0e6e181c3068b6090f30fc46fa47378e4a00ac600887916c901c64f4859306f20e1401e81470e561c9c2fe859d07aa10042c583710602147462d8661189a2fe45468c170c1a01c403c8736951b1cac39385fd0b3a0f542c984010cc22a345604c4d8cc21cac62a8c1d189a181c5f14c5b87aa164c2c5851d06f20e140a38b950e8a0bb427a8a9900aa2dba4f4c03d0e561c9c2fe87250b6218ac102807100f21cdc3fe86c10d7e35bc16b84ed07e242f40f4473787aa164c1bc8385028e02442ce84010e4e162c1b883010a3a1cdc6298c5713d21aac3588c1e93d32aa402589e898af2dac3588b7898a70f542c9858b0a3a16742008d471bfa40940f88b6b022e2b3239bc3d50b26162c28e8379070a051c5ca87370e8a0bb427a8be19532012c4ec47458e8a34da5c3cb6f0d5a2e1a5cac3f11bf921865c583d507060dc4408822719c21cac39385fd19ba0f542ce859310c2100410781f107e22d6a5c5cb9503d61cac393872507060de40ff85fb07de2f845c586c10d7e0b5c2768c51a17a079a5c5c1eb1716164c01e837906e20c041c281470e561c9c1c181ff0bf60fbc0fc8b9503d60014625880110461eec0f390dd0c05312e1ea85930b1614741c583db07b22fe460bcc1718931834305802a982f1cac3c48607174229fc358878697f334ec27a8e068f631ec41078be39a760bb47034be187160f54394872507060dc4021822719c229d46748bd907b2102466b8ccf20d616a42db85b3198e339c3b3820f0dee2f525ecc38b20912e560f5872b0e4a18ac5c5c2050e6d270e4e189e500ca2662430c59d0b261cac39385fd0802162c6698cc719ba16c42db83f1086e3384667840910c12e2602a898c96ff26f42da8b2b8dee373258bc06100c62b72560c72b0e4e16742c985fd080237f41f88860957b1cac3928b17162a182456c4a8d8d56314253ac7270e4a1b0409886be93c3168c81b83a090c319843958727189e20663038b770bca3142408c59d0b16448c3fb480d95ae27823aec14b00da000c82d875c90130e2c85147f78e561c941c183710c5616c411047f582f60afc08147f3848602923cac61307b2414442b476b8ac21c623b4cb9520462f0a2bec29305d213e60d084d5a026078a266c32b0de1125e22985350b41111639186328883116c05244058cba14f437743b78e4e0b3c32c86a2876b02f4235439b862e1b72160c4dd0aca11342d0426d82ba13e41368794857b)) (q (ReplayFast.packedGroup 6 0x7ac0f287bb104620041ec8c4b021a44f2078c07b1c0e0de41b883010e560e0c07881e90f76208c400812d0b5216dc6f982230c5e2e82096c38b0e561c9c2ce858b086244f46128c230bc60f62078c07b1c0e351c2c9858b0a3a1cac394838507060dc409685a90b6e16cc6f982231c1e18bc5e3802b179e045c335866d15be2f045c980f102e104b670387290e4a16742cc858b07060dc4218913d00fa18bc6f985ab0b4e088c7078bbb177e2edc335866d022e2ed45c78ad901e2130a03ec38b0e561c9c309879518ce21442f488850f6a079203dc5af201a01ec6e78d2905da40c203dc5af201a1cac393807d0b26162c28e85af201a01ec81882ed1a6e168c41b886f0f6e02460f881e480f71cac393807b00fb44bc2fe407ba06237f42d78db90b6235f42d6837906e20c041bf8603225e412403d8de3017a0984235828d0566123407881a10f52208c3f683a506f20dc418083d718a501ee81283ef07b501ce102837906e20c04395872700e601f41c5807b0bf60fbc87f9049189501f62c9858b0a3a373c6948dc705da083c6248d6514fe024203dc0730b26162c28e837906e20c04395859d046201ec03e812d041e3124048843114fe27c468e813189ea30ba096c72b0e4e37d45fc8b6f185e179461940918e4e1c946108c270d56309203ec72b17c6077c176820f1a6e34742d585b714fe263c6928409170101ee11880731c0e083c6be85b714fe44f45604073840a1cac392862b10221c9c03985fd03d601ec81987b080f71cac3938811040a1c9431580730bf60fbc20185af201a168c41d882310020f646e782ed1a5101ce2c98379070a051c2c5851d06e20c0439587270b3a0e0c0ff840100e601ec0ef807d025a1aac0488c39183e179c6e1412d9532015460e40918e4e2abc3558c1e80fb07c46fe407b8b3a164c200858b0a3a1c9c03d8b6f16e22dac55786ab1b9d01ee2ce859308020de41c281470b16147403d874510320bb46e7407b98ae2de43c38a6c80e716742c9840106f20e140a3858b0a3a0dc418087250122198444780750f9e1d12038c72b0e4e1c941c2859d0b26162c1c1837906e201c402e815b044e01ec36086bf14ea04ac03983e507c602940a385fb03fe123c5ae87270e4a01ec35f80730a1e056c6ec407380f629d43fe87250e4e1b0416b838300e201741b8815b044e01cc395872900f2371c6b282110b5616dc0f48dc1201a36743da840f110a2ee45dd87e70b7a0e8203dc38300e201741b8815b044e01cc39587270b3a164c03d804100f2371c108807d0bfa10046e18bb303e22af203ec07302b601ec0208dc700e208446e7805d00f20e0c1c2859d014a0dc411387250b1607ac0f287b50f6e221443787e7106e01f40968dcd0dee2efc4e5812500c204ac570412d80e201cc0ad8dc70422017403c838306e2089c39587290b4e16cc6e0900d1b3a103c1d08bb90b7a2eea092c72500522f343578ba680fb01046e7805d07060e142ce80a50e561c9c098812d00fa27245de86ad173501f639289270b4501ee1c1807100ba0dc40ad82270e561c9c1c2859d0b26162c1bc8301038a17f443c80a5028e049421c83e107ca16dc247886100f60844410807102b6162c2ce805d038a1cac39385fd10f2049421c85b707060dc411383e107ca0de41808385014a164c0a3848f00f601f44308211080600143018261051a055c84041258b260de41c2814700ba0e0c2ce80a506e20c0409282270e562d841f187370422247c3c48b4915791cde2c98379070a051c69d8be30e6e29a4565811316dd2d862c98379070a051c02e83830b3a02941b88301024a089c395848f10c22d761088abd13922d264e2804b14f5272630389c900c22b7a55ecb610c0e2d72430c59306f20e140a38be30e6e2dac534804d135d0716038805d0e561c9c1c1837910c201e41f081c490c321841bc838310f20f9c1fc81fe937f1c9c7038be313d1247e3c4872b182e181c5e3487980e2017402148618e561c9c2c9858b07060de428e83e30389056e038805d0e561c9c39283850b3a164c1c1837906e216c440887f70c4e01041f083e5014a051c2fd86bf03fe0c04247807b00fa08340ad882194ee012c4df415b80e216c402e88110e561c9c3fb83e10bf6189c02083e50e4a1afc1c1837903fe0dc418083850b3a02942c98147091e01ec03e820d080600143018261051a06840abc7a910461d7c035806d02ae045c3588d4682af012c53e407d83e235ba03dc38500ba049403d820d16b62d7c5648b59123e045c69b407b8e4e35f40ab8d1c80e701c402e872b0e4e1c941c1837107aa01cc408822700f629d40ad807d0bfa2084430873704222b045df8bbd0d562eda430c72510c22e0a03ec38b0e561c9c1c1837903fe17ec1f78b4903d601c402e83d510220e2c03e820d2039056e038805d07060e142ce807b014a29d41b883d51022089c039872b0e4e0de4093813102b617f4048882110c21cdc560887904222e6a43cc1df0d5a2ef2430c59d07aa164c200872b16ee2e045ae860910f120862ce83d50b261cac39385fd08020e0c038805d06e22044113840d00fa21e439b820d16b5056e276838b0e561c9c1c1837903fe41642fd407b80e201741ea881100e60e2c393872500f61ff436086bf05ae13b403e83dd1002208c3dd81e90422) (q (ReplayFast.packedGroup 6 0x16b43c485a51ba2378c3dbc5ad0b620dc41bf82ad0f9e0ba46c441258b620dc42d6837f055a0de417e872b0e4a18ac10285af0b4a164c2c5851b0c0604943e787b7215235823e7c5b10b4a01c4395872907060dfc5f68bef0b7e16f459f8be5000e076c094802d01051ede2d685b100e21e243d8c0b7000d1e266098293052e33d2247ce0f20f63662092cd6d01821ccc6c6410d8b6216bc2d685a506fe0dc466d8ccf021a03c42d785ad0b62331c2d28cdb00fa04920b1c72b0e522d145a385bd16810496667838919ce1cac39485990b1632ec26182970922301c60285bf0b7a0562086c389198e339c674872b0e520dfc1bc837105fa332c156829305d22fb45f782090b7e16f4335815881e30acc03ec071208101ee146913480e701cc038872b0e4e01ec03e8cd31b9e371c07885ab0b6e16d453f8dc1201a373437b802b0c5e370c2fe81eb021a04940d485a3106e21bc3db81e305ae0ba48a18d84824b37346ce87250b32162c0b18cfd098612445e2410d9b9a367439285990b160814624816319fa130c3e740f180f6371c038859d0b160e0c1b882231aca083c07885b30862058c2478cfd1b9e0de41b882fd1b0a1e141748291171903c603d8dc71aca083c6e780711b9a1ec4092407d80e601ec2ce858b01e2169c2da85b308620434247807107060dc403d85b5044616742c585b30862058c39487250b321e14346807d097907166b98d0b1b260ba40adc29120cd055e703820f1af904361c1837104460e2c39587270e4a33a46708cdb198e333c1078409177e2ef45dc86ad0c5e056c66e40f1871601cc03d80f1021a16ac2db8a7f0f12055c42881a9034a21e405c81c504c1247e37b861490f31c942cc858b06f20dc417e888f098621e440c88210dee1f441748d8119ea10243e74879a27a21e46cc488f816608c243ccdb90b32162c2618d1710c3124414a8bfc90a329fc2db80710b32162c1bf837102c6130c3b4848f055d1da639487250ed1055e2db81571c1d1fb6395872917762ee42de8ba88f1316dc03885990b1608140b184c30f121fb424787290e4a0de41b882fd0f0a208462486f7041231a43378c60904336bc6858d9309220ba414a8be8903337a46828d8d0dee37fa3f6c5b700e208140b1878902af41fc247838b06f20dc417e8d9705d2056c0ab8df88f13162c2cc84c30e561c947038e0f1b7244f468b84910ecf31843048c5c821b01cc03d80f100e21ca4392859d0b32162c1c1837f06e2088c08687670b5210c40b184c305661e243f687698ed22064336866b1721206639287290ed208243378bc48fdb0dfc1b8807102c60acc83f8b8f091e304a3c4c37f06e201c41c1822302c60acc2c5859909861cdc55f848f0f111f3e2488c608f131c941bc837105fa1e241078c490dee35741748c268f1335cc6c98d0b05260ba42488be882c7058c044476780f604343b38789091e04961c1837100f6088c03885930b160dfc1bc82fd055a1f3c37b8125228e145a3e7cd731b260a4c1748b8c8f1301ec1c18371044604343b3878900e2380c3d8838b0e561c941bf837906e20bf41568d9705d22e9c5d08b8d0c0e18bc0ad81468f1301c46f78de90dee1e243d8c0b9000d1e5644288508f130dfc1b882ad018208223b3c07b00e2001c05d90088e8b2fb45f785bf167d1cde701820f1af104c684d81a0821b381c6be820f0716043439b8e0f1afa0e2c0988d9881e31cac39487270e4a0e0c1b88ce900f2338467382270dee00ac078820f1892331c63485ab19b61d9c31785bd0cbe3374623838d0bf503c6015872b0e521c9c3928bd5177e102466785a919b61d9c31785bf19ba2cf48aa85fc80f701ec10285af201a20442d685b10e8a043407890308f0f38248358dde81e30b5c174807d01e236223a2c5af201a16b42d88d7d1c1e04340988d990e6f03c40e2c2d7206104c6149913480f716bc80688110b5a16c4395872506f20dc4315840300f6373c6ce810d038a04c417e80b9207212342358dbc826337346b2837f06e203c46c282ad052604c20e2c2d705d203c46c2410d8b26162c28b807d817608c203dc72b0e4a18ac20185af201a20442d685b106f20dc403d807d021a071417e848f817208c21ecc48d074908c60388006838b056c1bf837101e20ab40988157028d056e39587270bf617f41f781eb20a5055e39587270b4620ec41b882310de20043db83d903ce17a42f38c38828f35bc6fc82931b1d04c63938209025b2fac3558bf0821b2d8c35886af005103c6038837f06e202e4130813b02c60aca03ec5af201a13b45b1407b8e561c9c82483d907de17ec5ca407380e6164c2c5851d06f20dc4180872700f601f46e78d2905da03c46e0810d13d20492086cdc707060dc411181a50b6a2cac3e840f19b8e0e0c1b885ab0b4e088c0868dcc80fb01ec1bc837106021cac3938383071603c403e85fb0bfa0fbc87f81eb03ca1eec411880107b20f6c6258bf909ea088c20485b71a4901f6078807b0b26162c28e837906e20c04395838300fa16a42db85b3044604944df86f71bf237bc6a1862f05da04c203ec0f1071601ec2c9858b0a3a1674218903106f20dc4180838317c60bb469b8d25081201f44c785ab0b4e088c6a1810d8dee0492078c38b00f60de41b883010e561c9c1c180f11bfa17ec2fe83ef21fe) (ReplayFast.packedGroup 6 0x2d0c2f285bf1bc920f6014883d14ea29fe1c483a5206a1ed253ac20d1a9635bc4f8c1ef03cd27a6206840f1b3920f66b0829719f112be2058dc6874322143f3816387120e82039c5b306e20dfc15685a90b5e0eac25783d9107a058c03949cb8176145a0abc7290e4a055a4dfc389074a184c44387e8903f13dc381881f105e229241bc6cb0b461adc862883682630e24098498f871242cc0d0488790de214a43cc8830f2e0632428c6b92052221a3e7c7290e4a16642c587ce824b1cac3948124907b35f46f9882102c520d60d0873b80061cec3d448219b320a4468b48198b46000c39d883a8fa336943c4c7891bbd1d9e39587250ece2ed23e7c785097a1a32014c20700511ede6d2878989223402247c2a501f500a63928727091e00a23c3c7691bdd1cde3928727091f1afc360807106f20dc417d812f000d0f663c48cf118260a546ae439d8e561ca439b41298b7e17045d74125979e2ce42e18bac821b01f425e407b8a2211aa014c02900e24482039c8191bdd00ae059800680530434039837906e20c0403d80290b6e16d409483d90f6e00ac17681250dee1f440d3848e824b16d4176872b0e5204941ce82610352069c5d18ba10b7e2cc21cec0bd1bbd04962da85b70e561c9c09281a70fa2182461c86ab185e42d411841258f0e0e74092402b8e561c9c6a186f7005618bc8428d368f6f08c405e8dd887b304a401485b50b6e01ec08680730c060f643db90a90f0d1ede8548dae87b300a42da81290c0616dc03d837906e20c0403983d90f0e0e241ce8125034e1f4437b90671b2d1e1e39587271b6a1bdc015862f210a36aa1cec1c518921cac393839d0dee182461c86ab185e0f7c2fd8df90d961e1a1cec3890e521c940158c3f0c5e16f42d18835211e22146fc87e70cde0e721ecc0290c0616dc0868daf1b260e241ec810d005216dc2da812906f20dc418087430f5702ac11847439c0616642c584c3104104a6014807b021a01cc703820702511cde5e18b370b7e2f02319c0af04c1081e03887bc825316dc6dc83890b6a383c1bc83710602180c6cc8129040e182481842078e561ca461b866d20cd04a63958727005618bc8428dfc824b1cac104860917d900a603d837906e20c0408680710e4e1c941c18223024a16cc0948029040e0a343198737174a2e9c3558851173d1cde0868029046202f4804463397c60bb468e8d25041e1f3a014c10d00f60494094838306e2088c1bc830100e21ca439387250b26162c3018029174a2e9c3558b9f0a36001c0abc461016e1e1434640298c06043409285b3157e0e24014828d02ae083c8338d5c82af419c6c94029824a16cc0868abf0c0601ec094837906e20c04039872b0e521c9c39285930b161a340ab80290c1230e43558c2f0a3611841184029805600a431783f9227d0716624872b0e4a308c3048c2682af1c94394868d07120714258900882530e0c1b8822306f20c0439587271c0e35f40ab81290c06081c14681a10f561e8c3eb8885107a1ed40f281eb0bfa413c6fe42078b661ca439285990b161a34319826082531cac3948ba31742403c2df904a824b0e0c1b8810d044601ec2dd8379060201cc39285b9025233a46708125197d04a6038842307da0224094800680f70de41b88301021a1c942cc858b00f616ac2db85b51be637a46998def1b4e1bdc1768207091e0a942618d05092230b2247c7250e5230fc2cc858b0412098433780b5098630b2103cda7071234cc1768d8d040e0f661469066840f1c943948def1bd21bdc61f80710b32162c10488190cde263c616407b86f20dc4180810d0e561ca43928383044601ec2d385b31be637a46998b2d1ada369c17681e90f6e0e245d38ba10f6a0a3430388850d1a1f9c1ec407b87060dc4086822306f20c040398725040e01ec4df85a9091e1cdc43c8d731a3a1d0c6bc487988061ca439289e910f20a344f88ba717461bdc3358daf13962e724f8cbe30dee1854815885293d31c9c3928d4305da07a45d38ba50f6a1aac4428b9f0f4642d4823473786f20dc418080710e6e27a46b986f700520f7c6b480bd08d2030c12f49e980e2083c0758dd893970e242469038937f1c946f48d33165a37bc3a1c6f70e8501ee6be8e0f1be6055c2d48db9071201ec43cc5990b1609843b48633816a02f425e448f80e221441f6420787060dc4086822306f20c0403983d500e21ca439285990b160dfc156860310f216a42478207028e1cdc3198d731aba1bdc61f82090cde0a546168cf1131f1ec425d471b87120e94330c0030fce22143984029805600a439587270bf619842f1913e828f0dc41bf82ad0e561c9c3928ba7174a2e845c686ab173e0f7c2fd8b990bc6051a319c737157e083c1c4907d1b25081e1b8837f055a1c942098737040e35cc37b8c49184d104e39587290e4a2e6c5d38ba317422e3433686071c05081e1b8837f055a1cac38d8737041e081c6c9829304122fb45f386f9087a18cc8608412891f35f40ab848e90f30dc41bf82ad165a03045c6412585da331c673820f0dee2e9a086c073024a04320b1c72b0e52058c6088bf50b7e2fda092c07108520fb40928851a16a001a3e7c38922691ede6f98d3305da40b2092c07108520fb42d885ad0b4a0de41b882fd024a14446e8888f0f9e33c46be8d791aba0a543db47cf8b62))))) (q (q (q (ReplayFast.packedGroup 6 0x1b120bac5a32036214a0abc43b0b1210d20a3c22506da08aa094c38902b1049644e87be821b1ae4445880081e31bdc428407ba06a1f12039c7d70ec101c6411875e805b12441d2402987060dfc1bc837100e200a402e802d040e01cc2d785b70b6608a43d582ad07b2001c05d8737107a0bec3018b8c80e700b4038914706f20dc4103873705fa162c2ce802900ba01ec2d8843900e6069c0d285b5005a01c43018413038a381c3d8874280f7081c03981ad005a00a402e80710b3a162c1c1837906e2088439b82fd0f5601ec3c28439107a03c41dc8129070a04340ce40f18e4e1c945cd8bbf177a2e3c35688211af901ee10387370f560de41b882fd005a00a402e85990b1616b407888110986049430180bb00f504961b8837f055a1ca42cc858b07b2130c1048be90cd62fba060cae900c2274a03cc66b0ce22ffa039c231040e0e0c1b8802900ba01cc2d882270e9200b2039c02d005201741c1837f06e2088403c82070e6e03042d785a90b6601cc41e82ad0f0d030601480c1107a162c2ce805d08720e0c1b88221005a01c4393872506fe0de417e8125070a0ee45df8bbd1736051c35685a71c1e0ab40ba412586f20dc417e8029018220f42c5859d00ba10e41c182210e561ca4392860317362e845d18ba70f120494303866d095d03061c1837100520174110872b0e4a0dfc2d285ad0c5603c46b687b71b4e03041568403026212343b441478b2635b2092c029107a04a40d0810d8f4622143da810d1b72103c703410d821a2f8c176840f1a49043641e81e880fb0a3416b826080f30e0c1b8802900ba0884016837f06f21d1410380f1107a049403c83a90b6635e41568d9721320bf403e8e0e80f30e0c1b8802900ba08843a2820701e220f42dd802d00e216742c584390b7201e41dc83ed02ae08c2078c38306e200a402e82210e561c942d6862b102235e46cb810d01e2083470782e9028d1d16118866906e20dfc10382ad005a1cac39487270e4a0de405b80bb07b20bec36086030e891d2605b87488ecf1a4433a459380520ee4806802d21321ca439285b91b4e37a46f98dc10d560f743fd88850fce1e8c1d29081091a0a3434644af8b4a415a1c2c51107d905d65c787290e4a2efc3368bba81e300b439387250a1e1afa077c389074a19d43f580e590aa21c2053c855111100b6014805d07060dc405385af0b6e16cc114802d091a20f425780a70b6616dc1bf837101e20ab203ec2e9082501e63958729166a2eec2df8bb8805b00a402e80a70b6e0dc41c185af045216cc03887270e4a16642c58379107a001c072802d075a12fc077807d01660bec3608603082500b601485b70b5e20f402e8371070608a42d48079005903961c2858b06e205cc059817480f300a402e85b706e20e0c2d782290e4a20f45e2872917861cac5e085b30b521c9c03c83a9175616f46b68de91bde1bdc6f986bf0a2a1ff2053c02900ba0e142ce85990b160e0c1b880a70b5616c42da84bb044e164c6e887d11bb208443b3840f1b6a1da40d38125014a03923b3c029014e16c46ec82110b5637441c1837100ba089c2c5859d08721cac39487270b320de45dc8bbb0fda18bc2df83d31baa2cd40e0914c8b27162c2c9859d0052017405385b1087201c42cc85b509760e0c1b882270ece0ee41f687250e4e1f3c3608b5107d11f3e01480a70b62162c2ce805d087216642da84bb07060dc411387670772081c08647678b6a16c42d5872b0e521c9462e8c6118be1d9c7018de90cda16fc5fe81a716a503962ce859907a608c407280308f13369c2078de8873b018c032899c814f1c9c392837906e2029c1ce86c10d7e0bec0978230873b0e7405387cf111e0de41b880a705fa00a41ce85ad107a01741c182290b16167421c80710b26180c28d8b9b07da0ee2092c72902490e76053802900ba16642c5838306fe0dc425d82ad073a08a441e84af8ed2377a1cec0a706e20dfc15685990b1612ec014805d0e4e1c941c1822110221fdc08686c11bc635a41068769028e0ba46cb410d8e4e1c941bc837105fa0bec28a86be814f16642c5810d014d04a66b0840f1ae5029e01481290b5a20f402e8371070608a42c5859d0872169c39487270e4a1a341468d6903421e8c44287b5073a1b0425780a71b4912be39587290e4e1c945dc8bbf17762ef45cd86ad1b7237cc2de898e873b00a416b8916814f103c6ec402d80ba1cac3948725070a16741c18bb517822f145e18adb0c0e01846f489c7073a16f4053802d17550ee64f484af1b5d04a6014805d0e4e1c942ce85990b160e0c1b884bb077236d46bc8389044204a421c8e03081e1e2436082f90ff91e263938029041a2ef43928bbf1c1e1ab480f8916825300a46bc820d07060dc402e82210b4a1fdc6f7840314ea01f43c44125824a04a459d85bd166529d61c4872b0e522f045e183a50b7e42521dcc5990b1612ec014805d0e561c9c2ce838306e208841dc8439107a1da41468dd91ad242043d188850f6a07940f585fd1baa29d42078da494eb1cac3938bb90bca2ef241ec20d18b10ee603e83b88f6f08346b643b98b32162c25d837f06e20acc1dc91450ffa35a21dcc63306e21edc1bc82d7060202e412e827907060dc4014805d04421da43fb84030b4a1cac394872706fe07541dc85fd107a2d9c6028c09180e) (ReplayFast.packedGroup 6 0x10244e34c67838200da539ca730be131863958b6898bf42848a04c5d8362067262dc7e902c531660ce8843a13a210a5c5c1ad1715222e445914098af31fc3568c3097ff2ffc3184c5380824482627c14b00d9313685881629897029c3dc4c4984260672076c0ed02e1311e107819c986f35d438c4bdd815e097a145c28b04d22f72616c20f2269308e10781a08ce719cc072883895db2e7c3568bca9443288406d8aec983f02344d34c178d222f4c39b85ca98271cec0cf4c11a2820e843fd4c0980121cf2600c20f20392ffe23888a297fb02e417e4bf9a20a040a42ec85d06cd0dc60f6837097ef0b243504bf582fe1c9c3928361220a02641b1810297e302940518247006d2fbe893832301a114fe29f831d224d2fb605790dc97d30c9c0ff4be7847e19025f2c62f14e617ba5f1c513017611a2330c66102c52f8612f825d05ae0a3480b4bd98112020c5eac23d01512f3e0e081aa978f10248a04bc5832a065c0f5826305692f0e173907a978334146818386977f35d488d4bbda14e079a5cac20d17292eee403805a977302c48634bb5852e067a419c1eb10652ece14a8254976305c40444baf864208e41c34bad9a5e34b41c34baba14e07925d4c29304a119463488650973307940f58195035a06725cacb9917292e8e322824907262e7622a911e973306b41c590b6972b0e2c8978194972712ec07a4b8d848a19025c5c263032d2e0e14989c9833e06b44e44b81839e065a5bfc0e50f4d27264e481969027204c1284b7b835a0a340cf4b738daa149c1c14b71881645025b6d0fb0e092d9e16581da96c309ec12e46458c8a0924122819496bb0a040cb4b5388ae1bb25a8c7bb0f961fd25a4c1f100b1222e4458802968f02f413048598e8221625a2c0af1ea52cfe23f8466967b0f3c1ca4b3b840a07a259cd0650e712cde36286c1069a1bc259ac6c70d7e0c7c3534b33864a1a9a598c2c90c552cb605e825e9657102c3eb42b583ce081e103825285630ad41b582b08faf1f5c0b14ae985ce41d2570c6c90c9d09b62a7826c958306d40cf4abf8b5e3dd255ec3bf072511ee058847b08d12abe23f83948a0f13fc28385a094eb1b1435383690d4529ce4228b6893e711f41cb49eba1620e924f4c38b103127261318250938f2f648a0489da1620e8a448c62f0b91223e03887ba91171d040f2488988da22161e0839491070b0c1c1480b835e202a43dc21103c91f36204838b0b4641443e6487988120e92438c00b0e7921be14b81a090db1e041b3486b97a20f72434c20d0341218e80a81e48ed31da43934855871627aa429c4df0c5521460828036908f0ec423683948fbb0e2c3ee483f841a079241ec263033120ee19286b8906706b40ca483187621722417c26310571a443294829881645045e883a4904f1cf43e5825085df0bbc12f482185e22082412c28121c1208e0f587f890430bdc1c3481f8506066240dc4492195205604680589027098c3314811836e202e005818c8f7f079c0c882d70f7d201e3ab87ba900309443e181908ffb02d415282608fef0b9c1dc47f585ce1fce12981e704c607ac0cc47ed8d221f9e5e9886d0ce91f9618d81fe8fc7041406747e1905a22923eed0270e7e40bc2d1905103e20fc43ee81e707b61b2416b84ed0d891f7e0f881e68fbb07c41f885f08fb30be405c825e805700f401547d7a2821f561d887d187de0e4a3e7d03507451f361f891408f9302d413047bf84c6097a3dbc40b07491eb60f681e68f5718c43d1c4710e4d09b60bc826c83f718344e4417d82fa07ea3cbc71f22bd0e1602083848f27134c3fa47898716414a1cdc71f07351e1e39089f28e531ca453946998e5243c234bc7210d3105ee3908696828705ec0a147038e3a1c0a382c71d0e091c0638e87008d2b1c8434a46d98e3e1b621cfc389073d0e8e1c483a28c6b1c8c31a410382fa040a07fc17d01fd04060be81008db71c7c36d46df8e3e1b7a36bc71f0dad1b7638f86dc87bb0e2c1ee46318e4618c23c2c82f10291e06417879280071f5c00147718fae1f323b5c7d70ee11d5e41187568ea7208c3a9476990c6201a3b0c87b10251d7e43d880a8ea321ec3ea47499122206a3a2c85510d51d0e42a87808e7f21bc4234737910a20fa398c8850ea11cae44188688b4720ec2d145839062160a393c82b0b051c9641485828e33209c2c14717904a160a1b3c7e106cd1c563ef836680071cfc00147138e62000a379c71f0a9a1aac293881e82bb05e40ae415f82f2057a04cc17f01310e961c483a482c305e40b046f18e4a1daa202c72708091bbe39490f6899b1c9c26646ed830e1fca220c18708811bae3919166824f060c093412b830204aa35cc72721c902a60c380a88147061c05140a1830e0282052c187014905c60c081708c871cac32146418e56190231fc72b0c7d18f6395863c8d4f1c9c37946a58e521a9a351c7250e311a8639486a48c571ca435146038e521a820b7c18102dd05ce0c081728b3b1c9438b45998e4a1c522c9c7250e25162e39386f0895f1c9c377443b8e4e1bb221ac7270dd5104e19390fe837306e41b387dd07b321ec3d643b984aa081c0f3438386ce160c88787e286ff16bc77a437990f21e821b8c5a31066220c3cb8231801a0632115c7d906cd08961b387e50fc5082612a81e9040f437c3e441c58d92)) (q (ReplayFast.packedGroup 6 0x2aac1178237046608b45c38c2f169634045c6911f0bb2176c3108c311832308426c801f088e01845fa4aab83062a642ca83770d52162c6198531062e060457e855b067e0614513818713b21c740bb859f0702424c1b38225114e22043838669212a30bc88f85bb155630c42eb8c19088e135c1c14aab83062a642ca83770d52162c619853103022bf42ad8185144e061c4ec892f0e3a05dc33584d9185620b434b8447087e1b2c60c8aab18420e9c6d4509582ee08944338185144e061c4ec859b06fa112470183830b7613643508c30a127060457e855b067e0614513818713b21c742cd837d02ee0afc15b82c305762d2c5f58c3117b6423c617844921261a8482986690d0630a43838c2b09921f82849c5bb0bba111460c886509ae20b2847c59f0702176488f507f8b2a0ddc354858b0302060c4de907520d62a64619831715fa156c19f818713b21c742cf83810c0a19046178609046e11246808185144e061c4ec818115fa05dc1c0836f0446089c02e907717d6068c5a5801d057e41ee04c83610e2941de06c82b710da058283ac18103061ac43568d0ea0d706040c186ab1a17342c581505b9a4e41661f88d349787083c5e14d3b85d613d469d86f70219415e1a88625045216d4351477f83da063208dc77f02351926108861289a313443248694a0ab16943515053859e196c352504f848602a2243c483090e0e1a824c3f907d541168468190a0870ca411c81f8911f223c0f4503987d6112c1f650378dc21b12819c619089e190a6b4c5ff1ad21802816c38b081a42ba815c535072a114c6e34daf87be0f946de4d85868206646c281969a8f0ef41ca4cc788962ebc2358d4708d1015e004808d00d636bc02b4c0b8a7a15041cb4c0594d6157c1f54b1fa04e221c88c4b1d817244da118c1f304612c461be818106de06140798cc701e928d60c08185180a2c7406c8a34946f06040c28c0b163e036451b4a0b8302061450580dd16210aa60c0818501660aa40795029830e06040415025815a34b2811c19d203b424c0b1501b830e060480bc423010540361d88032950306040c280b71501402e3658a728f07050c0ae8db10f05402607f91052155383e2ad833f02bd2d0618b86da9673166c2c685b50b6e130a12acb3904a92b162018082943b11b406a4a158302061456280d91429273e0c381851682287400e89ce80ef114403b4e0b84f2065a671c5330aba338a704c031006e116c3764e07933a03644bd42019ac60a5c67d41fd83fa0dd41004e03846e112422244c585861364080900b013113062628587098137fe26e84ba9bfb017c19d81609bf30b1c11d81a303b537de16186949beb16142c884369be707dc0fa83049bdf0d342b386890d4537ae19284049bd300fc21183e89bcb0e9c6e083930a760e526f1c2bd0ccd180e21483e889bf137c301474f8e9e00926efc44f0c79321664288569bb7376416681969bb300c42208c669b9f373c6ec840d081e3ea26eccfb308163eb26eac3530ade05ca6e8c58b0cc9373e74a8e8b08123a3203bc23d00ee029235ec5610d7a16626e6c4e709c60e526e4c23f223d371e2ae83871b87137426d83949b830b042b2839509b60e1a6dec39707d60e4c270855f0a6611341c34d8f8aba363a6dcc62f0bdd36d661b86da9b5709fc6d54daf8eaa1d626d5c1cb032d369e22c86429b4b07046cc4d9d8a760e1a6ccc1950642065a6cbc3f90405364e287846a9b1f137424b4d8d881a0f726c4c3f7077a0e1a6c2c2c71b03090418d830499db33b464c8d7d830e06146be4cb1830206146584d7d838200c26bcc183030a02bc86c4d73815a04ca6b7c2fd026535b60c38185006135a619285f3080a0e5a6b2c5fd0bfe0c942a084ae9ac3113c310823f0c85357630085fd08aa190a6acc0b108fe0e5c1ca846708d20f342ae84969aaf116431e4d4b8ad205ba6a3c4db1a8715941c34d3f8a1e0faa69dc4f507b92d8e1c58b628cdf404481a83a30cde067a609c291182534de01f83ea9a671a045984d2f89be1a8234cc2d30d3129ae1fc83e893630ca42fc858a930f261c02680551361261e535804f130d34a612580a8908706d42e58843033d34962e7861b0c8534862e7911e825715a40954d1d83e22d2440381e4975f14d429d8468805300a45d745078052141a410c0291041125e0148496858300a416045a1805244521c3c0290b410c16014838686070c0c1b483049a2f010417d4d13841e2e9a687ccc31649342e0898a9e9a0b20cc0f14d01974a2e9c3558b9e82eb05d430a4cfd8ee2094a67cc55b067e44b267ac33f0e0933c65e98737112133a652b80d9140127ee52580db13f5339e5548b0f02223072568c0bb0a2604d2565ca4515a204545654ce388be1462670c06100be222a66ec1b50339336e862902f03ce17a435b4cd789220a5c0ac4cd38762058a667c74103cd332e348862f12bd331e25c82ac998730cc0888ab8997f1d6c0354cbb89ea0bb44044cb589ea4132658c2a501e532ae8848724995305d448f4ca7907241941284c978716168a647c03f0111123e05a848e990f42248404c8580e201b2447c88f00d9320e57d8ae501ba281a63bc6ab160931d606480f498e70fbc4e34c6f8422222a4f0c40b13c12cfe05e8b3e955719ac5554c6d85d2419a3f3c2950fcd31ae334870298d3) (ReplayFast.packedGroup 6 0x6040c181110cfa26f40c3899f08920c2c2cd837d02ee0edc3508b3117ea2c9436185bb0c8e383436d8895112e11c441686ff1c0519f62cd858d06fa0dbc33e8a1da0aa1a820bdc2e102f521761c0836f04451f862c6836f0c4a1a1c351465d8b3e0e0430f864082f704940888555030e06044cf809702ee060c1bb859f0b2a0e040bd822d046e2b7459086410fa61814310861f16122c4c4de86c7088e155c2c5870517ea1f820bdc125022215540c38181133e0c2c50680970b3605dc11290ab113244143688b0902f62b8c32e8b230d32191c32c8bf5101f1b6c592465d824a04440c0817b15c628340c3899f02ee155418590ab220a1b4458487d316420894407889906ee165442e86a70c8e197458c852d08e505ee0bb81250222155418590ab220a28340bd810290bb04941858111012e06040c1837707022fd4592839b0db6192c2f28ae322ca2b2a3e9c59f0702176c88f46d1803e040a2aac1810e461c84590908f164505ee0928181022228340c3899f003e2c241318183009a339c0bd838d163105ee0c18185143904960c183770b2a06140bd8ab90d4e0494279c6590cae035216cc01d04662172092c59506ee060c0bd8ab90d4e060452c8333141a167c1c08ab709a2447c55a84f3024a0c2418382d914e22a142aa8a650b7e362c13d82028aab0ddc1c09164824b060c0c3898d089208dc26c82c30e42191c2c6817706de089411583671102219c6d88125182a1a5c6fb85bd0b7e19a455286a30c0a18c43688183030e26340c08a590b36167c2ac855502a62ab45598099074e1c0600783d28da3060c46d87770b1a0dbc33486a30c0a060c0c3898d046e060452c909d0e8202446fe805f176a0852279c18302f62ae42ca83770d8e162a268c59506ee162c363829b8b1a0dbc2d3905482f706040c18a5906662834186829b156e0b0c26c81c502f50b960a780fe82f71c7c0c18187131a060452c80970b1a05dc2cf838106de37ec0bd8599137a156c17285bb223e2ad411b862f16d90b960c0818314b2156c38f8187131a05dc1728ab5046e1124112838311021b4c34b42e58302060c52c855b0e3e061c4c681770b3e0e0432086050e0a228445288a72212089434b822d0da629f44168621087e2ab20bdc71f0306061c4c68097030205dc2cf866905ca16ec0bd88751102226c112822f045a08dc5388a7d156a2e3430f86050e0226f2172c669012e37ec38f8183030e26340c081770b3e0e0488f8df1156a08dc2de85e3044a2a94673888109a20e34558429b861a1c7c3648181030629641998187131a283404b859b06fa05dc2cf838105361b0c4de8dfb05ca447c35086a51be22ad433486470c5e08dc380889f114e35d411286db057614ac54284958cb62ac2172c0971bf6060c0c3898d05ca2ad42f28a7106b632dc00f801d154a1774532435b879e061c1bb8381030a00e40e7820285cb060c0c3898d030a423c2eb8a650072007465b429b8d9216341b7829b0d8a166214dc30d0e3e06040c18a590666061c4c68a0d012e05dc2cf8381030a19a433e867b151603e406c82b71a2a1c243208ab5046e0b9c11587d30535025e2c6836f0d522aac2cc82e50cfa19ec04b82ed0302061407c859506ee1aa42c5818702ee060c2cf838115fa27646198a99144e30ac5f5871f0a620c5c06f84cf0aaa0adc19b8d070d96343434d911f185e08dc2248382812f1aa42c6836f0b3219a42ce859506ee162c0c08177030a13bc279835b10fa342c38f8097022627f46418afb099e1c943b08494812f1c7c0c0818501f2061c0bb8183149a26145438a9701b20adc19b84cf092a341c40b90c30da21df41158717012e04021adc181030641fa172caab0b2a0ddc354858b0302060c172835b20ff045c08a86af14bd0d6e354858d06de1664334859d030e060c54e835b20fe27f40898985089210fc54d861d152541fe43e84d9058616541bb86a90b16342c38f84f309de061c0bb81830b3e0e045c3882d0b7621fc88f86950d9e0e0c6d48113130a08dc54d4da9830e06044ca823715fd0d6e2ca83770d52162c685887d0b1a0dbc2ce86050b3219a46d4835a953b06040c18b0102262a72685c1810306342a6d4c187030627f4089833b130a29dc224861f153527f60c38181132a112421f8aff0c3a2bda43ec181030606144fe8113140d0d6e1ac835706b613cc277818102ee060c2cf838109b22e1c41685bb10fe219488f86950d9618c457f811315350b96354858d06de2aac2ce86050b3219a42ca83770b16061c0c081770b3e0e040c2887d223e424c1728afd13b230cc5138c31185e1c7c18b82c309b208dc2248da90efa08940a680fe85cb061c0c0817705ba0b94506811116462c944cf907f1641424e0c381770306061454c8ab9156e26345018ab505ba0b9483fc71f0586136411b8449044a36a644088670d2a1b2c318487d8d5216341b78aab0b3219a42ce859506ee162c2dd82ed10f932ae55b811116452fd60888531164928360c08183030a28340888a02970f1c8416184d9195605ea43ec605030e06040bb8183030a2bf44ec8c331532289c618871f0a620b0c26c817b10fa21fc2388e03185e18746108559087e20b2555c59506ee1aa42c581870302060c2cf8381030a26f438e907520d62bf44ec8c331532289c2ad853120fe))) (q (q (ReplayFast.packedGroup 6 0x16541bb86a70b1a0dbc362859c82f704940b081170306060408a858d06de15242a68a57137a11cc0c1812502c2045408b81810a96294c2a68623137905860c381810b3e0e040b0899502f611242238aff1a422bca0bdc181030e05844ca812510fa060c526817b153a0b0c26c829b0a5205dc30b89bd0a9a1b542c146178536049443e817b153a13640c0818302c2293429481770c2e160c1618187132a1b56473865d0d2b004440c465d8efa040a30bc125030205842a4854b15f62bdc296c6230a5910860c083a708422bcc2de8dbe8a5b16341b784738d0a1a8a1adc5a70d450c4635386c482f70a6c0c08161024a060c188835b02f615242a68afb065e26f214dc18102c2060c2cf83810e461c7457f89bd0536447a1adc18102c2049443e84d309ae2be45798181030e26540c18a4d009a0e3457a43118302061c4ca859f070211242238aff15e6175c88f417b824a06040c18161149a14a40bb882d0e32225c88181250302060c0b08a4d0a52025c2cd837d02f6191c10ac6a50b4e18aa0bdc181030629341bb859516822c0c353865708e62be20b0c59506ee05ec2c581610d8d05ee10a818703060494089898503762a6c2248237030205844de871d02f6153c43e809702ee342c36185271bf638142f2862f14d237c41888a9d058613641c1882d0daa21fc34b4311830e060c4c2835b196e007c00e8a8f0bba298a10ac18703060494089898503762a6c2248237030205844de871d02f6153c43e80970b360df40bb83770b2a181438288a3114a11c422285bb0d8e162c6858527105a136454e86a50c8e227c6ba88a502ee060c29386db105a0c442698a830cb62a520ddc59f07020f620b0c183024a044c2cf838102c206ec54d416182f6060c092811310fa025c2cd858d06fa06041b7818502c214b410a8a9d0cfa0cbc54380f901b234543848a1c842b18140c381830226261453b805f089208dc39188d50a9e21f40bb84d90c2e20b438b85830f8221946d8876d042a11146fe80990b7e03640cf80110e75185e0c1818703020ddc2ca85270a462a7c54a86a70c46021c23e8cd48a5b0494089818302c229dc0bd8187130a153c43e858d06ee16541b786a30a5a19a454e84d90c2e149c54f86a70c8e37dc342868710ea2a5c5438db101be37f20b0c17b024a153c089887d0b1a060c1bb859507020dbc31286a30cd214b454e84d90c2e149c54f86a70c8e37dc34290570d0e21d454b805d150e36c406f81608c2f049443e84d90586061c0c18113130a112411b872302f6153c0bb83770b2a0e045c38383105a16fc43f8a630d2a191c3538d0b062a0c448b28a828a5b16341b786a3030e060c0898985089208dc391854f10fa0df40c0817706ee16541c081850cfa0cbc54380f9152e036415b8d07099e34243178bc10d361a9c6868b731a1505ee0c181250226060419f833b066e26f453b87e1150d0496092859f070205ec61783d98c820b962d2911e8407156c67a417b830a0494513817b18621364161820303062a640c389d903022bf40bb823708920b9409f815485cb0614513818713b2060457e8183067e05440a6833b066e26f42628b9f17d60a6c007801d1bf22d2a0aac155089208dc16cc1410705055611b815482fb08dc26c82c3062e05f40aac155029e40220bec3170a62112411b84d905860e0c0a6817c82f7080c0928185144e060c54c818713b2060457e80970b360df40bb83770b2a19740bd82bf056e0aec5a58beb17b6423c33e8c2f137a11242ad82d90d4e18ac34c8cc30cd2306429884d719f10b660c28a2703062a640c08afd02ee191c32d86591852330c29684d31b69080e09281810306167c1c087230e3a30bc4de81bb8c2e19020bdc1250cf619740bd8185144e060c54c818713b2060457e80970b360df40bb83770b2a0e041b3911b21562d3c2bf8d7507b230641728b4b003a1e4c61482d90d4e1a9466185bb0bae14c41cd81bb185e06242f2820316dd0b96092867b0cba05ec0c389d9012e423c1728449185d19ee0c08afd03060cfc19b89bd0cfa2faa32ec183024a2a640c08afd06ee1654187831717b62aac66142e5830a289c0c18a99030e27640c08afd0b3605dc1b3911b169e35d42bf8c190d320b64614852d09a60b941c1457f969e135c36842d98c8e195c66185310db505ee0c389d9046608dc5a5908f185d049604b8187030205dc0c18a0d024a0444185899f02f615d42bf857909a6133c26b84d916322c6c5848b2305b20cbc4de83310aaa08941198237158e1f4c59045558b36060415f82bb158e2b8c32d86988663166c1be8181114e226438186690c56191c32b880e865f166c2c6837d06de19ec50e42d98302060c197833515d608d633e89bc82f706040928111030e267c1858a0d02ee060c0bd8ac7003a08cc15f8555137a0cc4590872305b20cbc575867d164616fc15f8233003a06040c183770702012c565810304061de40c487af04690b6615f82d88663061c0c0899f02ee167c1c086410c3a1974589808715ba10fc58b8331191641ea2aaca0d057e061c0c08111133e0c2c0bb871d066a0b620bdc181024a04440c3899f141a025c0bb818306ee16542aa817b06ae0adc16182bb15d62c8c571908f1642112433e89bd0dfe19a43418b1b0aa61c0c452882d17ea2aae32c86a68dff) (ReplayFast.packedGroup 6 0x309c0b08ba68e9b08dc22487aa8e93346c1c0836f1a72088c68947258302060c09b837d06ee0e041b78bad0302060c09b8d450d5e1ac436a8d1b061e347c1be837707022cb4202827b1a321c942d28d3103aa06c45ab47259a360e041b78d390446083c5eb46d58302060c09b830f0daa347a38cc37d06ee0e041b78bac8db708dc22484d911051b560c08183026e0df41bb838106de2eb42f5c0bd168e11ac1528b388afb1bdc33b430f8302060c09b8d450bd60ba40f387b920ca40bc1c0836f0daa15f418785ad0b6a34e41118d1b041e2464813430f9a62166c2cf8d41061e16c42db8d7d1a72348c1e98c9b0dee0ecc60d430f9a822ecc126837d0302060c1b78d1b055a0a4c5728bf3049e2a1c2a7833f061e14a43c1457d8b4a169c2d58d391a82346c107857c8dab0ddc1c081f91206409a2f5c181030604dc2f546118306013c5b245eb83d607b43fc8d18874306040c181371a8a18442f583a10daa2f7468f46d5830e06040c1818505d226544ba898513ba27342a78529067e0c3c3c180d907710e861bb85950302060c09b8d45030e18441d084af0bd60e0436a8d1f05d2023c4d746d586ee16540c08183026e35140c38611074209f425746118302060c09b8d45030e0ddc2ca89d913de0ba43568d1f13da12bc13e8bdc8bd706040c181370bd607b468c4405817a2cb420284688bd70ddc2ca8181030604dc6a281870742208c25743a187421abc35589dc8743276c35889f4838b16341b781258b3a039e2d68598812f071404b8181030604dc69a818706ee167c2ca838103fe07c4073840120b626ca073c181030604dc04b81c507020ddc0ff8d3503e2061c4d789b907421aa44c0830b0a5204942a783d501cd0e860c383770b2a162c6a286af1375071604b8181030604dc0928d35030e06140e290591a4e13ec01f82e5197a326c0f8805f00c200cc0f283b104e21ed41d08d2289f70fbc1f542e5807e023465e41c58302060c09b80971a6a07c42cf859505ca10041bb838103fe06040c18137012e049427d81c51206079c53487bb008a1cf227dc18314e2011427d817b03ca1eec486873c89f7060c5388045121a32f402f8baa838b04942a7833307aa06040c18137012e34d40e28cbd02be1e343a484fb217605ee01f8187030205ea27dc5270d5e13ea0e2c0970302060c09b81251a6a017c0f287b3108a17c435781c489a3073c0ca41c58302060c09b81c51a890b9604b8181030604dc0928377070207fc5368b7916d614a42a7833306160b943a683770b2a162c6a286af16f90b96670815982be05643c641bb8dee1b2c4b44125812e06040c18137037604941728d3503e2061c0c08377070216c431286231a36021c65e81ff041a2b22222c40d18dd0b9669a858d06de34e4351862f0b4e34c2092c6c7012e06040c181370b1a0dbc6a2812505ca16741ecc3d90d5e1ab459343d998ee2bf2172c181030604dc04b8d45024a0b941ec8afd15aa1aac3128b0487b3060435786ad15ba189459342e58302060c09b80971a8a04940c382e50d5e1ab44cf8b2702c2188c58942e58302060c09b80971a8a04940c38afd132a1aac0b08b050c462bda092c181030604dc04b8d350b2a0ddc2c581250302061c4d188f5009601345394161840a061c0c0840302c10a6e0438cbc8377025c0c08183026e0ddc2cf8595070206ec2c58d4505360b94320429b95fe2c843578b2883771b1c14d818103760b943118b1485cb167c1c082e483771b1c14d8125012e06040c18137038a34d469c8181030e167c1c0864113421bd40dd860e8537049404b8181030604dc0e286c70b3e0e041ec8403030e06044d0829b15be05860438160853706040c389a10dea34d4102829b0c4a34e214dc6110377213c422804d0bd505668668142824b06040c1859f070204941ec8a5a824b06040c18a59149a04dc04b8159024a297a0bdc205010105660c08183026e025c69a81591a7218bc2688d3082b3060c0c3818112fe025c09b83770b2a056452f858b0d8e18943118a47010e294c0b0c063197905660c0818314b2293409b80970d92049635786c51a89025e2cd837d030e06040bb818306ee16540c28097024a058408b811513ee25fc0dd8a5b0e4608dc224817b02b2181414d89bd0d8e0cd42c5870514be227c451889b0a4e0c346ba84710e2e1b6c22284d90c8e16ec3528a5c853705640c1812502c2045c0c0811503760a6c52d461797f21c9214dc183030e06044bf8449046e06144fb88cd0b360df42d285af0b6216b431286230d42291c0438a5314ba018c6728ccd19b233142de85bf0cde335c3898011098905660c08183024a058408b81150376296c0c289f70b1a0dbc0ac86a30d0a169c34380f914ae292c06e8d091a0e18bc68141598536191c0bd8183024a058408b8187030204544bf81bb14b6112411b8723030a27dc466809702ee0ddc2ca89bd0d8e0cd42c58dfb1c0a297c3178527061a1b6c6f88897113216ac2d4882d044a35ec6db84cf09ae0afc15b8158853705ec0c1812502c2045c0c38181022a25fc0dd8a5b089208dc391818513ee025c2cd837d06ee1654353829b14be1b144de8527061a37ec70283350c5e185c6f884d90b4e18ac52e4617830206140c189f70b3605dc38b838311360adc1618703149629743348b308537)) (q (ReplayFast.packedGroup 6 0x34043578bd682b306040c181371a72061c1088cbd0c36021a0a1c181030604dc69c81431a821bdc5e6816104222d8c65e817b1a4d050e0c08183026e34f469c81431a3e0ba468081610422308430d8cbc828706040c181371a72050c5e68b27041e093c1538d1a828706040c181371a72050c1088aec828706040c181371a721bec37e8c8d02ee06140a18d0115fa289c619822d041e1b3c83b8d1b054e2faa0a1c181030604dc69c86ad1796083c14c8d1a825b06040c181371a8a0ddc2ca838106de18941d081a9095e04b40f181430d6206e469c82270dee01740ac41b986ee165431281a9095e078c0c08183026e35141d0812d02861ac4356859b06fa06e463f85598b4a1a920dcc60506ee165431281a9095e078c0c08183026e35141d0812d02861ac40c286ad14720b6c1718c8d012e17840bb82c3037231ec11b8449219218c20dcc18106ee165431281a9095e078c0c181371a8a0e8409681430d621ab45928d3d012e188431b8c631a620184348815982b235020a1c2db05c606040c181371a7a025c2cd837d02ee06140a18d410c5606e435786cd07b2257451d8c810d2213641618d310ab2181431b8c7d046e206a2acc205191a05dc1c0836f1a72089c654805d0ab210fc3a341b98302060c09b8d41030a29046448691058634c41c0836f037218ce2d28222837306145208c8d02ee066c38c8b4703462d5c00e8233037118462d68222849f061451d8181030604dc1308c0f016a036467541e3830618941d0820503c606040c181371a8a18940d48d3d06ee165425783a1040a166c1be824f1a8218ac37b86f905161aac308429d88520fb2145c181030604dc69c8c8d012e17840bb818518662a7c5168c3d0a521a4426c8d310e9a18dc61c424f825a050e1c0836f0b5a0a64111412d86ee165431281a9095e0e840c08183026e35140a18181030604dc68f82e9040a166c1be862b025a078e5508935203e078a096c181030604dc6a08d1f05d232341be836f0dee34e41278cbd043a346c15682930259093e37c86f7040a025c2f0818102ee060c0c286110d562a7c5168b03187a14a403084d9184a1d343108c38828706040c181371a8a347c1748625035234f41bb8595095e0e84102838106de061433485ad1a72089c111805d033618cc145854d0d561bf454f8a2d1606057c29481e30f1a1e3c3dc90cd0ea2419414e824f04ce050a14ec0d9056e0a72145cd3d191a166c0c0817703060e040c28b05154228bc620854f0a521b3c1458d7d1936007400f8b4d1836068c0e18da70d322fcc61d8c3f066e1b6a145cd1f1a7a0df41bb828b1a31078e02581e28c6718940ac8c348c4b16341b786250b390a66153863282b319a40c08183026e35141bb859507020dbc0c286f5035212bc0ac82e305d21ab468f8a39164a156c0af878f0f021d4445287070c0a088c0cd82a7181a0adc14c41598302060c09b8d3d15fa2a64619833f0ab614c436781588c2324bc81841a9861e0e840c08183026e35143088205035118460c08183026e16342cf861100ba2c5c3928d3904222f345db86f7087216cc6a047258b360df42d885af0b5a169468d8d231a821a841068bcd179219ac33681308c2306040c18137030e32f404384030c2210a45b18d268c23061c0c08183026e32f4043861b0c222f3230dcd390b1a167c107817b13ae346a308c181030604dc69c8187197a021c04b858d0b3e1bdc6a085b3086200fc82441a98302060c09b8d450742191c187861105d2347c16d82e30c361b5402e81a90ab6156455d8c650c4e012c69c81e510b2185236ac38106de442a30dc181030604dc6a2837d06ee0e041b783d90f062c920d4c61b0c22025c2f0818302be1e346ba81a90af6110c22486df18aa31ec55a85f900962e1230dc59f07020dbc30d86430b56088a0d4c15f0f2211c40c08183026e323404b85e102ee0e041b781850daa28ec63e82370c6241dc3028c0f0352088a36ac781114a1e442388181030604dc6a280970bc2166c2c6837d06ee1ab436a8d390e0e16bc2d685a50d4218c463d8c79080a19ac25d8c708c6308dc31846d587020dbc30286f7044616d46a04611812e17841be81810702061457e8a27186a156c19f8611185e08dc22486d502be1e441b08471013218c431a800f003a18242dd8b4b22562e7a36ac18115fa0e041b7805d00c2017c6108b9f0c4e089a308c1831532025c3088b6f0d2717dc30cc04d183918460c1804b15310c3e04b83a10302060c09b8d45061e347c36a87250c32153435587930d26346c1c0836f0e9234e4111820f0c211a4e0c08183026e346c1d08d45012e16342cf838106de1a4c69c8223041e1bdc5d08ba514ee350430385b3173610c421c803f07d6012c2fc8b588d2706040c181370b360df42d285ad1a621a8434947938302060c09b837d06ee0e041b78529153e1e0e2028bac8d2706040c181370b5a350430283a1191a025c2f08177030a1e0c5158a290d261d323c1c0970c0a0e840c08183026e32342f0859b06fa05dc1bb838106de16b42d286a1175a101461e8c3909b21d323a4cd1b030e06041c086370c3618441068cbd2066021a308cba50bea17cc3088b588c3332342f0859b06fa06040bb8183030a2c145508a2f0a9e14a43a486050b4a16b43508c3f09b21d3461d86190c36) (q (ReplayFast.packedGroup 6 0x5dc039818115fa061c4ec8185144e093c0ac872109b20d9409f8183012e05f481b81c5137a0cfc0aa8c2f0ab60a2c2f0843f05b208bc5b785f502be14c441688970dbd05f60c28a27049e056426c872106ca04fc0c389d903022bf4039817702fa30bc11b844902aa05440a6833b066e13145cf80e7001e007400f8b4b183217546fc417d83022bf4039858d0306167c1c0836f02fa0cfc19d89bd173e187c1ad864282fb0614513824f02b213641b2828b027e061c4ec809702ee167c1c084f30b76190c187817d07410c3e0c28a27049e056426c8721051604fc0c389d903022bf403980970bc205dc0c1822f045a2dbc5cf830f0bee187c0af8c1d137a14c436f84430ab630da279c7210bc21e5c34b8c33110217d4112822f16dd093e1b2828b027e061c4ec8185144e01cc04b85e10b360df40bb867b049e324435285bb05ca30bc39485d7169600e400e8cae849f01cc33d8365051604fc0c389d9030a289c0c08afd012e17840bb8183206e07144de871d049e30bc11b8155044a15e4269889918521b7c32b8c32849f06040c18073012e40dc0e2824f13790d96145813f030e27640c28a2703022bf403980970bc205dc0c18365056e0b0c15d80e702b22f6c33e89bd0ab613cc32c865b02be30a429884d30dbe225c025804d105a2dbc67384490bee30ba279c185144e0b0c0ac82b701ce166c699428b830e276414583a180962dba145c647030e276404b817d046e0a2a0bec30f02be061c4ec809702fa0a2e3498c2e82fb14c438f813f030e27640c28a2703022bf403980970bc2166c1be8177030605f422481590d4a19ec2dd86eb10ce11c4112828b056e2d2c07386990cfa30644de84d70ab61c9a187c18713b2025c2fc8618827f04fc03942eb8dbe110c61b42e5846e11243f842e38306061c4c68a9900e6025c117823714e217d414d42db8be641aa0f1c4490f461baa0b0c07305b6025c81b86470bc206040c1818502c226f427981810306293419f854f030e261443e859b06fa0614685906b0a4e1b5c4468895113611c438187050cd2181435085bb0dd62a6c2ec85d703c6298a16dc097206e191c03985e10b360df40c381810306061408a811712fe27dc0b089bd0d62153419a82a714be0c3436c888d112a226c23887030e0a19a430286a10b761bac52d85d90bae078c52142a7830a060c279426f8302060c0398097206e05844de8a5906662834323817705ba41d41758659150a0aec88d90f904dd0a6e0c08183156a044459041df8302060c039858d06de16644de859b06fa1a845068097030e061431b85d90bae00e414c81df003a008c4f142998302060c5328111158d093e0d4824e85170afc09f8224849f166c1be86a1030e27640c28a27012e18dc2ec85d71696078e01c801d03bf32dc65986f7195906a62cf83810d3605ee2d6864282c316341b786790b31056603981591861057e03981810306343a0acc181030632aa073c0730302060c5f58ae502262a1a039c07301ce04b6363858d06de16d42d886a280e701cc0c08183026e346c04b818707020dbc0c2812d20920fe401f83e7072632f41108403076208340ac82710062348c0d6902282b334c468d837d030e0e0464d81db036a0b944d3412d80e6025c2c6859f20920fe401f83e707260efc2d2843880e706040c181371a4e01cc4e38181030604dc693838b1a36025c07390371a7a061c1c0836f080604b40f581ed1a3205646988bd310721cdc3a2815f1a821b1c3848d390446103414d415f830e0614348815f0c5a17142e383b1035a06d401c8c9a82bf17f4364883d0ca105661c0836f0c66100c0c38181010e169465e840d1a7104b60c08183026e100c1c5901f030e060441f81e5197a081404340738302060c09b8d271a36025c1f7807302be05641c983bf1a461024096415f83d607b42ff8d19032a176c1c9415987de346c1c983b1077e348c0b187e9205e0794107812d8b4a34e2039c181030604dc1f7838b030e1ddc5e98741206a01cc0f5883f03ca0e4c65e8205041e0ec40438d39080610b40b18d2280e7060c1c5809717a640d43bb83ef030e167c1c085ff0c8601cc1eb812d009e2e22096c187030626e40268a7080e71d040c08183026e0fbc0c38073197a04b40f28205010e10b46918143a122058a096c1870306013c02a89851312077c310898280e71d04039820d00d6013c41f40e78b1a0dbc0a1812d01ce06a2096c181030604dc09681431a8a166c2c6837d06ee16541b784af1a7a05646a085990c561694698869118ae32020acc5ad028504b61bb859502b212bc0964159828616341b780e7061d04b60a1858d06de04b407383a0825b050c0968181030604dc6a2858d06de039c30281590302060c09b8d3d191a166c1be81610ab208b40c08177030a078c17182db0d5e29045978c890a9e017c0bd815e83c708b40c08177030a2c145178c41187e153c02f833b02be1b3c0bdc2c310d905660c08183026e34f42cd837d0dea1ac42a686ab1a022c0c19e805f02be1e0445287070cd218ac1454143825a06040c181371a8a16341bb859506de16741d081a9095e050c0ac817b1a021ac40b0417b9a7216341be818703020ddc2cf838106de084465e808702f610c40408005175a06e6256846a82b306040c181371a72350437b815902c3) (ReplayFast.packedGroup 6 0x24c08a811303022c041538d0b062e14a404b85e10dbe226444b8183206e07144de871d027e05dc112814f0672039a0a7c71d030206145038187132a166c1be817707020dbc2bf822515e60cf42ee8ad50d42068c308413f812601cc07f8113030204545808185140e061c4ca809703062b0c00e813f206e071415389bd20d635b465b413f80e6024c07f81150302044c580859b06fa0852092c449088e2bfc2eb8af281ff024c039812502c203fc1be859b0b4e1a92092c18103062a7408b8a5c81ff024c2cd837d02c218aa049c0730b360df40c38183027e2a644c680ff046608dc532829b0126056439485d903521a82049c13f01fe060c0c3898d012608cc532822d14fa0d8c0c08a59030a280c1be836f09b2049408080d701b2036c5458ab303461a2c1594125827e03fc171815f0306061c4c6822f14e2025c0398a99046e0a6c2fb8aa90a5e0d7c2f087751aea049436e412d8296054c20381008127060c0c38093131903fe0c08183027e29640c28a03030e263454c8073025a053c02e814b00be018453e8aad05b2080c1ae8307150a0a2c0ac84d901fe025c0c1813f025a053c02e818114b2061c4c6805f14fa018455682d91532080c1838a8505160564039830914e217d414d89bd04de054c0ef83330bc21dcc3bc889b08e208a431a85bf0531080e0c0818300e604fc096814f00ba29640c3898d00be29f40308aad05b226f438e826f02a6052c54c8333030a280c2cd837d02ee0aec16e8159040608ac855889b220a1c0c080866909a618ac32b8ab085bb1364161910685b30e041b78629044d0aee0c1813f030e26340c282bb140508a60c1838106de1c0c382866d0c0a2a2c0d1822884df060c0c3813f131a060452c814f00e6052c0968a990666061450188db02ee0ddc2ca86a905ba12bc0e289bd0e3a09bc0ac84d9058642ac88282bf8d2a04020a7c12d03be060c09f8a9900e6060452c8333030a280c0c3898d11b605dc1bb8595029e1aa416e84af038a26f438e826f02b20b0c38a83610d2a02620a7c185030604fc5018187131a053c15dc8db00221cf40c1813f11b6168a0a7c12d03be060c09f8a99030229641998187131a025c2cd837d02ee026460a814f057605643158203076e40dc5428c93060e0d9a15dc183030e04fc4c681df030229640c28a030b3616341be836f098a035c06c80db15162acc15782b30bd612fa0a7c183030e04fc4c681df01321d8c44d8c151532060452c8333030a280c03986690576056426280d901b6053c5458ab30e061a244de42bb825a060c09f8a9903022964199817704060aec1b38307150a19e414542bb830601cc0c0871d0cf226f2101c185030604fc50182b705762a2c542867d051504b60ef8183027e2a64039818114b20ccc0c3898d02be0afc2b9852f0a56339c55882d9025a26f4101830b01321d8c187889b18d50c2e0c281831406061c185898c861f0b640c1813f1532057c186871f0302296419981851406025c2f0859b06fa05dc3b28c151aea0d9c36c82c30c8e18ac0ac42038302060c09f8a59030e26341c0836f00ba017c53e8227027e060c0c08a59030e26340308aad00be29f4039812d137a0b640ef8a99012e1784302862104062ffc14d412d8306060409f8a59030e26342c6836f065e2ab4187805f14fa18a442e812d0b390c3e09f818302be0afc2958ab1030201cc2978ce70ae62a64186871f03be296419981851406061c4c68177061d0cbe0c1813f02be0afc2958ab1030201cc2978ce70ae62a64186871f03be296419981851406061c4c6817700c20c3e83b8a8b0cfa0564161871506c20264185c01f071a2a9216cc183027e2a641768072857f057c15f81258d5216341b78181030601cc0af813f15321ab409289bc857f060c09f8a99061a1c7c0ef818114b20ccc0c28a0300e6025c2f0859b06fa05dc36e888d112e226444d8225056e0b0c15d8a8b02b22a1433e89bd0ab61c0c416866909a6125431541df830604fc54c818114b20ccc0c28a03030e263403980970bc205dc1c085810af6110c224843f19ce0a6c55685f70be6057c18a81df0dba226411282bf058629940ac85d92065077e039858d0302060c1b786a90d5a05f64de861d0b3904fe039813f05b2077c170817c83bf061c0c08073027e04444cf80970e461c7c14d8b250be6077a16cc187030201cc09f8111133e08dc14d8097030608bc56585f703bf0134587417d830201cc09f8111061628340bb818306ee16540be85750af2133c26984d909ae2c6c58c815916120cbc2aa89bd044a0cc435490750cae12ba0bec18100e604fc0888a0d012e17840c1817d056e0b0c15d8aeb02b22b8c33e89bd0516057c5fa86c320ea0e6c44b888d11360b642a98b1b0d06077c37f829a85b3061c0c08073027e04444cf8177105a1124381829b0cd2077a145c3770b2a1964127c6c7095d05f60bb813f061605f411288990e2a11c40c3818100e604444cf80970bc216340c1836f05b215cc025804d1596339c2fc85f702be0a6c36e86310d520f64302859c82fb061c0c08073027e04444cf80970306110c2248ce7053605562fb804b159504fe0398097030e06040bb81830702061457e8a2713b204fc1458365049e056439084d902fa40dc0e289bd067e055461784f30b760c3c8198c20861f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x27dc161818712fe1c8404b8177024a2b2c081812d8a4e149452f85f914a1040e03981830302024c007811702ee039c3908115030e25fc0c289f7058604945658099137a136404b85e10b1a0df41c0836f0206297c07f872708e217d452d82370e9a078c09f83830c0a16ec52183070d4629240c985b503a90496184822f0449040e07380730126003c08a8181030a060c08b89f7058613640c3897f0e42025c2f08177061a1b741128897046e08bc4168a5b1596110c2fb8a508133039c0398093001e04540c081850306045c4fb82c309b2061c4bf8721012e17840bb86b10a9a0cd404c8a5f0a4e0c3436e8897113220b41128443089208bc5288a5b0bee2b2a04cc00f066a024c0738073022a06040c28183022e27dc161818712fe1c8404b85e102ee0264292852314a229542f985f914b62b2c184810185ca16f41c68a4e8133025c0398093001e045408b80ff066a153435886f501ce06040c2818313ee0b0c26c88cd030e25fc390837d02ee0ddc1b787170b06226c3be87030cd219b43358a4b14ae040c34a810101ae0262081c181030a060c4fb88cd030e25fc2cd858d097e035c15f40ff8306061c0c0897f0886112452885f314b5026615786c70809003e049818100e602640898187132a013404980730132044c0c08183012e003c81b81c5137a15340c389950a52039c43e82c309b21c8457a80ff02aa06040c3899502ee2bfc224861681ff060447381870d2a265204cc09300e6060c0c3898510fa026400888d5103102660c0818300e6025c0079037038a26f40498a4d0a9e061c4c2864701ce21f416184d90e4217840bb80ff02062a6c04c835f045e29a42fb85f515220bac6854099830605dc43e8187130a0604526854f02062a6c19f80990886053c16d8a90820708dc224809881ff01cc04b800f206e024c277826b1bc1003e0738073012621f416184d90e42025c0c38177030603fc2a78113130a003c54d82370892040c53481250132149c2928d0b0bf22a42092c183012601cc07f8113030e261446a869510f9040e039809301fe044c0c18187130a23540238818801f061c0c1809300e603fc08989850a9e039c43e82c309b21c8404b858d030205dc1b78159025a298c0928583105a1df444b800f14d208bc0a98a910be6053468583150d521aac1c189bd0676167430f8a76801f05640c38183130a21f416184d90bc20df41c085f51a161e1c54181930206003c00f81dd0bb62a3a0a9c1870306013c4c2414d82b217840c185f70be60c5436e8d0a824b024c03980ff0226060c0968a63030e2614073887d05861c8404b8181088610fc2238a9115262a3c2fb85db14d2049411789bd067e054c0a7412d812e01cc049811302b2061c0c189850a9e039c43e82c309b21c842c6818102ee0dbc0968443087e2a4454985f31a16053435486ab02f905360898183030e26140bb887d0a9e05640968443152217cc68585f7062a007411985e1029e1b740a68893220a04020acc1830a4e149468585f3152104b600e8233013304b42c1876d0131053e0c38183130a17840bb857b08862a442fb85f3062a342c11288990db903fe0398097030e06040c18995149a03fc0ac844308922bd40aa8afe81ff060407f8ac3030e2654073809300e6025c2c6836f029e110c22489fd15ea2bfc2ce85f30d89053e43e8181030e265400e8183149a14a416184d90e4217842c6817706de197443385830a962bdc09f8aff024a18741ad413f8b7e1baa07fc181030e265403980970306167c1c080ff1b5208bc1168acb15aa17dc57a844302b2174430f864281ff024c0c08183149a14a40c3899501ce01cc43e82c309b21c8404b85e102ee03fc4de854d027e2bcc0a7815302b2110c224843f15ea2bfc57b85f70be635845658d0b15aa0c4c36e833d177d056603980930302060c4de81530a9a293429480e710fa136439080970bc205dc1bb8595105a225c1cd824f1a15054e1bb85950d5212bc835414f8302061c4ca81770b76176c0a7413f803e111c30b40ff812606040c18a4d0a52061c4ca80e700e621f416184d90e42025c2f0817701fe04fc2dd85d1029f078c57f413f8302061c4ca859b02ee167c1c0813f15fe190c092860513fa187c57b87170b062b54402877d0cba018c20a86d1001e0e641e98af2827f17842c6837d02ee0e041b784490e9a160c302865d0d46003c2da81da81ff0604039809310fa039c04b85e10b1a0dbc2bb84f10a96152457b8afb01fe049457f84730302061c4ca82c309b2166c2cf8605084218c443288670afe19743808af2824b167c1c0861d0c8503fe0c085770bc216ec07f86350ba22bfa07fc181030e265443e82c310ca15fc2ea8af281cf024c03980970bc2166c1be8187030205dc0c1818501fe044c2948115132a281c580813f029e1a64352872915e616ec0928aff09ae1c8c37588650afe20b415b854d046a039a0a7c13f012601cc07f8113030204545808529012e17840c1859f0702191c81b81c5054e26f4685854d20d60c5c36f888d1136053c1ac8da90e0a17643028642829f191c07f807301260454089818116020a9c68583170a52025c2f086df112a11c4446889b030640dc0e289bd20d6153409f8187132a166c1be814f06ae1c0c33486a10b761764092863515fd053e32380ff00e6) (ReplayFast.packedGroup 6 0x1d262058445111608346b8474785f6003a154c59b0b1a06040c1837706de06142db815f05f604bc56882a917251ca62428489070d1c9e16987258482076a16ccdcd02a60efc16c819684e706fc13981968e433734350471f834e097237ec48b0cc5071e0e386fd00711a9e0cb8d81033110ee21d86a709fe14f436e4719881e185238ac53d0d7d1bc635186f10ace0ed2384c24701511c1688e82c08e03136c29e838682e73f6c27a8f12823f047c0b9445d864e07e2121c24303f1092e22e824a8d9b071c0ca427b84f61b3237fc24117d11bf6121819485770b1415d420785ce081c17246fb8c723592299c6e1206e1b042b085330a3111ce23981e48df3041470443d1819a440406841d18a6615841c3409f813e07441e880388dbf3bac7bd84f51ec91b7605e8468854f08cc1534621889e18845f346db8b56357212dc0b504b51b663ca891e84b70a7c13a825a8daf151489346d1815e096a367c10501e9092e12580a48d9b361412f425184a21f1481a80968d7b199432f84e7059e1a8231bc6370d5b17fc2fd86a586521a6e29e84ae854f136c15346998a66136c2ae83868d2b1a541ca46979b1e0fdc16083ec8d2b0e5c6c784688d2703dc07d84e50ada0e1a344c3950726136c6ce4683841a08447cf467d8512065a137c38b04dd19ee1c587768cdf0e2433041dd88b2077210ac03f042907661bd81d88cdb40ac1cb44438082110a18ac04106291976389901110d1172e0cc85cb032919661208657865207fa18dc31b05f5194637086be8c9f40f44054641a1aa163c893463584c6034a319c40902c518c610281aa8c530a4c4344625a13a2e0a30dc6c90c35187e1b682fa8c3707ac30046198dc21802309c20f033a1704309461785222722308c20f0beb135413182530f8a1f1c808902f1a0a067226ac197033206b40f584d5033917ce124864089df4194053825309de1ada2f5c6e10bf517662b385928baf1b24348864e8ba3135c7ba45cb84c606b483c45c986a61a8a12ac2e704a9171e01b8033048e07522e2c1eb0bfd160e17385828b3b1b843324599852642022c1c2930809160627690368aff146400741e9842207a21dbc1af0ef50bfe14882e9076d08961b7859506ee0bfc11242bf8d461afa0c6c2bf031915f617689168af70a4414a8fa281c7052c07187388af30a3407c424f97a640441274577815e3cf22bac8450bd915ce05680af1e1d038e3b780e28ab31d2c4534555841e1cf43d487bb173108560aa8423042a37a22a5c2890ff207ac2f886c90cc914de1078b988a6302bc7a8419fa112067a297c3470d4514b679380b91f71149e14281988a4310348a0419f8522329c5c5819e8a3f1994279c65f059e34ba278d0270eee40bc3b887f489df1b2426cc2630cc9135e17382912031134e1488834899f3de405d8eee899b429c8074447815602c476a439b8362111a1afc39b017a0d7a262c291104d09561488254892b02bc7dc4473a17e17ba238c6e30d7d111e39d8c48883b10ac20e8386888714541f5430f8e7a0c3a20ac213082910860578f4e882b321488c441185ce403a203c29121011016106873287b31da420843b7841e1cca1d0c2950af90e6e76980b71f690e0e205886b0f6d0de61bc80bb016e3aea1bcceeb01663b1a1b3ceed01763dc21b2c0b1015a3bda1b1c2e903d10d86056836086b302c41ac435d81620d721b0c0b11e450d7e7da80b51db50d760558ec686b700340f6903a86b302b40558ebe86af0034171434f836206a219ec1b106f2317208ac24702290cee122911e86730e242d140ef8d22124414a80ee866f0bb466d4333a1a6058a198c5150d890cbe1c4840f04261d7218bc62f036a31642e443158a2a0fb2189c0b11ee10c3e3dd883e861b084420789be86174344036430987121cf2183c2e720c10bae81a8cd285cb0b9c0f342e38712206215fc2bf0bdd0b860d881b71c850b761a7817085b716142c784bc85b30b3c35242c38d961ada15fc73f0f350aee1a08304856f1a443f342a787da40e46a1429b9d461a4474f4299830a060c066428b8a6e10d2137c2e720dd039e15280e6849f083c4374237841e317211ac2ed201d08ce299853b07d508be14b819f16fe1d9a116c269175108ae2878d3f198e0fb2114c1ef208a27c2112c51b001d08566c783ec8407033486d80d283c7083c5f041df838237620eec23f1a4907660e08dda83af0eec6c441c59b7a0fa20d4c00d0efd068e1fc8c0482fb002440a402d871200b20bbc1d906f6075a0b0c03f202d057e05a8cb082b3138c8294155807e406a0a9c4e70d31053e22e8d28829b02f4233413f868e1af2096c541136104962a284cc822f19bc2e5411588a20292081c3290a7a162a080c3f914c103fe23e839481cf02d412e40998a42161428f409789220e8a049c537095d01ce11c8220801f06040c18073013226f4049800f022e045407380970a96294c2a4852d14ad039e35481c4812f01cc00782e10302060c03980e70126003c08a8185022e27dc16184d9030e25fc39080970bc205dc081812515960c2407f85270a4a148c52f8a5114aa17cc0808a5a81ff22642f0818102ee060c2c186dd01fe297a092c183030e06044bf8177024a160c221844914a217dc52d41258302060c096410381ce01cc049800f022a06040c28183022e)) (q (ReplayFast.packedGroup 6 0x3d4009859b0b1a01cc2db84ba80e7004c100859b1afa167c2d58a8107a62aba010c59b0b1a167c1cc83b308660f4c3b140178402004c6be859b0b1a0df42cf836f01ae0abc00b8d83194233246ca85ab0b6e362c21984c31afe0f4c1d9840b0922311200bc201002635f400b8021002616dc6d94021852a08040098d7d002e07ac2db83b905ae0ba4173800f1b6e348c2898da0803f288c50f866b1449005e06b859b0b1a061c0c0859f073210cc2618017003e102c6e582950922030200fc59b01ae16341cc84c3030e06143c38861196602344bc80d913a1005e2cd80d70b1a0e642618005030e061464a8ce5052a124450f89d3003a1dbc5a1401383d607ec01084f9002e004c6b18d5f1ab633bc00f8d77052a12441dc82d705ce003c68d84ed007a0e0c662401f898a005c00981fb03d616b42bc401789f20084002837d03020dbc0c280f301ea1a2c156401389f200840fd81eb0b1a167c1b7801319f633dc67980171a221314039843319720834205801e898b07ec2c681870302167c1c0836f0b5a10c41118086802f0a4c3308cb9007a1fdc675401389f20df41b782ab002e08040fd8775004213e400281eb0b36061c2cf81850532098c0c9803100260f4c6bf8ca11b160ecc0da8a15139d005e0108005053213e41be836f05561f1c0fd81eb002e16946bf858d030e06042cf838106de10c41118d91010e083c3c1801e802f0084100819304c607ec3ba81eb00270a440c281870062131400982070cc2326c01e8c948027061c0c28013135200445094013830e061400b801312e51f1e27c8021000a07ec3ba8201030e06146c1829904c6064c0188ca3001213123d7c691108504a61be8187070206140d681db201a04a200fc187030206140f28a19138a2b643da903502c60e941d8801f01b600cc64c47ab8f56366c3c18dac8f57102c2078dc48ecf036c38d4661907e189e80988688af316342cf84311ac61ebc6b843a98f1e1e4c2bf41e185223652010c0210752061c0c080810c4e020a088c0b3026903e60c08185206a40441d281a1091a15e2010c1fb0eea08040f5836f00e604446cd8d6319a208348908d270cc200843da81e105ce35e46c14021841a061c0c08185206a4044434819d051a06b407c8d6d091a008465146619a4e358c10681870302061467d814b140a264c0f287b50f76404439e819d002206b46b68ca280430e8c011802112e1185e06e80df1409044608883ef224208041bb836f0c2e1d9c00746178b1a165482e8518822308040fd877506de01cc2c6859f0866044466281eb0cc213b41ed8c510ff61ffc16b901120ca185c65e82e71af2332230bc181030604cc05980b91972185c66446618cc2003c100837706de1d9a330c18103061f02088c1eb030e06040c181110816357c41f820d0f764144330899313061eac1ed84ed0226348c3e0c0ad02691eae0f58051061d19861068181030601845238045061d044608886610e92450481080450e691d2602686618302060c53d805f14a504460f581870302060c4e2899b131208346af811107de01441c983b10cc104460c081830f120b5c0888d731a350ea62c6859f03f610c4814838106de088c0f5818703060ea43a487af1b5a35c466f840b041a1eaa3d7c74907020dbc111818703061e0c3d78cc5041e1eaa3d7c38106de088c0c3818304221eae53d804d13890ea62c6859f08620ea46e24797816e1d421d4c181030a366c6b18cd1081e084c50c8ad910c603648438cfa83f70ea40fd81eb09f216cc2d78d711b22380469c82930fed1e3e2c683770b2a0dbc3c743a9840235e41d4479185ae31421d4c1fb03d60ea42d78d711b2208340f287b5202218a42d98e00875307ec2d783a88aff16341bb859506de0bf428b800e8753061c0c0838106de088c66f803d010107ee0f581fb09f20ea428e857f007a001458887968aff0e041b786050446061c0c080ad162202043cb451d8b1a0ddc2ca836f0afd0ea627c81fb07020dbc3028223030e060454083a90f2602043c843a995020dbc2c686050b661a8c27c81fb0702088c0f5818703020ddc2ca8797007a021c0ff82fb0752003c28e87a38d8217e41c94797998a332465c820f0522218a3c9c18103060ddc1b780bb15a235ba3c8ccc5199232f426b8cb88f1f0c0428e800e89f335e410041fb8b66167c302838109f207ec3c6c5a90c8513e60f58181030a2a043a880f316220a343c6825f05ae084427c8d668f1b0a3410881eb03ca1ed43dd901120a2095c840800f1ac613b46c647518b1a0ddc2ca836f016a02cc2bf41fb86de163430286a30422167c02e84370702088c0f5837d030e06040c18185056607ec50c89c514f62b645c780d919f601343a8420186ee0e040fc41fb86fa0dbc1598187030210340fd8dcb04022e5a3c3c18114162b9a3bcc59b0b3e16dc3bc4783881210346664781841a0cf23bfc0f508be033a3bec38b1b7515fe17d857e8ef316ac1e9477587120e2c6cd477386ee0e046cb4763830e06043b1476f83260a623b6c42904451da6106819c8ecf35e417d47659ace13346eb476395ae1d8c4e08065132d1d8e0c38181101908762c681870302167c0408083043a10c23aec4ed05ae003a3a8cd09088a32e23a6d06322811d263a48dad088a33323a4c74919be331410784091115) (ReplayFast.packedGroup 6 0x8941004193844a146a028c18703020f5a022c2250a3100661d780158b6612fa008c011002a003400481c31939005600a82250012329200ac187030a0f3c0e7803880231e4c00881fb0046166c2c6837d030e06040c1836f030a08946bc8019055e12fc00a40199af208940fd80230b3616341be81870302060c1b781850b6a16cc15584bd002b005400c80db13f601144b94019830e060c544804513a500560fd81870302060c0c280df19d20114703401180a200443a887a2802306040c280190022005450440518f26166c2cf800900a20e346bc87ab07a608946be8183030a03546b6819303f6359c3c18d868f57061c0c282710f4708946524051830e06040c1805112fe01245284051830e0604028804513311e5e11284bc8f2700341128d528f1f02b4110478797fa04d23c1c2910b951de6106904b107d1d0e56d80d914351ce602a896e899b061c0c18185023627e4027896a823307ec39c874302310ae6266820f0e260b5c15c475d8f061de208dc183030a27fc0c38185142e012c4bb4119829604643ae811a8f07061c0c081830f06294402589988f07061c0c0818300aa013c4bf4603807e180a3bfc1870302000c8528803040a0f7420180868ef3061c0c08183159a291402689908edf01948524749830e060c4f28b7700962a9a39dc183030a27e40268a168d1736840948d228af307ac5de411b8296046c39a421d801e16340c081830b2a146c28b80b9043914762c681810306165400789cb02650f96010871a87af00fc0404129817604a21c1c08d11650d2620689c682bf02b40af433d80260652112c0b1098908860c081830082089409a41fb83f6008c0c18185019e02c467f40b78b5a02da0fdc47f004633fa094c181030604a20afc1810306057a0f0c0bb0a2201ca0afc03d026504a628880410269044605c913081f3288c06d8c068033061c0c08185132e00644b640c183c235da05bc023004233fa02fc73b0339008e1bb805f001e0dbc05b8797004601cc1f282fa80e706040c18072804704a402f800f05ae0cf41c5834900463254660800903da2ef2011c38102520df41a4815f03a60dbc110833d016e004c02f800f05ae061c0c280c11a92327407c820d011a353c4d38971004604441df89c08183061c0c0818303da079c3dd87b30eae41cc0608c9f041a26ac5648a67009a3382060c1ed0b1a061c0c0859f030a0234060817d102226444b789a500ca08341f780171ad6008c21983bf0d15057e1a4833d016e04a4009805f001e0b5c0fd858d030e167c0af8d4d194207b404681e713721eec3d9875720e605f440883d7002e362c2d2843686930cf409480b700261e5c0fd858d06fa061c0c0859f07020614079827101ea1d440188433091a0f3c1a481d502be33241c18d7e867b04a405b801303f6061c1c0836f1b0633446a8815f03da00341108d63041a030419e8ca31b7e070e1e78750825302dc00981950252070c2688d790a3903e6205820d122e03e43da451d816e1e5c02f800f03f616340c383770b3e0e041b782fb1b06356c5888ca1005610cc6bf8cc90442102c106808d138904a605b8013033206543cb805f001e06040c280f304ae069c0fd837d0702356c58881db025235fa05bc0b7016a017c00783e583020614079829984ae0a62088c1af036a355205bc05f001e06040c1837706de0bec28e811080bf061c0c0838106de15e40af80b70e9215e402f80b50989030604681ed1355017e1c0857906ee017c6bc81f880c7262c4db805513cd017e2bc80b507020dbc0af8221016e001c1f183e519aa061c0c081830182270c02f8b5b009629e202fc05f00c62c2a05bc57902be16340c081830b2a02dc28c8517163a451401e828d1ace335433081ed0edb35e46a946278c4e245a112c5110a2a08922bcc1fb0af2361a3b1c37706de143c00782fb0a3a1e4a3a8c187030a00ca3a4c03f01061db4040468b830e060c4c38aa313be012c5ba40b7816e06040c181850efd07ee0fd8579816e131228ec37706de345a27cc7cf0f8913160c1818508fe033a1d4c3f9072504a60c38181030a03cc07a8031051a12340e781288707030441442a9881230420fdc1fb073202ac1548181030a02ac079868b01e90aa62cd858d030206145c941fb9b4216dc0fd4225840206040c1837706de15fc17e821d808204ca100c58d044907ee12680ab162103060c38181018207ec1008055132201944d54201830e06040c1898300ca25fa0fdc1810306013c030804d148903063a48017830e060c4da80551311004e00985b5002e07ec3c79133018107ee1008d790026005c1008d7d0b1a0ddc1c0836f03f600f417d81ff0b621a8c3bc87a283f7004c00b85b70439030600b84f913aa1472039c03d0269005e27c8016804312446ee4017802e00843d88013075206040c187510a3a04cc15481348043004c2db86d50b361634261859f086608040098d7d03d616ac1e985b100e603043d5839303f60fbc0108de7088a36fa0fdc36f06fa0abc6508c9910c232ca060c59b0b1a130c2cf843306de0df41578cd1197233246728cdf0f062182039c58d0b3e10cc1b7837d055e35fc6668db319ee36b43d5829504222e3a00bc201002635f40c4837d06ee0e041b780170daa16ac0398ced19722f042db802119ed01ce0c28181000a))) (q (q (ReplayFast.packedGroup 6 0x57e007866c82ab003c6c24133801e3792097c00f1ab104a60078dc68237003c6e04119801e075a07cc00f038900a6007802881bf003c28340dd801e208206cc00f092d030600782c0816f003c2d04081801e14e2039c00f070d018e007830480a30eec022c3f30725008e007803f075e1a641f6402187f20e5a00fc2451b4d006601f829c802f06540cb8393072a17dc2ef85a709c6196c167862a802707d412481948023221c817840f042219240f2862d0b89003e00c801700220084007803d008208943be80031006004c1f78b7119a9006600f80190385007e00b80110042003c02082250efa000c401801307de100c8a040198026003c00281850306033c1c682250046166c2c68018802f00840078041044a36ea007c013003e004400b83890006200c1f78021008a0b5c007851d09da144c1ed8dba808b004c1f78017003e00440fd83890006200c39e87cb004206040c1804515a22c746dd8d87178e2ecc0288dd6808b004c00f8011002e0e24001880307de011427683db03f600441c4873d0f761ea41cc90a503ce07b46a8833d035a018c2d685b11b962ed46b140638b1a167c21890291b8a0844668401f804206040c18129003e0b5c00781330a2a02e46c382e91bc1007e00983f9004204a400b801107121cf43dd87df1ba5005e00f80210302060c27687c08027004403980c100260b8c6664013818201cc01080230b3616340c3818103060ddc2cf8381002601040948081097a13b400f801703fe29ac201843900c602dc5868a57009a2672031c3930762061c0c28063016e25ec0c18185140201345184063871200440fd80db00061fbc1cf4017803e00440fd875d00c601843b380d88027008c2cd858d0b3e004c219875d002e01843cb806383f61d7406f80db030e060c03140c1818201cc11280dc81bf061c0c2811b0e72133206ec399003e13b404080130eba06040c18021026e0b5c008858d0b3e1df43b78b07002d0306039822519a90206010804108860112039c021007a06040c1808100e604d2040c08109da030416b80dd003e0e24008877f1b75037601080c1025e131206cc11b009e1cea00bc1830e92005c027804d14dd03060af80208103008401e8443008a13b430181fb003e008401e9029080607840c3818100220e041b78081044616d41f24045804206040c1837706de1e1c09b401f808a007c0e14073815a008200fc48d0b6e06140c3827106fa0e042d485af03b616cc00f40458042043c022868b004201140208129030e0614138815519aa3294039808d0f1e00840fd81870302060c1bb8381030a2c7410e876d222635e40f6825703f226b406c899080e70084094815519aa02340398187030a0084094897d0a2a361c0108129043a0b5c0c18185030e25ac45480110af225bc0f880551ba60fe44bb4073804204a4087824d204a0882022c045004200440c38181030601cc01e8ad10efa000c401808308060f746dd4073844a1df40108183030a444c1318cd500e60d6c3b640739b7600840c281832226098c3be801103f6361c81688271bae0a54028c5ad1bb901161128185030e008c2c6859b008a12f413885950a2e00842bf80b900e6004c66a8ca50eda02340f689b8808b16342ca8517001e0ddc1b782fd030a28cc0fd8181163603646018201001d0086010858d06ee16541b783010326003a010c02100a2011406e859b0046163426180df1a590086028859b0046163402284c301ba030406f803f03f6061c008818101f20084562871a81f301442cd80230b1a011426180dd1b42037e6c980bd0ec50306028859b0046163402284c301ba037c07c80c10232070e1128da0823307ec0a580110712124408c871b080629ac0c08187133a0ddc1c0804b03fe2b3a060c1fb01be052c0c380dd00a2166c011858d008a130c00881811b660e2408c82250042038c4ce804d011a012c5868cb3159e1dcc6bc8d7d018103e606e80510b36008c2c68045098600146c98ddd00a2166c011858d008a130c06e80051b263684028859b0046163402284c303f6037c0a5818700220604248871b073a1b5456d40df83f60374028859b0046163402284c30022333467284910e36100c66a8d930a1e00141f640dd844a01146d0805103f600842c685950a32003c16b80450eea004439e87130f7640d46dd8011030e060438d84030f6e335459d8086808b03741bb836f0e8e16342ca8045030a061c13880510046166c2c6837d0702037c28784bf0b5e16dc2d481db003d037e0e180dd9af21634011859b00a2089425f8185030e09c41be83810b6e074c2d7801f86fa0dbc01182b30b1a0e043518223055616a414c801f01ba037c3048258803f166c1be86a106de163435181fb003e28dc5c88c07168618242df8de6803f166c1be86a106de16343518181003e2b4c5788aef0c1219ac700401f8b360df435081fb030a036c07c801f142616fc6f6429983f606040c28299144228d2155c59f07021e3212cc1fb0302061412c874281bf07ec1558d7081bb07ec0c08185146e037c06e8a1085570a5c700429983f606040c28a3501be0374507425983f606040c2861680a3089469680110b1a1654028877d0a32003c2d682d70b6a1d92028c5b30b5a375c0fd801107020dbc6d085b51ace088c197805119a9080612c82988387) (ReplayFast.packedGroup 6 0x1db61079015211506fe0de81bf00c5062e0c59068859706540cb81eb04c615fa08fc0bd0d1501be08286a7006e091c03781d506d60b2c08f80cc8ce7083466e443b824a110c36b42ef817a10ec19282ee8a3309f428c464f922e01f44344627881e29fc0f4452585260ba4313426d8a4a09b22cbc1ed0c9d0a1e22b8286802b165c2c480150979133e22b80a280bf083402f447383e211ca24bce3b1cf618bc0518009011a230440c43798d2219ca016c40900590d9e13b806304ea0a7c12e4131816204c45a24313884e01ca098c13101623dc42d58f42826304c418980b11ee216945e18f7486271dbc2d38312826302c43b6837906ce3d7c77585a50b4e16ac05c8f75099e3d0c7a98491052e0bfc1078f7b092e04c23b7c0b11ef11db62d483128ed70bb436c4767836a311a3b2c42500e51d8e1c58fb08e9b3efc27a8fb08e8f0e2c4388c96855f0db41574739829623c211fc23f0c7d13f60f8873881ab034406a80ad0825138627e8072836f09a40db4117876606d439b811683a313840e8434b87e60a1a076c34b01d91bf60f68e7a8b3702bc2cd41b7836e002c0c745338a66023a329c3890ca51af61c5874c8047108c011469d9ad2066234cc3891811146624585188cf309f437e4277815e09da29cc5350a7117262b785c881eb02cc07a463b871642ba2cec41d0bfd121e3bb874110f5019648488e300c20194458848712010afe13082be896f28fc5f88032811300140448083096e16745ea445b88b6028a25bc005096e2f6231cc1ed0e8d187e17390a48c33137422d80728bfb083c74344a1894201ca022c04519c5174e0d881ed0e0908ee11d82228b3b115c1c943519dc60a4c7684343841a08447d343418a1a01ca0bdc35106861b02047c17b06821674122808e8a5f159c29744e78d8a15843604081889614e404086508683139c370865f055b174c5aa425784ae2cdc1a082ac80530d0c01444e78dc2139c35e8b5489cf139c2ce817b011f0c8404744e782f60db4370865f0d3a17ec2ce83ff07fa01cc38586c10ca2143427345cd848a190a273c27d06350a1e29a855d00e505ee2ce827d050e05ec30c86e10bfa115432f85cd0a6a01cc2738b548b9b167414386e10bfa197c1678651206e0d1c03186390cf21a8a0bdc6190dc217f422a865f0b3a0b3c2c3817b0ca21c4434c863b00c505ee2c386190dc217f422a865f0b3a0b3c28685610d821734350861f02f51d760f8817c8eab227419c403b879e2cf45c081cf00751d46204886b10f11d2628783e68e8f07c473f474387f244941d4473b87f229ac0d1844c8db307a410886d90f691ce61c583f117c91ca631783b11aae23f4678436384220d8a393cb690c5e42e2226c39707261134112471f8eaa2d2238dc45b0725005e0e783cf002d1c26624901310f51c166238701a026422a371c6e10dc6100236ac5a50d791b3e20f8417044a05ac08c83968023103c1d483f90762004462d401f8dc20e4c30c801f0bf51a9e082803285bb020c16e80848557001415546998e161c3c350837b0c8513ae38e8b6c85ab13ac16a86a0897b16242cb84bc8d2f0fcc039469584262c7a349c2890ff219f4393866284ef09dc177468b807e064a344c4a708f201ca340cc6110550556057827902a919b6287826a896f113422d8082894b129425b80728ca7168c20789ea8c57106c1f44617820a03ca2edc0ab188604142da833d1bfe0e522e2c27d04b9168613e825f04ba0b5c14686268b3f1dac4394127864e049a2cdc27904be05560aa825c8b2b0b9c40440e784f2039a2c6c00113c1094614a82508aff0ba415a41c9839206522bcc40b18e60e5a2acd0b120a22caa07dc149091a03ea18cc03f10bd078618c81e08a73157c225807284571594115451d896a107c1d7407b805a01ec5d942c985921a0428945198cca02bc12f80d3063e048c36b45138ba61bba283c269001a07b4400425784ae2cda266c197006e03241ca40a1848e0282262c2d103b5130e3b088a0838f023468e416b87260e542258224813b0e340828271038e115c0528225096a0414160803302d6027411244c185261eba25fc409189a325a254cf5f04d23f5a24bc40306290e866308652819f2fbc06743538a1e11a210ec3b5043a1b72072c02d09221fac07283a0869b0e2c1f8900a82e30d4c0b842f581664582130c2f50d8e0d341304227827208e41b48226890f08f4052438f830e01cc1fb838e88a3157c21b443388f20e5a007c00f16c1107612485db1b4d0f961e5839482e315bc0b843db83da07c47b041538cca054a1ebc4a908d50e7e3418e88873b1c7c0cb43878c5e22442f7873f108102de5359049016e0ea21c0c47500e50df6228870886ef1134039436f8ad212ea19ec56901e6130216fc2df0ab60b9c174815d0ab21c0a197c22507290c1628083ea860302c423f825885fb001408280cd064e0f42160c0ab0d9d0aee1e38392855711f412c42a786e60b2c1e8429d89b612ea14ccf2d05d23c1a13dc20d111d096612c8466801f003c13d4259801e1a52115c00f0d11089600787288443003c380421d801e0a9a100c00f0e09074600781d083f7003c34c41e1801e0aea0ebc00f0d2d074e0078692838b003c35341c3801e10720c9c00f0455061e0078486830b003c6f94183801e36ba0c0c00f1b1d)) (q (ReplayFast.packedGroup 6 0x17cc09980a1008a057c17482ed05b618bc2d48fb51e46105e05c916085b7243c4ad86590d5e25820afc1ad02bd028608d85af035a011401b80a120063ff40f8815f8e0a16dc7d241338aba057a050c1330142157408d80e102bf057c26d81fb074e0eec1c9413381c2046c20b81328143038405083e68253052c04688ac8143038408d85af014206b40228037091a0fbc1fb83f304b217cc2ec812904620b6c0f88ff91ff63b74259876f0b6e3e7216dc1e7217e243c48a890d12121aac30385f11ff104a64978931125a24d430386ab1ff224cc0f8812d1205046e05080e105b612f408d812907da0e2401b8fd301c2028425e82db023607c476a80451fb600fc0208e9d1a963c4c0a5806505da239c118c2410fc9028607080a1020700fc84340a18712040c74e823101423e42118c389006e3f4c0d681f10ef102862d5810307123a7401b8fd31fa208c47af8ba303823934050808d118218bc238423182060e2474e80371fa606b411881f30f3640bc1c4887b08e316c47ea410381c216bc01b8045094612e425a83a708e216a42ec84ad09fe12ec2798a611ff2028429788b70bce178c45888c502060e5a27fc4bb0b5e11c425986f709fd13ce53080a109e6230437b852f9d62023472c44bb8b5e11c475a823f14c212ec72d44ff9fee18bc53084f39d6e397425dc0a1011a2302259cffb0dee3ff2256c5af08e224fc4b184ad1d5e298472b80a1011a231a256c5e70bc624544b483291816162a250c8f711c2044c4ae4471849216a431f44618c16249a143c319050e05821ecc38b07120f6222fc6f7118d08a6365808d11890386180838b07123f0c2d4838b07123f0c1d580e0827f0e2c7f680371fce01141148fee81c30e2c09f8fed1fca00dc7f380451fde2d547f584df0d961a444b284350a7a0382114cfe90bb218bc37b8962827f0e2c1c485b31f8503862a08390808b01142db80450b5e08a422f80450b520e2c07083011fda3fa401b8fe7027e3fac7f284df0c7a332a22fc5b300890f261c5820f1f2d08a6180838b01c23e5c022822909720c0400a4229808a16bc1e485a9071603841808fe91fda00dc7f3813f1fd63f9426f862f0d2208a21e4c38b01c20c0402285af041e3fa21bbc37712be24e42e088fe86ef0ddc47d85bd11f90dde2e185bf126d0d2e59a852f14e903860708045027e00dc0288dc300e615741a1c56716690856028803f0632108c6f482150046157428a84ab110a02a212cc4b3094108fe7fd90010c5e3fd2114c923047e257a070c0450a0216bc07086bf0d8a16cc29740e1808a14042a083ad07cd011611480e1008908a6114813f006e2cd4022845f08c20962022c38b07123f0c02285850b1e16441fb8501097634dc1f385ad087101161c4838b1f8600dc7e983430aba14540af812909b60a741a5862b008a169c2d685b51d3a0f247e88fd51f2239340f881b50e110d0e01b8229027e2cd2117c3c900e508a62b3868506020d0a100c3a708f21d241bb839283af0004114413f895a08041178389071611c423e8be31e22075c37a848d0d0a3f3427f85b11f1e04fc31a8fa8827f02f436e86bb027e13cc12f4635852641b457444ff84020e241c5822f095a3f14238847d17c63c4401b8fc703ae159c7e48def0d4614bc317836d168e18fc7d482e7126112b6100822f07120e2c238847d17c63c440eb85a51f9237bc2d385ab1f9a14bc7c78b4717863ea223dc20f0ced11c610081d70ace00dc1c583891fce3f0c2388fe91bde1a142db85a90d4614bc7f68f971fca0db4317863f12560a4c14b8fb10f923b621c7c5af095908060eb85670d0a19b410083439b8612ea100c1d70ace01441d58343071d075e180820081ff0aac4f981d701fd080601b8389040211c42d78fd31b8616c42d68f910976157433a86c70d7e00641f782d70d923a740f8872f122d11c61c583890b5e3f0a100c38b071208bc7e180371fa62d5410083f703ae06041c6800500821afc28c8f130dca3eac0f891270c6a081a100cb55045e0e2c1c48fc31b863f5401b8fd30cea12ec2d385b51fa2355c317896304020fa44a3803f028e1834490420181820804238434389ba2d52054c2dd01522f541b68bb0838f3fc47568e550686071a226c74101210e9e1fb8696845f0eac5aa40e189fe11ea01bc44d1b860e2c1c4848d074e1e3c1ff83fd00e612cc3c384a7096a3b643c98feb07560e2c2db8f97052e16a47f28691045e03840d681b501fa00dc729479396aa0eac226478f889a0eac1c9478d8f1a012c02689068f1b235c02788ce8c330e2c729808d1d4d12b6256852e874f00841fc805103f60f9c1d383a8889b0c041c4838b1f860fe433a8dc3097611341d483e907ce00fc1cb911d0b5a3a740fd85b50c323f542cf814704220e0c726444d86020e241c58fc307f2113433ac55d0aca0f9a315c03f0c5510ce21980728b3f0ff41e4839281c303842cf86748f0f3fb42538fcc8a3b37a429a83188957108c28e83f3075e128c03940df80e6037c255846a8f072f1c5e888788cbb0e2c32e45c78782221406485c68eff03540cc477da13a1d04327477587822d5212acfbf1e5a3b9412a8fa48ee707c417244e18a0a13821fdd08d10210fd61fd83f500e519de14b867710dd1dbe14b8bb50cef2dfc33b41c98392018a2cbc00b0b2d) (q (ReplayFast.packedGroup 6 0x1ae40fe891280b32f741c48fd30da6131c1318bed0712368c6cf8fd300023d7c0fe81911212242c3ce879b0aa21d5c817873f00b202442f784490c160f6202dc3890002079c3dd87b30eae211402d85f1027a14647eb86cb1fb61424057822501a6098c13c81d71ebd01961c4804500ca0cec789406587f20e247e981f107de043c0328fdb05da1e2c3d988450be21b2c7eb848b0a320c0c2a581fd1205019608783ef008a0fdc1fc83891fa601a40f883f3006e00041f68005007e3a7403a81e70f761ecc3dc8757108a41943ae80590be2393404586c900ca3eac1dc8253051a098c62180d31daa122c1c68291095200d40e08f9080cb1b1435f81551baa07f4032407587123a740878fd303e20b5c1738fab04be1b1c3628dd51076019400781fc80d30e240f88001027a016c3ab87bb06763c4c893878b05ca3f6c13b8faa808b00dc1f7838900020f7c1f0811500ea10942b68427034603b47e98fd51d3a011478980ad027604d416b813d03e22eec0f44045806e0f7c07683e100ea068c2b58585022a0e2408780450826449c191831d03321b1c1ed8fdb05da240a022c115071201d4213803707be03b474e83e103463f4c2b684250b0a112c20183ef012a3f6c03482c1023a3b54245814b086a01147eb411d87123f547e98b3d1fa2377c003862f0e72111a034c3891d3a39340518069011a22aa076c47f02f902561ef80750ad615b42508427022a0e2404a80db86023a7204ac6a907c201d42b6856b0b0e151c08a83df006e036c07688cd11b2052c0a8809481db0e2c1c480ed11de23b429484f7103a1d8424984cb099223a41c688ea81db052c0a88113012a254a06dc0db01da23b4089895281db036c33483890cd619c40768301210e3b540a5813311e501a61c48e4d014601a40468113117d03b63548389091605040c68447000d036e33488d9075619c44698bf7055a2cc204ac3890932130c381407f88fa118a03ac3a7022a00dc22583df07f20fbc0dd83e101b6049418884c71b9a05c41c48fd11b46367c7e98e4d0796006403f80751faa377c20080070c5e256c4aa89631182153433580951fb2124c34690c301da1c5c08e852911b9049608a803708960f7c1fc83a706220e240dd8fd101b63f4c26383ef07160ddc6e683cb00ba00647ea8ddf0c5e256c4aa896311e2257c2a6833f0cd6124c37988170f0a25843a588a51c1e1c0c08986a9024a23721e5c3891c9a100c21c8e9d014618140468069117e22f446388c30a9e0cfc33587070986124a1bbc171074d06ee09483a680d3000404680690e3e1d620b8c3cd02d5036e1f080db000d04a61e5816a81b7045401b844b07be0fe41d3848507120c447e983e5072a3f441e684e9088e02b40558f1302e206ec09480191faa18bc06d88ca82530e2472680a302523a7206dc95501b623c20ddc61d0c79045608a841f07be112c01b81bb07be045401b831188ee05f20ddc0730a76118a08ac5b7083e0e9c2c783110d52108c20f85af0896100c1fc81190b52377c08a80a3072a373424184350b6606ea138c8c1116a16f446141bb84521aa42c98471037639547fa808d08bd06ee1bb81ad037508a67fc8e591ffe08a475841bb8d5211c41388fa31f4206ec7ce44719d663abc0dd8eb484e3084c62487a5110e185488c84b2822b0e542728a3d022a09c2170c1770146125c051817705c2395c75784711f39125e72c8f9f1d6211c604681b5115d0b8624b862f05c223f2200c967124618244af431187be107c08c83a708020fdc1fc85af0b520e542d98ddf09c6120c2378b350d460da41a3831088df3ff48018ff7200e332c802440188ea0e521d5c8d911c219ac46f418d8716052c47788ed11d6152426484f708de1d7c40e417d81621192099cb3111c90306355847112b5020e2518960808b1b2c47a403786020fcc09984dd074e15a40c083f701820b541df83cf0142011401b83ef071200047e98e4d1fb6063419d8f130f161eec3ab8b4902fa022c74e803f01050cee02083ec85ab04cc1c6818109ba0fbc0508045006e0e24000825905aa0e9c2b483011fb6063419d884b109a1d5c3a0805b03ce1e2c09e82d7026e3c4a19dc389006e3f4c0228fdb1fa217c46dc86c90d963f547eb85ad0a3d0b5612c838b07120a1e1808fc284b30eac099422b836a07ee2db8f96831b07ac0ca80e082670e5423f8133006e07ec1f780a1031a19fc256418d87123f440c6837706760652099c3950a7600dc20081fb09b601cc2b483ef01421a242db82590b5e18f41158a3d05aa03241bb81971fe23fcc0fe828703e204ca115c0370b5e18f426d8689045612ec0518089811228fa25dc5af0b6e028401b800102c2071c1bb84ad96aa137a0fdc5a9072a14ec26d80730ace07ec0228037071211fc7ed8fd303e212b40fe890d122a1aac358891312060c7c2c544ad814200dc6cc8195032e07fc1bd82450bbe169c32d8852831b0e247e98f5f071200047e881f306ee18b419d818d120a170c48844a392d2181c4a540a186020282238c6ab0c0e2512230c60708c10b6e2f1890e82bf014427083e68267051c480811b841e0e7a070c1f103da3dca050c0a101c2046c2d7804502be04cc80182e905da14b48b08f2682bf038402280371ffa0ba41768fb7082e3c92099c1f10236038402880370b5e) (ReplayFast.packedGroup 6 0x14ba00ec11b0b5e012c00a85b7003a051c45988f90b52028208ec41f001e014411283968237003c53040a1814202347218e55036238ea00ec7db0b5e012c00a800f072e06540288197157a051c2e68159019223e44598921124623242df801d1ca904561f384190ec903b622c83a8806f003c01b80ed0bca17a449d40ed801e24f42f389608127421482480930bfd0056025801481b3106c1894037801e244c16d8906802b00dc1c4838b1f86005400782111d3a00fc07c40c1807e1cea049c329012502867448e1b036a3ab202ac78d116e22ac02a88b0806f16dc00780150c0a0e4c1de80a11bd200dc08d40a1801e417405040b5875218fa050c3c90029020601f82110bf9016602a878a802b005402c80810141029e04688b08103003c1cb847f0101028600a838900963f52044c0051b2502060078603071216c4040404588f2138403983eb0cea0112040cf91041a3a7202cc00f072e00541c5838908fe3f0a025c47f001e0e5a01bc05102be107c219401586020e2c00a85af1fd100560078de90b5e3ac42db8682801f003c1c5838906023f0c2d4803700b20e2c007801506023a9c1c48fc300960f042d785b70b660e541d78fe91bea3e5c7f68213010206842cc886f051a1d8c76c80b503a50206007838b07120c047e1805900960f041d780370b5e005421b856b0b0e16dc7cb8ea71fd2084c2288403072a11b42d98fed1bea3f943d087a50e56221c88c891f1fce3fbc04086bf0bae3faa025c38b001e0c047298fe507123f0c00a84cf0c32012c0508249173a17dc2db808902ed012e007838b07120c040258fc281430c0400780a107160e247e185b7035a0c04007838b1fca0ec472980150c32000401287530f523a9c3398f96814300542678301001e1864460838b1fca0e247e185b7116a09c42e088af02ee0b4c1ca81db02b209040cc403780b2003c1c5838906023f0c225803680b3003c1c5838906023f0c00a80a104b2115c2d487db1fca394c30c804b845622ba00ac04b08fe012c00a83950162016200ac015018210bc053812901b1030600780c10096005422584310aca157c07640c18b52029e00a844b05aa012c053842f0182119c058804a81b3012c00a853901d9030629d8380814f005422582d50096029c060842b077a036407640c1802a112c16a804b014e0e3400784310abe05f2053caaf009502265b3819880970e2c007804b07123f0c00a842b02d5012e007838b002a0e247e1842d1fd2112c1f783bd07820efc0e18e531fca0ffc2a18fe70c7a18bc46e822b0c5e0ec4394838706fa012c4604015801e0e2c1c483011f8616a47f280890ec600541d883c11ca616dc7cb85b31fda029c76c829710861a4428c8fea814f0c04007838b07123f0c2d48fe5002a0f0472985b71f2e06d42d78fe901121d8c05a870503c607b413c8f64802b003c1c583891f8616a41d780150972029a044c00f06020e2c1c48fc30b5216cc05383af071a0222053c00f07163f941c48fc305aa11542d7813e8113003c180838b07123f0c2d98fed0b523f941d785b707620f047cb8e5305262b0442184c10f4e1a3c7f5906510250056007838b07123f0c2d483af002a0b52041c0690d420dcc1678dd080d3198c034865e80b306042344045800a11aa01bc453075d003e022803700b2003c1c683ae80b711d4270400f80b2011401b808b001e1414231400f806e011402c808b075e0f0403085a90b5e16dc1f983f907de003c02d40618632158c044405b8a8e18f400081c70146051c04180a700c2158c2b7805a814f3abc744862f041e11ca030c0610c5e395c7ce820f070501864a388f100c22302041cff91d6239647cf81f1036a1de202dc95d12a225644a68963118e148c264843f0e4611840bf83d8801f00dc0228059075e0f0404583f307f216bc2d4863d0b6e0fdc1f780010dea016c2b18319038e028c17083ed000a01042d98083012a1b1c59a86e5068a003c17d40838dea0f0435f808305b21bbc140866481071bd4041865f08de0304114405b806e011402c83af0782022401b804500b2022c37a85710a120ebc1e0858707e60fe42d785a90c7a16dc1fb83ef0002071c05182e10b66016c0418095825a162c192819880b7016c0534083810614bc462405b822a02544a0805b1175025608a852b0992025202dc17f00c223ac478852b0992016a08ac8bd128601844764095822a251c45c817f0129045608a88c1115a05e402d411582fe018404a88f0814f3ac475b86f71d69025611f805b128619c4335892917ee252202dc71d087a016a045c119075d01d603a82e705da3eba03acf0505d23c7a034c3250b15019619081fe80b300dc02c80ed0162420a02cc3f907123f4c0f8805880b7155c30383d880b301941c483f91fa60fcc02283ef00b23eac03487b3108a17c402d8fd70d963f6c2848315074e3c4c103864d0c963734112894e80d30e240f382e505d23c4c28a8fda80b70e24032848b00b23eac27686c900b63c4c28a8fdb05d2079c27787b880b7136410340598a320194276838907f23f4c022803707de3f5c02c85150a163f6c14583a70d96252c4ab85f1109a21246e68741014e259404886b30cd618347ec85ad1fa901661c48fd707de01141f983f91fa6019402d82d7006e3c4c1768fdb0a120e9c02c827717da))))) (q (q (q (ReplayFast.packedGroup 6 0xc8c192c5b706023bda191c30100020c740ac8f2286430c4418ec3011dd504261d984be801716c41bf4001860216ac77b80c70b4e16942d483011dd6000479c8f1d0812042479d800b138e057c7184317833e1eea000c5a506020c5c7938001018d0c5e1808eeb0b5216941888f188003083c204811b034a0004858867110f108fe107823e82d705ac77443138efa0502188c1ed00a90a5614a80de8213122c5aa839707620fbc60840d196aa122c05580d1072e114c1e9858f0212033a187c7dd1e490c1e00680768317050403b87410316079a170c2e9006d0b6e167802c821b04341ee42d983ce312c16142d5851a037a169c4030f1107be7768f2f1e6207bc02a42cfa06a0682163cccf0281003e10782e9001d0ae63a08140856f0b5c823417d9e5a3c9c0be8f1282eb083c01b4001800205d2156c0010d01062e000818a84ab000412a405f8002017a145c00106f10a06000869484fb00042cb427180020ada12cc0010fd9094e000861e849f0004243424b80021c9a124c001106d091e0008c16848b0004643424380020ae211fc00109a5056e000815a847b00041834239800213c211bc001049d08be000830e845b00041cd422b80021552071c00101c508a6000835a83f7000480541f3800229ca0f2c001163d075e0008c1283ab000467841d380022f92078c00101e107460008712838f000439641c380021cd20ddc00116d106be0009026834b00042d141a180022f4a0cfc0010e79000e0008002833b0004833418f800241f20c6c4a5188506063808236827302bc8208617188601bc26e836e80df04e4037415f87de2f7a037c617188615a40374125800241c40af400b80021ddc3cf81af001604940c7828d04c609a42b9825d1e1d05fe846908a82fb10240bcc001041e40c45b186b102e905c61d8875482d70a4c08d415f9e1208b47994159800206c41b841558916023a06ac0d50331054614487f916aa435c06a414f85121fe42458de2805f0a243fc8b55005e0352068c1050156122c1cb87e301a20c8c87f414180021dda04eca61013a2212099c3c10265035624580d5072d04fe057827d10ee122c069831d21fe0e5a09cc6a702722142099c6a710a204cc09cc247058e0752099c0071886185c25a806e825300043bd412580020eda014c1c1151a00a40d540eb855603aa08ec46d105d046e0008c2c81fb00041d040df8002329a04fc0bd093e037c1b38105013d031e1808f20814f000463640a18002067a03bc001103101560008c00809f000441c404d879a08ba025c409041e007201bc001206100ce0f6800d0f01009e00090b6804b13d4783401d8766407466e4015802a0ba41738f36802b3f041768f0a801f4294000c04b00020e2c1c48fc3001e29842d48e531fca00747b281ed002a0fec0f2401d80020e2c1c48fc3003a16bc7f4800f072600940d6841d0bfe07ac38281fa804b00041c583891f8616bc00785a91fca3fa45308e53032a16dc11581eb0e0a3e5a00ec00107160e247e185af1fd200041c5800f07123f0c2d48fe514c2394c00e83b1002a3f9c18b81fa803b003c1c940018002009c842804d001e07741c94001809a00cc11c804b003a0e2400a800f00023f4c09c81fd00ca02441c981970f6a0ec40d6873120221cdc0ce8f910b5636947e88e4d112200947ea808d0c063a72013c04d006608e419481ff003a012c1c4804f0dc23f5c01b803306521b240f5804d002a003c000904303ca0e4c1cb80f90f6a1ecc1d8846d000a1cc4395865504c6065c1e881ad01fa00bc0138e4c809f00cc0258389003a00dc789804d002a003c7ed904305da0e5c6f584d5032e06947c840378066013411c80410e76195a019c00f009e0154019803700ee151419584430e76162a01bc033009600741c4804d001e18047e980370c420fa2019c04b003a0e240278055001e010401f8e9d00ee18047e9803303e2029c7264055801e0152019c04b071200740078bdf0082013c0268fd303e222c43c68077006e372422c8391018e00ca03bc32b0dad013e026800f047a013c01f84410725013e007804d00ee0fa2026c04b003a0e2400a800f123602845ef811b009a240402788b303e2053c2ff8fd2823700741c4804b001e02845ef8e4d002a00fc1c98e9d08b60e0a026c00f01422f7c00a811b11661cec007804b07120074050801512360134468832705762f7c726808d1d3a180c7e98b8d1242178c21d892482371c6c82740a1809600741c480a11fa61cec092804b071200740508fd3001e046c2ff90850652005448d80410dae090c08e412580960e2400e80a11fa6003c08d85ff210a0ca400a891b07260e5c07c81f50a7a010401f8441224e0476459804d11a1046e0258389003a02847e9800f002a246c076811b07260e5c07c8013007e190c2208e9d0b6222cc7c8804d009e1de446881ad0196065a08dc04b003a0e247af81ed003a012c1c480a11fa603b40078015123624042e682450c06092c459804d08ba2342050c04b003a0e2400a800f0bc20284490811b1ebe07cc0fe8900823719141c940a18bc2007402583891fa2003c00a891b0bce178c48089250cb207f447c8197072e16fc0ac8922803b003c6f480510236028c007811d0b5e00742db8147002a046c1c9841d12420e5c48e88b300a2012c1f381d108c2) (ReplayFast.packedGroup 6 0x4447bb417d9cf615640be41f983f200e41838f6483f300e4056800b03f20c1c1ae82011ebe16bc2e8420183f20c1c1ae8039015a002c2e8830706ba07e42d68f7904023ddc5aa83b110aa025a100c49104e107e61838b4483db0fbc3c841c384ea171a09ac03d0a1a059409a4143881203ee08f80fb21620fbc0a140fb81f62f1a04dcbc705521e0c3fd83b1091a40440e14031813600c20e3c3011d5906a632e828f0c7606a413686bc838721445bd8c4283630fbc634417b8dc205ea0c7c5590f5105be173819c822319e42e282c916a903ee828811e80df01bc843405f8ab2069201cc0e900be0c1c07d830700be00e41738a3f031e3de42d685d106b903ee0d88eea80730c1c7a9803902223baa02fc30700be3bac2218e7b07f203840ac405f80be05bc1838e7b05ce10142c1828d05223de476380fb0b5a3dd207dc35d01f5017e1838f5300be070a0b7c16f060e3d7c2d78f75038e075e6298eea838f2f0c2d98f7882df0c1c7a9816f0387105c77541b98e9e071a0dac5a51e4506c60568a3e8353083418581c2832707c41634191836a009a07dc40f0c4e03ec13d4181a10e3b2a098c5ad1d0500e601c81311ea505be02f80390262022c7a74131a15a017a089c00900ed028e0988a3e80bf00e4051816f1ee23d4c73d805f0012060471d8f7502ee044c7b9405f80723dc402f81f1045d017e01c8f7307520ec41fc805f0cde06d42018e3b07ce1404284804c8317103c20a407d841e01f20c0c17f015e047a0bfc40f041a42c4038816300d6011c382908b0b821ed43ca864882ef07c40ac416f8b76028c01c8f531cf608342d2813102ee3dd48588071081e05bc1d2806b00da3b1c246808d02920b0471d41778b7600e42d28131023e3dd2051c17f0072066c7b88f531cf63d7c02885af041a051c7ba80af03c609d42e38e3b02ee028c0da8c1e8227167c1fc874302260e5a03ec11b00fa00da0bfc0390b5205fc7a78421062505fe2d48e7882fb1ea43dd864e82df083408f840f00e2313a0b0c20d006d047e3dd87a9041e0adc807411985ce062a089c489044a142408a40ff881e0a02074c50f177100e61ab803881170c64284851d084637a410a808a813f01341c94089851a0972040c2e702e900e604080890b5e16a401c803f013e03fc074800d0459027e756800d03da08ba01cc0390b5e16cc04f81b10ba640040d4879920222ed48208ede81d31bf40c0409f8b6609342d485af1fe63fd40f6908b041e1ed4808886f06be001a01cc5a90b5e16cc01c803f010a027c07f800d01d102167da80331d1d00e62d485af0b66003401c8de9010a027c07480ff80663ac2074c22d023102167da8fb9045a3a3a01cc0ff013e00e4800834f0f862ba201cc10f045a0464211851d0632142408983190a121474211819b021e00e403983c5042a0eba01cc4230786115c1d7816105ba02140748169047600e208ccbc31d69044e0288119095602a207fcfb50ba63ee204fcff317863fd2044c08101123eac04f8fd101fe1ef204fc08101123eac2d385a51faa027c002817e813f3f547ec81ed2116083c3da901110de410476a4089810202247e8809f01ff00fc0198e9c813f00340448fd10362075c8438ed48113169c2d28fd917863f52040c09f010203fc3a48d3f075a022207fc66d0b5e03fc00280e281ff364c0c884a709360fd2071c0b103250206287826b010101fe07f807e810302c404080e30a1e1a2c6c9835309b605f40898baf07f209a410041138a1e1d2408a86230e290206071819b0c0a16e405886050a1e043c3458d9303260d4c1eb868509621274040814702de1b1c35f853f063e0bec110811306da0fd40fc8749089e17fa071c5a50b4e0c447d68fe11fbe0a4c283409f8a1e02f41da86dd09b6027c2d985af075a129c1f382bf07ea1204177409f8a1e1b7424082090a1e047c04f817d01c6143c1da86dd09b608040dc82698e1e2cd20bec17d1fb9038e28786dd017a2ebc29e87490c461afa04fc6dd076a123405e82610b4e16947f086f11d421afc006853d01c609f476b809f1c9d082605e817f83c6098c0bf41b98a1e0ed436e84db07f219d4100411383fa044a0c8c3531b26143c0dc84a7041105fe00681ed02fe0642089c3db14ce2d7c0898ac884130d2c29e86c5071e1afa071c29701c505f60198ea082b30ae441f4001818e002c18080011e463cb40ac840902fa3bdc2da8f2b06721bdc0d790b1110e00b43078ebf0c5a18bc79281af218a3cb44e383ef0bf61b2435a82d70ffa0a620bec3990c0a05f20acc3011dd600047918159041108a679385af1e25082677b85b71e2504961f781d280170c040928eeb0646002a0dbc5b11e4d002e1ab800b1dfa16dc78c416b9e1a16bc7824125818e0c740928321036e1024180832b192e3c1c82886051dee0f74276830f02d63ca40f7c269045106de063830106563c1c33d87410fba3c5c180822903da09a40f3833b1e3505ae29986e10ca20d1c18d82fb06ea1b6a092c16b0b6e16cc063832b060200040928ef31e023be43ee867b1df61e7c3a087ad05ae14cc77f8269036e0ca4156412582d616cc2e9860506560c040008f091e6a07bc1078293024a082419dc2d70a6505ae2db85b31dce3bbc0b5832b815e0c740d781bb205e41cc00681ed0f7d0ca64448e28864f)) (q (ReplayFast.packedGroup 6 0x3fc1fc905d008903fe01c839907aa00740758f7d1f0203fc08d8e85052200fc8438ecc81d70e641ea822f0039024e0a082e919f9011601c820f01260b84022409380824124049850301da02d42e68375095e05f205dc0bb0a22082a05ec0bd0b6a02f412683d50732169c00e40bd817a16ac62983011eea3d0c7758f7900723dec075811f1cf6040c76340bd849a0f541cc80bd0039047e248828081d7103c3b540bd8602314c0578a3f1eea3bac73d81af0672103c10890d121620e940368c4f091a05242478ec68167103c3244045808a00fc0088e8480fb00fc7ba80111cf501be1fc89f2808b0fe482481a30a3608cc1cb401d803a0c047af401d803a01147a88f6500de16b47b7406f9e82069485880bd1ece04cc71c80eb1eda11fc0a6848d074609641d8829700de3b12022c0451e7a3d4c0d281af205e01f41388e7680fb02c485880391eba01f42be8ee880fb14441c2840308fe09941d24045808a3dc47a2820102d639f2022c0451e8606940ac812f1c65011620b8045025e3bac03e90ad1cf501f601c81611ef5011620b80451c76016e34c81a4808b0804022803f0032180c214850507e60e9c02d814d093e02a2022ce13026604c200ec0b3008a047c00e8f511ed602ec03e401d808a02cc08f821d1e9e3d6400e91331ced047e7af8f531eca3dc47ba811f1cf6010405b80ff1ee5047e05c8a3e808b02cc0228f511eca02f403e8f6a808b02cc0228f4f1ebe05ac1008e78808b02cc0228eeb1eea3dc47a981711cf6052c002811f02fe0c220a5ce7b016e41047b9814b1d8d05c68568f52808b02cc0b8818a803b103c7aa8213003a38d407f8f5707f2167c022839683173ba401c8f5d04da3d620b8d0cf08fe2ee40a683e3091a05c41c8416b817a28fa0a5c14b031505661d990b104d20e8a099c117034102ce7a080b3007e15dc00340b39cea3cfc7a48f45081e004410881e51e8d00ce180830707aa09340198e3b001227a2018c301016600c47d84085841a009c4198158806302cc018830b010a04cc0b585af07820e4c1f783010a5a0afc4ea8e8e82d70c047834133810a16bc1e0839307de0c2c059803106023c1c7dc9131057e3a3a042c031016602141cc80ad0265021618080b3061616a41cc80310266001c01e80851ea504ce000816a816700c40198245018e16bc18085b31fda3fa409980b3046e3b62099c301226204cc7534245806616dc114c3011f2d04ce18085af0b663fa41228fec806700cc04e80330b5e0c042d9830b033600c4147813313aa172c0f588630cc2083c758413386020e6411482dd1d7d00ce18580330b52066c0188133064d00ce1858031064e275418085a9001600cc1488141213a0c3a019cec71db600cc731430f90d2029c75b4133816604ca185c3c100620c942db83930b5e275418082b787de0ada177c20d05c10bae2d4800a85c708342fa4277852209da16ec291041e09da164c2e9058d09be03b840d049e014c4e340818522090a018c5af00620c047f48fb10b6e02047cb40318b5e0c041378fb900620c042db8f8b0b663ef411b809d1da10afe2909051045900c6180826f1f7216a418085b30b6e3ef47c5803100163efa137c23904dd0ade74483491f3d09be2db830104de04647ba426f81020c047a1830104de1dd47d0400b80160c1c7b842a98c5e11ca153c7710c490a660508e62851f15ec1a88ece851707c41a6422386f6088a140c6f708f509f60f881fa84f707c402a42778b9607ac4314271816228fa06fc26301bd09b6176817484570024115426b828242743a0853684d3123459f421d8a22010410e42678522029a122c29304890996246846484bb05043a0836284af0a5c12c416185da0582069c0d30ff1090e1dc81eb0b9508fe149823b82522e2c06f40d38162034c0034127801a002470940d3816212041358289024e034a117c2e902e908b63d487bb0a6d08860cb8725033108560cb86ff0331082613f8196840302f41894179881a05e20fcc46d15c1078e37c819483871f2c3dd82e90fe5011623a804483670f0425b41a987f21ab2049c3f90125063e16882a6816b369c05a40958a820252017c02f0cf905f61fc860082df02ac30b40f1858a095a025c2a50bb5012605785a0806313d417680f0801707e42dd8307033600c40258f7502de3d4c4f4800b1cf601247638009026638ea024c40d0426101c02487a880170c1c01c819b000e00f4005800909ae38ec0998ec6809301c4828806b009214820b7c16f060e012c7ba803103f216ec0cd81e30012070c71d416f80960c1c0fc82431ee904e60048e3a82230a4c06f819d04b20a2c094826704ca0cd42a981b309d5012e2d78031860e3d7c0188f5302223dd42048307009638ec09c816f1cf6156420487a910ae184c2c6416f83f216ec18380390336001c01e800b09ae104476387b505d601ba09cc20f08120c1c01c86a9047e094c763800b005606a473d4111860e00c47a98f5f0b5a3de418381111cf6063c3144111852600e4088816f001504460fc913081f700ac7634031860e3d7c0188f75081207e407d4031860e16b47bc8f5f04023b1c10483071ebe07e40cd817d1ef216ec0048e3b04ee04440378139020a00c47bb4209860e0b8c7af403187620a7c151824700c606b40184201852e12440fc830704b2) (q (ReplayFast.packedGroup 6 0x43140758fbb1f623c1c1768025058501a674780eb1d6d018611c80c6803b0184037807b17f60fdc5aa848b009200fc84383d50bc2066c068801d013600042d6806901061a7c289409b81363d8a068c51909162cf40ae8f631e9e01f471b407b80de018403d409b84ce3b0a03dc0491eee3dec051860307de09f2037c5e100c2012403d8f7b013601bc28c8ec704ce3d4a04dcf7b0092169c7bc8f5f013600ac18e86df013204fc0fe80e105da0c0c5b7409b96aa0ec428c8ec71ea60ba4093406180922754011807b027e0342011c02300c2026a03dc04913aa0c7436f8f7b03a20bb403d41d1835e0cdc826409b93aa00fc843809a80f7178403d82d91ed9073605782790332065c118825e81ab1fe433e80d5048213120dcc2790332065c110824106e607fa0d9c1a907260e5c244804c83530fdc1f981a3809a0cba044c0af04f2382c0d680890251017602e818b810a012201dcbdf09a22d4c01d409589162d5433e8bfb0512177404a8666830f16c436d409b80a2026a0c0c24d051d04e6006813881f7002407d4033860200ca068c30101a105fe02881b282fb077c05940d5851203520bcc1d9016505de0598f4282e30734104416b8a6a146c05691610a2d0186213806082c316a42e341318922095a024c0490261057e2ae82c080930c040248f5f01663d0c0af803905d63d920afc30102be3d940598f431ef605043a0857d03ad057e1808f7b00923d7c0598f4302f22afa0a5c3ff09120e5a05ac5af004206a42d480b501c60dd434d4049860202cc0a58f43029a3d0c0af80491ea5057e7bd80010b5a14947bc414d829a00020aec5a50001052e0a58001060202cc7a1814d80723d942d2800a8297052c18080b31e860bbc7bd414b81660c047a180b300020e64180814b07aa00740a1814c82b70fcc1fb8159844a0f94039414d82ee3dca0a5c30100be3d920a1c3f90c6e0e5a099c3b3098104c61808e7a81b316dc06c412f82123ab2036c211061a01ac03686150dd6156c19f885b02b9038e84280ed01c5049e24884f9176502de02080b6824b1f7c403875c8207040c745411f89d20f4a086c009000503a622280e88207093c7d640ff849e3c6207dc08d037103be1fc844281d316c47d640b3860202ca047c08f0dc2139c0c340e5966e06aa03fc50900fd038e0be85cd210903662da8fd8816716dc18380b281a300cc7a940bb8b6a3ef2059c5b1014700047af409f830a17fa04dc423007e008c054403380663d9203dc1f11ed1008e1e0888500a2008a025c4091975011637b84f500f500061808f75060200045a280450002026c7a9809f0b6a3de402582db1d8d012e1cc82a50b6a04140258c43067a0a7204dc04500023d4c04d809f82863d0a04dce3b0b5604247b8407b85da0432022c0451ec900061808000803700240468cbf03a10006022807b1eca3d0c204820f00023b1c1488c23131e1ea41d890510fa24502000c0451eca102403d8f43003600040158e7b0812156405987bb013620fa000c20f1eca000405182e70016057c62f401b81ae01ec7a180451eca38ec04f8e7b041e10242ac80b30f521eec42b87690b3207a430a801b05be0cca04fc20f0012094c04f409b80a6026a04fc02b000101ee04f80451eca16ac7b880bb0b6a3de403d8ec70812017c0688e7a80f71024077807b09223ddc16b85810ea103467b2802b00020b9c4e38037033a08f41f78205051a07ac1c9859d035502f6868875b0fd21fec59540bb817616d47bc40bb9ef60ba47b284090db234ec0728e7b01f60002059c6bd0faa19ba051c6df0b2a000204fc0451eca1f347b94045817a01147ac80a31efe027c0228f7481473dd407580e91f0501f617487df00120c5a022c04500fa027e1fc905c80fb011403e873a808b01141808f7280ff00fc06c83ec80df00ac0684045808a16ac07f806f00fe02ec0d28141035e1d0439f8887016607c43ef869905ca0b5c051803f0c5e074c2f683ef0d92110c18284e7013e389a05dc1af110e040c08f407f8556038c05d8141009e1d0403f87731de101fe23e82e909de13b403f40ff86023dcc02285ab060201bc07f81a10f2a02cc081c03f22423bac0f8823c816705043a080b31cfa07c443d40b38c5e02cc31c81d3047a0fbc2218e6881ff040c0d08795023e3dec07f8f70823f05043a0811f05d2097431c81e6823f3df4742862f0165040e7c280eb83e20b22037c045017a3d5c2d58f5503e201bc2458125072d01be3178f5b00de3d740748f5280df06ec3658574808b02f4081811b008a02f401c80eb023e3d740938f8100de3dea093c0390b4e3e1c14981f10ed9047e075820f008a02f408f82e905fe169c2458b3d024e1ccc1498eef1c7a00241294127841e010439982930301047e1808f5281d7083c01c804509160e5c1f783f901d63df41548f80808b02f402281039e92040c7ac4045808a046e1808f42808b011405e820f02360fe439d8bdf008200fc0088e77024e094c734411b841e00e408f811b1f01047e05e822f04f63d5a08dc44d028101161ea8399003a01147a4810380723e0c0a082e90e82056c48b8ec902063a02022c0451e96046c7a3873b007e004473a411b87320f5400e81af110e3d1431780b31cea03fc7a680e91e8503fe01f82e904921b2c27684fb049501161cc83d5003a) (ReplayFast.packedGroup 6 0x942458b5517f6005c229803900021b8c2d686d4804b00744ea800f060e053400e802500b200fc843809b003a00fc843819b0302014a02cc02500c2020c11c8f2b1e4e3ca46958083001e1aa408881b480a70b9c1214025849a00741cc800f004a030401f80f900b2169c84383f707e606a41128395023e1dfc1418b330152060c59a86c50e1a0bea012c5ad00c2020c11c8f26803b066c1838049002e009400e4017802e028a012c0a7060e0124040805d038e009475a829300a604a40d681e28103025418380490b5a02d405b805d019a020c03b823b014200241468e6501023872066c26b1d5502d600785ad014e02541cc80b500ba03440668eac81a33aa413d8eaa819b3abc27e8eb0816b110c1f9805908720c52053c30700920254629805d1d4e020c2d28eb08147122c0178692812b0254183801d009102660d985090b0e1614017870f022a0fe459a4095860e012402e82391cdd009670d80251d690176183818a80b31614284870b166900960998eb2803b166c04a4019830a072200bcb550baa19f2007c301001d005600b8158801f066c00a85e10296007401d805d001e016404c802507f21d0c06080b707520e5c34e86ad060603b400c83d300e604546d585610ac606142d682b103ba0d52012c015003a178402e800f004a014e0508085053208e475f83592261009600e80991f623efc04a81af205e01dc4ea80251e0e4134029878a8133166c00e401981c6369c1ba84ae802b00740c4801900290076183801c8127048c0664059807601641fc83a9072e173c3564059801e166c02c85a501263ec476c8fef05fe3fa2049c0831dbe3ee40939002810708b420490b120a21f5a02cc59b0b4a3f6c7d58ed505fe3f52025ce4504563eb2007c00f00b2012a040c14b0145016601d814b07f21d0c1d483970d3a1ab40fa8da701da04541e980730ac6057a025c00f00960204015830300b201847d840598056052c0cd80270506449c13f82630076016407082e901260ad40f582cb0b961bec14681db00c605a40b7405981323efc783874d035e0bb48268a99205e0162040c081010a00ec0cd8e8f1d5a0ba40d7902f010606840f3873703d6065434e81990df635940d68b6707fa029431688310d4d028e2cf818c813b08e4789408980c23ea203dc0851d3901be0428e8a8097003c13c8199009609e46d5908705fa0614151806985e61b42025c279033602ac03d8221053e041c12d80cd024203ca013c1990156421c01582fd00f5005e1fe82ba801f166c013800f002e1694037802b00d2012c17486111cb23c9c004819f16a1012e7dc8fb11e0e083c0254069a00601a472e406f8b4a005c0cd814700de020417486111fd22e5475840819fde2e5475b406f82ae373c037820f045a42c4828816307620e4c1f784cf178e2714746808d1c8d01be74a8b951f6501a634c822c804f05c4055803b07f20ea40a18027072e1a743568675030a10740b68c75032d00ee24587f916aa19f45fd8289029e04b40a9400f8b36005c2d28fdb1c9a3eac0078fd4804f056c1c98397078e089200ac59b002a009c015803a80bb017403783f917f602d202ec05d0b3600c403480810b5e275404481271c4a003c76f4081806202040938095810a3a3a040c08105d2070c171819f00123842040c0851cbd01a62cd803100d22754018819b1cba002412a406f80ba073400ac02713aa00547db80811db901762d480ab210e02742d7806f00ba00ac0cd807b04f2098c049c09301133ee41368f0680bb066c02e807d01070ba417781751d61003e004800e80fb068404290111c2a3a543b38e9080df066c2d4809d015601bc015807b04f203847df406f813a01a604281131c4501760558279032e0884168829f04b603cc09580f680773edc11c8f24804f0214757401d8092006400e80c11ee5007601380490076028c7b28f5f1d8e00740d09035209a0fbc1c983b1012e43f201dc04913aa1b7c7b2904d00ee0fbc5308138804f3dec024801900561b7c024802b063a3dcc7b281af05da32d481790c507de1e2c30d86b6803b275436f40198336178402e801d012a01a401d806f147e02b401f908701a20224041859b147e02b46d581410e82006403e849480330064301842902d6158c6478205043e08640318d99035a009a044c59b147e02b401f90871f7e028411c8ec08107066c2f081b9007e421c011808301120ba405080a70c220d442d68ede81130684808813f1c923ed43b381171f7a16b47dc407b831e065a037c5e103360254034859b00de03ac2cd8e9702821d040e7406f80f63a6417a82391ce500ee0b8819b0bc20254034803b007e421c0ae806f010617840b8803f210e057403780eb1f7605043a081f103f6422c1f786031f7101f611a8f0680df02bc13c806e807700ec2f0819b012a022406a81d11c3e01f474b41d18076066c2f0809500d2022406a81af205e03ac0e7c1f103f61e2c1f78e6b008203e206ace230b52069434c8ea4812b00bc04a80d4831f063c110415d839e0f3c26640698b3601a4041815d03a202847d841d1824e0a2c7dd415d9db20a2c770413f9f56028476a412785d20202037c215040501a62cd812700d200ac03741279d6e3efc01580e184723cb2068c2390137028475f40839f7e0284772407b9d320284733406f835e)))) (q (q (ReplayFast.packedGroup 6 0x2b413f80810125009e001800f13aa022c0a58095004e01cc00580ef0062010c10490e9035a00e41c985f909cd010e04a802700ca04dc00d8003001e2754045800b01de00c400a8221030a032c0ca8395035a00e62d783b101f600aa00dc14b012a009c039806501de002c0188015001e0dac1b682f70e2200e411081db0d86032c15e8194802b16a42d280148033006c72040158006003c05681710096052c00a850d010600640b3913b011605740778229006e015c1ca85790762010c72040578016003c2d381710096020c00c814b002a1c440b380ad0a1a44ec0a383550562035c07781570ae21234001808b006e057401c813d0b7608a408785e1019606640f58057017a1edc3f4888700d9015e720803b00ad01b60368f9e80970bc417b8018803f007c2e785ea801f16c4007402b9ca609bc72c400f8b6e00cc1b682f7015a44c4007804b005606840a081af00be1e548108079021a393a03cc40d1b1a13b436386f504221852015c5b5207e05f42cf80c502160194015404b815a44c42da85ab00660bdc042836b0e4216dc077800f02ae3fa40a0874103421e5443d821103d606640ca8263035a069c02586530e32103c03c8fec80973f347e5804b1f89002e05c80890b6243cc00580b281130c043ec9145058a0be405c800d01121b9c047809b0b720054286809881371f648a282f9001a022404786e7058a02e4013809500ca01cc04cc6c704c200ac2e485670566031407a409587760ff41c9408f80060be48a286870d8e13b42d985a7001a105c1148f911f363e7c20483dd0ff640d40b183b10766390c2cf8065090a0e52044c0f10d0e1b02037c0031f11019688e8340809f017c045404d86023e82021c009003619bc01dc2111f2900de01b8f8f081a3e5201bc40f08163e6201ac36b044500a60bc80b3038240fc54685b1044e01942da82af0355008e05985b1004602242db80290046022406980b28053003c01d40238602013c1cc85b1001e008c05985ab0c8e00dc0d280290d323862014ceb1025e386a011c0b3009e0e6432385b10b56070481f8a8d0b3e38240bc85b504c607d40528029030a003c01a805d006e0ec4064814b020a02fc0628397009a010c1f78167026e13b4747904d00460944730405d80f602ca027c5b701b500e60b381368047008c75c4033a1c60614037400f8b6a00e405980330b3e070481f8a8d001e05e437681f508da00a401a839707fe17e4273804c806700e40898e16801f02cc2d5903f001e098c0198088807316d401c400f81661b8400781c1207e05e41b6817b0052039201cceb11d6a16ac01c80891d5a1a44027874500ba3a9c1fc80e303f20e5a02ec339216202cc084802d1c36023c731403981660174370836d007216ac071818709da007c0428ea703d607b2047c1c103c5022e1808e8881130c04759407d80821cea034c2a100d1002e13985ab00fa002a037c06f0329021600f83fd011d020e37481f7050605141964081859a439a03fc301001901f60de8185037e1ba46ae407b8382382a037c1bf030a207a014c1e1005101868718185033101764128185032a066414281be80b33bfc77d81fb1e05015621280410a160fb2028c0091c850036001807700a200340bb40539dee0d948988e8880a316c4001859b1f1616bc7c88055015a0144898805280ab3e2c11c8ef680a73e5c02f8e8880a3000c2d880410e7603e47ce83ef03e2064c0f982d705d21b241988fa480970ab44238246807319441a39036801f00e4007403f9d223a540e98e92801f0614293800e8073072c5ae403787f2038c1cb86a50d3900ce14d80fc80571b1c2e48136804b3b9475b802b1e59007600e83d080470ba4027814120ca1d043f9402185da13d4628401d8c82080a00bcb350ace0d2a007c1850d9a018a005c1850329000e1808021003a005c001800f0016003c183803903363d442988f670b5e3dac107803703220b5c71c825f04ea0582010c003001e0c1c01c8033003b0c1c001801d1ebd005e1838003003a16a47af400380a200940cd800f002e166c0258003004616bc010807c8007003c2cd801d00a20094029803f01f20fdc0a08059000606cc0048e4480a7166c0374051804a166c00e805300a216bc7d5405380623eaa028c04b004a166c0d090111f723ed43b38e488097009400e85a902ba16942cd804a804f12146a3402580a208fc01389d5001e166c0458031004a08e40898e3080a3009c012819b001e005c02a8021047e014a010c6cf004222141e081b309120ebc28483428043014401083f9044a14241f34055847e009c2cd8031004a014e08980851c41009e029800f00aa009c0d9858500b1009e03d814b00a601544ea802500c2066c00b801d037608e402e872b1e3a3c6c0138f1480f7014c4ea800f0b36007404482390fba3c5a030c15d00a9017605082391d790156012801d02820a9c00180091ca1014e012801d028202141538ea2804b16b400e85b31faa01ec10782770472111c8988f12803b003c183814d003a0154060814b00a6066c00b859b004a3eec7de8fb101063ee42d28fb5034206ec08b872b1c92009c0988ed0804f27540558027020a04740674055801e166c0128fb703e201547dc87dd1f6202640898e4880b3161c03f40538b3600942d6826b1f71009600783070336) (ReplayFast.packedGroup 5 0x3f8a01ec30100063e4201dc30100ea05cc82f403786020fc47ed80371d3900b61808e4c8043003c0018fa91f1207c41f8802d1f5e008478289d501d23a2a016c00f0fba3ea2007c00f07aa00b462981131c55003e2cd823907aa003c016c003060200b411480b30382065c0ca800d04c607ac7e4803b1f52081c06389d5049e3a6a01dc02d00ba08a2016c02d016601ec059802718a62a3481f85b103d6098c081820701fe39b201cc3f901920e5a016c3071e7e00b477a82390b3601ba016c027016e3e4c04581f1036601541278f94803f0c040018027003e390c7248e4d1ca60c0472d85b11cb20c040598339216200b40738e24803f0c0401c8f8b1f7a3eac7d880b3038216c42d58fb91f6a27542048f07008a3efc0cb826300760fbc1f88393072e3edc236801f055a3eea01dc3011f6216c46348fb880730c0401c815d001a01742dc4039860202cc1148f91001a004c7cf81b117bd00de174812480570854015402f84f200ba01ac0031f19007610b821b00c50016002801c805f00141ce402b800a080a013c005147d007e03f801e80370c047d24019800a2214064817e800f0014003400f82263912002c0b10032003c002800302320d9200cc00302ee003c002800304720d92007c0af000a000c7c540058b6e02cc2d580af000a3ed47e8836105ce2f145a881c10d323952002c5b7016602bc002800f1f56448404e400f816600640d681970b6a003c05780052242030c1ca83b1034240d404b80271f79006605980050032448400d85b5004f003c0d08239206a025c795401b801e035c05990e3003600640578fbb048e02ea00dc02f02a1006605980af07620ecc1ca801b0032392200dd03f0192319a00cc3950166001489080c3207e08e4716400f8156003a00ac0030451003e00780b300060c04767400f800a433c00291211d7e02bc11c8ed08017006c00581ef001e02cc00180188017006c005800f016603bc0018229002a3e2401887471c7d006e00789d5009100560018014803305540264015801e02cc077822913aa013a009c00d0b71003e180800f0026005408980031c8500560a5859f0345004e28680131b5600640cc86cd0506037400a8062803314340fa818501ba005638886c6802714342c3858900260054056800f01de0f4c1c9839507de006401e8165026a04ec06582d705ee06640e281eb209e00340018229006a0b4c04340198026003c00180ef0452022c006803700be00ec00c4013801e000c077800b006227540098149001a022c015808d035e43441cf80668027006c001800f01de2754114802705e200e40318013013e16bc15b4039804e)) (q (ReplayFast.packedGroup 4 0x6b43184023859e0c040058163081e3ee2004c3010b6e002c010801f0046017c03f800900223ee2010c021060201fc0d280b30472438c0028025005200ac4ea8eb0805739c434c800f1c5d00a61808025034a42c40598239005200b40158e6e805b0c04016400f816607046d2800e805b27546298ea68057009c063402998d21f54319402582821d040d28071004a0844207887b00d6011c03b402580be001c0598239005201040124029860200347f44025860206da00fc02f016500162da8021000a0e640128113003d0096146819d004a00144ea82e7034a1a641808e2c804b02cc14680df207d00162db80b3000a070454686f9000a0174059903f151a0704012800b1c1200a40648039004615e4004c3011f61001603b8025000a0a940044005804a0014004c30100123922002c0b321c609e4002802a804b02cc16a8263034e065a002c03306d2438c02e827901ce0012010c5b7001500760898e42801f00740d5400580c201a4002400b8602000c00580b31f21002e180800b0b363eaa005c30100063e44126800f004216c481f8a8d1faa098c06c81eb058e081c127829505d23c4c00580248043044c016400f86023f4c00782870fba0084007803701d63f3a01bc1f100420fc401d803d13aa00dc01685b1207e098c2bf8ea5088a) (q (ReplayFast.packedGroup 3 0x8e401a400f8b5a0002006c301004e000c002808b00023e740f8824f0b5a3e7a004c59b000f000c002811a8003000c18081770002002c1808003000a0074003859b0061001e180888514c214ec1f7800d000e0f04001800518a604041f083e30eea00641d78199002e06bc0f5801b205e1e2c02c4001800200241808399000a0574009400180fe0002004c077060200140018050800b16dc00580b3000a438c004800f0042007c02d83011c91002615c8301001216dc01085ab003e001403f802307620e4c1f780251f6e06943ab80b301221d741028211179e392a012ce9303e200fa011c0231d223a5474981d50122) (ReplayFast.packedGroup 1 0xc1c18080010016001c0018005001200542cd8f8b00be08e40294009801200062d980008013002c006800700060014013808b002201f40078efd0012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34051 : (runProg 6 (evenMask 217) (s34051,get4 s34051 0) p34051).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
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
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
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
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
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
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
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
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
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
  have Z1254 := (m.sepC 24 (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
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
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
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
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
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
  have Z1651 := (m.upC 31 1 [29, 63] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1653 := (m.upC 31 1 [27, 15] (by decide))
  have Z1654 := (m.upC 31 1 [27, 63] (by decide))
  have Z1655 := (m.upC 31 1 [23, 15] (by decide))
  have Z1656 := (m.upC 31 1 [23, 63] (by decide))
  have Z1657 := (m.upC 31 1 [15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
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
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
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
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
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
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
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
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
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
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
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
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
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
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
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
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3164 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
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
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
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
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3871 := (m.bitC 60 4 (by decide))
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
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4031 := (m.poolC true [7, 44] [32] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4147 := (m.poolC true [13, 28] [32] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 44] [32] 0 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 28] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 44] [32] 0 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4259 := (m.poolC true [19, 22] [32] 0 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4327 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4339 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4351 := (m.poolC true [21, 44] [32] 0 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4379 := (m.poolC true [22, 28] [32] 0 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4391 := (m.poolC true [22, 38] [32] 0 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4523 := (m.poolC true [28, 38] [32] 0 0 (by decide))
  have Z4535 := (m.poolC true [28, 44] [32] 0 0 (by decide))
  have Z4539 := (m.poolC true [28, 55] [32] 0 0 (by decide))
  have Z4547 := (m.poolC true [28, 61] [32] 0 0 (by decide))
  have Z4551 := (m.poolC true [28, 62] [32] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4631 := (m.poolC true [38, 44] [32] 0 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 44] [32] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4695 := (m.poolC true [44, 55] [32] 0 0 (by decide))
  have Z4707 := (m.poolC true [44, 62] [32] 0 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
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
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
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
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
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
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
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
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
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
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6321 := (m.poolC false [12, 40] [15] 0 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6510 := (m.poolC false [24, 51] [15] 1 0 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6518 := (m.poolC false [24, 54] [15] 1 0 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 58] [15] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 40] [15] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 40] [63] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6634 := (m.poolC false [40, 53] [15] 1 0 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6638 := (m.poolC false [40, 54] [15] 1 0 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [15] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [15] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [15] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  intro h3 h6 h9 h21 h41 h50 h51 h53 h57 h66 h67 h70 h74 h85 h98 h115
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u6 := posOk (f:=f) (i:=6) ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mpr h6)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u41 := negOk (f:=f) (i:=41) (fun eq => h41 ((cell (p:=z) (x:=40) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u1 := Z1
  have u65 := Z2
  have u5 := (R u21 (R u6 (R u1 Z200 1) 6) 21)
  have u10 := (R u74 Z459 74)
  have u32 := Z1625
  have u96 := Z1626
  have u34 := (R u98 Z1712 98)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u114 := (R u115 (R u113 Z2506 113) 115)
  have u117 := (R u115 (R u113 Z2511 113) 115)
  have u121 := (R u115 (R u113 Z2512 113) 115)
  have u97 := (R u115 (R u113 Z2513 113) 115)
  have u81 := (R u115 (R u113 Z2514 113) 115)
  have u17 := (R u49 (R u21 (R u1 Z849 1) 21) 49)
  have good : Claims4 f s34051 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),Z3668,(R Z7828 u41 41),(R u1 Z7 1)⟩,⟨(R (R Z1146 u70 70) u85 85),Z4915,(R (R Z1146 u70 70) u85 85),(R (R Z1146 u70 70) u85 85)⟩,⟨(R Z1974 u70 70),Z5692,(R Z1974 u70 70),(R Z1974 u70 70)⟩,⟨(R (R Z2785 u114 114) u117 117),Z6694,(R (R Z2785 u114 114) u117 117),(R (R Z2785 u114 114) u117 117)⟩⟩,⟨⟨(R Z347 u67 67),Z3864,(R Z347 u67 67),(R Z347 u67 67)⟩,⟨Z1348,Z5114,Z1348,Z1348⟩,⟨(R u74 Z2172 74),Z5867,(R u74 Z2172 74),(R u74 Z2172 74)⟩,⟨(R u115 Z3034 115),Z7091,(R u115 Z3034 115),(R u115 Z3034 115)⟩⟩,⟨⟨Z590,Z4315,Z590,Z590⟩,⟨(R Z1516 u85 85),Z5265,(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨Z2329,(R Z6268 u41 41),Z2329,Z2329⟩,⟨Z3233,Z7421,Z3233,Z3233⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4753,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u96 Z1655 96),Z5484,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u48 Z2468 48),Z6500,(R u48 Z2468 48),(R u48 Z2468 48)⟩,⟨Z3446,Z7560,Z3446,Z3446⟩⟩⟩,⟨⟨⟨Z160,Z3741,Z160,Z160⟩,⟨(R Z1195 u85 85),Z4998,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨Z2015,Z5727,Z2015,Z2015⟩,⟨Z2823,Z6746,Z2823,Z2823⟩⟩,⟨⟨(R Z400 u70 70),Z3883,(R Z400 u70 70),(R Z400 u70 70)⟩,⟨Z1397,Z5147,Z1397,Z1397⟩,⟨Z2223,Z5986,Z2223,Z2223⟩,⟨Z3099,Z7141,Z3099,Z3099⟩⟩,⟨⟨Z647,Z4407,Z647,Z647⟩,⟨(R u96 Z1556 96),Z5303,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2347,Z6308,Z2347,Z2347⟩,⟨(R u48 (R u32 Z3283 32) 48),(R Z7461 u41 41),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z4780,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨(R (R Z1788 u3 3) u51 51),Z5538,(R (R Z1788 u3 3) u51 51),(R (R Z1788 u3 3) u51 51)⟩,⟨(R u112 Z2487 112),(R Z6574 u41 41),(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3498,(R Z7615 u41 41),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3795,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u96 Z1238 96),Z5056,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u48 Z2044 48),Z5752,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z2890,Z6809,Z2890,Z2890⟩⟩,⟨⟨(R u74 Z489 74),Z4035,(R u74 Z489 74),(R u74 Z489 74)⟩,⟨(R u32 Z1431 32),Z5192,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2239,Z6114,Z2239,Z2239⟩,⟨(R (R Z3153 u117 117) u121 121),Z7306,(R (R Z3153 u117 117) u121 121),(R (R Z3153 u117 117) u121 121)⟩⟩,⟨⟨(R u6 Z680 6),Z4623,(R u6 Z680 6),(R u6 Z680 6)⟩,⟨(R u96 Z1599 96),Z5353,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2388 112),Z6342,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3328,Z7493,Z3328,Z3328⟩⟩,⟨⟨Z1018,Z4816,Z1018,Z1018⟩,⟨(R u98 Z1848 98),Z5573,(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨Z2647,Z6608,Z2647,Z2647⟩,⟨Z3542,Z7726,Z3542,Z3542⟩⟩⟩,⟨⟨⟨Z309,Z3829,Z309,Z309⟩,⟨(R (R Z1306 u81 81) u121 121),Z5072,(R (R Z1306 u81 81) u121 121),(R (R Z1306 u81 81) u121 121)⟩,⟨Z2122,Z5827,Z2122,Z2122⟩,⟨(R (R Z2994 u114 114) u121 121),Z7060,(R (R Z2994 u114 114) u121 121),(R (R Z2994 u114 114) u121 121)⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z4187,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨(R u21 Z1480 21),Z5234,(R u21 Z1480 21),(R u21 Z1480 21)⟩,⟨(R u112 Z2279 112),Z6156,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3189,(R Z7380 u41 41),Z3189,Z3189⟩⟩,⟨⟨Z749,Z4715,Z749,Z749⟩,⟨(R u32 Z1634 32),Z5427,(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨(R u112 Z2430 112),Z6416,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3390,Z7534,Z3390,Z3390⟩⟩,⟨⟨(R u21 (R (R Z1063 u5 5) u17 17) 21),Z4860,(R u21 (R (R Z1063 u5 5) u17 17) 21),(R u21 (R (R Z1063 u5 5) u17 17) 21)⟩,⟨Z1901,Z5649,Z1901,Z1901⟩,⟨Z2734,(R Z6650 u41 41),Z2734,Z2734⟩,⟨Z3618,Z7792,Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3708,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z1155,Z4927,Z1155,Z1155⟩,⟨Z1989,Z5696,Z1989,Z1989⟩,⟨Z2796,Z6704,Z2796,Z2796⟩⟩,⟨⟨(R Z352 u67 67),Z3870,(R Z352 u67 67),(R Z352 u67 67)⟩,⟨(R u74 Z1353 74),Z5132,(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨(R u98 (R u74 Z2180 74) 98),Z5872,(R u98 (R u74 Z2180 74) 98),(R u98 (R u74 Z2180 74) 98)⟩,⟨Z3044,(R Z7100 u41 41),Z3044,Z3044⟩⟩,⟨⟨(R u74 Z595 74),Z4339,(R u74 Z595 74),(R u74 Z595 74)⟩,⟨(R u32 Z1521 32),Z5272,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2335,Z6278,Z2335,Z2335⟩,⟨Z3248,Z7438,Z3248,Z3248⟩⟩,⟨⟨Z883,Z4760,Z883,Z883⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5505,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u112 Z2474 112),(R Z6508 u41 41),(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3456,Z7579,Z3456,Z3456⟩⟩⟩,⟨⟨⟨Z184,Z3760,Z184,Z184⟩,⟨Z1199,Z5008,Z1199,Z1199⟩,⟨Z2019,Z5733,Z2019,Z2019⟩,⟨Z2833,Z6780,Z2833,Z2833⟩⟩,⟨⟨(R Z405 u70 70),Z3975,(R Z405 u70 70),(R Z405 u70 70)⟩,⟨Z1406,Z5160,Z1406,Z1406⟩,⟨Z2227,Z6008,Z2227,Z2227⟩,⟨Z3105,Z7147,Z3105,Z3105⟩⟩,⟨⟨Z657,Z4483,Z657,Z657⟩,⟨(R u96 Z1560 96),Z5308,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u48 Z2352 48),Z6320,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨(R u112 (R u96 Z3309 96) 112),(R Z7471 u41 41),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨(R u115 Z980 115),Z4787,(R u115 Z980 115),(R u115 Z980 115)⟩,⟨(R u115 Z1797 115),Z5543,(R u115 Z1797 115),(R u115 Z1797 115)⟩,⟨(R u115 (R u113 Z2604 113) 115),Z6582,(R u115 (R u113 Z2604 113) 115),(R u115 (R u113 Z2604 113) 115)⟩,⟨Z3505,Z7697,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u6 Z260 6),Z3814,(R u6 Z260 6),(R u6 Z260 6)⟩,⟨(R u96 Z1245 96),Z5060,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u48 Z2050 48),Z5785,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2958,(R Z6832 u41 41),Z2958,Z2958⟩⟩,⟨⟨(R u74 Z501 74),Z4067,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R u96 Z1446 96),Z5208,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u48 Z2243 48),Z6126,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3158,Z7316,Z3158,Z3158⟩⟩,⟨⟨Z724,Z4639,Z724,Z724⟩,⟨(R u96 Z1603 96),Z5362,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2402 48),Z6350,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3337,Z7497,Z3337,Z3337⟩⟩,⟨⟨Z1028,Z4822,Z1028,Z1028⟩,⟨(R u98 Z1857 98),Z5578,(R u98 Z1857 98),(R u98 Z1857 98)⟩,⟨(R (R Z2651 u50 50) u51 51),Z6620,(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,⟨Z3559,Z7772,Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R (R Z322 u3 3) u5 5),Z3842,(R (R Z322 u3 3) u5 5),(R (R Z322 u3 3) u5 5)⟩,⟨Z1316,Z5091,Z1316,Z1316⟩,⟨(R (R Z2134 u97 97) u121 121),Z5836,(R (R Z2134 u97 97) u121 121),(R (R Z2134 u97 97) u121 121)⟩,⟨Z2999,Z7068,Z2999,Z2999⟩⟩,⟨⟨Z545,Z4215,Z545,Z545⟩,⟨(R u21 Z1484 21),Z5252,(R u21 Z1484 21),(R u21 Z1484 21)⟩,⟨(R u112 Z2286 112),Z6168,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3193,Z7400,Z3193,Z3193⟩⟩,⟨⟨Z767,Z4731,Z767,Z767⟩,⟨(R u96 Z1643 96),Z5453,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2434 112),(R Z6424 u41 41),(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3395,Z7541,Z3395,Z3395⟩⟩,⟨⟨(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53),Z4871,(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53)⟩,⟨(R (R Z1920 u97 97) u117 117),Z5657,(R (R Z1920 u97 97) u117 117),(R (R Z1920 u97 97) u117 117)⟩,⟨Z2754,Z6660,Z2754,Z2754⟩,⟨Z3645,(R Z7799 u41 41),Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨Z152,Z3716,Z152,Z152⟩,⟨(R u21 Z1164 21),Z4936,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨Z1998,Z5702,Z1998,Z1998⟩,⟨(R (R Z2809 u51 51) u53 53),Z6732,(R (R Z2809 u51 51) u53 53),(R (R Z2809 u51 51) u53 53)⟩⟩,⟨⟨(R u6 Z357 6),Z3875,(R u6 Z357 6),(R u6 Z357 6)⟩,⟨Z1374,Z5139,Z1374,Z1374⟩,⟨Z2209,Z5943,Z2209,Z2209⟩,⟨Z3054,Z7122,Z3054,Z3054⟩⟩,⟨⟨Z621,Z4359,Z621,Z621⟩,⟨(R u32 Z1532 32),Z5286,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2339,Z6286,Z2339,Z2339⟩,⟨Z3253,Z7453,Z3253,Z3253⟩⟩,⟨⟨(R (R Z908 u17 17) u50 50),Z4769,(R (R Z908 u17 17) u50 50),(R (R Z908 u17 17) u50 50)⟩,⟨(R u98 (R (R Z1760 u66 66) u97 97) 98),Z5526,(R u98 (R (R Z1760 u66 66) u97 97) 98),(R u98 (R (R Z1760 u66 66) u97 97) 98)⟩,⟨(R u112 Z2478 112),Z6518,(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3464,(R Z7598 u41 41),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),Z3764,(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,⟨(R u32 Z1216 32),Z5023,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2024,Z5744,Z2024,Z2024⟩,⟨Z2864,Z6791,Z2864,Z2864⟩⟩,⟨⟨(R u74 (R u65 Z441 65) 74),Z3991,(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨Z1410,Z5173,Z1410,Z1410⟩,⟨Z2231,Z6020,Z2231,Z2231⟩,⟨Z3121,(R Z7154 u41 41),Z3121,Z3121⟩⟩,⟨⟨Z664,Z4539,Z664,Z664⟩,⟨(R u32 Z1574 32),Z5329,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u48 Z2364 48),Z6326,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3319,Z7475,Z3319,Z3319⟩⟩,⟨⟨Z993,Z4803,Z993,Z993⟩,⟨Z1818,Z5557,Z1818,Z1818⟩,⟨(R u115 (R u113 Z2614 113) 115),Z6592,(R u115 (R u113 Z2614 113) 115),(R u115 (R u113 Z2614 113) 115)⟩,⟨Z3515,(R Z7705 u41 41),Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R u6 Z265 6),Z3820,(R u6 Z265 6),(R u6 Z265 6)⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z5064,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨(R u112 Z2065 112),Z5794,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R (R Z2968 u50 50) u57 57),Z6854,(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩⟩,⟨⟨(R u74 (R Z509 u66 66) 74),Z4135,(R u74 (R Z509 u66 66) 74),(R u74 (R Z509 u66 66) 74)⟩,⟨(R u96 Z1456 96),Z5217,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u48 Z2254 48),Z6138,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3167,(R Z7346 u41 41),Z3167,Z3167⟩⟩,⟨⟨Z738,Z4671,Z738,Z738⟩,⟨(R u96 Z1607 96),Z5389,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u48 Z2406 48),Z6370,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3352,Z7514,Z3352,Z3352⟩⟩,⟨⟨Z1034,Z4841,Z1034,Z1034⟩,⟨Z1863,Z5582,Z1863,Z1863⟩,⟨(R u115 Z2661 115),(R Z6632 u41 41),(R u115 Z2661 115),(R u115 Z2661 115)⟩,⟨Z3566,(R Z7776 u41 41),Z3566,Z3566⟩⟩⟩,⟨⟨⟨Z329,Z3855,Z329,Z329⟩,⟨(R Z1333 u10 10),Z5097,(R Z1333 u10 10),(R Z1333 u10 10)⟩,⟨(R (R Z2159 u10 10) u41 41),Z5853,(R (R Z2159 u10 10) u41 41),(R (R Z2159 u10 10) u41 41)⟩,⟨Z3018,Z7078,Z3018,Z3018⟩⟩,⟨⟨Z557,Z4239,Z557,Z557⟩,⟨Z1502,Z5257,Z1502,Z1502⟩,⟨Z2310,Z6244,Z2310,Z2310⟩,⟨Z3208,Z7410,Z3208,Z3208⟩⟩,⟨⟨Z773,Z4737,Z773,Z773⟩,⟨(R u96 Z1647 96),Z5462,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨Z2453,Z6434,Z2453,Z2453⟩,⟨Z3430,(R Z7546 u41 41),Z3430,Z3430⟩⟩,⟨⟨(R u21 (R u6 Z1105 6) 21),Z4900,(R u21 (R u6 Z1105 6) 21),(R u21 (R u6 Z1105 6) 21)⟩,⟨(R u6 Z1934 6),Z5661,(R u6 Z1934 6),(R u6 Z1934 6)⟩,⟨(R (R Z2759 u50 50) u53 53),Z6670,(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩,⟨Z3653,(R Z7818 u41 41),Z3653,Z3653⟩⟩⟩⟩,⟨⟨⟨⟨Z156,Z3733,Z156,Z156⟩,⟨Z1184,Z4971,Z1184,Z1184⟩,⟨Z2006,Z5712,Z2006,Z2006⟩,⟨(R u115 Z2819 115),Z6740,(R u115 Z2819 115),(R u115 Z2819 115)⟩⟩,⟨⟨Z378,Z3879,Z378,Z378⟩,⟨Z1382,Z5143,Z1382,Z1382⟩,⟨(R Z2215 u41 41),Z5966,(R Z2215 u41 41),(R Z2215 u41 41)⟩,⟨Z3078,Z7127,Z3078,Z3078⟩⟩,⟨⟨(R (R Z639 u5 5) u9 9),Z4379,(R (R Z639 u5 5) u9 9),(R (R Z639 u5 5) u9 9)⟩,⟨(R u96 Z1546 96),Z5293,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2343,Z6294,Z2343,Z2343⟩,⟨Z3262,Z7457,Z3262,Z3262⟩⟩,⟨⟨(R (R (R Z934 u66 66) u81 81) u114 114),Z4775,(R (R (R Z934 u66 66) u81 81) u114 114),(R (R (R Z934 u66 66) u81 81) u114 114)⟩,⟨Z1765,Z5533,Z1765,Z1765⟩,⟨(R u112 Z2482 112),Z6532,(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3489,Z7608,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R Z192 u67 67),Z3771,(R Z192 u67 67),(R Z192 u67 67)⟩,⟨(R u96 Z1229 96),Z5049,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2028,Z5748,Z2028,Z2028⟩,⟨Z2870,Z6798,Z2870,Z2870⟩⟩,⟨⟨(R u65 Z449 65),Z4019,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u32 Z1420 32),Z5185,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2235,Z6106,Z2235,Z2235⟩,⟨(R (R Z3131 u53 53) u57 57),Z7172,(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩⟩,⟨⟨Z668,Z4579,Z668,Z668⟩,⟨(R u32 Z1579 32),Z5336,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u112 Z2378 112),Z6334,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3323,Z7484,Z3323,Z3323⟩⟩,⟨⟨Z1014,Z4808,Z1014,Z1014⟩,⟨(R Z1844 u34 34),Z5562,(R Z1844 u34 34),(R Z1844 u34 34)⟩,⟨(R u115 Z2626 115),Z6600,(R u115 Z2626 115),(R u115 Z2626 115)⟩,⟨Z3522,(R Z7714 u41 41),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u6 (R Z270 u5 5) 6),Z3825,(R u6 (R Z270 u5 5) 6),(R u6 (R Z270 u5 5) 6)⟩,⟨Z1292,Z5068,Z1292,Z1292⟩,⟨(R u112 Z2073 112),Z5815,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z2985,(R Z6865 u41 41),Z2985,Z2985⟩⟩,⟨⟨Z518,Z4167,Z518,Z518⟩,⟨Z1472,Z5227,Z1472,Z1472⟩,⟨(R u48 Z2261 48),Z6146,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3180,(R Z7370 u41 41),Z3180,Z3180⟩⟩,⟨⟨Z742,Z4691,Z742,Z742⟩,⟨(R u32 Z1629 32),Z5420,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2410 48),Z6384,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3382,Z7518,Z3382,Z3382⟩⟩,⟨⟨Z1039,Z4854,Z1039,Z1039⟩,⟨(R (R Z1894 u5 5) u53 53),Z5597,(R (R Z1894 u5 5) u53 53),(R (R Z1894 u5 5) u53 53)⟩,⟨Z2672,(R Z6640 u41 41),Z2672,Z2672⟩,⟨Z3614,(R Z7780 u41 41),Z3614,Z3614⟩⟩⟩,⟨⟨⟨Z340,Z3860,Z340,Z340⟩,⟨(R u74 Z1341 74),Z5106,(R u74 Z1341 74),(R u74 Z1341 74)⟩,⟨(R u98 Z2167 98),Z5863,(R u98 Z2167 98),(R u98 Z2167 98)⟩,⟨(R u115 Z3030 115),Z7086,(R u115 Z3030 115),(R u115 Z3030 115)⟩⟩,⟨⟨(R Z563 u67 67),Z4259,(R Z563 u67 67),(R Z563 u67 67)⟩,⟨Z1511,Z5261,Z1511,Z1511⟩,⟨(R Z2318 u41 41),Z6260,(R Z2318 u41 41),(R Z2318 u41 41)⟩,⟨Z3223,Z7417,Z3223,Z3223⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4743,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u96 Z1651 96),Z5476,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u48 Z2461 48),Z6444,(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3436,(R Z7550 u41 41),Z3436,Z3436⟩⟩,⟨⟨(R (R Z1142 u70 70) u85 85),Z4906,(R (R Z1142 u70 70) u85 85),(R (R Z1142 u70 70) u85 85)⟩,⟨(R u98 Z1956 98),Z5671,(R u98 Z1956 98),(R u98 Z1956 98)⟩,⟨Z2780,Z6684,Z2780,Z2780⟩,⟨Z3660,(R Z7823 u41 41),Z3660,Z3660⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17),Z3670,(R Z7829 u41 41),(R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17)⟩,⟨(R Z1147 u70 70),Z4916,(R Z1147 u70 70),(R Z1147 u70 70)⟩,⟨Z1977,Z5693,Z1977,Z1977⟩,⟨(R Z2786 u114 114),Z6696,(R Z2786 u114 114),(R Z2786 u114 114)⟩⟩,⟨⟨(R Z348 u67 67),Z3866,(R Z348 u67 67),(R Z348 u67 67)⟩,⟨(R u74 Z1350 74),Z5116,(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨(R u98 Z2176 98),Z5868,(R u98 Z2176 98),(R u98 Z2176 98)⟩,⟨Z3035,Z7093,Z3035,Z3035⟩⟩,⟨⟨(R Z591 u10 10),Z4327,(R Z591 u10 10),(R Z591 u10 10)⟩,⟨(R Z1517 u85 85),Z5266,(R Z1517 u85 85),(R Z1517 u85 85)⟩,⟨Z2330,Z6270,Z2330,Z2330⟩,⟨Z3234,Z7422,Z3234,Z3234⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4754,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u96 Z1656 96),Z5487,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u48 Z2471 48),Z6502,(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3451,Z7563,Z3451,Z3451⟩⟩⟩,⟨⟨⟨Z161,Z3756,Z161,Z161⟩,⟨(R Z1196 u85 85),Z4999,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨Z2016,Z5728,Z2016,Z2016⟩,⟨(R u115 Z2830 115),Z6747,(R u115 Z2830 115),(R u115 Z2830 115)⟩⟩,⟨⟨(R Z401 u70 70),Z3884,(R Z401 u70 70),(R Z401 u70 70)⟩,⟨Z1398,Z5148,Z1398,Z1398⟩,⟨Z2224,Z5998,Z2224,Z2224⟩,⟨Z3101,Z7143,Z3101,Z3101⟩⟩,⟨⟨Z650,Z4411,Z650,Z650⟩,⟨(R u96 Z1557 96),Z5304,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u48 Z2349 48),Z6314,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R Z7468 u41 41),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z967,Z4782,Z967,Z967⟩,⟨(R (R Z1789 u3 3) u51 51),Z5539,(R (R Z1789 u3 3) u51 51),(R (R Z1789 u3 3) u51 51)⟩,⟨(R (R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u53 53) u57 57),(R Z6575 u41 41),(R (R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u53 53) u57 57),(R (R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u53 53) u57 57)⟩,⟨Z3500,(R Z7616 u41 41),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R (R Z244 u70 70) u85 85),Z3800,(R (R Z244 u70 70) u85 85),(R (R Z244 u70 70) u85 85)⟩,⟨(R u96 Z1241 96),Z5057,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u48 Z2045 48),Z5760,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2891,(R Z6811 u41 41),Z2891,Z2891⟩⟩,⟨⟨(R u74 Z495 74),Z4039,(R u74 Z495 74),(R u74 Z495 74)⟩,⟨(R u32 Z1432 32),Z5197,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2240,Z6116,Z2240,Z2240⟩,⟨(R Z3155 u117 117),Z7311,(R Z3155 u117 117),(R Z3155 u117 117)⟩⟩,⟨⟨(R Z694 u10 10),Z4627,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R u96 Z1600 96),Z5357,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2389 112),Z6344,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3331,(R Z7494 u41 41),Z3331,Z3331⟩⟩,⟨⟨Z1019,Z4817,Z1019,Z1019⟩,⟨Z1851,Z5574,Z1851,Z1851⟩,⟨Z2648,Z6612,Z2648,Z2648⟩,⟨Z3553,(R Z7769 u41 41),Z3553,Z3553⟩⟩⟩,⟨⟨⟨Z310,Z3830,Z310,Z310⟩,⟨Z1307,Z5077,Z1307,Z1307⟩,⟨(R (R Z2130 u97 97) u121 121),Z5830,(R (R Z2130 u97 97) u121 121),(R (R Z2130 u97 97) u121 121)⟩,⟨(R (R Z2996 u114 114) u121 121),(R Z7061 u41 41),(R (R Z2996 u114 114) u121 121),(R (R Z2996 u114 114) u121 121)⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z4195,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R u21 Z1481 21),Z5242,(R u21 Z1481 21),(R u21 Z1481 21)⟩,⟨(R u112 Z2280 112),Z6160,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3190,(R Z7381 u41 41),Z3190,Z3190⟩⟩,⟨⟨Z761,Z4719,Z761,Z761⟩,⟨(R u32 Z1636 32),Z5429,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u112 Z2431 112),Z6418,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3392,Z7538,Z3392,Z3392⟩⟩,⟨⟨(R (R u21 (R Z1064 u17 17) 21) u53 53),Z4863,(R (R u21 (R Z1064 u17 17) 21) u53 53),(R (R u21 (R Z1064 u17 17) 21) u53 53)⟩,⟨Z1906,Z5652,Z1906,Z1906⟩,⟨Z2748,(R Z6652 u41 41),Z2748,Z2748⟩,⟨Z3619,Z7793,Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3710,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u21 Z1159 21),Z4929,(R u21 Z1159 21),(R u21 Z1159 21)⟩,⟨Z1990,Z5697,Z1990,Z1990⟩,⟨Z2797,Z6708,Z2797,Z2797⟩⟩,⟨⟨Z353,Z3871,Z353,Z353⟩,⟨Z1355,Z5133,Z1355,Z1355⟩,⟨(R u98 (R u74 Z2182 74) 98),Z5883,(R u98 (R u74 Z2182 74) 98),(R u98 (R u74 Z2182 74) 98)⟩,⟨(R u115 Z3045 115),Z7119,(R u115 Z3045 115),(R u115 Z3045 115)⟩⟩,⟨⟨(R u74 Z606 74),Z4347,(R u74 Z606 74),(R u74 Z606 74)⟩,⟨(R u32 Z1522 32),Z5277,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2336,Z6280,Z2336,Z2336⟩,⟨Z3249,Z7439,Z3249,Z3249⟩⟩,⟨⟨Z900,Z4762,Z900,Z900⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5508,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u112 Z2475 112),Z6510,(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3460,(R Z7581 u41 41),Z3460,Z3460⟩⟩⟩,⟨⟨⟨Z185,Z3761,Z185,Z185⟩,⟨(R Z1200 u85 85),Z5009,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨Z2021,Z5738,Z2021,Z2021⟩,⟨(R Z2837 u117 117),Z6784,(R Z2837 u117 117),(R Z2837 u117 117)⟩⟩,⟨⟨(R u74 (R u65 Z434 65) 74),Z3979,(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨Z1407,Z5164,Z1407,Z1407⟩,⟨Z2228,Z6012,Z2228,Z2228⟩,⟨Z3108,Z7148,Z3108,Z3108⟩⟩,⟨⟨Z658,Z4499,Z658,Z658⟩,⟨(R u96 Z1561 96),Z5309,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u48 Z2360 48),(R Z6321 u41 41),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨(R u112 (R u96 Z3310 96) 112),(R Z7472 u41 41),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨(R (R Z983 u67 67) u81 81),Z4799,(R (R Z983 u67 67) u81 81),(R (R Z983 u67 67) u81 81)⟩,⟨(R u115 Z1799 115),Z5545,(R u115 Z1799 115),(R u115 Z1799 115)⟩,⟨(R u115 (R u113 Z2605 113) 115),Z6584,(R u115 (R u113 Z2605 113) 115),(R u115 (R u113 Z2605 113) 115)⟩,⟨Z3506,(R Z7698 u41 41),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3816,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨(R u96 Z1247 96),Z5061,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u112 Z2058 112),Z5788,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2959,Z6835,Z2959,Z2959⟩⟩,⟨⟨(R u74 Z504 74),Z4107,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R u96 Z1450 96),Z5211,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u48 Z2247 48),Z6128,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3163,Z7318,Z3163,Z3163⟩⟩,⟨⟨Z735,Z4643,Z735,Z735⟩,⟨(R u96 Z1604 96),Z5368,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2403 48),Z6352,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3339,Z7498,Z3339,Z3339⟩⟩,⟨⟨Z1029,Z4825,Z1029,Z1029⟩,⟨(R u98 Z1858 98),Z5579,(R u98 Z1858 98),(R u98 Z1858 98)⟩,⟨(R (R Z2652 u50 50) u51 51),Z6622,(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,⟨Z3560,Z7773,Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R (R Z323 u3 3) u5 5),Z3847,(R (R Z323 u3 3) u5 5),(R (R Z323 u3 3) u5 5)⟩,⟨Z1325,Z5092,Z1325,Z1325⟩,⟨(R (R Z2135 u97 97) u121 121),Z5837,(R (R Z2135 u97 97) u121 121),(R (R Z2135 u97 97) u121 121)⟩,⟨Z3005,Z7071,Z3005,Z3005⟩⟩,⟨⟨Z548,Z4227,Z548,Z548⟩,⟨Z1485,Z5253,Z1485,Z1485⟩,⟨(R u112 Z2287 112),Z6234,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3205,(R Z7404 u41 41),Z3205,Z3205⟩⟩,⟨⟨Z768,Z4733,Z768,Z768⟩,⟨(R u96 Z1644 96),Z5455,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2435 112),Z6426,(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3397,Z7542,Z3397,Z3397⟩⟩,⟨⟨Z1095,Z4875,Z1095,Z1095⟩,⟨(R (R Z1922 u97 97) u117 117),Z5658,(R (R Z1922 u97 97) u117 117),(R (R Z1922 u97 97) u117 117)⟩,⟨(R (R Z2755 u50 50) u53 53),Z6664,(R (R Z2755 u50 50) u53 53),(R (R Z2755 u50 50) u53 53)⟩,⟨Z3647,(R Z7800 u41 41),Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨Z153,Z3719,Z153,Z153⟩,⟨Z1167,Z4940,Z1167,Z1167⟩,⟨Z2001,Z5704,Z2001,Z2001⟩,⟨(R (R Z2810 u51 51) u53 53),Z6734,(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩⟩,⟨⟨(R u6 Z365 6),Z3876,(R u6 Z365 6),(R u6 Z365 6)⟩,⟨Z1375,Z5140,Z1375,Z1375⟩,⟨(R Z2210 u41 41),Z5951,(R Z2210 u41 41),(R Z2210 u41 41)⟩,⟨Z3060,Z7123,Z3060,Z3060⟩⟩,⟨⟨Z622,Z4363,Z622,Z622⟩,⟨(R u32 Z1533 32),Z5287,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2340,Z6288,Z2340,Z2340⟩,⟨Z3258,(R Z7454 u41 41),Z3258,Z3258⟩⟩,⟨⟨Z920,Z4770,Z920,Z920⟩,⟨(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114),Z5528,(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114)⟩,⟨(R u112 Z2479 112),Z6520,(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3465,Z7600,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z3765,(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,⟨(R u32 Z1218 32),Z5042,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2025,Z5745,Z2025,Z2025⟩,⟨Z2865,Z6793,Z2865,Z2865⟩⟩,⟨⟨(R u65 Z443 65),Z3995,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1411,Z5178,Z1411,Z1411⟩,⟨Z2232,Z6022,Z2232,Z2232⟩,⟨(R (R Z3126 u53 53) u57 57),(R Z7155 u41 41),(R (R Z3126 u53 53) u57 57),(R (R Z3126 u53 53) u57 57)⟩⟩,⟨⟨Z665,Z4547,Z665,Z665⟩,⟨(R u32 Z1575 32),Z5330,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2375 112),Z6328,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3320,Z7476,Z3320,Z3320⟩⟩,⟨⟨Z996,Z4804,Z996,Z996⟩,⟨Z1828,Z5558,Z1828,Z1828⟩,⟨(R u115 (R u113 Z2615 113) 115),Z6594,(R u115 (R u113 Z2615 113) 115),(R u115 (R u113 Z2615 113) 115)⟩,⟨Z3517,Z7708,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u6 Z266 6),Z3821,(R u6 Z266 6),(R u6 Z266 6)⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z5065,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨(R u112 Z2067 112),Z5801,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R (R Z2970 u50 50) u57 57),(R Z6856 u41 41),(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨(R u74 (R Z510 u66 66) 74),Z4143,(R u74 (R Z510 u66 66) 74),(R u74 (R Z510 u66 66) 74)⟩,⟨(R u96 Z1457 96),Z5223,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u48 Z2255 48),Z6140,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3175,Z7347,Z3175,Z3175⟩⟩,⟨⟨Z739,Z4675,Z739,Z739⟩,⟨(R u96 Z1608 96),Z5391,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u48 Z2407 48),(R Z6374 u41 41),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3357,(R Z7515 u41 41),Z3357,Z3357⟩⟩,⟨⟨Z1036,Z4843,Z1036,Z1036⟩,⟨Z1869,Z5583,Z1869,Z1869⟩,⟨(R u115 Z2662 115),(R Z6634 u41 41),(R u115 Z2662 115),(R u115 Z2662 115)⟩,⟨Z3572,(R Z7777 u41 41),Z3572,Z3572⟩⟩⟩,⟨⟨⟨Z330,Z3857,Z330,Z330⟩,⟨Z1335,Z5100,Z1335,Z1335⟩,⟨(R (R Z2162 u10 10) u34 34),Z5859,(R (R Z2162 u10 10) u34 34),(R (R Z2162 u10 10) u34 34)⟩,⟨(R (R Z3021 u51 51) u57 57),Z7081,(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩⟩,⟨⟨(R Z559 u67 67),Z4243,(R Z559 u67 67),(R Z559 u67 67)⟩,⟨Z1504,Z5258,Z1504,Z1504⟩,⟨Z2311,Z6250,Z2311,Z2311⟩,⟨Z3210,Z7412,Z3210,Z3210⟩⟩,⟨⟨Z774,Z4739,Z774,Z774⟩,⟨(R u96 Z1648 96),Z5463,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2456 48),Z6436,(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3432,(R Z7547 u41 41),Z3432,Z3432⟩⟩,⟨⟨(R u6 Z1114 6),Z4902,(R u6 Z1114 6),(R u6 Z1114 6)⟩,⟨(R u98 Z1951 98),Z5662,(R u98 Z1951 98),(R u98 Z1951 98)⟩,⟨Z2774,Z6672,Z2774,Z2774⟩,⟨Z3654,(R Z7819 u41 41),Z3654,Z3654⟩⟩⟩⟩,⟨⟨⟨⟨Z157,Z3735,Z157,Z157⟩,⟨Z1191,Z4973,Z1191,Z1191⟩,⟨Z2007,Z5716,Z2007,Z2007⟩,⟨(R u115 Z2820 115),(R Z6741 u41 41),(R u115 Z2820 115),(R u115 Z2820 115)⟩⟩,⟨⟨Z385,Z3880,Z385,Z385⟩,⟨Z1383,Z5144,Z1383,Z1383⟩,⟨Z2217,Z5970,Z2217,Z2217⟩,⟨Z3080,Z7137,Z3080,Z3080⟩⟩,⟨⟨(R (R Z640 u5 5) u9 9),Z4387,(R (R Z640 u5 5) u9 9),(R (R Z640 u5 5) u9 9)⟩,⟨(R u96 Z1547 96),Z5298,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2344,Z6298,Z2344,Z2344⟩,⟨Z3264,Z7458,Z3264,Z3264⟩⟩,⟨⟨Z936,Z4776,Z936,Z936⟩,⟨Z1770,Z5534,Z1770,Z1770⟩,⟨(R u112 Z2483 112),Z6570,(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3491,(R Z7612 u41 41),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R Z193 u66 66),Z3773,(R Z193 u66 66),(R Z193 u66 66)⟩,⟨(R u96 Z1232 96),Z5050,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2029,Z5749,Z2029,Z2029⟩,⟨Z2879,(R Z6799 u41 41),Z2879,Z2879⟩⟩,⟨⟨(R u65 Z450 65),Z4023,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u32 Z1425 32),Z5186,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2236,Z6108,Z2236,Z2236⟩,⟨Z3134,Z7293,Z3134,Z3134⟩⟩,⟨⟨Z670,Z4607,Z670,Z670⟩,⟨(R u32 Z1580 32),Z5337,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2385 112),Z6336,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3325,Z7486,Z3325,Z3325⟩⟩,⟨⟨Z1015,Z4811,Z1015,Z1015⟩,⟨(R u98 Z1845 98),Z5563,(R u98 Z1845 98),(R u98 Z1845 98)⟩,⟨Z2628,(R Z6602 u41 41),Z2628,Z2628⟩,⟨Z3524,(R Z7715 u41 41),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u6 (R Z272 u5 5) 6),Z3826,(R u6 (R Z272 u5 5) 6),(R u6 (R Z272 u5 5) 6)⟩,⟨(R Z1301 u81 81),Z5069,(R Z1301 u81 81),(R Z1301 u81 81)⟩,⟨(R u112 Z2074 112),Z5816,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z2988,(R Z6867 u41 41),Z2988,Z2988⟩⟩,⟨⟨Z519,Z4171,Z519,Z519⟩,⟨(R u21 Z1475 21),Z5229,(R u21 Z1475 21),(R u21 Z1475 21)⟩,⟨(R u112 Z2269 112),Z6148,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3181,(R Z7377 u41 41),Z3181,Z3181⟩⟩,⟨⟨Z746,Z4695,Z746,Z746⟩,⟨(R u32 Z1631 32),Z5422,(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨(R u48 Z2411 48),Z6406,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3384,Z7519,Z3384,Z3384⟩⟩,⟨⟨Z1040,Z4857,Z1040,Z1040⟩,⟨(R (R Z1896 u5 5) u53 53),Z5603,(R (R Z1896 u5 5) u53 53),(R (R Z1896 u5 5) u53 53)⟩,⟨Z2673,(R Z6644 u41 41),Z2673,Z2673⟩,⟨Z3615,(R Z7781 u41 41),Z3615,Z3615⟩⟩⟩,⟨⟨⟨Z341,Z3861,Z341,Z341⟩,⟨Z1342,Z5107,Z1342,Z1342⟩,⟨(R u74 Z2169 74),Z5864,(R u74 Z2169 74),(R u74 Z2169 74)⟩,⟨Z3031,(R Z7088 u41 41),Z3031,Z3031⟩⟩,⟨⟨(R Z564 u67 67),Z4275,(R Z564 u67 67),(R Z564 u67 67)⟩,⟨(R Z1513 u85 85),Z5262,(R Z1513 u85 85),(R Z1513 u85 85)⟩,⟨Z2319,Z6262,Z2319,Z2319⟩,⟨Z3225,Z7418,Z3225,Z3225⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4745,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1652 96),Z5477,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u48 Z2462 48),Z6446,(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3437,(R Z7551 u41 41),Z3437,Z3437⟩⟩,⟨⟨(R Z1143 u85 85),Z4909,(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨Z1958,Z5679,Z1958,Z1958⟩,⟨(R (R Z2781 u114 114) u117 117),Z6686,(R (R Z2781 u114 114) u117 117),(R (R Z2781 u114 114) u117 117)⟩,⟨Z3663,(R Z7825 u41 41),Z3663,Z3663⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),Z3680,(R Z7831 u41 41),(R u65 Z28 65)⟩,⟨Z1148,Z4923,Z1148,Z1148⟩,⟨Z1978,Z5694,Z1978,Z1978⟩,⟨Z2787,Z6698,Z2787,Z2787⟩⟩,⟨⟨(R Z349 u67 67),Z3868,(R Z349 u67 67),(R Z349 u67 67)⟩,⟨Z1351,Z5122,Z1351,Z1351⟩,⟨(R u98 (R u74 Z2177 74) 98),Z5870,(R u98 (R u74 Z2177 74) 98),(R u98 (R u74 Z2177 74) 98)⟩,⟨(R u115 Z3042 115),Z7094,(R u115 Z3042 115),(R u115 Z3042 115)⟩⟩,⟨⟨(R u74 Z593 74),Z4331,(R u74 Z593 74),(R u74 Z593 74)⟩,⟨(R Z1518 u85 85),Z5267,(R Z1518 u85 85),(R Z1518 u85 85)⟩,⟨Z2332,Z6272,Z2332,Z2332⟩,⟨Z3235,Z7435,Z3235,Z3235⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4757,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u96 Z1657 96),Z5499,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2472 112),Z6504,(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3452,Z7565,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R Z164 u3 3),Z3758,(R Z164 u3 3),(R Z164 u3 3)⟩,⟨(R Z1197 u85 85),Z5001,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨Z2017,Z5730,Z2017,Z2017⟩,⟨(R u115 Z2831 115),(R Z6772 u41 41),(R u115 Z2831 115),(R u115 Z2831 115)⟩⟩,⟨⟨(R Z403 u70 70),Z3885,(R Z403 u70 70),(R Z403 u70 70)⟩,⟨Z1400,Z5152,Z1400,Z1400⟩,⟨Z2225,(R Z6002 u41 41),Z2225,Z2225⟩,⟨Z3103,Z7144,Z3103,Z3103⟩⟩,⟨⟨Z652,Z4415,Z652,Z652⟩,⟨(R u96 Z1558 96),Z5305,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2350 48),Z6316,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨(R u112 (R u96 Z3300 96) 112),(R Z7469 u41 41),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨(R u115 Z969 115),Z4784,(R u115 Z969 115),(R u115 Z969 115)⟩,⟨(R (R Z1791 u3 3) u51 51),Z5540,(R (R Z1791 u3 3) u51 51),(R (R Z1791 u3 3) u51 51)⟩,⟨(R u115 (R u113 Z2602 113) 115),(R Z6576 u41 41),(R u115 (R u113 Z2602 113) 115),(R u115 (R u113 Z2602 113) 115)⟩,⟨Z3501,(R Z7617 u41 41),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3810,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨(R u96 Z1242 96),Z5058,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u48 Z2047 48),Z5762,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2892,Z6830,Z2892,Z2892⟩⟩,⟨⟨(R u74 Z497 74),Z4043,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R u96 Z1440 96),Z5198,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2241,Z6118,Z2241,Z2241⟩,⟨(R (R Z3156 u117 117) u121 121),Z7312,(R (R Z3156 u117 117) u121 121),(R (R Z3156 u117 117) u121 121)⟩⟩,⟨⟨(R u74 Z703 74),Z4631,(R u74 Z703 74),(R u74 Z703 74)⟩,⟨(R u96 Z1601 96),Z5359,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2390 112),Z6346,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3333,Z7495,Z3333,Z3333⟩⟩,⟨⟨Z1025,Z4818,Z1025,Z1025⟩,⟨Z1853,Z5576,Z1853,Z1853⟩,⟨(R (R Z2649 u50 50) u51 51),Z6614,(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩,⟨Z3555,Z7770,Z3555,Z3555⟩⟩⟩,⟨⟨⟨Z320,Z3831,Z320,Z320⟩,⟨Z1311,Z5083,Z1311,Z1311⟩,⟨(R Z2131 u97 97),Z5831,(R Z2131 u97 97),(R Z2131 u97 97)⟩,⟨(R (R Z2997 u114 114) u121 121),Z7064,(R (R Z2997 u114 114) u121 121),(R (R Z2997 u114 114) u121 121)⟩⟩,⟨⟨Z541,Z4207,Z541,Z541⟩,⟨Z1482,Z5247,Z1482,Z1482⟩,⟨(R u112 Z2281 112),Z6162,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3191,(R Z7382 u41 41),Z3191,Z3191⟩⟩,⟨⟨Z765,Z4723,Z765,Z765⟩,⟨(R u32 Z1638 32),Z5430,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u112 Z2432 112),Z6420,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3393,(R Z7539 u41 41),Z3393,Z3393⟩⟩,⟨⟨(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53),Z4868,(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53)⟩,⟨Z1912,Z5653,Z1912,Z1912⟩,⟨Z2749,Z6656,Z2749,Z2749⟩,⟨Z3620,(R Z7797 u41 41),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3712,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R u21 Z1160 21),Z4932,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨Z1993,Z5700,Z1993,Z1993⟩,⟨Z2807,Z6710,Z2807,Z2807⟩⟩,⟨⟨(R u6 Z354 6),Z3873,(R u6 Z354 6),(R u6 Z354 6)⟩,⟨Z1360,Z5137,Z1360,Z1360⟩,⟨Z2189,Z5895,Z2189,Z2189⟩,⟨(R Z3048 u121 121),Z7120,(R Z3048 u121 121),(R Z3048 u121 121)⟩⟩,⟨⟨Z616,Z4351,Z616,Z616⟩,⟨(R u32 Z1523 32),Z5279,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2337,Z6282,Z2337,Z2337⟩,⟨Z3250,Z7440,Z3250,Z3250⟩⟩,⟨⟨(R (R Z906 u17 17) u50 50),Z4763,(R (R Z906 u17 17) u50 50),(R (R Z906 u17 17) u50 50)⟩,⟨(R u98 Z1749 98),Z5521,(R u98 Z1749 98),(R u98 Z1749 98)⟩,⟨(R u112 Z2476 112),Z6512,(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3462,Z7584,Z3462,Z3462⟩⟩⟩,⟨⟨⟨Z186,Z3762,Z186,Z186⟩,⟨(R u32 Z1209 32),Z5010,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2022,Z5742,Z2022,Z2022⟩,⟨Z2840,(R Z6786 u41 41),Z2840,Z2840⟩⟩,⟨⟨(R u74 (R u65 Z437 65) 74),Z3983,(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,⟨Z1408,Z5167,Z1408,Z1408⟩,⟨Z2229,Z6014,Z2229,Z2229⟩,⟨Z3109,(R Z7152 u41 41),Z3109,Z3109⟩⟩,⟨⟨Z659,Z4523,Z659,Z659⟩,⟨Z1570,Z5311,Z1570,Z1570⟩,⟨(R u48 Z2361 48),(R Z6322 u41 41),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3317,(R Z7473 u41 41),Z3317,Z3317⟩⟩,⟨⟨Z989,Z4801,Z989,Z989⟩,⟨(R u115 Z1808 115),Z5547,(R u115 Z1808 115),(R u115 Z1808 115)⟩,⟨(R u115 (R u113 Z2612 113) 115),Z6586,(R u115 (R u113 Z2612 113) 115),(R u115 (R u113 Z2612 113) 115)⟩,⟨Z3510,Z7701,Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3817,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z1254,Z5062,Z1254,Z1254⟩,⟨(R u112 Z2061 112),Z5791,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2965,(R Z6849 u41 41),Z2965,Z2965⟩⟩,⟨⟨(R u74 (R Z506 u66 66) 74),Z4123,(R u74 (R Z506 u66 66) 74),(R u74 (R Z506 u66 66) 74)⟩,⟨(R u96 Z1451 96),Z5213,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u48 Z2248 48),Z6134,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3164,Z7319,Z3164,Z3164⟩⟩,⟨⟨Z736,Z4647,Z736,Z736⟩,⟨(R u96 Z1605 96),Z5372,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u48 Z2404 48),Z6358,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3341,Z7500,Z3341,Z3341⟩⟩,⟨⟨Z1030,Z4827,Z1030,Z1030⟩,⟨(R u98 Z1859 98),Z5580,(R u98 Z1859 98),(R u98 Z1859 98)⟩,⟨(R u115 Z2659 115),Z6624,(R u115 Z2659 115),(R u115 Z2659 115)⟩,⟨Z3561,Z7774,Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R (R Z326 u3 3) u5 5),Z3852,(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,⟨Z1329,Z5093,Z1329,Z1329⟩,⟨Z2136,Z5849,Z2136,Z2136⟩,⟨Z3006,Z7073,Z3006,Z3006⟩⟩,⟨⟨Z550,Z4231,Z550,Z550⟩,⟨(R u21 Z1486 21),Z5254,(R u21 Z1486 21),(R u21 Z1486 21)⟩,⟨Z2295,Z6238,Z2295,Z2295⟩,⟨Z3206,Z7405,Z3206,Z3206⟩⟩,⟨⟨Z769,Z4734,Z769,Z769⟩,⟨(R u96 Z1645 96),Z5456,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2436 112),Z6428,(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3399,Z7543,Z3399,Z3399⟩⟩,⟨⟨(R u21 (R u6 Z1101 6) 21),Z4896,(R u21 (R u6 Z1101 6) 21),(R u21 (R u6 Z1101 6) 21)⟩,⟨(R (R Z1923 u97 97) u117 117),Z5659,(R (R Z1923 u97 97) u117 117),(R (R Z1923 u97 97) u117 117)⟩,⟨(R (R Z2756 u50 50) u53 53),Z6666,(R (R Z2756 u50 50) u53 53),(R (R Z2756 u50 50) u53 53)⟩,⟨Z3649,(R Z7801 u41 41),Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨Z154,Z3722,Z154,Z154⟩,⟨Z1173,Z4942,Z1173,Z1173⟩,⟨Z2002,Z5706,Z2002,Z2002⟩,⟨(R (R Z2813 u51 51) u53 53),Z6737,(R (R Z2813 u51 51) u53 53),(R (R Z2813 u51 51) u53 53)⟩⟩,⟨⟨(R u6 Z366 6),Z3877,(R u6 Z366 6),(R u6 Z366 6)⟩,⟨Z1376,Z5141,Z1376,Z1376⟩,⟨(R Z2212 u41 41),Z5958,(R Z2212 u41 41),(R Z2212 u41 41)⟩,⟨Z3075,Z7124,Z3075,Z3075⟩⟩,⟨⟨Z628,Z4367,Z628,Z628⟩,⟨(R u32 Z1534 32),Z5288,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2341,Z6290,Z2341,Z2341⟩,⟨Z3260,Z7455,Z3260,Z3260⟩⟩,⟨⟨(R (R (R Z932 u66 66) u81 81) u114 114),Z4773,(R (R (R Z932 u66 66) u81 81) u114 114),(R (R (R Z932 u66 66) u81 81) u114 114)⟩,⟨(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114),Z5529,(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114)⟩,⟨(R u112 Z2480 112),Z6526,(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3467,Z7601,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z3767,(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,⟨(R u32 Z1219 32),Z5043,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2026,Z5746,Z2026,Z2026⟩,⟨Z2866,Z6795,Z2866,Z2866⟩⟩,⟨⟨(R u65 Z446 65),Z4011,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1412,Z5183,Z1412,Z1412⟩,⟨Z2233,Z6024,Z2233,Z2233⟩,⟨(R (R Z3127 u53 53) u57 57),(R Z7156 u41 41),(R (R Z3127 u53 53) u57 57),(R (R Z3127 u53 53) u57 57)⟩⟩,⟨⟨Z666,Z4551,Z666,Z666⟩,⟨(R u32 Z1576 32),Z5332,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u112 Z2376 112),Z6330,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3321,Z7477,Z3321,Z3321⟩⟩,⟨⟨Z999,Z4805,Z999,Z999⟩,⟨(R Z1839 u34 34),Z5560,(R Z1839 u34 34),(R Z1839 u34 34)⟩,⟨(R u115 (R u113 Z2616 113) 115),Z6596,(R u115 (R u113 Z2616 113) 115),(R u115 (R u113 Z2616 113) 115)⟩,⟨Z3519,(R Z7712 u41 41),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u6 Z267 6),Z3823,(R u6 Z267 6),(R u6 Z267 6)⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z5066,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨(R u112 Z2070 112),Z5807,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R (R Z2971 u50 50) u57 57),(R Z6863 u41 41),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨(R u74 (R Z511 u66 66) 74),Z4147,(R u74 (R Z511 u66 66) 74),(R u74 (R Z511 u66 66) 74)⟩,⟨(R u96 Z1458 96),Z5224,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u48 Z2259 48),(R Z6142 u41 41),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3176,(R Z7363 u41 41),Z3176,Z3176⟩⟩,⟨⟨Z740,Z4679,Z740,Z740⟩,⟨Z1624,Z5414,Z1624,Z1624⟩,⟨(R u48 Z2408 48),Z6378,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3372,Z7516,Z3372,Z3372⟩⟩,⟨⟨Z1037,Z4848,Z1037,Z1037⟩,⟨Z1871,Z5585,Z1871,Z1871⟩,⟨(R u115 Z2664 115),(R Z6636 u41 41),(R u115 Z2664 115),(R u115 Z2664 115)⟩,⟨Z3575,(R Z7778 u41 41),Z3575,Z3575⟩⟩⟩,⟨⟨⟨Z335,Z3858,Z335,Z335⟩,⟨(R u74 Z1336 74),Z5101,(R u74 Z1336 74),(R u74 Z1336 74)⟩,⟨(R u98 Z2164 98),Z5861,(R u98 Z2164 98),(R u98 Z2164 98)⟩,⟨(R (R Z3023 u51 51) u57 57),Z7082,(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨(R Z560 u67 67),Z4247,(R Z560 u67 67),(R Z560 u67 67)⟩,⟨Z1505,Z5259,Z1505,Z1505⟩,⟨Z2315,Z6252,Z2315,Z2315⟩,⟨Z3211,Z7414,Z3211,Z3211⟩⟩,⟨⟨Z775,Z4740,Z775,Z775⟩,⟨(R u96 Z1649 96),Z5464,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2457 48),Z6440,(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3433,(R Z7548 u41 41),Z3433,Z3433⟩⟩,⟨⟨Z1134,Z4903,Z1134,Z1134⟩,⟨Z1953,Z5668,Z1953,Z1953⟩,⟨Z2775,Z6676,Z2775,Z2775⟩,⟨Z3656,(R Z7821 u41 41),Z3656,Z3656⟩⟩⟩⟩,⟨⟨⟨⟨Z158,Z3737,Z158,Z158⟩,⟨Z1193,Z4992,Z1193,Z1193⟩,⟨Z2010,Z5720,Z2010,Z2010⟩,⟨Z2821,Z6744,Z2821,Z2821⟩⟩,⟨⟨Z386,Z3881,Z386,Z386⟩,⟨Z1385,Z5145,Z1385,Z1385⟩,⟨Z2218,Z5974,Z2218,Z2218⟩,⟨Z3081,(R Z7138 u41 41),Z3081,Z3081⟩⟩,⟨⟨Z645,Z4391,Z645,Z645⟩,⟨(R u96 Z1548 96),Z5299,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2345,Z6300,Z2345,Z2345⟩,⟨(R u48 (R u32 Z3274 32) 48),Z7459,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z4778,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨(R Z1786 u51 51),Z5536,(R Z1786 u51 51),(R Z1786 u51 51)⟩,⟨(R u112 Z2484 112),Z6572,(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3495,(R Z7613 u41 41),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3774,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u96 Z1235 96),Z5053,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u48 Z2038 48),Z5750,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2887,Z6804,Z2887,Z2887⟩⟩,⟨⟨(R u65 Z452 65),Z4027,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u32 Z1426 32),Z5189,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2237,Z6110,Z2237,Z2237⟩,⟨Z3147,Z7298,Z3147,Z3147⟩⟩,⟨⟨Z671,Z4615,Z671,Z671⟩,⟨(R u32 Z1581 32),Z5339,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u112 Z2386 112),Z6338,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3326,Z7490,Z3326,Z3326⟩⟩,⟨⟨Z1016,Z4812,Z1016,Z1016⟩,⟨(R u98 Z1846 98),Z5564,(R u98 Z1846 98),(R u98 Z1846 98)⟩,⟨Z2645,(R Z6604 u41 41),Z2645,Z2645⟩,⟨Z3525,(R Z7716 u41 41),Z3525,Z3525⟩⟩⟩,⟨⟨⟨Z300,Z3827,Z300,Z300⟩,⟨(R (R Z1304 u81 81) u121 121),Z5070,(R (R Z1304 u81 81) u121 121),(R (R Z1304 u81 81) u121 121)⟩,⟨(R u112 Z2076 112),Z5824,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z2991,(R Z6868 u41 41),Z2991,Z2991⟩⟩,⟨⟨Z522,Z4175,Z522,Z522⟩,⟨Z1476,Z5230,Z1476,Z1476⟩,⟨(R u112 Z2273 112),Z6152,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3182,(R Z7378 u41 41),Z3182,Z3182⟩⟩,⟨⟨Z747,Z4707,Z747,Z747⟩,⟨(R u32 Z1632 32),Z5423,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u112 Z2428 112),Z6408,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3385,Z7521,Z3385,Z3385⟩⟩,⟨⟨Z1041,Z4858,Z1041,Z1041⟩,⟨(R (R Z1897 u5 5) u53 53),Z5607,(R (R Z1897 u5 5) u53 53),(R (R Z1897 u5 5) u53 53)⟩,⟨Z2674,(R Z6646 u41 41),Z2674,Z2674⟩,⟨Z3616,Z7783,Z3616,Z3616⟩⟩⟩,⟨⟨⟨Z342,Z3862,Z342,Z342⟩,⟨(R u74 Z1343 74),Z5110,(R u74 Z1343 74),(R u74 Z1343 74)⟩,⟨(R u98 Z2170 98),Z5865,(R u98 Z2170 98),(R u98 Z2170 98)⟩,⟨Z3032,Z7089,Z3032,Z3032⟩⟩,⟨⟨Z565,Z4299,Z565,Z565⟩,⟨(R Z1514 u85 85),Z5263,(R Z1514 u85 85),(R Z1514 u85 85)⟩,⟨Z2326,Z6264,Z2326,Z2326⟩,⟨Z3226,Z7419,Z3226,Z3226⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4746,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u96 Z1653 96),Z5479,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u48 Z2465 48),Z6448,(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3439,Z7556,Z3439,Z3439⟩⟩,⟨⟨(R (R Z1144 u70 70) u85 85),Z4910,(R (R Z1144 u70 70) u85 85),(R (R Z1144 u70 70) u85 85)⟩,⟨(R u98 Z1962 98),Z5681,(R u98 Z1962 98),(R u98 Z1962 98)⟩,⟨(R (R Z2782 u114 114) u117 117),Z6688,(R (R Z2782 u114 114) u117 117),(R (R Z2782 u114 114) u117 117)⟩,⟨Z3665,(R Z7826 u41 41),Z3665,Z3665⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u81 81) u97 97),Z3684,(R Z7832 u41 41),(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u81 81) u97 97)⟩,⟨(R u21 Z1149 21),Z4926,(R u21 Z1149 21),(R u21 Z1149 21)⟩,⟨Z1988,Z5695,Z1988,Z1988⟩,⟨Z2795,Z6700,Z2795,Z2795⟩⟩,⟨⟨(R Z351 u67 67),Z3869,(R Z351 u67 67),(R Z351 u67 67)⟩,⟨(R u74 Z1352 74),Z5127,(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨(R u98 Z2179 98),Z5871,(R u98 Z2179 98),(R u98 Z2179 98)⟩,⟨(R u115 Z3043 115),Z7098,(R u115 Z3043 115),(R u115 Z3043 115)⟩⟩,⟨⟨(R u74 Z594 74),Z4335,(R u74 Z594 74),(R u74 Z594 74)⟩,⟨(R u32 Z1520 32),Z5269,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2333,Z6274,Z2333,Z2333⟩,⟨Z3236,(R Z7437 u41 41),Z3236,Z3236⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4758,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u96 Z1658 96),Z5501,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2473 112),(R Z6506 u41 41),(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3454,Z7566,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R Z165 u3 3),Z3759,(R Z165 u3 3),(R Z165 u3 3)⟩,⟨(R Z1198 u85 85),Z5007,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨Z2018,Z5731,Z2018,Z2018⟩,⟨(R u115 Z2832 115),Z6779,(R u115 Z2832 115),(R u115 Z2832 115)⟩⟩,⟨⟨Z404,Z3886,Z404,Z404⟩,⟨Z1401,Z5157,Z1401,Z1401⟩,⟨Z2226,(R Z6004 u41 41),Z2226,Z2226⟩,⟨Z3104,(R Z7145 u41 41),Z3104,Z3104⟩⟩,⟨⟨Z653,Z4419,Z653,Z653⟩,⟨(R u96 Z1559 96),Z5306,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2351 48),Z6318,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨(R u112 (R u96 Z3306 96) 112),(R Z7470 u41 41),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨(R u115 Z971 115),Z4785,(R u115 Z971 115),(R u115 Z971 115)⟩,⟨Z1796,Z5541,Z1796,Z1796⟩,⟨(R u115 (R u113 Z2603 113) 115),Z6580,(R u115 (R u113 Z2603 113) 115),(R u115 (R u113 Z2603 113) 115)⟩,⟨Z3503,Z7619,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3813,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨(R u96 Z1244 96),Z5059,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u48 Z2048 48),Z5767,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2946,Z6831,Z2946,Z2946⟩⟩,⟨⟨(R u74 Z498 74),Z4047,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨(R u96 Z1444 96),Z5203,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2242,Z6120,Z2242,Z2242⟩,⟨(R (R Z3157 u117 117) u121 121),(R Z7313 u41 41),(R (R Z3157 u117 117) u121 121),(R (R Z3157 u117 117) u121 121)⟩⟩,⟨⟨(R Z721 u70 70),Z4635,(R Z721 u70 70),(R Z721 u70 70)⟩,⟨(R u96 Z1602 96),Z5360,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨Z2401,Z6348,Z2401,Z2401⟩,⟨Z3335,Z7496,Z3335,Z3335⟩⟩,⟨⟨Z1027,Z4820,Z1027,Z1027⟩,⟨(R u98 Z1856 98),Z5577,(R u98 Z1856 98),(R u98 Z1856 98)⟩,⟨(R (R Z2650 u50 50) u51 51),Z6616,(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩,⟨Z3557,Z7771,Z3557,Z3557⟩⟩⟩,⟨⟨⟨(R (R Z321 u3 3) u5 5),Z3832,(R (R Z321 u3 3) u5 5),(R (R Z321 u3 3) u5 5)⟩,⟨Z1314,Z5088,Z1314,Z1314⟩,⟨(R (R Z2133 u97 97) u121 121),Z5833,(R (R Z2133 u97 97) u121 121),(R (R Z2133 u97 97) u121 121)⟩,⟨(R Z2998 u114 114),Z7067,(R Z2998 u114 114),(R Z2998 u114 114)⟩⟩,⟨⟨Z544,Z4211,Z544,Z544⟩,⟨(R u21 Z1483 21),Z5250,(R u21 Z1483 21),(R u21 Z1483 21)⟩,⟨(R u112 Z2285 112),Z6164,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3192,Z7398,Z3192,Z3192⟩⟩,⟨⟨Z766,Z4727,Z766,Z766⟩,⟨(R u32 Z1642 32),Z5448,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2433 112),(R Z6422 u41 41),(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3394,Z7540,Z3394,Z3394⟩⟩,⟨⟨(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53),Z4870,(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53)⟩,⟨(R (R Z1918 u97 97) u117 117),Z5655,(R (R Z1918 u97 97) u117 117),(R (R Z1918 u97 97) u117 117)⟩,⟨Z2750,Z6658,Z2750,Z2750⟩,⟨Z3644,(R Z7798 u41 41),Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨Z141,Z3715,Z141,Z141⟩,⟨(R u21 Z1161 21),Z4933,(R u21 Z1161 21),(R u21 Z1161 21)⟩,⟨Z1996,Z5701,Z1996,Z1996⟩,⟨(R (R Z2808 u51 51) u53 53),Z6712,(R (R Z2808 u51 51) u53 53),(R (R Z2808 u51 51) u53 53)⟩⟩,⟨⟨(R u6 Z356 6),Z3874,(R u6 Z356 6),(R u6 Z356 6)⟩,⟨Z1371,Z5138,Z1371,Z1371⟩,⟨Z2208,Z5930,Z2208,Z2208⟩,⟨Z3052,(R Z7121 u41 41),Z3052,Z3052⟩⟩,⟨⟨Z618,Z4355,Z618,Z618⟩,⟨(R u32 Z1531 32),Z5280,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2338,Z6284,Z2338,Z2338⟩,⟨Z3251,Z7442,Z3251,Z3251⟩⟩,⟨⟨(R (R Z907 u17 17) u50 50),Z4767,(R (R Z907 u17 17) u50 50),(R (R Z907 u17 17) u50 50)⟩,⟨(R (R u98 (R Z1759 u97 97) 98) u114 114),Z5524,(R (R u98 (R Z1759 u97 97) 98) u114 114),(R (R u98 (R Z1759 u97 97) 98) u114 114)⟩,⟨(R u112 Z2477 112),Z6516,(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3463,Z7597,Z3463,Z3463⟩⟩⟩,⟨⟨⟨Z187,Z3763,Z187,Z187⟩,⟨(R u32 Z1215 32),Z5011,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2023,Z5743,Z2023,Z2023⟩,⟨Z2841,Z6789,Z2841,Z2841⟩⟩,⟨⟨(R u74 (R u65 Z440 65) 74),Z3987,(R u74 (R u65 Z440 65) 74),(R u74 (R u65 Z440 65) 74)⟩,⟨Z1409,Z5168,Z1409,Z1409⟩,⟨Z2230,Z6018,Z2230,Z2230⟩,⟨Z3115,(R Z7153 u41 41),Z3115,Z3115⟩⟩,⟨⟨Z663,Z4535,Z663,Z663⟩,⟨(R u32 Z1573 32),Z5312,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u48 Z2362 48),(R Z6324 u41 41),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3318,Z7474,Z3318,Z3318⟩⟩,⟨⟨Z992,Z4802,Z992,Z992⟩,⟨(R (R Z1813 u67 67) u97 97),Z5548,(R (R Z1813 u67 67) u97 97),(R (R Z1813 u67 67) u97 97)⟩,⟨(R u115 (R u113 Z2613 113) 115),Z6588,(R u115 (R u113 Z2613 113) 115),(R u115 (R u113 Z2613 113) 115)⟩,⟨Z3512,Z7704,Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3818,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨(R (R Z1275 u9 9) u17 17),Z5063,(R (R Z1275 u9 9) u17 17),(R (R Z1275 u9 9) u17 17)⟩,⟨(R u112 Z2064 112),Z5792,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R (R Z2967 u50 50) u57 57),Z6852,(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩⟩,⟨⟨(R u74 (R Z507 u66 66) 74),Z4131,(R u74 (R Z507 u66 66) 74),(R u74 (R Z507 u66 66) 74)⟩,⟨(R u96 Z1452 96),Z5216,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u48 Z2249 48),Z6136,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3165,(R Z7325 u41 41),Z3165,Z3165⟩⟩,⟨⟨Z737,Z4663,Z737,Z737⟩,⟨(R u96 Z1606 96),Z5381,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2405 48),Z6366,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3351,Z7513,Z3351,Z3351⟩⟩,⟨⟨Z1031,Z4839,Z1031,Z1031⟩,⟨(R u98 Z1860 98),Z5581,(R u98 Z1860 98),(R u98 Z1860 98)⟩,⟨(R u115 Z2660 115),Z6628,(R u115 Z2660 115),(R u115 Z2660 115)⟩,⟨Z3564,Z7775,Z3564,Z3564⟩⟩⟩,⟨⟨⟨Z328,Z3854,Z328,Z328⟩,⟨(R Z1330 u10 10),Z5094,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨(R (R (R Z2158 u10 10) u34 34) u41 41),Z5852,(R (R (R Z2158 u10 10) u34 34) u41 41),(R (R (R Z2158 u10 10) u34 34) u41 41)⟩,⟨Z3009,(R Z7075 u41 41),Z3009,Z3009⟩⟩,⟨⟨Z554,Z4235,Z554,Z554⟩,⟨Z1499,Z5255,Z1499,Z1499⟩,⟨Z2305,Z6242,Z2305,Z2305⟩,⟨Z3207,Z7409,Z3207,Z3207⟩⟩,⟨⟨Z772,Z4736,Z772,Z772⟩,⟨(R u96 Z1646 96),Z5459,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2437 112),Z6432,(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3427,Z7544,Z3427,Z3427⟩⟩,⟨⟨(R u21 Z1102 21),Z4897,(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨Z1924,Z5660,Z1924,Z1924⟩,⟨(R (R Z2757 u50 50) u53 53),Z6668,(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩,⟨Z3651,(R Z7802 u41 41),Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨Z155,Z3724,Z155,Z155⟩,⟨Z1180,Z4957,Z1180,Z1180⟩,⟨Z2004,Z5707,Z2004,Z2004⟩,⟨(R u115 Z2818 115),Z6739,(R u115 Z2818 115),(R u115 Z2818 115)⟩⟩,⟨⟨Z372,Z3878,Z372,Z372⟩,⟨Z1380,Z5142,Z1380,Z1380⟩,⟨Z2214,Z5960,Z2214,Z2214⟩,⟨Z3077,Z7125,Z3077,Z3077⟩⟩,⟨⟨Z634,Z4375,Z634,Z634⟩,⟨(R u32 Z1535 32),Z5291,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2342,Z6292,Z2342,Z2342⟩,⟨Z3261,Z7456,Z3261,Z3261⟩⟩,⟨⟨(R (R (R Z933 u66 66) u81 81) u114 114),Z4774,(R (R (R Z933 u66 66) u81 81) u114 114),(R (R (R Z933 u66 66) u81 81) u114 114)⟩,⟨(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114),Z5531,(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114)⟩,⟨(R u112 Z2481 112),Z6528,(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3488,(R Z7605 u41 41),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z3769,(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,⟨(R u32 Z1221 32),Z5046,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2027,Z5747,Z2027,Z2027⟩,⟨Z2867,Z6797,Z2867,Z2867⟩⟩,⟨⟨(R u65 Z447 65),Z4015,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u32 Z1419 32),Z5184,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2234,Z6026,Z2234,Z2234⟩,⟨(R (R Z3130 u53 53) u57 57),(R Z7157 u41 41),(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩⟩,⟨⟨Z667,Z4575,Z667,Z667⟩,⟨(R u32 Z1578 32),Z5334,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2377 112),Z6332,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3322,Z7482,Z3322,Z3322⟩⟩,⟨⟨Z1005,Z4807,Z1005,Z1005⟩,⟨Z1843,Z5561,Z1843,Z1843⟩,⟨(R u115 (R u113 Z2617 113) 115),Z6598,(R u115 (R u113 Z2617 113) 115),(R u115 (R u113 Z2617 113) 115)⟩,⟨Z3521,(R Z7713 u41 41),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u6 (R Z268 u5 5) 6),Z3824,(R u6 (R Z268 u5 5) 6),(R u6 (R Z268 u5 5) 6)⟩,⟨Z1281,Z5067,Z1281,Z1281⟩,⟨(R u112 Z2071 112),Z5813,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z2984,(R Z6864 u41 41),Z2984,Z2984⟩⟩,⟨⟨Z512,Z4155,Z512,Z512⟩,⟨Z1466,Z5225,Z1466,Z1466⟩,⟨(R u48 Z2260 48),(R Z6144 u41 41),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3179,Z7366,Z3179,Z3179⟩⟩,⟨⟨Z741,Z4687,Z741,Z741⟩,⟨(R u32 Z1628 32),Z5417,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u48 Z2409 48),Z6380,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3378,Z7517,Z3378,Z3378⟩⟩,⟨⟨Z1038,Z4850,Z1038,Z1038⟩,⟨Z1873,Z5586,Z1873,Z1873⟩,⟨Z2671,(R Z6638 u41 41),Z2671,Z2671⟩,⟨Z3613,(R Z7779 u41 41),Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z336,Z3859,Z336,Z336⟩,⟨(R u74 Z1339 74),Z5104,(R u74 Z1339 74),(R u74 Z1339 74)⟩,⟨(R u74 Z2166 74),Z5862,(R u74 Z2166 74),(R u74 Z2166 74)⟩,⟨(R (R Z3025 u51 51) u57 57),Z7084,(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨(R Z562 u67 67),Z4251,(R Z562 u67 67),(R Z562 u67 67)⟩,⟨Z1508,Z5260,Z1508,Z1508⟩,⟨(R Z2316 u41 41),Z6258,(R Z2316 u41 41),(R Z2316 u41 41)⟩,⟨Z3222,(R Z7416 u41 41),Z3222,Z3222⟩⟩,⟨⟨Z777,Z4742,Z777,Z777⟩,⟨(R u96 Z1650 96),Z5473,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u48 Z2458 48),Z6442,(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3434,(R Z7549 u41 41),Z3434,Z3434⟩⟩,⟨⟨Z1139,Z4904,Z1139,Z1139⟩,⟨(R u98 Z1955 98),Z5669,(R u98 Z1955 98),(R u98 Z1955 98)⟩,⟨Z2776,Z6680,Z2776,Z2776⟩,⟨Z3658,(R Z7822 u41 41),Z3658,Z3658⟩⟩⟩⟩,⟨⟨⟨⟨Z159,Z3739,Z159,Z159⟩,⟨Z1194,Z4996,Z1194,Z1194⟩,⟨Z2014,Z5723,Z2014,Z2014⟩,⟨Z2822,Z6745,Z2822,Z2822⟩⟩,⟨⟨Z398,Z3882,Z398,Z398⟩,⟨Z1389,Z5146,Z1389,Z1389⟩,⟨Z2219,Z5978,Z2219,Z2219⟩,⟨Z3094,Z7139,Z3094,Z3094⟩⟩,⟨⟨Z646,Z4399,Z646,Z646⟩,⟨(R u96 Z1549 96),Z5302,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2346,Z6306,Z2346,Z2346⟩,⟨(R u48 (R u32 Z3280 32) 48),Z7460,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z4779,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨(R Z1787 u3 3),Z5537,(R Z1787 u3 3),(R Z1787 u3 3)⟩,⟨(R u112 Z2485 112),(R Z6573 u41 41),(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3496,(R Z7614 u41 41),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3794,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u96 Z1236 96),Z5055,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u48 Z2039 48),Z5751,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2888,Z6807,Z2888,Z2888⟩⟩,⟨⟨(R u74 Z488 74),Z4031,(R u74 Z488 74),(R u74 Z488 74)⟩,⟨(R u32 Z1430 32),Z5191,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2238,Z6112,Z2238,Z2238⟩,⟨(R (R Z3152 u117 117) u121 121),(R Z7300 u41 41),(R (R Z3152 u117 117) u121 121),(R (R Z3152 u117 117) u121 121)⟩⟩,⟨⟨(R u6 Z679 6),Z4619,(R u6 Z679 6),(R u6 Z679 6)⟩,⟨(R u32 Z1582 32),Z5352,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2387 112),Z6340,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3327,Z7492,Z3327,Z3327⟩⟩,⟨⟨Z1017,Z4815,Z1017,Z1017⟩,⟨(R u98 Z1847 98),Z5565,(R u98 Z1847 98),(R u98 Z1847 98)⟩,⟨Z2646,Z6606,Z2646,Z2646⟩,⟨Z3536,(R Z7717 u41 41),Z3536,Z3536⟩⟩⟩,⟨⟨⟨Z308,Z3828,Z308,Z308⟩,⟨(R (R Z1305 u81 81) u121 121),Z5071,(R (R Z1305 u81 81) u121 121),(R (R Z1305 u81 81) u121 121)⟩,⟨Z2110,Z5825,Z2110,Z2110⟩,⟨(R (R Z2993 u114 114) u121 121),Z7057,(R (R Z2993 u114 114) u121 121),(R (R Z2993 u114 114) u121 121)⟩⟩,⟨⟨Z531,Z4179,Z531,Z531⟩,⟨(R u21 Z1477 21),Z5231,(R u21 Z1477 21),(R u21 Z1477 21)⟩,⟨(R u112 Z2274 112),Z6154,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3184,(R Z7379 u41 41),Z3184,Z3184⟩⟩,⟨⟨Z748,Z4711,Z748,Z748⟩,⟨(R u32 Z1633 32),Z5426,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u112 Z2429 112),Z6414,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3388,(R Z7532 u41 41),Z3388,Z3388⟩⟩,⟨⟨(R u21 Z1044 21),Z4859,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨Z1899,Z5624,Z1899,Z1899⟩,⟨(R Z2680 u114 114),(R Z6648 u41 41),(R Z2680 u114 114),(R Z2680 u114 114)⟩,⟨Z3617,Z7791,Z3617,Z3617⟩⟩⟩,⟨⟨⟨Z346,Z3863,Z346,Z346⟩,⟨(R u74 Z1347 74),Z5111,(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨(R u98 (R u74 Z2171 74) 98),Z5866,(R u98 (R u74 Z2171 74) 98),(R u98 (R u74 Z2171 74) 98)⟩,⟨(R u115 Z3033 115),Z7090,(R u115 Z3033 115),(R u115 Z3033 115)⟩⟩,⟨⟨(R Z588 u10 10),Z4303,(R Z588 u10 10),(R Z588 u10 10)⟩,⟨Z1515,Z5264,Z1515,Z1515⟩,⟨Z2327,(R Z6266 u41 41),Z2327,Z2327⟩,⟨Z3228,Z7420,Z3228,Z3228⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4751,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u96 Z1654 96),Z5480,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u48 Z2466 48),Z6498,(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3445,Z7557,Z3445,Z3445⟩⟩,⟨⟨(R (R Z1145 u70 70) u85 85),Z4912,(R (R Z1145 u70 70) u85 85),(R (R Z1145 u70 70) u85 85)⟩,⟨(R u98 Z1967 98),Z5684,(R u98 Z1967 98),(R u98 Z1967 98)⟩,⟨(R (R Z2783 u114 114) u117 117),Z6692,(R (R Z2783 u114 114) u117 117),(R (R Z2783 u114 114) u117 117)⟩,⟨Z3666,(R Z7827 u41 41),Z3666,Z3666⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34051 ok34051)
