import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1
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
private def s21074 : Store4 := (node (node (node (node (node (node (lf 1138821) (lf 891789696731217932) (lf 1138821) (lf 1138821)) (node (lf 16711622839) (lf 1108019656671526950) (lf 16711622839) (lf 16711622839)) (lf 1990819) (lf 810737553593761820)) (node (node (lf 1220629) (lf 7453286324582622838798) (lf 1220629) (lf 1220629)) (lf 1564849) (lf 16443662547) (lf 1144016570873266234)) (node (node (lf 2953117733) (lf 945840589646364698) (lf 2953117733) (lf 2953117733)) (lf 13758980293) (lf 69277555056698) (lf 84664945745946)) (node (node (lf 11879702701) (lf 1071964470836232228) (lf 11879702701) (lf 11879702701)) (lf 65426781003847) (lf 3506497) (lf 130849265975304))) (node (node (node (lf 4899086345) (lf 1125976880844161036) (lf 4899086345) (lf 4899086345)) (node (lf 94905178124558541550665754) (lf 9002956961756329164850) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 136905372803273) (lf 918823944785068062)) (node (node (lf 12215107736) (lf 9076870019049658892302) (lf 12215107736) (lf 12215107736)) (lf 117111747289221) (lf 68177573347380) (lf 1135024764781297750)) (node (node (lf 89464347826477860678582280) (lf 7305712378589747757082) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 113813078204559) (lf 2072701) (lf 134148203528225)) (node (node (lf 1089973376486105250) (lf 1044950569250865188) (lf 1089973376486105250) (lf 1089973376486105250)) (lf 1794139) (lf 3408225) (lf 909824986230177800))) (node (node (node (lf 24191134990349) (lf 9002920912068589207564) (lf 24191134990349) (lf 24191134990349)) (node (lf 8389107771) (lf 9224480033421971603530) (lf 8389107771) (lf 8389107771)) (lf 8322416716) (lf 981879287706239020)) (node (node (lf 102814874558603) (lf 1071938082556903444) (lf 102814874558603) (lf 102814874558603)) (lf 1646665) (lf 66528440148023) (lf 6862963501421172195358)) (node (node (lf 368677) (lf 9224263834251578359834) (lf 368677) (lf 368677)) (lf 49483795300435) (lf 1056895) (lf 882783596853706760)) (node (node (lf 134702859460787) (lf 1107983372787269670) (lf 134702859460787) (lf 134702859460787)) (lf 120410684874907) (lf 3416479) (lf 1044950569250865160))) (node (node (node (lf 113811198713999) (lf 1044913185855143950) (lf 113811198713999) (lf 113811198713999)) (lf 4228341791) (lf 1144046262788374734) (lf 954862087988478004)) (node (node (lf 12684861589) (lf 9002812830075578630164) (lf 12684861589) (lf 12684861589)) (lf 50033081294923) (lf 66528440295481) (lf 8855392013067104190508)) (node (node (lf 4228243471) (lf 130849265991716) (lf 4228243471) (lf 4228243471)) (lf 12544182333624451366932) (lf 3490077) (lf 882790193923571720)) (node (node (lf 12416639155) (lf 1126008766681628710) (lf 12416639155) (lf 12416639155)) (lf 6376087631) (lf 981874338628845584) (lf 7231790286609372577804)))) (node (node (node (node (lf 106663500660868) (lf 1071933684510392332) (lf 106663500660868) (lf 106663500660868)) (node (lf 16711622825) (lf 7748515314347014651954) (lf 16711622825) (lf 16711622825)) (lf 16443547845) (lf 918823944650850332)) (node (node (lf 46732801187861) (lf 8560172033800502018062) (lf 46732801187861) (lf 46732801187861)) (lf 104466222612656) (lf 16577880243) (lf 981896879892283468)) (node (node (lf 3154452519) (lf 1125984577425539098) (lf 3154452519) (lf 3154452519)) (lf 1695823) (lf 140204713140459) (lf 97865192325156)) (node (node (lf 11879686289) (lf 945864778902454308) (lf 11879686289) (lf 11879686289)) (lf 14430134471) (lf 3424585) (lf 97859890626568))) (node (node (node (lf 40134926016521) (lf 9002812825677532119052) (lf 40134926016521) (lf 40134926016521)) (node (lf 105015911276699) (lf 8781541999571487998020) (lf 105015911276699) (lf 105015911276699)) (lf 1117024664621449384) (lf 810740302842593320)) (node (node (lf 10330573028833030774804) (lf 693635709025861652) (lf 10330573028833030774804) (lf 10330573028833030774804)) (lf 8412670170696942895236) (lf 136905641074869) (lf 1144034163059310682)) (node (node (lf 15570763945) (lf 9002812833374113513498) (lf 15570763945) (lf 15570763945)) (lf 113813011087502) (lf 16980599029) (lf 666609712007053320)) (node (node (lf 33538661834789) (lf 1071984262045827108) (lf 33538661834789) (lf 33538661834789)) (lf 50033349713947) (lf 3539297) (lf 945863679390810120))) (node (node (node (lf 112711552868493) (lf 666610812726706190) (lf 112711552868493) (lf 112711552868493)) (lf 8389107741) (lf 1957999) (lf 1144008874291871788)) (node (node (lf 981886983818403978) (lf 882786895388786708) (lf 981886983818403978) (lf 981886983818403978)) (lf 44535120437257) (lf 65978684325942) (lf 8855211866882985787432)) (node (node (lf 103365905588364) (lf 9224317877447106904090) (lf 103365905588364) (lf 103365905588364)) (lf 8929206034056162730178) (lf 3449251) (lf 1125977980355592200)) (node (node (lf 846777897163571348) (lf 945863679390810150) (lf 846777897163571348) (lf 846777897163571348)) (lf 1794261) (lf 3539325) (lf 639588115316588556))) (node (node (node (lf 927837190414786698) (lf 1125977980355772430) (lf 927837190414786698) (lf 927837190414786698)) (lf 12819325111) (lf 1144045712696787118) (lf 1135006073083625524)) (node (node (lf 10551960982613844549658) (lf 9224254823753788719124) (lf 10551960982613844549658) (lf 10551960982613844549658)) (lf 8634058124478226456770) (lf 136905775554793) (lf 9372026947921477763116)) (node (node (lf 131404458745999) (lf 882803388063301668) (lf 131404458745999) (lf 131404458745999)) (lf 16443416787) (lf 3522857) (lf 1044919782924828680)) (node (node (lf 1107989974287311026) (lf 1098989367538040870) (lf 1107989974287311026) (lf 1107989974287311026)) (lf 6375989279) (lf 774708756306296856) (lf 693631310845132812)))) (node (node (node (node (lf 107762072780933) (lf 882782497342275596) (lf 107762072780933) (lf 107762072780933)) (node (lf 4094124059) (lf 9224254840246463135794) (lf 4094124059) (lf 4094124059)) (lf 62129453998121) (lf 981874339434151964)) (node (node (lf 99516339626117) (lf 9224254820455253835790) (lf 99516339626117) (lf 99516339626117)) (lf 1728707) (lf 2007157) (lf 1144026466477916236)) (node (node (lf 1384489) (lf 909811792090546202) (lf 1384489) (lf 1384489)) (lf 61028197556295) (lf 140204578791611) (lf 108860308766756)) (node (node (lf 1466419) (lf 1107994367903711268) (lf 1466419) (lf 1466419)) (lf 5973401685) (lf 3375445) (lf 115454224154632))) (node (node (node (lf 13624254603) (lf 8781532961585907662860) (lf 13624254603) (lf 13624254603)) (node (lf 1126004373065261234) (lf 9224317900536851087428) (lf 1126004373065261234) (lf 1126004373065261234)) (lf 16846282987) (lf 783720904101576748)) (node (node (lf 1269787) (lf 7453178241490100633620) (lf 1269787) (lf 1269787)) (lf 5839069255) (lf 9298276040563618513108) (lf 6862963493724590800912)) (node (node (lf 376876) (lf 7748515301152875118618) (lf 376876) (lf 376876)) (lf 5436465225) (lf 69827243729007) (lf 945832893064773640)) (node (node (lf 64324987412501) (lf 1126034055449444388) (lf 64324987412501) (lf 64324987412501)) (lf 12765696389844702937114) (lf 3482023) (lf 1126007667169984520))) (node (node (node (lf 7527046286980775231620) (lf 8559982882616152113166) (lf 7527046286980775231620) (lf 7527046286980775231620)) (lf 12685058221) (lf 69276749652014) (lf 954858789453594670)) (node (node (lf 10478020867438799962132) (lf 1044916484390043668) (lf 10478020867438799962132) (lf 10478020867438799962132)) (lf 99135754527527676485861384) (lf 140204310192311) (lf 7822230229749414133804)) (node (node (lf 12617883788) (lf 9003083049351756234778) (lf 12617883788) (lf 12617883788)) (lf 1089990970954113218) (lf 3457297) (lf 801722100888010760)) (node (node (lf 1098981675520925844) (lf 1107993268392067110) (lf 1098981675520925844) (lf 1098981675520925844)) (lf 1745101) (lf 734170311808974864) (lf 7453124193896525578252))) (node (node (node (lf 9346855575561) (lf 909805195020779534) (lf 9346855575561) (lf 9346855575561)) (lf 12819292335) (lf 7584161841) (lf 900822190994817082)) (node (node (lf 104464276209806) (lf 9002956945263654748180) (lf 104464276209806) (lf 104464276209806)) (lf 8634058124478159274122) (lf 136905708339384) (lf 9372062981116543303732)) (node (node (lf 3288719401) (lf 1044932977064558628) (lf 3288719401) (lf 3288719401)) (lf 134704470319253) (lf 3424567) (lf 1125984577425457160)) (node (node (lf 8120639543) (lf 1098993765584617510) (lf 8120639543) (lf 8120639543)) (lf 12987084340326780502048) (lf 918823944382414872) (lf 7305604284502109274124)))) (node (node (node (node (lf 319503) (lf 1044912086343532556) (lf 319503) (lf 319503)) (node (lf 3959840795) (lf 8560199075189475590194) (lf 3959840795) (lf 3959840795)) (lf 61579698176040) (lf 774708756708950046)) (node (node (lf 12282224793) (lf 8781559984283183562766) (lf 12282224793) (lf 12282224793)) (lf 5100863557) (lf 68727329169461) (lf 1080980469741125716)) (node (node (lf 26940786647049) (lf 1098962979258679322) (lf 26940786647049) (lf 26940786647049)) (lf 61028197523471) (lf 9372081034555501002938) (lf 108860308766758)) (node (node (lf 3892756531) (lf 1071967769371164708) (lf 3892756531) (lf 3892756531)) (lf 5973385289) (lf 3391835) (lf 135247849373704))) (node (node (node (lf 1155085) (lf 9002902897670079692812) (lf 1155085) (lf 1155085)) (node (lf 1548349) (lf 9224317901636362715206) (lf 1548349) (lf 1548349)) (lf 8389533773) (lf 918828892922937388)) (node (node (lf 50031738740763) (lf 891794094777729044) (lf 50031738740763) (lf 50031738740763)) (lf 963883583378350274) (lf 9298262528114529304756) (lf 9372026932528314974224)) (node (node (lf 3288703013) (lf 7453376403172240179226) (lf 3288703013) (lf 3288703013)) (lf 5436416017) (lf 140204578824383) (lf 1125976880843948040)) (node (node (lf 93091568025198314593337364) (lf 945853783786012710) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 16846119115) (lf 3424633) (lf 1098987168514752520))) (node (node (node (lf 43432789811215) (lf 882783596853886990) (lf 43432789811215) (lf 43432789811215)) (lf 16980091053) (lf 140203907735727) (lf 819754099167117364)) (node (node (lf 10537361557) (lf 1125981278890672148) (lf 10537361557) (lf 10537361557)) (lf 127556839325892) (lf 1144050111280234678) (lf 9371783753541599313964)) (node (node (lf 7449485359) (lf 108856349081636) (lf 7449485359) (lf 7449485359)) (lf 64327135158341) (lf 3375389) (lf 1125981278890524680)) (node (node (lf 65425170161715) (lf 1044943972181000230) (lf 65425170161715) (lf 65425170161715)) (lf 1679517) (lf 810737552788455440) (lf 5682263784414951669772))) (node (node (node (lf 97316511015053) (lf 1098956382188912654) (lf 97316511015053) (lf 97316511015053)) (lf 17114325151) (lf 16175186096) (lf 981886984287633466)) (node (node (lf 270353) (lf 801725399423025178) (lf 270353) (lf 270353)) (lf 42336231399437) (lf 69827377979451) (lf 76968230133772)) (node (node (lf 3288702993) (lf 891820483057057828) (lf 3288702993) (lf 3288702993)) (lf 134704470204565) (lf 3375425) (lf 108856349065224)) (node (node (lf 8120639513) (lf 1108013059601661990) (lf 8120639513) (lf 8120639513)) (lf 1990891) (lf 734173611149213724) (lf 9224065668171392303116))))) (node (node (node (node (node (lf 1335429) (lf 909804095509135372) (lf 1335429) (lf 1335429)) (node (lf 12416622761) (lf 1126034055449444390) (lf 12416622761) (lf 12416622761)) (lf 1089999767986520226) (lf 819744752848519196)) (node (node (lf 29139004497941) (lf 8781451897892126474254) (lf 29139004497941) (lf 29139004497941)) (lf 1548473) (lf 16443662515) (lf 954873083104755784)) (node (node (lf 3489988645) (lf 1044919782924910618) (lf 3489988645) (lf 3489988645)) (lf 112713566560397) (lf 68177976049722) (lf 2550431777)) (node (node (lf 11879702673) (lf 1098986069003108388) (lf 11879702673) (lf 11879702673)) (lf 12617996333166656897094) (lf 3522881) (lf 134148203511816))) (node (node (node (lf 4899151881) (lf 7231925394598193938444) (lf 4899151881) (lf 4899151881)) (node (lf 103916399648923) (lf 9224317890641246437426) (lf 103916399648923) (lf 103916399648923)) (lf 136905372803241) (lf 981874339568369694)) (node (node (lf 14362591384) (lf 9224443971639603740686) (lf 14362591384) (lf 14362591384)) (lf 8412670172896167502018) (lf 139104664576213) (lf 1080983768276009050)) (node (node (lf 89464347826477860678565896) (lf 7453286331179692605466) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 131405532717199) (lf 8389615733) (lf 891810587452260385)) (node (node (lf 1089973376620322978) (lf 1071972167417741348) (lf 1089973376620322978) (lf 1089973376620322978)) (lf 52232909905995) (lf 3440993) (lf 1098976173398310920))) (node (node (node (lf 41784394776589) (lf 9224281840953506480140) (lf 41784394776589) (lf 41784394776589)) (node (lf 8389107765) (lf 8781695129655400267858) (lf 8389107765) (lf 8389107765)) (lf 8322416684) (lf 1080958479508570156)) (node (node (lf 120409073901723) (lf 1098959680723779604) (lf 120409073901723) (lf 120409073901723)) (lf 48933166964805) (lf 69826975031351) (lf 7822194193255813709854)) (node (node (lf 499757) (lf 9002920919765170602010) (lf 499757) (lf 499757)) (lf 5772050515) (lf 1056893) (lf 891790796242665480)) (node (node (lf 134702322573461) (lf 1125997771565187110) (lf 134702322573461) (lf 134702322573461)) (lf 138003407855771) (lf 3441021) (lf 1126015363751493640))) (node (node (node (lf 113811198828687) (lf 1071934784022020110) (lf 113811198828687) (lf 113811198828687)) (lf 8523341883) (lf 1144046262788374702) (lf 981883685752750132)) (node (node (lf 846763051944411276) (lf 9224173758960495902740) (lf 846763051944411276) (lf 846763051944411276)) (lf 5235114059) (lf 113643749955258445950812216) (lf 9150539918246993887276)) (node (node (lf 7449600047) (lf 134148203528228) (lf 7449600047) (lf 7449600047)) (lf 12544308436063486623764) (lf 3522845) (lf 891797393312530440)) (node (node (lf 16577405111) (lf 945866977925742630) (lf 16577405111) (lf 16577405111)) (lf 6376087583) (lf 1134996725959720976) (lf 7453151215494289850380)))) (node (node (node (node (lf 10000375941) (lf 1098955282677268492) (lf 10000375941) (lf 10000375941)) (node (lf 16711622809) (lf 8781532982476628590642) (lf 16711622809) (lf 16711622809)) (lf 134155989721284) (lf 927831143905607708)) (node (node (lf 46182978224149) (lf 8781532962685419290638) (lf 46182978224149) (lf 46182978224149)) (lf 1614019) (lf 16846315731) (lf 1080976071694614604)) (node (node (lf 3691323431) (lf 801725399423041562) (lf 3691323431) (lf 3691323431)) (lf 44535523139655) (lf 139105067163835) (lf 107756703219745)) (node (node (lf 16174686381) (lf 1044943972181000228) (lf 16174686381) (lf 16174686381)) (lf 16577650899) (lf 3457353) (lf 107756703236104))) (node (node (node (lf 40134926082057) (lf 9224173754562449391628) (lf 40134926082057) (lf 40134926082057)) (node (lf 138001528610971) (lf 7748542345840383574084) (lf 138001528610971) (lf 138001528610971)) (lf 1080992018976014504) (lf 837761900606865448)) (node (node (lf 10330573028833030774792) (lf 6567734525950431543316) (lf 10330573028833030774792) (lf 10330573028833030774792)) (lf 8412670172895966150788) (lf 139104664461525) (lf 1135039058432458864)) (node (node (lf 3959808045) (lf 9224173762259030786074) (lf 3959808045) (lf 3959808045)) (lf 130855776895118) (lf 16980549821) (lf 693631310173929480)) (node (node (lf 33538661834773) (lf 1108013059601661988) (lf 33538661834773) (lf 33538661834773)) (lf 67626072694811) (lf 3375473) (lf 1071964470836232200))) (node (node (node (lf 112710479093893) (lf 693632410356760590) (lf 112710479093893) (lf 112710479093893)) (lf 12685107381) (lf 69826572574799) (lf 810743601377476654)) (node (node (lf 981886983952621706) (lf 891794094777745428) (lf 981886983952621706) (lf 981886983952621706)) (lf 48933166948361) (lf 69277219209270) (lf 7379535391378320605224)) (node (node (lf 12617908397) (lf 8781695098869074690074) (lf 12617908397) (lf 12617908397)) (lf 981902380739748034) (lf 3482023) (lf 693635708220506120)) (node (node (lf 1098981675520925874) (lf 1044942872669356070) (lf 1098981675520925874) (lf 1098981675520925874)) (lf 1794253) (lf 3359103) (lf 639588115450806284))) (node (node (node (lf 927837191354318991) (lf 801718802353274894) (lf 927837191354318991) (lf 927837191354318991)) (lf 12819325103) (lf 1974385) (lf 837769597188259894)) (node (node (lf 86441664369572614550798350) (lf 7748542319452104507412) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (lf 8043708269824413548682) (lf 136905775456441) (lf 9298276000423524368428)) (node (node (lf 104465417232526) (lf 891810587452260388) (lf 104465417232526) (lf 104465417232526)) (lf 14295916693) (lf 3359023) (lf 1071941381091704840)) (node (node (lf 1515577) (lf 1126010965704917030) (lf 1515577) (lf 1515577)) (lf 8523603999) (lf 810737553325326360) (lf 693631310979350540)))) (node (node (node (node (lf 122889) (lf 891789696731234316) (lf 122889) (lf 122889)) (node (lf 8254890043) (lf 7453376416366379712562) (lf 8254890043) (lf 8254890043)) (lf 66527500509225) (lf 1080953531236483100)) (node (node (lf 810733705035423876) (lf 8560181040999756775438) (lf 810733705035423876) (lf 810733705035423876)) (lf 1613893) (lf 68727597867093) (lf 981897979403911246)) (node (node (lf 22542605918217) (lf 945840589646381082) (lf 22542605918217) (lf 22542605918217)) (lf 43435743043599) (lf 140204578660539) (lf 97859890626593)) (node (node (lf 32439284441139) (lf 1126008766681628708) (lf 32439284441139) (lf 32439284441139)) (lf 5973401673) (lf 3391829) (lf 127550328455176))) (node (node (node (lf 10403045515) (lf 9002893890470824935436) (lf 10403045515) (lf 10403045515)) (node (lf 1126004373065261210) (lf 9224471022924181962820) (lf 1126004373065261210) (lf 1126004373065261210)) (lf 16040943819) (lf 810742501865848876)) (node (node (lf 32437673631771) (lf 9002704743684521541652) (lf 32437673631771) (lf 32437673631771)) (lf 5839118407) (lf 9298276040563618513076) (lf 7527046280379342618640)) (node (node (lf 475180) (lf 8560172040397571784730) (lf 475180) (lf 475180)) (lf 7583965263) (lf 69826975227967) (lf 1044912086343319560)) (node (node (lf 31339638464533) (lf 882803388063301670) (lf 31339638464533) (lf 31339638464533)) (lf 14698569931) (lf 3506545) (lf 909835981346619400))) (node (node (node (lf 1171471) (lf 9224065669270903930894) (lf 1171471) (lf 1171471)) (lf 12685058205) (lf 61580100878382) (lf 981880387217866798)) (node (node (lf 10478020867438799962124) (lf 1071938082556919828) (lf 10478020867438799962124) (lf 10478020867438799962124)) (lf 128106595147973) (lf 1144050661371822294) (lf 9150395803058917769260)) (node (node (lf 1433647) (lf 9224470999834437779482) (lf 1433647) (lf 1433647)) (lf 1744981) (lf 3490065) (lf 945837291111350280)) (node (node (lf 1499191) (lf 1126007667169984550) (lf 1499191) (lf 1499191)) (lf 2072789) (lf 734172510832263184) (lf 8559928838321111941132))) (node (node (node (lf 82209907429036952849072140) (lf 945833992576614414) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 12819292319) (lf 111225898279995991730552880) (lf 918836589504331834)) (node (node (lf 270367) (lf 8781695095570539806740) (lf 270367) (lf 270367)) (lf 1679437) (lf 136905574121656) (lf 2416189448)) (node (node (lf 3288719377) (lf 1071954575231434788) (lf 3288719377) (lf 3288719377)) (lf 16443416773) (lf 3359035) (lf 2550431752)) (node (node (lf 3825639465) (lf 1126015363751493670) (lf 3825639465) (lf 3825639465)) (lf 1925349) (lf 954852741401444376) (lf 7453178237092054122508)))) (node (node (node (node (lf 581647) (lf 1071933684510408716) (lf 581647) (lf 581647)) (node (lf 8254873651) (lf 9002920932959310135346) (lf 8254873651) (lf 8254873651)) (lf 65977744687144) (lf 810737553727979550)) (node (node (lf 14429708441) (lf 9076707889463073259534) (lf 14429708441) (lf 14429708441)) (lf 5637734469) (lf 68177774944340) (lf 1117009266760155220)) (node (node (lf 57727649128485) (lf 1107970178647638042) (lf 57727649128485) (lf 57727649128485)) (lf 100949364644900102929465358) (lf 9372081034554964132026) (lf 115454224154657)) (node (node (lf 102816619602099) (lf 1098989367538040868) (lf 102816619602099) (lf 102816619602099)) (lf 8120901717) (lf 3440987) (lf 137447141064712))) (node (node (node (lf 24740957921293) (lf 9076689873965052117004) (lf 24740957921293) (lf 24740957921293)) (node (lf 4094124085) (lf 9224444002425929318470) (lf 4094124085) (lf 4094124085)) (lf 8389533741) (lf 927836092177694764)) (node (node (lf 49480036745243) (lf 909808493555646484) (lf 49480036745243) (lf 49480036745243)) (lf 113263121064130) (lf 9298276040562678857908) (lf 6198808653873847435288)) (node (node (lf 401453) (lf 7748524308352129875994) (lf 401453) (lf 401453)) (lf 7583965201) (lf 140204511772862) (lf 666610811518697480)) (node (node (lf 101716973740181) (lf 1044932977064558630) (lf 101716973740181) (lf 101716973740181)) (lf 14698504347) (lf 3449251) (lf 1107994367903711240))) (node (node (node (lf 43433863553039) (lf 891790796242845710) (lf 43433863553039) (lf 43433863553039)) (lf 1564735) (lf 132507191861423) (lf 837768497676632116)) (node (node (lf 10537361549) (lf 7231925398996240449556) (lf 10537361549) (lf 10537361549)) (lf 15570903238) (lf 2039929) (lf 8043699245025388494892)) (node (node (lf 4228243495) (lf 111055640772644) (lf 4228243495) (lf 4228243495)) (lf 46734814781461) (lf 3391773) (lf 84664811470856)) (node (node (lf 65424633258023) (lf 1071965570347876390) (lf 65424633258023) (lf 65424633258023)) (lf 2072733) (lf 837759150552727568) (lf 666609713080860684))) (node (node (node (lf 9731948684) (lf 1107963581577871374) (lf 9731948684) (lf 9731948684)) (lf 96718788214909369626001440) (lf 16175136944) (lf 1080966176089964602)) (node (node (lf 1466531) (lf 882790193923653658) (lf 1466531) (lf 1466531)) (lf 5167996941) (lf 68727731871803) (lf 81366276644884)) (node (node (lf 7583703085) (lf 909834881834975268) (lf 7583703085) (lf 7583703085)) (lf 1761367) (lf 3408193) (lf 111055640756232)) (node (node (lf 12416639157) (lf 1126027458379579430) (lf 12416639157) (lf 12416639157)) (lf 1925315) (lf 756694358065217564) (lf 76968364376076))))) (node (node (node (node (node (lf 1335435) (lf 945832893064970252) (lf 1335435) (lf 1335435)) (node (lf 12416622745) (lf 1126035154961088550) (lf 12416622745) (lf 12416622745)) (lf 16443580645) (lf 837759151358033948)) (node (node (lf 46731190542357) (lf 7305793436785970806798) (lf 46731190542357) (lf 46731190542357)) (lf 1548465) (lf 16846348531) (lf 981894680869027912)) (node (node (lf 3490021413) (lf 1071941381091786778) (lf 3490021413) (lf 3490021413)) (lf 13758980237) (lf 69277487677498) (lf 8657354788)) (node (node (lf 16174686383) (lf 1126007667169984548) (lf 16174686383) (lf 16174686383)) (lf 12618104422856315822162) (lf 3547567) (lf 135247849357320))) (node (node (node (lf 4899282953) (lf 7305712370893166362636) (lf 4899282953) (lf 4899282953)) (node (lf 138001394393267) (lf 9224471013028577312818) (lf 138001394393267) (lf 138001394393267)) (lf 132506789159081) (lf 1134996726899245086)) (node (node (lf 14362787992) (lf 9224480000436622770190) (lf 14362787992) (lf 14362787992)) (lf 7822338331541218279556) (lf 139104933028021) (lf 1117012565295038554)) (node (node (lf 12349472937) (lf 7748434236359582302234) (lf 12349472937) (lf 12349472937)) (lf 131405532684431) (lf 8389566525) (lf 891820483057057825)) (node (node (lf 1482805) (lf 1098993765584617508) (lf 1482805) (lf 1482805)) (lf 67626341195859) (lf 3473761) (lf 1125997771565187080))) (node (node (node (lf 41784394874893) (lf 9224317869750525509644) (lf 41784394874893) (lf 41784394874893)) (node (lf 4094009373) (lf 9003083080138081812562) (lf 4094009373) (lf 4094009373)) (lf 7516815404) (lf 1116987276527599660)) (node (node (lf 837756402579759242) (lf 1125981278890655764) (lf 837756402579759242) (lf 837756402579759242)) (lf 57729259987013) (lf 69277286588502) (lf 7527046293573482151976)) (node (node (lf 368653) (lf 9224281848650087874586) (lf 368653) (lf 368653)) (lf 6040485971) (lf 1056889) (lf 909805195020582920)) (node (node (lf 134702591025301) (lf 891820483057057830) (lf 134702591025301) (lf 134702591025301)) (lf 138003407790235) (lf 3473789) (lf 1071984262045827080))) (node (node (node (lf 783713206245908618) (lf 1098956382188896270) (lf 783713206245908618) (lf 783713206245908618)) (lf 4228309039) (lf 1080995317913600174) (lf 1080962877555081268)) (node (node (lf 1302559) (lf 7453367392674450538516) (lf 1302559) (lf 1302559)) (lf 6040420427) (lf 113643749955258445145505848) (lf 9298113870836938735660)) (node (node (lf 7449468943) (lf 135247849373732) (lf 7449468943) (lf 7449468943)) (lf 12544308436063486509076) (lf 3359007) (lf 909811792090447880)) (node (node (lf 12819292339) (lf 1044946171204288550) (lf 12819292339) (lf 12819292339)) (lf 6376054863) (lf 734172511369134104) (lf 9002677717688710758412)))) (node (node (node (node (lf 13221601413) (lf 1125976880844144652) (lf 13221601413) (lf 13221601413)) (node (lf 1531963) (lf 9002893911361545863218) (lf 1531963) (lf 1531963)) (lf 1908841) (lf 954852741669879836)) (node (node (lf 99516339658901) (lf 9002893891570336563214) (lf 99516339658901) (lf 99516339658901)) (lf 1630403) (lf 16846315699) (lf 1117004868713644108)) (node (node (lf 3691372583) (lf 882790193923670042) (lf 3691372583) (lf 3691372583)) (lf 61028331806795) (lf 140204578857179) (lf 107760797122596)) (node (node (lf 16174686377) (lf 1071965570347876388) (lf 16174686377) (lf 16174686377)) (lf 16577650887) (lf 3359055) (lf 108856349081608))) (node (node (node (lf 9597722763) (lf 7453367388276404027404) (lf 9597722763) (lf 9597722763)) (node (lf 138001260109979) (lf 9002920942854914785348) (lf 138001260109979) (lf 138001260109979)) (lf 1117020815994978472) (lf 954855490918711336)) (node (node (lf 84628054252200188107194376) (lf 7231817312605183361044) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 1630279) (lf 139104664461493) (lf 1135043456478969976)) (node (node (lf 3892690988) (lf 7305793443383040573466) (lf 3892690988) (lf 3892690988)) (lf 1071970524325265550) (lf 139105000128700) (lf 76968229961736)) (node (node (lf 29140480991253) (lf 1099009158747635748) (lf 29140480991253) (lf 29140480991253)) (lf 67626072629275) (lf 3408241) (lf 1098986069003108360))) (node (node (node (lf 6346382602072256233604) (lf 693632410490978318) (lf 6346382602072256233604) (lf 6346382602072256233604)) (lf 12685107373) (lf 69826572574767) (lf 918829992434565166)) (node (node (lf 1286173) (lf 909808493555662868) (lf 1286173) (lf 1286173)) (lf 57729259970569) (lf 140204444672215) (lf 8043618178033072422952)) (node (node (lf 11812577420) (lf 9003056027753991962650) (lf 11812577420) (lf 11812577420)) (lf 1089988771796639938) (lf 3547567) (lf 81366276538376)) (node (node (lf 1098979476296319124) (lf 1071964470836232230) (lf 1098979476296319124) (lf 1098979476296319124)) (lf 2072795) (lf 3383707) (lf 6567680478356856487948))) (node (node (node (lf 927837191354310794) (lf 882783596853903374) (lf 927837191354310794) (lf 927837191354310794)) (lf 12819325087) (lf 7584211049) (lf 981884785264377910)) (node (node (lf 10671579279) (lf 9002920916466635718676) (lf 10671579279) (lf 10671579279)) (lf 8634004080183119200394) (lf 136905708437736) (lf 9372026949020989390894)) (node (node (lf 130854635831471) (lf 909824986230177828) (lf 130854635831471) (lf 130854635831471)) (lf 134704470319301) (lf 3522863) (lf 1098962979258581000)) (node (node (lf 3825655861) (lf 1044950569250865190) (lf 3825655861) (lf 3825655861)) (lf 4649007398023202455582) (lf 837759151089598488) (lf 6567734521552385032204)))) (node (node (node (node (lf 319497) (lf 909804095509151756) (lf 319497) (lf 319497)) (node (lf 4228341811) (lf 9224263847445717893170) (lf 4228341811) (lf 4228341811)) (lf 65978214719560) (lf 1116982328255512604)) (node (node (lf 954848893111279748) (lf 8781541969884674048014) (lf 954848893111279748) (lf 954848893111279748)) (lf 46734412161093) (lf 68727597867061) (lf 1135020366734786638)) (node (node (lf 57727112241189) (lf 1044919782924927002) (lf 57727112241189) (lf 57727112241189)) (lf 61029271330891) (lf 9372081034555501134042) (lf 107756703236129)) (node (node (lf 3624304691) (lf 945866977925742628) (lf 3624304691) (lf 3624304691)) (lf 8120901719) (lf 3424597) (lf 130849265991688))) (node (node (node (lf 13624270987) (lf 9224254819355742208012) (lf 13624270987) (lf 13624270987)) (node (lf 1126003273486450842) (lf 7748542346939895201862) (lf 1126003273486450842) (lf 1126003273486450842)) (lf 16846250187) (lf 837764099630121004)) (node (node (lf 50029859676187) (lf 81366410887188) (lf 50029859676187) (lf 50029859676187)) (lf 47284235075655) (lf 9298276040563618382004) (lf 7822194185559232315408)) (node (node (lf 475182) (lf 9002893898167406329882) (lf 475182) (lf 475182)) (lf 5436448841) (lf 115457138711704186097745982) (lf 1071933684510195720)) (node (node (lf 64325255864357) (lf 891810587452260390) (lf 64325255864357) (lf 64325255864357)) (lf 16846119123) (lf 3539313) (lf 1044943972181000200))) (node (node (node (lf 3154255887) (lf 78067876003854) (lf 3154255887) (lf 3154255887)) (lf 16980091061) (lf 140203907735787) (lf 1080959579020197934)) (node (node (lf 10478020867438799912972) (lf 1098959680723795988) (lf 10478020867438799912972) (lf 10478020867438799912972)) (lf 127556839325892) (lf 1144050661371822262) (lf 9297969755648862617644)) (node (node (lf 3288719399) (lf 97859890626596) (lf 3288719399) (lf 3288719399)) (lf 48933972369477) (lf 3408153) (lf 1044916484389896200)) (node (node (lf 65424767508531) (lf 909835981346619430) (lf 65424767508531) (lf 65424767508531)) (lf 1745053) (lf 756694357259911184) (lf 9002650696090946486284))) (node (node (node (lf 82209907429036952849072136) (lf 1044913185855160334) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 17114325175) (lf 132507192074417) (lf 954865386523361338)) (node (node (lf 270365) (lf 9224470996535902896148) (lf 270365) (lf 270365)) (lf 5436448843) (lf 2056315) (lf 2550407176)) (node (node (lf 7583703087) (lf 1098976173398310948) (lf 7583703087) (lf 7583703087)) (lf 14295802005) (lf 3391803) (lf 97859890610184)) (node (node (lf 3825541145) (lf 1071984262045827110) (lf 3825541145) (lf 3825541145)) (lf 1990885) (lf 981874339165716504) (lf 7748326142271943819276)))) (node (node (node (node (lf 581671) (lf 1098955282677284876) (lf 581671) (lf 581671)) (node (lf 67623924949019) (lf 9224281861844227407922) (lf 67623924949019) (lf 67623924949019)) (lf 132506789388489) (lf 837759151492251678)) (node (node (lf 14429905049) (lf 9224281842053018107918) (lf 14429905049) (lf 14429905049)) (lf 5637767237) (lf 68177774944308) (lf 1135023665269669972)) (node (node (lf 57727112224777) (lf 1125984577425555482) (lf 57727112224777) (lf 57727112224777)) (lf 100949364644900102929432590) (lf 9298289549712696230074) (lf 130849265991713)) (node (node (lf 837769598330101922) (lf 1107996566926999588) (lf 837769598330101922) (lf 837769598330101922)) (lf 5973385241) (lf 3539291) (lf 882803388063301640))) (node (node (node (lf 42333143965709) (lf 9224263826554996965388) (lf 42333143965709) (lf 42333143965709)) (node (lf 4094124077) (lf 9224480031222948347974) (lf 4094124077) (lf 4094124077)) (lf 7583932461) (lf 954857689941966892)) (node (node (lf 49481915793435) (lf 945837291111481364) (lf 49481915793435) (lf 49481915793435)) (lf 117661167575234) (lf 2023543) (lf 7527046284777389129752)) (node (node (lf 4094009381) (lf 8560181047596826542106) (lf 4094009381) (lf 4094009381)) (lf 1728595) (lf 140204511707326) (lf 78067741605896)) (node (node (lf 134702591025331) (lf 1071954575231434790) (lf 134702591025331) (lf 134702591025331)) (lf 16846119067) (lf 3375485) (lf 1126008766681628680))) (node (node (node (lf 5301985295) (lf 909805195020763150) (lf 5301985295) (lf 5301985295)) (lf 4228341815) (lf 140203773485263) (lf 900818892459933748)) (node (node (lf 12684861595) (lf 7453286327881157722132) (lf 12684861595) (lf 12684861595)) (lf 15570903236) (lf 66528440393833) (lf 9371864818334892130348)) (node (node (lf 3154436111) (lf 115454224154660) (lf 3154436111) (lf 3154436111)) (lf 64327135158293) (lf 3440925) (lf 84664945688584)) (node (node (lf 65425170161703) (lf 1098987168514752550) (lf 65425170161703) (lf 65425170161703)) (lf 1135026967093543068) (lf 918823943845543952) (lf 666609713215078412))) (node (node (node (lf 96766755192972) (lf 1125977980355788814) (lf 96766755192972) (lf 96766755192972)) (lf 1564861) (lf 16577896691) (lf 1116994973108994106)) (node (node (lf 29140078370853) (lf 891797393312612378) (lf 29140078370853) (lf 29140078370853)) (lf 5436448837) (lf 69827243499579) (lf 81366410862612)) (node (node (lf 7583703081) (lf 945863679390810148) (lf 7583703081) (lf 7583703081)) (lf 65426915254355) (lf 3440961) (lf 115454224138248)) (node (node (lf 12416639145) (lf 1099009158747635750) (lf 12416639145) (lf 12416639145)) (lf 1925283) (lf 774708756574732316) (lf 801717702841630732))))) (node (node (node (node (node (lf 1597579) (lf 1044912086343516172) (lf 1597579) (lf 1597579)) (node (lf 16711622837) (lf 7453367409167124955186) (lf 16711622837) (lf 16711622837)) (lf 15638241477) (lf 900809546141335580)) (node (node (lf 46732801155093) (lf 7748515294555805351950) (lf 46732801155093) (lf 46732801155093)) (lf 1515697) (lf 16577880275) (lf 954875282128011340)) (node (node (lf 30239724216359) (lf 1098962979258662938) (lf 30239724216359) (lf 30239724216359)) (lf 13758931085) (lf 140204713140467) (lf 97859890610209)) (node (node (lf 11879686313) (lf 909835981346619428) (lf 11879686313) (lf 11879686313)) (lf 135804116164807) (lf 3375433) (lf 137447141048328))) (node (node (node (lf 22541666230281) (lf 7453286323483111211020) (lf 22541666230281) (lf 22541666230281)) (node (lf 138001394393243) (lf 8560181070686570725444) (lf 138001394393243) (lf 138001394393243)) (lf 1117024664621449416) (lf 774711505823563816)) (node (node (lf 14362787998) (lf 693635708891643924) (lf 14362787998) (lf 14362787998)) (lf 8412634141899923931268) (lf 136905641205941) (lf 1135026963804553306)) (node (node (lf 15570698409) (lf 8560090975604278968346) (lf 15570698409) (lf 15570698409)) (lf 130855776895174) (lf 14020102025499227619388) (lf 1071972167417741345)) (node (node (lf 31339638579237) (lf 1126015363751493668) (lf 31339638579237) (lf 31339638579237)) (lf 67626072694859) (lf 3514795) (lf 891820483057057800))) (node (node (node (lf 86321394720901) (lf 9224470992137856385036) (lf 86321394720901) (lf 86321394720901)) (lf 8389107757) (lf 8322121772) (lf 1135001675037114412)) (node (node (lf 981871590655615114) (lf 801722100888158228) (lf 981871590655615114) (lf 981871590655615114)) (lf 40136939708425) (lf 69277286588470) (lf 8043555127638289121320)) (node (node (lf 3020201997) (lf 9002956948562189631514) (lf 3020201997) (lf 3020201997)) (lf 6040502355) (lf 1056881) (lf 1098956382188716040)) (node (node (lf 134702859460757) (lf 909834881834975270) (lf 134702859460757) (lf 134702859460757)) (lf 1126020317460381850) (lf 3506557) (lf 1126027458379579400))) (node (node (node (lf 927828394321764490) (lf 1107963581577854990) (lf 927828394321764490) (lf 927828394321764490)) (lf 8523341855) (lf 1144046262788145326) (lf 1116991674574110772)) (node (node (lf 10551816850933027127310) (lf 9002893894868871446548) (lf 10551816850933027127310) (lf 10551816850933027127310)) (lf 6040436811) (lf 113643749955257345633878072) (lf 8855419034664868462636)) (node (node (lf 91277957943850287122137102) (lf 137447141064740) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (lf 14295916741) (lf 3424553) (lf 945840589646282760)) (node (node (lf 16577388723) (lf 1071967769371164710) (lf 16577388723) (lf 16577388723)) (lf 6376054815) (lf 756694357796782104) (lf 9224038646573628030988)))) (node (node (node (node (lf 13221666949) (lf 801717702841647116) (lf 13221666949) (lf 13221666949)) (node (lf 4094124083) (lf 9076680887656518287410) (lf 4094124083) (lf 4094124083)) (lf 66528037642281) (lf 963859940924637212)) (node (node (lf 117110136316053) (lf 9076680867865308987406) (lf 117110136316053) (lf 117110136316053)) (lf 1663171) (lf 16309182643) (lf 1135019267223158860)) (node (node (lf 29689901285415) (lf 891797393312628762) (lf 29689901285415) (lf 29689901285415)) (lf 44535523139599) (lf 140204578857147) (lf 108856349065249)) (node (node (lf 16174686353) (lf 1098987168514752548) (lf 16174686353) (lf 16174686353)) (lf 135254360342726) (lf 3457359) (lf 111055640772616))) (node (node (node (lf 10403029131) (lf 7748515293456293724172) (lf 10403029131) (lf 10403029131)) (node (lf 855787295844221082) (lf 9224281871739832057924) (lf 855787295844221082) (lf 855787295844221082)) (lf 1117024664621220008) (lf 981877088682983464)) (node (node (lf 12349284500) (lf 7305604288900155785236) (lf 12349284500) (lf 12349284500)) (lf 5302198343) (lf 139104664330421) (lf 1144052854756982908)) (node (node (lf 3892690988) (lf 7453367395972985421850) (lf 3892690988) (lf 3892690988)) (lf 5436465229) (lf 2089087) (lf 76968364179464)) (node (node (lf 64324987412517) (lf 1126030756914511908) (lf 64324987412517) (lf 64324987412517)) (lf 12765696389844703002650) (lf 3457393) (lf 1107993268392067080))) (node (node (node (lf 7526974222789667537028) (lf 7231817309306648477710) (lf 7526974222789667537028) (lf 7526974222789667537028)) (lf 16980091067) (lf 62129856700463) (lf 927848737299611694)) (node (node (lf 15944730714125) (lf 945837291111497748) (lf 15944730714125) (lf 15944730714125)) (lf 99135164195684672269221896) (lf 136905775308983) (lf 9150566937645734903848)) (node (node (lf 103365905588364) (lf 9224416956638909235226) (lf 103365905588364) (lf 103365905588364)) (lf 1089990970819895490) (lf 3375377) (lf 81366410756104)) (node (node (lf 1098981675319574676) (lf 1098986069003108390) (lf 1098981675319574676) (lf 1098981675319574676)) (lf 1794205) (lf 3408255) (lf 7305550241306580729868))) (node (node (node (lf 1187857) (lf 891790796242862094) (lf 1187857) (lf 1187857)) (lf 17114325179) (lf 7584161873) (lf 1135007172595253302)) (node (node (lf 105014032031887) (lf 9224281845351552991252) (lf 105014032031887) (lf 105014032031887)) (lf 8634058123378647646346) (lf 136905708437688) (lf 9150548929844295155764)) (node (node (lf 1450033) (lf 945853783786012708) (lf 1450033) (lf 1450033)) (lf 117112149942421) (lf 3424565) (lf 1107970178647539720)) (node (node (lf 3825655849) (lf 1071972167417741350) (lf 3825655849) (lf 3825655849)) (lf 778273) (lf 878304192119652376) (lf 7231817308207136849932)))) (node (node (node (node (lf 581641) (lf 945832893064986636) (lf 581641) (lf 581641)) (node (lf 8254906427) (lf 7748542335944778924082) (lf 8254906427) (lf 8254906427)) (lf 65978214719528) (lf 1134996726765027356)) (node (node (lf 954862087519248516) (lf 9224263827654508593166) (lf 954862087519248516) (lf 954862087519248516)) (lf 46184589230149) (lf 66528305913909) (lf 981901277938794580)) (node (node (lf 57727112241161) (lf 1071941381091803162) (lf 57727112241161) (lf 57727112241161)) (lf 61028197556239) (lf 9372081034555501134010) (lf 108856349081633)) (node (node (lf 3892740147) (lf 1044946171204288548) (lf 3892740147) (lf 3892740147)) (lf 5973401625) (lf 3359063) (lf 134148203528200))) (node (node (node (lf 13624369291) (lf 8560181039900245147660) (lf 13624369291) (lf 13624369291)) (node (lf 1126004372998078618) (lf 9224281872839343685702) (lf 1126004372998078618) (lf 1126004372998078618)) (lf 137454927306954) (lf 900814494413422636)) (node (node (lf 50031738724379) (lf 882786895388770324) (lf 50031738724379) (lf 50031738724379)) (lf 118211393167559) (lf 9150688575524852891828) (lf 9371729694952907980816)) (node (node (lf 1417261) (lf 9224254827052323602458) (lf 1417261) (lf 1417261)) (lf 7583965257) (lf 140204578889967) (lf 1098955282677071880)) (node (node (lf 64324987297813) (lf 909824986230177830) (lf 64324987297813) (lf 64324987297813)) (lf 14698569883) (lf 3408249) (lf 1071965570347876360))) (node (node (node (lf 25840603766799) (lf 801718802353258510) (lf 25840603766799) (lf 25840603766799)) (lf 12684992669) (lf 140203907735759) (lf 1135002774548742190)) (node (node (lf 86322065875085) (lf 1107966880112754708) (lf 86322065875085) (lf 86322065875085)) (lf 13490503876) (lf 1117028513516011702) (lf 8855274919476792344620)) (node (node (lf 3288719375) (lf 107756703236132) (lf 3288719375) (lf 3288719375)) (lf 48933972369429) (lf 3424537) (lf 1098959680723648520)) (node (node (lf 65424767508519) (lf 945864778902454310) (lf 65424767508519) (lf 65424767508519)) (lf 2072781) (lf 774708755769425936) (lf 9224011624975863758860))) (node (node (node (lf 82209907429036952849055752) (lf 1071934784022036494) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 17114325167) (lf 16175186152) (lf 963872585778118714)) (node (node (lf 270361) (lf 84664945770522) (lf 270361) (lf 270361)) (lf 5167996997) (lf 69827377979483) (lf 8657354760)) (node (node (lf 3288703017) (lf 1125997771565187108) (lf 3288703017) (lf 3288703017)) (lf 16443416725) (lf 3522875) (lf 107756703219720)) (node (node (lf 8120639529) (lf 1099005860212703270) (lf 8120639529) (lf 8120639529)) (lf 1876131) (lf 1134996726496591896) (lf 8559982881516640485388)))) (node (node (node (node (lf 2751602697) (lf 1107962482066243596) (lf 2751602697) (lf 2751602697)) (node (lf 8254873627) (lf 8560235103986494619698) (lf 8254873627) (lf 8254873627)) (lf 136904835899593) (lf 878304192522305566)) (node (node (lf 14429905055) (lf 8560235084195285319694) (lf 14429905055) (lf 14429905055)) (lf 125908377215173) (lf 65978550091828) (lf 981902377450422358)) (node (node (lf 57728185999369) (lf 7231925402294775332890) (lf 57728185999369) (lf 57728185999369)) (lf 131405532717255) (lf 9372076526007534436538) (lf 130850541649958)) (node (node (lf 1089971177462849698) (lf 1126010965704917028) (lf 1089971177462849698) (lf 1089971177462849698)) (lf 8120901657) (lf 3375457) (lf 891810587452260360))) (node (node (node (lf 42334217805837) (lf 7748542315054057996300) (lf 42334217805837) (lf 42334217805837)) (node (lf 4094124061) (lf 9076897073632771997770) (lf 4094124061) (lf 4094124061)) (lf 8389238829) (lf 963864889196724268)) (node (node (lf 49481915809819) (lf 1044916484390027284) (lf 49481915809819) (lf 49481915809819)) (lf 117661570228418) (lf 69827109511255) (lf 8043537106642709839900)) (node (node (lf 3020201997) (lf 9002902905366661087258) (lf 3020201997) (lf 3020201997)) (lf 50033618231379) (lf 140204243271870) (lf 78067875823624)) (node (node (lf 103915996995733) (lf 1098976173398310950) (lf 103915996995733) (lf 103915996995733)) (lf 138003407855819) (lf 3391869) (lf 1126010965704917000))) (node (node (node (lf 113810124972175) (lf 945833992576598030) (lf 113810124972175) (lf 113810124972175)) (lf 4228341807) (lf 140203773255855) (lf 918833290969448500)) (node (node (lf 10537312397) (lf 7748434233061047418900) (lf 10537312397) (lf 10537312397)) (lf 1663051) (lf 66528440295513) (lf 7822347323339725979692)) (node (node (lf 7449468967) (lf 127550328455204) (lf 7449468967) (lf 7449468967)) (lf 64327135043605) (lf 3473693) (lf 801725399422943240)) (node (node (lf 11437260579666835947558) (lf 1107994367903711270) (lf 11437260579666835947558) (lf 11437260579666835947558)) (lf 6376087639) (lf 954852740864573456) (lf 6567707499954620760076))) (node (node (node (lf 11812348044) (lf 7231925395697705566222) (lf 11812348044) (lf 11812348044)) (lf 1564857) (lf 16846332147) (lf 1135009371618508858)) (node (node (lf 28590255439909) (lf 909811792090529818) (lf 28590255439909) (lf 28590255439909)) (lf 5167947789) (lf 69277555056730) (lf 84664811528218)) (node (node (lf 7583703057) (lf 1044942872669356068) (lf 7583703057) (lf 7583703057)) (lf 65427317907539) (lf 3473729) (lf 127550328438792)) (node (node (lf 12416639129) (lf 1126030756914511910) (lf 12416639129) (lf 12416639129)) (lf 1990851) (lf 783715955829489692) (lf 882782497342259212))))))
set_option maxRecDepth 524288 in
private def p21074 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x21542c280d70b5222d41ab830f07e1130626584c90a5e137428f847f12c511be017837b07022564558830905ce0e842c641d992c21c0c382897303b20754260813b028609ec2bc85830b9a16142e5856b0b52059c2378343068e0e8c29a84c50d720c3e18782f505c513060ea81d912c21c0c3828133041a083c10c88f70ae621540ab827b0af2160c2e685850b9616a42e4846f06860d1c1d18535098a137435c852705ea111a237c7030e0a0dec1bf838106fa13044ac828d057a0b0423783f08ae715cc58d497382a606641068219025623dc384897186f60e044ac8ab106120b9c17183a105f61fec2c8c02f0b1b036c064457386f60e0415f895882ab05542b98a19162225b22b9c1db0b222cc42c881db133226544cb8a5d041a0864087801d022e00642c6885d0ae60d1a2c8c59102ba054c0ed8999132a217452e820d025615cc384c4cb068e14bc1d08b288ae70dec1c082bf130d05564328155143e2c444b7415582aa15cc383c141026115ce4b889730e0e1c2409881350276050c2c381dd03ae09ec2bc85830b9a16142b985a904420ea41a382e506fe0df417a83f08b0f04d41068131003a006400a8587075216320aac59102a92cce08381008b2305042c8415582ba056c0aa815312e225cc42b8b33068e0ea447c8b3703a62bbc5768325071d2cde4b984310e121c1c26584c909c2137459b847f12e92ce657688f8966f14bc1d083a30a3e14d410685cb026617340a18b358af209ea599c37b07020afc4b54b31821e04c407e8194965f09ec2c2858296372cbc1a34865962a2c6c4328b27802a1df258fc0ed00cd21960ed8b1514ba083410c8b1f003a006400a8587074216344318b03120916361d08431164e132c264852f09ba147c23f8907160621922c3c347068a0b94173837f06fa0bd417b843d063a163c2c685b10b9a16942c382cf082a1bcc35c4b1f94ba086410681db162a04c40a9815d163e218c4828b2d965a2cbe1d08b02965b0b9c595c30915d92c7e098815d02a610c458f83a1165214bc2658381002a2c9a594c4310a361484221846b08c52c9e1d0837b0e7a2c9659182bf851a0afa591cb0311f92c8657688fc963f05741a382e505ce0dfc1c0837d065e0bdc184831d0b1a17342c38153002a04241678419163b11ac23242bf864a0afa58dcb15163300543bf4b17864a2bb258ac141162704c42c8c10902010d96172834705ce0d94197837f07020c7453e859086cb0b941a3834505ee0df41b24b11822a2c3e0a0810095db00cc5764b0d874e0b9a585c5ab161317342b54b0787420b9a048c09103a12c1608a8b00960703b40654b01835e03fa57fc4dd09912bf6291849a95f705040994af9835a041257bc3a1068d1416298850495eb0eb41734af387560d1a578c13f02652bbe07680a695db03b40364aeb841a04d2574c21f02692b9e0ae813095cb0bcc17146db858a0a62255c4fd0db502b607a808503ea02b2251c4a30956100a0f2c0fb03ca068c13680a088e7151c23946ed89120d4235cc54507360fc211fc0f5047e02dc06846b78dda1adc0ba86b88ddb05fc0b986ec95c703d4122803b01a90dc6240829106e20d3a2d9c00b1551169e0fb81228ab702142ad45538b66169c2a9407382fe0cec0394ae188fa2b7e202840295bb171c2b0c5a70ac12b6e204840295b30a342014a4b851a12045254ad7843e04ca561c2490a4e2b0c271455b81ee156a055c27b015615f42abc5bb0aad2b562be827a95a7101c2134a9f81ea02d41f18a9f01a52b4601a80088aa3092406a454b8a961542567c5ab0acb17342b245c38b861652566c00f05552ab60078aac8ab702b42ad80d495970dec1a14ac985620a6a2c5c3a7068d15a610681328ab7156c2e08554897716c42c544b589760fd425a454d8a9a15a2563c03100112b1601b8008958716dc2dfc5c10b7d164e249839b09ce0d8c2c985b68b8716ec2e14ac18b5e16da55fc0fb091a08b40d140cb8066032a55ec22d01892aee07680c695730be41724ab787122ac255ac03300112ace0db81048847108c2794aaf87be2aba1cac545072a0f7c1f84ab1851a0afa557ca9f01a903060608008955b101c1554aab8302053a554c02f00112a9e14583c907960aaa2bdc57b04f50aa614582a8954b0a340044aa3805e0132550c48509a516e62a685a88a9315242dc4a9f87e2156c2e085a0953b0f7c1c8833f07e20d842d085938b82164a54dc5cd0b952a664d383a9133d2a5e20382a88adf16ec2b74a95890a100a549c25103952a4610c89b295030a2c5404a8f88ea1192546c48d08052a161248a84951714dc26c4a898b9a15ca543c43108050ae614682b8950b150c13d80d50af616be2e0855a8aff151c239827b0b5e16c42bf4a838a86151c2214a8186de0d3a2cbc5cd0b2d29fe2d58a7d8b9a163253dc15d026929e618482e694ef0e240534a75835e0412539c28f001a0c0c1554a7186b20d12537c00f001102f606780bc94db0dec1a3446f88de1052535c2d3084d29a610c8a5c94cf057c0984a6586b20a72531c1af022a040a530c00d0011297e17d82e494bb076c0cc4a5b835e065a52cc02d00d1295e17982e494ab00345264a5385ee0b92528c14705f6293e0678044949b00b40044a4b87120d42524c15f0269291e19b817d082211ca16ac2b705a9) (ReplayFast.packedGroup 6 0x201e24680fb08620a3455884030612102c17382e307420ea417b88fb0e3e08b4256851c8b0f1234588843116ea161c2d88806926700744994807891a03ec5668807120e1fa426e84c903a603cc0d1897f9096083453d4807851603ec55f81d315fe2d422c3c48d162210c45ba80fb08920e04403880101e6216c0ae8a7b0b0e08340e981a292672c4447e480786f603ec21882bd15622b34160830905ce0b8c1d4833f03aa201c4838b5d1699201e14580fb15b62d445ae8b488fef112416f833d097a13d40aa84310fee201c49980fb0702287c51348078fee112416f833d097a13d40aa8431100e24ce2d8811b106f007449e4807891a03ec1c0898b028204c45ba815d106e03cc44947f788920b7c19e84bd09ea05543fb880715620aec1bd82c10b6209944bf8933028222262e0871e900f0c2419282e305ee25fc57388888fef10c422482df067a12f427a8155091a2dd440385b10fed2dd60a282fb034f069c428c3a105c91fde07d811b12061fdc0a0813102ba03cc428480786f62ac4184832505ce0b8c1d482fb100e240c4288ae782822b9a403c0fb0e3e201c0d28b73828204125b8c3530681069e0998447041a069a5adc14505f62d6c0984b6f85ee2db6171830905762dae160826487df09041f74b6989ba127a5b3c0ed00c9299617b8a6496cb0d4c1a14a27944e24f45b1c2f716c30ea41724a1f8702289c50f82fb05ee20dc56d8a268b6f16dc2df852696bf0c1c1554b5d82822d2a5adc04300b60b8a5acc1c30e3d0fbe26584c90a82098c2708221151215d459a85cf07de14d25abcadb168e25e25aac2f716a70d6c14e4b51959a29844054b4f84322d3c566892c969f0864580893e969b2b343b64b4b823a04025a4cacd0e6d2d1e17b8a1f943e0a725a2c5b1148f0b9c1bd8a4696870ea453c82ba8b73041410685b894c300bc5304b41864a0aea2b9c13105c611140a98572967f06b40ca4b3d86ba0d0a58ec131088a054c58e4b3b86a60a9259bc35b06852cc60d78194963708141444aeb85ee0b8a56dc02f001a0a2c004480795b6201a566c28b15992b6e00685ca959b11fc56d4ac386b20d0a238c47102761112557c2c10575046e246811a955b14842358440952f2bb45818a8582a62baa52ac4c5082a14bc2358460948f0c245584a1f867e0b9250cc2f7053925c60a282fb088d075626e849b0872105202ec05d067a13d44b081d512e223dc1d485b105ce0dec1c08309156225624b8c48d086208b455f81d312e216a24cbc2fb12e72ac4390c30905c51c7e246822d03411c4e15a82e305820bcc1534709805e035c06445cb851a2aa22bbc2fb05c5099617b8298823708b455f81d30b51017602e84f50282172c0e9813102662a0c13285770b621c24380810504ca07b408d47018e262afc380411b847608845448b3502360402384c9bb157e24522bbc20d07020df41bf85770d711bf624681a28aef0dec2bb45cb82820174098813302a608342e587090b9a26f2376c431165211a41d08a788b970504099820d0702172c35cc9b50b9b12342dd45cb86fe0df41bd8141026204cc12f8a830aef041410684f5034a08ec2bb85c9891a06822bbc71315620c2417382e307520bd4110857707e117060d281048b7704142dcc1a5034116c61d483468b53132c1a3852f0742147a02ec05d028204cc2d2c193020901760a084f500ba04c22d1c3790812159a2d0c0f5155d167e2a18ac28ab70e742ad45938a86164a2c2c0f5150902b61ce80ac8aa303d42a844e78a8a139a272c54509c9034e07a80d281a303d406840d581ea035229ac5410a69138e2a284e280ef03e403b40a981ee02a2293c5430a4d15de2c285768adb16142b645638b0a158a2c7c5b10b1d16562dd85948b1316ec2c445718b7615c22ccc5c10b3115d62e0857487e316a41f8458d8b4a0fc22c1c5a307e116062d083f08afb167c1f8427b8b0209ea079c28b14a903a607980e881d703cc07540e781e6039a03ac0f900e915e614886ec80e703e4039456785162b32263c28b155913061458a96854f0a2c15342ed851e0bb2152c28b05490aae14582aa869b0a441a6434b85220d2a1a4c291069111be2a38a4685470a2c15142bd851a0af215dc28d05750d3e148834e86a30a441a842e9851e0ba2178c28f05e10bae14782ea85df0a3c17741a381f6068a0cfc0fb033d067607d819c834303ec0d0439582420d9613d857d03b316ec2b341a78a42147202ec1410332083c10a8219032a069c0d781ad00ba06540d2819904320854107820d122e27f423f81d90686132c264834706a614bc26d83a1096e0fcc28f41d98e3e1c741bf838106fa276c14681d907422c0c43b815704f613042c184470b0a172429341d985ca0d940ab84c080bb08340a9814108621c241bd837f07020df40ec805d07422ca429784c70a8a11bc0ab8395051a130422282e30ae711ac184846489830bcc17a82f7098215ae13d83f10b72160a260c7150e421bf4204837915990e562a283a113ba1c5c23f827b0a3a160c2908585088e16a417a839488df10c443c830f88fe14a428e405d85ce01741b241d980a60d941d08b03057e243a0eac70512be2574381895512c210c40ec8135026208341078215043204ec0a288f70ff600bc2378343068e0e841d184c103aa09ec2b985830192)) (q (ReplayFast.packedGroup 6 0x1dfa1f7c2cf07de00744c643ef882e0b3c19e85b107de101c16982bb06120b8c17982fb054e003440443ef920a0b7c27a84bd1352055443280fb157e2b6c0e98809028a0bec4b8813308e20fba20bc2cf067a0b7c27a84bd06f625fc0aa80fb132e2024079801910c50b3e0a0813102be0b3c18583a3803a1eda186c40705e60bec153800d0e690c2e0898100859f0504098815f067a0b3c2d8830b080e0b4c15d830905c60bcc17d82a7001a0404089873486170504098815f05be13d425e8155162222244a542cf828204cc106813102be0cf416f84f5097a0dec4bf85cd02a9098e0b28130823f046c1318961023e25641c083110e820b8c2d882c105f623dc16787fb07ee2b6a167c2f305f60a9c00687fa823f046c13189610a660ab4149811f0e1a257a08fc11b12c20c54382870308da105c26f830b059e04ec0a182e3061a047a18ac3a3062a0b9a26fc4df082a0e641a14533855a1c14381829306f60df41bf897f12be12ec167c46d0616105c09d8143059d12ee17182e506120c5c1d083a90b4a215220bc1630a661142185c46d026604c4221844504be056412082cf85ea047e2b5858d09c212ec20a8417023e0b3a131c1410b4e0fcc1fe8263026604c412f8575081a1fdc18581650a820bec3e7886f01e6204a3fbc1310702276c0b2886f01e6204c17d85408aeb0504098805d0aea150417d857d0f9f0c44389800d0af7005c3974575870215f2131c5a707e615d42bd857504c51de600682aa8e2320645ae872e8b4f169c0a08711026604c412f8263081a101c185854105e60bec1a1835305560a8c00682c10e82204a185c9db068e1de4171844500360c2c0ba84731616059a3bcc70b05c20b0415a474186220ad2388c5a704c61c36203857b85a60aec184857a8a830b8c227844484c70504098805d02ca054c099820d0b62150459682628e170bcc17d82a70de7003440d41a78282069a2d3c381028215d43fb857d93b22d743c6457586f605044bf8ab100ba0c24173813302620e841d4820d02ca098c5818541922a14365ae875c84c721d45ae873e8237046c2ba87110e821de42be81430276143427a85b1026a083400c8263003a25e442d82f710a22c8a131c5b1081a1c9415d82c104c6076c0ee81d704422a2413283658e1a1c2c59a4263821e132c26480150a82098c0fb85a70de60d923a0c7790a1a0e041bd8135041a00643a0897910b60bdc17283a107522c8a3bcc01d0a1a1de40ae81530b621f3c4bc885b11fa2cac57547cf88620a3439282bb08ca1f3c20e80fb15191de60ae837b07021d04387457d803a1434218857d0262054c0ae877912f2216c57585b106122c823bcc15d02a610c42d8857305ee216458b88fa8afb0dec1be837f0afa00643a0cab10e4b0c241928aeb10b11c4608d85750e4a1c44286801d08621d044b581db12d60664106821900321de23e7c4690a5e132c0ed8b3910ad1de642d8af716451d0607d848d100d1c9628682d305760c241928019144e15dc3e4471186f625fc1c0850d0e1f00543bc457d8e1e1c442248133026215cc106815d05ea216c2be8a7d063a0b9c1d083a9164914360a081330262083428681530dda14bc391cb330995143621881410ae60bd4098815d02660834541844906f60e041be837f168e143439188850e4a15f453e831d05ce0e841d48b0312591c8e1bd8ab1064a00543a0450d92fe0504098815d02a604cc1068a830862112459f8b1d08d2119417d82f508d6110c2908b4d0802123428687cf16920ea410c82e70e460c742c7c58f0b191f3e5818adb0f9d2d3620388070a3a000c5534b3f841a050421882df06120b8c17382f307420ea41948b3f080212345818b498ec624840898b4e967f101c403851d00060f4c155497f85a60af22d2ca9711ed15d608d857512fe169450fc959002e1dca2d2c431028216942d88133041a2cfc2d4caeb05ce271448683a10036287a2d2c5a5028210c4203857b06122c7417982e116e20a8a2d2c14108620b042d285a9167f0c2458e8ae785c20d1a2d4c2b515d627122d2c141086204cc2d2848d08fe262c00b81050f1206bc3cb45a5841a201c07d85a5002e04142d481930f111c061798353055515d64bf811b0aea1c0415d830915d6255c38082bb0612101c2bd470185820b4c13289568aeb05042d8813302622a0c10681530dda14bc26584c503e2074c12f84f5020a040411d819302e208843808574944f101c00684c10b7f0f44153457b85c60bcc5b282a28aeb15d42bd45ad88de149c2df85ac943f2c0c436497f823610c41c0837d06fe25fc4ac8141168e27143fbc7f7091a11fc4c5c9b514ea27723fbc1410266201c07d85a5936a16943fb497f86f60af455882d312670c242c3814105c62d1c09981311506041408082f50e2a08ec12f817103e615aa403c28b080e100a3fbcb3f1196101c0ca81a5035e27741bc84c707ae12e22c3caeb12ad12b628e83db0191046e224805d08920b7c19e84bd09ea055424684310fee2dd45888587100e16c4256811b126512b63fb844905be0cf425e84f502aa10c42468b751622161c40385b101f60a34201840b095a23ec3f48b37114e002c0e18009034200b44bf44ad891a2afc38f822d03a612b4265852f0a2d201e07d837b0702201c400897905ee0b941d48b5711f9) (ReplayFast.packedGroup 6 0x6bc0d089ba8197017406583a301fe05d4107801d1451083e0a0813302620834185848b066e0f0c2dd84170ec1069e10484ee82eb0ed418640ff80ba032c07f83a3091610340a08315139a1c5421881330262069c106815304be0bd422880ef165214741bd852f0a421314265844303e2074c0ba81a30afe083c4d94451828204cc106848b07862434205c5bb15210c562458141080e102c18a834f07420b9417982fb0de60aaa225c40705560db44c5440b880e122c14884310806000c0d382f306ce0aaa1d1cb1513ae0b3e00b879081ff032c0a082cf01fe0c2c1d18141026204cc106840a882f08643ce440b876a0cda1abc35701e6102a207c3570816003407983f7054d102e3948ab30e6d0d5e3a38ab30e750cde0a98b290a5e03bc1bd810d099503fe07f8360862b0dbc1b68356861b122c1b3834e81ff032c16780ff13962d743c540ff828210c42458b7502ce069c17980ff03af0d9c1524167801a040440c811d0e5d03fe218848b034e0bd40a081330262097c0a9820d01fe119423581d681ff0b0421881531506122c16f830905ce0e84594851d0a5e1484194844300a605d40b38b090b5611cc077837b056a131438b84e1081e2cd407f81a90d710b3e0a0805d06920c2c58887c081970b3c065814100ba0cdc18a830d162a2732186c40705a60aec18482e3061a0c2c385431587120c521f7c40705a6201c15d8003075f0c2457282a6862b10c40a08133026208340a986ed0ae614bc17982fb098a136c1be830b075e0aec192845715a60c521d7c2d30f510df64e4881706cb101c169800d054d0cde19b836102820c2c58887c486c327d45ae879486af27f455988d2866f0b3c0658337086205040998131041a054c232846908d614bc1ab848b03af0ed40eb851c86af017416f84f5097a132c0e986fd02aa0d264f68b5d0f210cde19282b706120e240a0813102a604cc106805d062a0b8c37682f305f614bc262836113da205c26e800d13e2102415342cf8282017455882cf12fe0d22167cab10612032c17383a1059e03bc19b42cf86120b9c1d081410262054c099820d165214bc26280ef064a10c418482e70742083402e82df06ae0b3c26e889f02ba27b21abc20d09ea12f407d8005080205544dc84ad0432244a065c14100ba0dec065897f15620d261ab8133026208341a44357939a0c2c3d5434988620c9418a848b076a0d241e9851c862b27240ae888681970dec065897283ab0db41a640cb85be01741bd8ab106120b9c1d082bd028204cc27a84bd0196075407d80ef02aa244c10c89b883ab0c2417383a105820bd40a08a8306f6017418a8ab306ae03bc521872703a90d5e24883a105820dec1468431064a0d5c245834908060a7c205435782822acc17a813100ba0d5c1b0c15d1622227a1abc9ed0e36075654e81d4862b0c2417383a1028204cc106813100ba0b3c18a8351066f01744f78b1114850c56245847f14890b3e18482e707420a340a08431064a0c54185815d0e8e11fc566851d059e221a18ac31513e2273c245836706910c5623f8acd0a3a2724167c4a3069103be245835081970dec558830905ce0e840a08133041a032c1fe8005080212b2065c4f500ba0dec558830905ce0f7c0a081330262097c05883af0b32173c29a859b0b2a16742b683a1057a0b0417d820d01960c941678ab301de0c540ea839106c10c563e9815d103103be1468a6105b9032e0a9814105be12f423b832b00a6032c077805f0a7e1adc080810902cd0b3e1bd8ab106120b9c1d08141026204cc1068431064a0c3c2c8881d02ba1f52115c0d700161c2404a8097044e08ac58d42b98862056214bc979002e1dda110c2211319047e1d482e507520bcc08f4221802e1e020eec4311599075e290844282c711b420c415988fe2b7a0a1c3a90689047e15583530689046e4908b31127d017614b811f00ba056427a811b02c6057c15c85b105ca0b8c0988135074204ec0a28143041a11442a3844b0996076c0ee81d704422a241b28b35166e1bfc37c87090df50ae61bd89730a350a5e02e811f02b20bdc0d9c0150eed058e4c082f715d60c2417283a107520074482898d02c62cdc46081b3026204d40a2820d0e1220220d9c15d152e218a0b1c2f705ca0dec19f82b905820a5a0acc05d028204c4099820d02b20b9422383a10a42137c297872300ba05641718141061204c40af811f02360dec1c08b47156228a20acc14100ba04c40af830b023e046c17b87aa80bb047c08d805d12c2255c17b84ba80bb047c08d814100ba04c42a081410266083417b8159138a0c441c085b10b5105660a0813105ee1c5417d881105ea04cc106815902c62a0c18a82cf0b6224340d988c915ee1c220d9c343020a0d5c0d9823b0ad50b3e18a837b06fa24cc558405d8282017438e89cd081a0bdc57d813104be04140808299088a08ec0f98171066e15fa08fc11b023e0b3c1f78417097e11c428dc15f05c60c4428d44bf882e12fa28dc2e305ca04d418b83a107520834591885a897f0e043874417882e057c2d88135041a11c417182e506120c5c1d0845108da12fc28cc2d30575114622084510a4214bc26fc51b07f2146225fc90316062182238c15f026210f45738452882f0dec0af897f082e11b458c441786f6114c2288309097e0ae400a82c1082a))) (q (q (ReplayFast.packedGroup 6 0x2c6e24781a0963312240f3819e962f120c25b419b850e0a140cd41f98a2614f2055c39f03f202aa585c03105dd2c2609f81048a0f141c4034a7d864629f2580c40509d2109a214c40509d210a23dcc3a705c916de1f587b88af316dc27344d18912068c268857895ef0e0459e4ae787960c3a572cacb15612b7e56f88c306b6260a56fc35906ba22da111c22303410f961c983e507e12b4e1428281018608ca557c14d0c712a760008aba952f0d6c14d4a91801a2d7a544c1a103f6068a541c48b046d29fe1ad834494fb10cc1784a6d85a6101c2154a61835a065a259c4e90965295e291844684cf034407485650ab103ae1f5826701d529561248526948b120c0cf408b8a2214f2011c08b00460a6a0a8c03301da2c0c1e780c4829b0534142815088e705fc19d8472948700640aa4a2987560d12513c27509a214fa4f6c03506420bb2233cab108ca119c2188808935310cc19182ec934709e407849a188c211a40c2c18508f5265e17c82989317148c2504981874e0d124b9c2cd053124ce1c680a49157102c413489f858e0a62444c2c50535221e1af829a90cb123c1a64861802e00743c7485f8a6e134a1dfc3bf05dd11c6267847090470e2c243834c901309d4268853a8fef082c05747d5831e01fa049c00b012508de1e583d1069d08d610d821f1155073e11a827d046d07360e7828303991f4e0a08b008f9f086c0cb47c186ba0d123dcc2670a691ede06980730a96157a3d5c2e7061229b455847a9826610fc28147a780662c7a3cfc1f709cd1e0621f81048ef32abc14d476386b20a6a39dc02f01ae014239bc00b01ae025a39ac03500d91ca60b281348e4f00dc1e082ee8e4b0b7415e419b83360722391c21b02691c760db81028e3704fc559471587120d42389c2f305311c3601980c5008e0192385c37b0b151c161c68ab08e070e3415e46ff84362972035c09f00d51bee09f81008df3086c0cc46f388da1112376c48b07860d3a362c9dd0d7b005c3cb46b385f61acc35e80270d89019e033818300fd1ae600a87a68d6f24342e7c0150ec117362a081308b770b0415e45ad921e005c3ae45ab936a16a600b87888b4f007418645a58fd600b4426459d862e059417ac2f50261166e0218021053115fe0a281328afb007400a87b68aeb006444640ef878603ba2b9c24b045d15b618a8aea8ad70a445544533802a1ee228dc25103020a2218ec31d14fe11ca270c47f095e147225fc0150f3d12ee0ed819488a7137424e444b83b6043a207c1450261102e17d82f710450ebe1ac88d486fb0bec17b881086af005c3c54297852e1d8a186c0150ec50a5e166826482eb0ea45a2415580261e3207fc1450085032e1a182c106f60af202ec155019605d402e848b01fe0a5c17182e506220e844bc8a1906a60d3a14bc15502ea03fc17b829685eb0b8c21e8452853f1c3c4ac4175894601720aac17500bb03fc02e815512b9059e160816282ab03fc02e8b2681ff032c1be80ff0946122c0a081310a820bdc0af8133041a2714188840b0b5103fe1be80cb02aa05040988133041a05042a082fb05e605940af80ff0916101c0b3831105ce0e841a780ef06de0db41bd87130006005c1ab416790de204c00680f301f6112a07fc1410a820bec179816502be05040b3848b0afa0c4417383a1069e03bc1b7836d06f603fc3898b5d053e103a0aac37d01960504098854105f6057c245814105ea101c16983af02aa0034007836d020a20740db87dc85eb05041868b5d05ea0dbc1b6874f15661e5a186c2f5061a0db44688ab313ed0df606581410262150417b815f00ba272406581410262150417d816502be04cc02e837d041a21cc40b89d701e60c4407d82e713720e8410c8b0312250df606581410262150417b82fb05e6057c02e837d0691075e17b81d6895b0d4c50c44a387120ed407742f589160bd2238c20109dd11461628264875f101c16983af0575083e15583cb069d032e107801d019505561a782a30742295a065c20f02aa032c387420f82aa032c50f41d785ca0e841a78353053905565b7820f019605540eb83ee882f0e2415e43ef802a1e020ebc1d7156e006439241d783ae0b8c18ac309156d075e245843116ea0bcc18a801905760c943e4800d03ad0c56245843116ea0fbc1798b1905820c54558837b14aa137420b843d0832045c3c1872d08120db43bc4417886204cc098820d02a61bb4297846508d6132c0838418862b0c2415b82e7074203ba0aac05d12fa01744d1843105be13d425e831505c60c2415d8ab105820b4c1bd89a102aa295407d84dd159a269218ac05d05e60bec402800d062a0e8e20382d3054d0c5602e82fb100a003417989a308620b7c27a84bd1342055407d8acd134a137418a843d087e105424d82c116750c5607d813102ba03cc42f420f819625841078b6f12ad083e02e895d091610c4107895f16ea1fec006831507460b8c18482bb15620b041bd8a5509ba0d9c183896308120aaa1d1c2f3087a075c160841509ba258c19bc40906da0aaa18ac05d12ba122c218820f12be2dd43fd800d026615cc10682f303ae0b041da830f01de258c1bd82b709ba2952186c48b06de0bd61da834e841f101c169880700060d9c15440cb89ea050406582f7088e111414c829d020a040412184990b5903fe4fb8105034a) (ReplayFast.packedGroup 6 0x145217ec841105a20fc56182fd072e16822f8c40107fa0bfc17d897b145a2bec291820d0a3a28ba187c003000a0f541e8805107920ff459d81a501f60c3c0e6837506d6051400280fb028220143ff880b10061ff45cb87e901920e7e1068196861f0ddc61584a9184e12441e983d1000600141ea805101f630a412285f10d1e1ab401f843d0d5611ec206830f0496072413f81eb040a08bc2fb80b1073e034c56084e6861f0f241e986a707a21a3c1b483d507fa001459d830f019219fc51580b705ee1fca2f8c3d107a60f54614824506ee30ac1b484a909220ff4001800500a20f2459d843f08761a24346868b08f610342f8824b061e03243398a9909f602dc0a387f88be303ec0e4827f03d608142f8839f0af213d427d82310ce530ae07d8285050e0722614c617087e1822613c40100060fdc1b982ab07ae12c22b9c0fb047e034431a80b104da15ca612c17f00e9305e007836f041d1e8e0518c17014d1d5e07680a28ea31d443ba878303621d323a8c7570f4606dc3a84757835e06b43ab451f890a10c428f4c2389020db41074c219292086c4924c1f886a0f9260ec3f50e2b1c541c48c1b87920d325fac1e717e929f601a8a7c983303b457780a3182f07fc0574c158f36005c00989e110fa0e241b3834d06960fe41d08ab707ca0c2417389ea98270ea452f4c1186222bd25b8c00b16e126a601a89a8981f04fc5c54c0d81f62a32605c0fb156930260898102980f05042234b51827e2b5a150c2a1069d130616984c088ab135422a8426958b0bec0a28a5694730a345434a37890a2d4251ac26f046524e6203842c8a5b14b41da83d317fd17be10f821b11f109ce13980a4844b08942e445998b3224e451b8a348b33166451c83ad127516661d483a7128116061478ac4876316042cc83b08bdb17b42f780088c3f187430f8008980b0da45f94b7180620c145b84b5f83f62d7a601c483034128ae6018a2b07520eac5174a2b94620eb45154c03926e24c41d3892e95332a644848901074e23fa54cca99075a0eac4ca4c01938e0bfc40a4bc9979227cc48983ad13c52f265e483ab074e24425e4cbc912392ffe247834e97fb148c4834bfb875e27244e7835d11910ebe5fd83af119d2fee1af835b13e107860f08bf9840a02825fbc0c504e6068a5fac48903452fce240834e8403108c54a885f0402101c2794b5188622d421cac1ef07292fc61ad863c97df037c1ee4bed831a049227fc3a709fd2fae0e78be9846209b40634be781ae031a2dfc5bf05512f960ae816513dd195632a86310876195a5f1c031006e1fa25f0c32117252ede0178bb6951b0a3c54644b3880a12ca5eac40517a92e7e01b8b9e972700dc5c94bdf81ae0312526c28d14992f760188b228f6700543d94ad1851e2b421f2c03507c912ce23e84b2966f0e0459b474186220d0c3a0829505c52f6e1c08ac2973f10d45cf4b93886a2e4a5ecc3a714a52f5e216818d08f12f5623e84e9096128de1d58a3697a714c427f4bd1967612e2434c869179f004c3c34bcd8a2a1474137822e8f87044c3e14a47874e291c2c54bcb80261e6a5e4c3a913d52f1e0d88b24978b06245bd4883937a00644414881803222025e1c3ab043e14125e0c32115612efe0098794977b11f45de4ae586b62b92389c32105762ac4160837b068e0e8438982ea977b13a425b4bbb868e0e841754bb989d2134a543c48d150d2ede18283bb05d52a3621a8a8c976b12e4258820709e12ece21a8b9a964710cc59140e384ae038a5d8c38d057d2ebe0a08a6695d305945744bad87ea0e3426b4bab86b216ea5d4c2190332043409a4ba795620c245754ba5823a2e425d1c28102952e8618b82e6973f0f141774b9b87722e6a5cec21914912e6e18282ee81970d6c0658a96896b03f426d84430a4212d20b1c2cd023a058a4f6c2ff028e1bca1f2c9ed06420f92036c30900d92e6615782988b2b16541b14b9786b2050a209c35f0825147e29b851e959308642bf45b585fe0a722a6c35b08df2b241a1412188de04842a685b4972b087c3d44b93878a0bc25c8c1ad02050b3e00e82ce8837136c20d4b8f82822b5a5c6c1af16e52e2e10c813297130fcc4d0449f86b2127a5c3c1150e392e161ad874c81ef0d6c07b8a7e9707050457c4b81843a296a20ccb4b08320a625bfc1b716e52df616281010db6106621e8418951f0fcc5474b7b84a2052a5bcc20709e50ace1d485b105660b9a5bbc20501292dd606f809496e3037c0284b6584322bea5afc26905112d5e10c8a5a96a314dc28a4b4f869a2d361e483508943037c04b449f835e1282209c1030536104c24f4b4984ba0e525a3c41f09ad2ce600e8b38862b0c5457a4b45843e292259fc0150e792cee1e483d105dd2ce600a874295970c7c55b4a83802e1cfa2ddcacb0b750efe54183be8e8f21e400a87468f030c2438245bb8b760a6a250c29d0f02128259ac35310452cce10d8afa965b086c52d4b2b863e1c12594c2c705352c9610e819696470c7c17683e587960bc207bc29d07420bcc17740ab81ee02aa198c33107c9075624081d4952b10c454a4a8b8812003c1bc82a88253123c1a8412782520a1c0934a438036290a39dc00b0e750efe21a83be90bf12145454423890a217a104c209084507e613781f8964309e429d4b1f841613ca58ec48f0345)) (q (ReplayFast.packedGroup 6 0xd640c640ab800a03ec04781cd0006025410281cb04960e8406483fd0802009c28e83dd050a01cc05580b9020e18f434e8675016e13ec0c34107840a13bc1fe80fb0396092c200802707421474047834f00e6041c323867f016e06340c3833f09fa1a8426686ae820f08142778b7907fa03ec0e5824b0802009c1d0851d011e0d3c142827d00e6000c00281070c6a05ec05a861f01e2026c04c812509b219ac315853d14fa042c5e4417b830e05045fe410788020e841a78003016e052427d818d123a0d6449b84c1060203e600e8598817300141d080c907fa100428e834f000602542fe86170c1a181427d8187017217e404d81250c1e17ec19f89f30f86269a055c00501f6023c0e68003012a08140e5824b074203240408027015603e430a86170926183207cc08f004e092c07c83fd08020e8428e834f04720a1413e807301ea02dc11f855d0ac2152408386470d5a1a742a2839b030e13f4357853b097a063419f86a1101219bc0f8825d04f613940bd840d08f61aaa0c6c0fb1841061e0a08908820f13ec48481410c7a124c32240f98cfe19f424986748157001407d808f039a000c04a82050396092c1d080c907fa1004013851d07ba08e4142827d00e602ac1828107029218d433f867d0cea150c1cd81870d0213dc07c4187800a0ff41d082f10a7a0c8c22b807d01e219ec2ed861d067600ec54f414981f602dc4a9821b1251041e1fe8401074214742fe86170c0a13ec07cc9b1028e211a055c005074203241fe84010a3a0d3c001809515322f2407c81070102000c00280b5016e187c04d8099024a02aa07cc943128e0e9c4a940ab8cfe19f433a86770cd618ac19f81f1022a164a013c08f000603ec12a83db004e07345bb81ca804f0f341fe800507ae0bbc200808f069e0f6c12a8073034a03ec24884a50a52009c0e480810156052407c80c704da032207cc0fb039e2a6407c8bc88293100404783cd069e0f5c294807304aa0f6c24884a5004e03ec0e4808101560ff400282ef046203245e48a99034a03e607c8107828217f207cc1410c7a191431a839b047e15742a4810303ee045427340ab81f6190435286970d121844122839b007e03d406a855d0ac2152407c8231015619e207cc54504b60a04092862f02ee07dc13d40ab851205bc05581f70c5e063421e86a28157151407d827b09c6097425e81e90cd9009e001800500a20ff417783f7055610041a780fb04fe0a1c0f58203040a07ec0e282310192009c32085f50d2e1a243088085007e1f8c03bc2f70fc1009e001800500a22a645e480270bfa18542fd85e50c0618142a281770226097411e80aa804f01fc5e48a99004e175c2ee85df0ba21754122803f0226156a013c3f700060aac5158bc91532027403b80f90cea17cc31680b7004e1caa07cc08506b6179c0898730813b00ec01e863880ef1f8c3f383ad0fb101ce03b807307ae0f6c2d0407784a2023c00180fb039a2a4c143820516ea0522039c251011e10041fb80fb0962081c0e48073074201dc5f7814c80ef2dec04e80f5061e023c07d825108020fdc2588207039201cc04084910b2a04dc0d283fd050205bc0c48181030e053418282d5020e10ac278870300ee1a7435580f90a8e0cec193858308c61334350407781f615442af85610a96171c52a84f509f608c4315867b0ce20cec014807685ab03ec2f185510ac2171c52a84f509f608c42ed4107811e165407d825108020fdc258820703920204039830f013a06240c08187029a0c140b7828101ea0f641d0834f092204dc00281070aa2157c2b0854b0b8e295427a84fb046219ec064833b095201da083c3f7011e2a4420083a1069e12440d2869d0d56151c19d85830d4203e416a82b708520e3a07cc6570d560ff4232869514b2016c227810510c502761ec830f0c26185c2a1808f0c1a03ec128840107ee12c410381c90006025403983a101021244002814d16f62a440248305050206040c385d3072e17fc2fd80f90676160c307809d0c0e133c21481e90c06026c08380c70be1133e2ff85d308020ff427882d5099e13343058a590c06145402d810710f902762fd85d30c260fdc1608029082210ac3c9809d020e180a187c18b16f501ce039830f07b20f2c308430f81f60944200808f07ee12c410381c9029a037c187407381f60944200808f07ee12c410381c90102124406680730d4e0f2c2d04073819a1654128800501f615442af8561029a2dec2a585c7061e0a040c48181031629541e585e10ca61a8c27a80730462014c02b80c901e2188a2cac0390299160e1ef833f072216542c145f1880208dc1fe80fb045e2b9c5e4408f87aa0f4404785a1861e0532254c4f509f62a645e481130c550e5e07d84f509f608c4302430f800600140278bc500a1023e1ea830f0bfa0f4c32383d10c720ff4001800500a20f2459d80fb0872190c04781cd185612a4613836908f20e5c17f82fb11ca25ec0678afb125e08340644397872e0bf440143978c8e10e4321864108020ff417b82e1105e18ec1d384570a2a20d217ec40107fa03ec4138b3315f6210c106851c811f0f5418785fd07a6191c1248543079219041e886390006001402883fd167602041bb837506d6023c2f485f105fa191c21c86430c8210041fe837d05ee0b84419863b0a46299c41a883108ae) (q (ReplayFast.packedGroup 6 0x23c1fb803b0962081c33c867b09ee1a04056c9a3164209e45ea82890a7a06140c7845700d102a60e28057048e0014046803d079601f40648401046e009c04783f7007612c41038003185607dc0f88305024a02a42aa85af01a6035410f823c815302b427d85f5015218ba056c003000a19e42f6862b095202b20f8c2470006001411f855d0aae04940f885ed0c5602a6042839d03ea02a211fc003000a03540f8823d810a17b20fbc401004e023c1fb803b0962081c05741f181f605e20e2c057048e023401e83cb00fa100411b8027011e0fdc01d84b1040e124452a85bd0b8e165c2b080d301aa020404281c5015e17d20e2c003000a02dc05a85ed0c3e026c33b83df067e0e441c1801d13e5015e01e83cb080208dc046803b0922009c039808f0c8e18f40e280568397034c56e8a5480fb001407d807c838b01cc0138647011a17f4124803d07961904200808f07ee00ec2588207092200141fe80fb09ea2b9c28a8a55049609bc2e381c9045e15840408573018d015e00280fb00ae18d403ec24b17d5015e32085fd000a03ec10680b709f6032452a892b129216f42e38215067e15942b0863f047e02142f4809b0c320f8c074403d811a009c039808f00060fdc00282ab07ba014402b807d0c72191c2fe8635038a00f42eb81cb0872190c0c781f708f1072e1dc83bd01f60bfc17d8a07043224ba0e2c073004e01f4323808d0bfa092402b8635011e18f431c83f70006001402883dd0556100401d84b1040e12440e284f514aa171c2b080d50102021405785e8838b092407d817b01620eec06985610b8e149c10d88aa82f705e441582190ff105e610f821b0fd901f602b83f700e6009c0018005011a014404783dd055601f430b868f0cfe00fc08383bb077202ac10f82f0820f0504061c7ff05ee200a055c1410fd101f603e8057087e0234001800500e601440a283230ce501f602b843f0ce60234304802700761244001800500e6014403e824709ea29542e3856108761a2c0a280d5010230ac23c84590256193203ec40107fa145c21f86730d2213e40a282f080af009c04681071852041c07d824b015608c4135826f0502009c047808d07ba073c06180b108020fdc01d84b1040e07240408003000a01cc028824501a215642b28179087e1abc312865701d6014c02b807d0bc505e634886210c9a03ac029805700fa1772083c0fb049602ac118826f04b6009c047808d07ba073c06180b108020fdc01d84b1040e072404080730c8e17f4324861904920fac13340ab849601cc013808f011a0f7401d849101f613d428983bd045e0a04136826b0156191c2fe86490c3218c452a85bd153616dc224844d08f2190a055c14501f6092c013808f011a0f741de822f04da0a0412d851309ea10041fb803b0962081c0e48081092230a412280d50ab2158454d85c70156295434740ab887a10fc35586af0c4a11e41f584490a6902362008027011e0fdc01d84b1040e01cc0d283fd01f6094c1ec83cf0392036406f808d045e073c1378514811b0ff4200851d011a0e3c31a408d88020d3c1fb8003055602343238179020d02361fb8401069e000c155808d0156041a046c3fd000a0bbc200834f0c82041454c403b804e01cc0478401000a0ff407d81cd0076094c1ec83cf01b2037c04681cb069e0bbc13f81eb040e080c117851d02f6191c32085e90c7a18d4322862717922a6427d839d0482124c08a857882f70ff4200851d069e0fdc00182ab071e041c055817987fa001417786a7028e2a62083c3fd000a0bbc17881070d1e1a9c54c8a2b05ee0bf2083c43f09f61a22055c3fd000a0bbc0a3843f15321a2201dc0fb039a009c039808f0802000c1fe8095040a072c142824b0076147428b83cb0156191c347867f087a1aac23c84590256195a055c003000a01cc1fe80fb011e073404a82050396092c2008027007614741e58051020e0a1404080ab0b8e15842a8809d038a07c2055c3fd00e6009c07d808f039a000c04a82050396092c200803b0a3a0f2c28b84f5020e0a1452a81790c7218f421c84930c861914055847882f310fc21d86870d16124c23c868d015714dc277403b820e02ac07d808f039a000c04a82050396092c11c82850102009c03983f702f22a9c54886a70c8219e403f85e100762b8c2b082f10b8e0c3a0bcc10701ea02ac07d808f039a000c04a82050396092c11c828504fa020401380730802001411e823707961a9c06486410d2e19e42a181790072013406a856305aa188c059817a85ab03c402f809b15621a4c34f82d706621a120bcc08100fe178401d817915c615842e382d5085202cc3118099024a19b4317825d03de1612214c7ef06b21fd21cbc27b0ac2034211ec0fb011e07340018095040a072c125802700e60014028823d071e0514191c32305e10e3e33f843f0ce50c8e07d814104361ff2187c52305a90bc60a0880c85ab03ec293821b105108f6039802700060014028810701f6023c0e68095040a072c11c8285010218e4323863d0872190c23d8479081a07dc06a855d0a9208f414a8637024a108431386450736124c3cf423d9066148c41a41f78c7203ec01e82ff05f6175c03e89a9145e281c599897a83e301fc2eb41c5807e01fc2ee414981da0312083c0ab004e01cc2fe8611079630a205cc0b70292) (ReplayFast.packedGroup 6 0xc1fb800507fa053455780770c8e10e432180d5013a0aac25c817b05fe28b405488e682f7009c001800507fa21043f280a985de0f3c04b409d955e00141fe8b3b013a0a4c17f80a906ee210204ec14d07aa17f41fe8005167605ec04e87d50bad05ee420882d06f21f8a06ac14d02822abc04681ad00ee191c21c8643035206bc013818505ee05ec1e483d50c8217f417080d50c7615842e38a5509ea086c27b86350c9209bc22b853c82f7100400183f7055612e44194077804e000c1fb800507fa0f341e983db05de0aac04b80a9030a01da054c7e305fe2392046c027000600141fe80fb015205ec04683d7079a0f4c1ed807305de025c0a688dd028202ca0bdc0a9004e100400183f701f605ec1eb83d907a212e43308097028218cc0a68305060e281c46e835f143505ee013817b00e605340a0863282f7009c32f80a90802000c1fb80fb0cd210e421f86650c66062c0a6814b0506095c126860101be0f2455384b90cc2025c0c388dd11b623840bd83b30a460d645114187804e021405785ea815302a401381410c66061c1e583d707b215a406f4187829a009c200800307ee03ec32f807305ee19a421c86650316052c12b824d01be0f2455384b90cc2025c46d8a0d06ba148c50483b51421037e32d86010cd2100400283fd01f6198c064851d016e13ec49540a980060fdc07d80df015206140a08aaf08160aac1b98375105206dc3ef4185828e0bec55740a981be1004001800507fa01cc0548185010206dc1a983c907aa0144027818902960934064851d030e0dcc1b4840107fa147407d818d1432247a0c6c0fb024a050c511418781f603a45128125875a0492039c003000a0f6c028804f04b201ca0c2c0df07ee000c1558027080203ec05484b9036e283417b868706b602245108609079e0d3a06fc02708020fdc07d82f3046e0f5c1ec83d1015212e40db8a21028202cc0a6830716a62832059c63d011217f2046c0a9036e009c20083f701f602341e882370972288450d814106020c14506814d17e1023605481b7004e100400183f7000a0ff407d80b301be013c02881890296093404684b906d22f441e48a170a3a032450e89230756049610f8678811b06dc04083f7000a0ff407d8a1b167629cc0bd82ef141a28941d983bb144203a41ad808c81bf009c20083f707fa03ec1ea83cf09722c2c50d40b3815206dc013840107ee00141fe80fb016612e41b98bd1140e209c0a082ff155d02ce00183f7000a0ff407d8a1b1052050459d8aaf05560bfc50640a9804e000c1fb800507fa03ec05980a9012e037c1ec83cf029a0aac17781250816281c17f8826824b050431c40a9804e10041fb80b3097203ec4708141024a148c24c80a90c7a053454888db02f623740c382f707961a1a0bdc00507fa2e6a092c02708020fdc25c80fb11c21a74323814d1522236c1ac88df046e0d3c34783b305ee2372059c00507fa03ec1a98b3b0792049405988dd1432236c1b3818511be148c1d386a6816713d41e483d507a20ff40028b3b01f60ddc1ba836b02f6148c34786a7031a285c0a083ab0c8e248c05980c8831b0bdc1d38a0882f703ec5068a1b14420bdc1d38688824b049407d83c908020ff40c3837702f628920c3c40107fa03ec471817b828205ea0c2c37306ea2382092c3c907fa100407d8491028204940bd80a8824b0f241fe800516760d4c1ba814108020ff407d8125143a05ee2b4851c824b050407d8a1913662844533805d141628dc50740e9916606b449440b98cc6100400283fd0cb6147406480b9145502ce1268056815b00543a840ab8316052a054c8e3035e23d2047c0fb046a19e41d683ab11d5023610f867480fb000c002824d029a013c039c1890295015e00280fb17d500f619782e1063500ee013840107ee12e400182ab07ba0edc5fd4027804e050402b4027815a02ac054803d07fa00ec03e8ae704961004013808f07ee12c410383cb0a2a09bc144808d00e6000c00280fb0ffa013403c818f0306215c0ae8654815b069401e83fd007601f41cf8ae6815700f41fe803b00fa2b9c10681a501f6065c4aa40a9828a015a03ec057028a0014046803d079601f40648057080208dc013808f07ee00ec25880a90c2e1a7433f86a7048a02dc069818d015615641d2833f09fa159435086af099a14ec590825b01d21892054c08d007a0f2c03e808f015a02a433a8697016e13ec05540ad800a023401e83cb00fa032402b8401046e181430880ad060a0492056c0fb02f502ae002808d007a0f2c03e80c9030e015a054c057048e00f41e58401004e023c1fb803b0962081c07d81c5015202ac0e4827d015a13ec27c86230d520984059853b01a613342ac869f0aca0f9c07440ad81f61004013808f07ee00ec2588207038a02a405581c904fa015c123808d007a0f2c03e86790c3a13dc1f180b50d02034c29d8559097a13342cb8677067e0e441c240ab800a023401e83cb00fa032402b8401046e009c04783f7007612c41038073038e10ec05686790c3a02d40558b71024b050454c40ad8006001427d84f90d46188c35480b3015601340c7828904ee04ac32940a9838a0014046803d079601f406480570802009c04783f7007612c410380a9038e10ec09284fb09f21a8c05686a8824b0014046803d079601f40648401004e))))) (q (q (q (ReplayFast.packedGroup 6 0x30a44058237152202e2024c085007603ec200802707ee12e401589750006023404b88c303561a743068049028a10fc4058687079608dc1828697134a266c1d383a90395012631e8049010a009c001808d012e10041fb84b9007600ac461860d010617cc0558283015d012604280270006023404b840107ee12e401d802b1186183434e80fb12ea06ac4b18699087618f421c814d00321a1c01c8237060a01244d2899b0bbe050c3db402b804e000c046809708020fdc25c8085007602dc04c8a9101721a7406a83dd013a0c1403b804d00ae093431e80d90802009c1fb84b9007602dc001808d012e026454880b9010a1a7424a869b01aa02741ee830500ee013402b828309e61034126863d0486183401c80db0162034c2ae81d904121084316868303e605dc091802b015e17ca026c085007602dc0138003011a025c20083f70972026454880b90d3a090c306803901b602c4069856101aa02741ee830500ee030c24a869b01ea150c00283fd0a2a089c0708699041218b40f980ab009a18f40c7813b08f209ec22c815b0ca1038601c843b0c7a01240a585df03021edc0ae865081b700ec05b808d010a035404e809907ba0c1403b80270006025c20083f709722a4405c869d092a1a6c1fe80fb15321454137822f050a0a0c12684ef0c7a28dc23c80d988761a6206ac0270006023404b803b016e10041fb84b901322a4405c808501f60e8406a867501b2036c4b78a7112d1036e0d88219114d036601d80b7004e000c046809708020fdc25c8099152202e406a867507961a1c04283bd077603640d8821b1189036607d896d05ee25a206ac003000a026404683cb00fa0142061c085007603ec4aa81b1116902de042803b080203ec1a783b7076a073c05a867f093219d205ac0fb016d02660138003011a025c05a80270006023404b8099029a051431e40b5810a00ec24c86170112053406d8646813b1a9c24c8696811b100401383f70972021401d8003000a0ff407d83d9079e0aac177834f011a25f44b4898312f606c445b809d01b21ffc60988fa8153202c04cc085007603ec3ed81b10ff9023620083cf069e0ff400283d905de0fdc00182ab004e12e4042803b01f602344b6899b132a06c41ac88bb0d0e027417f80c2811b10041e7834f07ee000c1ec82ab004e12e4042803b05ee1a3c3448687093202e44d280d90752241a042c0850076009c200800307ee00141fe83d7079a0f4c1ed82ab05de198c1a78661012e02e4294852b1532015c06440858076009c200800307ee00141fe80fb011a12e4330808507b20f3c15582ef0cc60d3c05c80d901c22f3454c4085804e0234330840107ee12e401d8003012e02a406a8085154e0ed405c4085811a02a406a84f5004e000c04b86010cc210041fb84b90cd200ec0028663069e0f7405c8307029a18cc06d80850bd60264063861b016a037e0a287e8813300ec01380fb013202bc32c81eb0416199c249839b0b3e258c0ed897481b705143ed40d5804e000c04b866108020fdc25c8669007603ec0e780d5069e015c14180db118a26c41ae89a681b7009c00180970c02198401d80af0bd6021429188c281ab00ec00183f7154e0edc05c40a9804e000c04680970cc210041fb84b9007603ec32d80a9154e02e41da83b7016f17bc05b40b995be25f44d2835f117902de07d897704322422054c0270cb61804334803b080200141fe86630192147405b84fb1211023601d8027080200141fe83c907aa023432d80df0192147410c821b121102360138669004e0f541e8865f00fa10fc3194077880200141fe80c90a3a2a6201dc0270802000c1fb800507fa023403b80a90cd20504319814d00760f241e883d51676198c32f804f08720624332814b08f6093432d80c90a3a086410d8945123a0bdc49b82a706ce0b4c07c403b80ee009c05481410c66053401c866908020fdc07d84b90cc20274548803b0cbe0f2c11b83d900920c145fd86010bb2092405c824d02960a040c0818b045e192c33280b102ba1eda01dc3f700ee009c05481410c660534548809d0cc2100425c80390cd2023417984390cca062c23d814b081a08e412b824d0c02196c10c821b01a615742b085890b8e2954249866704121084314865d052a0e6419a82d1022600ec48640a980ee009c00183f7000a0ff41eb83cd07a601cc32f82ef055605343198147020d023e56e80d080ef0234200807707ae009c1fb83d10972000c1ec8097079605040d7800501f62d940748569019101de04681ad035e009c200800307ee01dc03980a9011e0aac25c809d11ce0bdc428808d035e1004039802707ee12e400182ab035a027447382f701f60f741a7868901b623c41d480e8811f02a403b80730802000c00283fd06a60f241ea8051009e06240a5824d0a3a286400283d50792032416f808d035a03541b9837706d223a404788ac81ab00141ea83c901920b7c04681ad035e03ec06a837506ce23d404780e881ab28cc0928934815301dc039808d035a06bc2008003000a0ff405483c907aa2cec028804f0312052c12680c90a3a035400283d5079203241fe8b3b06ee0da4458808f11dd03565b28942815301dc039808d035a06bc013840107ee0ff407d84b9013a23b458583bb16ca03a204ec0270006128203bc141011a06b40d780270802) (ReplayFast.packedGroup 6 0x4c418ec14502821ffa0b5c31f08660f440b5431b80022c8a0c5c31f0866025c1e783d905d1053e555814f03161192187c31f0a310c1e1698b4085fb170412142f185ee111a177c1c318050b8620f84f285af26cc00a879c85ab2f8c40142d183ce0952163c309054d0ade2bd8812854f054c576425592662c7c5d641a3891a068c28e84df0862289a112c52d04aa0892061c1c301850a861168b9f078a03261ec80c8852b0dec5774223837e088a142c037077d0a0e0018a9484fb0be45b6427b805e2f7a13cc28f158d09de2d28033005e1f2a0c0c017030109d600e88fc84e7259c00a878684df09bc13986e309321baa139c497092a1b92137c6d50da6124c368426d8032270a133c881136d02b6056819484c3296c10c884e838b05140e2425d8eee004c42c425b96ae1eb2118cbd7084d05760ae823110d905760ae8165139907de17b8a1905320d4c16081f684b306bc126425789d2101416b842c849b0474081424987e61152100c28b0401077e12e81de811f09240474063880e018a061c3790185091e1148bf680430ce4010419b8016066a122c47d177102ce20380b2848710145de4241851629ba11fc1470615077e0c981de83b305040ec423d858e0b1403e423985fe03fa11ac13f14cd089e0d882268463057c445422f828a299a01ec3e10079089e0d689ac841f09f45d1420b82822012104c219026900f62c7803c811f023c52a4185897e26d206cc26b01b208ba015c01d1399009e01381850055081e00e892c83f3007449d41f797aa2ab458041f5801e0dbc247820e81f7079c5fa838b03f2123c26c408b851a03ec0f3848917ea022c20141f1876e0dac1a541c1837a070414441eb87861bb438f822d157e12bc27084df04ea10c4268853e83b305143e441cb8fe220e44128b57100107262848506838f00d459141c585f61bca0d5c1650e4506a62438350834f0be45cc82e282431044090419b81ae2a8a09dc2d30275063600081878812308a0c2c113023a234202fc28d051e017c1944181803a1dca013c755004e1d320bdc9630f2e04744fb403f82f600fc3ca417b822604543e24173835e127202ac575139d0086010817300aa01d20bcc2c5110d05de27483f316022fb4216416b87920ba207cc48701f105a61b68bf28127035c049415b806a0efa070c19b01c1052e1fa84d7094e067a09dc4070b7d04de204836d09020a8c15082a8824b0fd41a6412383862912083c0af014103e61c38b4e81170fe455884d904de117404540eb8a4e170c1b140e980622eca070c24b16bd037e01883be81bb10d456640db836212ea06cc27d050a05aa06ac2ff028a111a059c2d30165034e1ec80c68187120c20484b9001e0f6c04b40b985fe227a05ac13f026101ae192806b0faa119a059c00f06ea0aa2055c2ff053102a610d87a8813b0bec52b408d86660c72031c2d306e60c04151406184ee14ea029c36701520d2c5ff800305160c2415b809d15220aac1a78567011a00041fc848b0902121c20682ef064e0ca42248053015602cc22d845f00c2018c0b480b501062c0c06e8230816b073c05a80b91282007448e40b9829a021405c80c30db21ac436080eb159e11ca061c17905f612ac36e40b98dce1b5c27e86e881670adc193832901661f5403f8463016f0a0429d40b38612019404d80ed1642118c21280b3016b23fc4918b33128902ce042814d01661dc435987f8816715dc3f48b330fd902ae055801d002e30543cb878917021dca055c0ab0162284c57a8a14816300543dd8751097502ae4ea8af513c102761b3809c81530a8c04ec3f5069d02662038a6b034e29b2046c2db054501f6239855300f902160a080de81072a7455a407d8676309203bc141028a2002039cbe510e501ae192806b057d015e5c482aa80a305144b8804d89f604ca024c38916760d2a01fc9f5023a258201dc7890f2e06bc3b9402b916a045c45f4027822a1d3a002c27301e1000e0268003005600fc1fe8005004e2cec1e88085007603ec0a280490c720dd417d8056809b009c0018373009300ac01f83fd000a009c59d83d10076051431c82ff05f625ea001c3fd004e0f44015803f000600141ea805116760d4c01d8803009228643ff40498006001401383d107aa00ac01f805100760dcc1ba80a88057009c1e4802b009201340928027079230141b583fd000a2cec042803b01f6015e4b688bb0362266a026c027079200ac602836b08020ff41e9851d010a00ec07d8977118a06c44d84049804e0f240158c0506d600141ea80c9010a00ec07d88f9120e06c4453403f804e0f541e8807c80570ff4002802716760f541e983c900761004064851d00ee02d433c40278076009c200800307ee00ac1eb83cd07b60aac1a78097009202e401f863d00e6053201fc02b07ae00ec1fb80030556009c1ed809708020f341a7804901721a1c3068005026e00fc02880a88093100401583cd069e0ff400283d705de0fdc00182ab07b600ec294852b00e6015c0a680c9153218443448641007e041a015c0850076009c200800307ee12e404680970056230c024804d0166020c05c8a910299020e04280270006023404b840107ee12e401d802b1186012404480fb069e0edc1da81cf016a1812026c085004e000c046809708020fdc25c803b0056230c0248089028a)) (q (ReplayFast.packedGroup 6 0x18414b820701f224c214bc261052e0bdc5b7893b113e1d9a045c48903ce0e343818b4701150a5e0308261166a286212dc01506c61dc2124c25b11f902de2e78261016e092441b8451052d09561c6872482970e340f3814b0115078e1c6870304aa108c0f182e082b3002c1c340b780c20564130824903ee0c72001c003016d09e600182788483000c12041dd80060772041c00301050e460018a388403000c100438f800616021c3c00314990e160018ad08707000c5434377800615aa1b5c003100d0da60018ada86cb000c55a430f8006172a186c00315510c0600185b285fb000c55240c180060302079c00301e50026001800885d3000c2014159840605642d34129871604a20acc061090a1c5204dc4ad05f90186030809b01b7245428688f6813701843ae806112360d2c130809b1226036c48e818b069a243a06dc05d1235026e030809b06960b4c20b409b802e243a04ac379098d01861b4830106960c2c04d806105d2098406d840904c200543b487710ebe04541d3834517220d4c3a580950acd036e18682d3151600543af874b035a12ea030c30b01b609841a5830101360cf41e3801500c21dc41d381270eda1da426e811509da1b3a08dc7b90e022602030c4830812049c06180150ed21dc43a58115020601844c040db8696026c1808261061a0b4c00a82bd0ee1026e185834b01360d9418780db002a056400e811a82b3076c3af40db81b60496092838902b10d96185834b06020d9404d820304d60dac41b8115003a22bc38e893e86eb1da43b68b870e950dae247800f06de08dc152c2db0549026e101830106960c2c04d836586ca0dac2d3430f928e0c3c492436b86d602cc06dc0150ebe1db406d874a86cb169c199836b0132080c235840703ea00543b6874b0a461c6c220872b05e60d921b5c203010f0b4c203836d010e0f2c151430186020da2174c2e9002a0c3c3af42b9857207521a5c34b0d6d01360a0804d088d0da600a876e861b0ca41a6830c857b1c2c15e43638ed61d7c1a7c15f0e450d361c0858a86970d2c13082f70492243c44f875c869709845b785a686730be414e4333802a1dc2198c48103ad0ca600e894084df0e241374327802a1da2191c2f7063f0a74172835307422ffa18ec01d14ca24fa18dc01d127a24fc5318920861f06bc25d430b802a1d6a087c12b021d0c0602e826085db299448c42e9802a1db2124cb6f04c1080e00a876683fb00543af41c9841a2fd20bbc003051611f42748ae102ee24e413f81fd0406135412484b3039214f216ac2d30e050746001880705aa13a40e842d1871a0b4404541d189d60742121c35304850976001825c825304a41e4886485ab13542888a3485730e1c04dc36d01350986130891084df120460d8a4a84d7123c38a4261802a1d9212ec40515b1096e00b875a8463212c009875a80b3206440a8059103d082e00d873e840b04fc0ecc21b0265071e10d8a7a8353006448e40a3803a04da002c0050145068600a87a4831714641848b0c82e709ac0b6416f815e07fc53b40dd81ba1c9a092c389001e0dbc09282aa82d705940af887080e711240af807282b30f2c096414f87960f441a54137826e086410f8a14826f248410d8940825b0dbc1a540dd87f20d3a06cc145041502de0068278813710242408bb5079a05a2044c2d3080e08c2043c2d3026d019e019806715d901861a98081034a022404384b709721fdc1ed86ba80b3016402e882080b31fec40e84dd00c20fd4291845302e6069440781a100b2083440b83a70a05018640e8061101e016440b83a7068a0e9c3e087dd001e0d4c155809585e61ee2030c81d0ff609643974059891e1fec02e882100b20d4c432837b15fe074c0cf81a5049a1cba02cc4dd15f9015e1c58851035101560e38433063e015402b82bb16462cac5588bdd058200dc030837b00b20c3c04a809b15e602ac3eb80130e71026e219831f17ba0aec595806100aa01645918037010a071c02b830f012a0b0416f809b01560b5204dc0ab0fd60c2c395409581362ac41bd8af3112200644e9405988f602dc4d0405780aa2c8c01b805715960c7c15d82c1006201640558845171e1fd2030c055063e10cc232806108c1015e565831f08660364174805505da0f2401b80311656025418f843300aa0c6c187805700c214ec232828108f5036602a8b2317ba0c0401b8095946220bc498808d828a2b5a02cc0ab1009015618f82bb00060a3c02a82b901ba0b7202ac1c708660c7c02c8bdd011a0c3c0b583b905d20bcc1eb809500062a3402a409b825a213a02ac2bb05820a640e6814d05760c7404d8465084209bc02a409b82a60c8a04ac2bb07ea107428e8a8508c9023618f843307720ba4180831f05ba0aea02cc31f086601641dc82e880b30bcc0c5831f1726000c18d8433038e0a3c15d8bdd07960f4418083d907ae0b740ac805909be1454234848d01b1016604a820505762ac404d82dd0582016414c825d03460234446826110fd0236046812d80322432046c01304b61e7203dc0130ee5016629c840d057601ec1608ab700061124156820d0496143c0a7828915b205bc23a8a8f02a6016414c870712f9016602c812d0282051440583590ffd016602c81d90282051400c87fa80b31b0c35a86e10dbe0fa402c808c83170c6c0b5818a8647) (q (ReplayFast.packedGroup 6 0x128c07c81b1002a076c3d741b18332087400a87b080a715b402941a9964a021e4b389fb049a1e6a029c2df0946001407c8389057e014c0438ab70612053c0308af513a5053e0f88c1880a706a41c48ab10612053c583805283530e24392416f875a297a05ec3ad043e02f2036c13505ce054c036416b8b7204ca043c087050d03c607881ad02dd012607c8a40800b09ac002804900aa07340248055000a0064009878e809305ac1cc80010e2a0fe41d9804882d706a444181a902d606c442b886b04f208d43e641ed803225520d8c1a902d6128c00c826d071e2ba448541a982d6128c15681a90362096c00c8960836306c442a838f01f2212c534886683632f3c00c838f15d223da0d4c16b094606a40d88877114603e437f88a0836300640d8838f122d06c613c8c0f103506a60b584a3035206c41c78279069e21345a887ca836321f41c780f910a629a445241a9835605ac251838f03520864394416b800a06c4002826703da00140b58871113208d43e8416b800a128c0b541b1836221720f6c00504ce128c00281ed10e2227418780f900c2226c10e8a5c83db00140b5c1ed000a00644f3816b0e4507b600c89ea839b0a0c43841b18032256a0b7c1b112c503c645a81af11a9029611388c0800b09ac13780f9014a07b420b82c1000a0cbc0b780f1039905be132885881e3076c5b78b311119001655b838907360014092816f01e202ba1ccc32b156d0cbe132888e83db006405241cd96de21fa052c26b014904b60e986f8814b128c07c80a510f6004c3cc40a58ada0e641c480a510d621b442a81d50e7e096443c40a5873215b40f6801304de1dcc3c4812d0f2e073426e8389035e2cc40e98a77014a2c8458f86f109861bba096cc1d07121e2c0078aa7025907b620684a3073100f6197803c82fb06dc209412182fa04820efc1ed03bd0e5e07a8396850f02640448479050e13ba1ccc26b07310e6e1c4814f07350e6616f839900c22adc18483b080f701ec42a43b195ea0e965e5887c87330e641d2895f13f6086c2b689cb06d22bc440c43a5871225fc55b8309074a2ccc2c343a595d6274a1cfca5312ad0e761db8c0487370edc0294399956e0c241c489bb12fe2bac4d9404d85ee0134529439386ea2c541c9825485bb00cc1c6870305ba090460c439384920ddc188806086ef05d41b14375803a09121b1cb15164d0d2e1248b15068b00543bd412b822a2974589812b08950cfe1e180830dd90cd65b08060866705d40304329803a1eca041c3d501050c9e169828b006603b41de831f81a6020c1ea82a280cf03b4033410b82161d4a18ec38d15dd0c6e0d2871e862308b40a842f596ca0182176c00d02750ba623f825c85c3007435c42d1802a1e8214dc29b0329042e0d68b9102160652084c13f02110a6e0858102844b002c18741eb80160dda0d1c29d05360d0c1a283df07260cd41d840ef81de0f0c0f5822d044a068a15cc43106d50a8e20382a285430b4c5a1429780320a0e00a874484ff0074387404b851e0f145cf83650096020a13ac0370541096e42d805510c5092600e824884ab00543ba4249840610d41f28245962a1c3a101cb1503fb00540fcc0190e7903c613f80f083ef002c13c41098202042420741e3802a1ed20ebc35b067107460998105041a07260d285c882bf047437d4087810e0ae208bc02d022d036e188874108de0cfc17340b7862e2c32051c141026608342e08b1a812b0be418f406184c2018405180b70696057c06d8095123a24641d387c111520e9c3dc834505e60d4c2634095923a025447b8b3303a2242a0afc34b0146018413a8912822f002c00440b7814623dc28680a3122a018447b8261016e242c08b890d0516101c141891702822e0c38388a90a82003c17983a30b59045e130811705da07dc1304117890a075c48940b78146018447b80a98282072409940a3848a080c05180a906360922054c1f9015201841308015063a1dc2054c203014602a405b8249022a007449087d3127d02de1228326815302dc03080a3048a0a2c05481e3050502a603082450406028c054830b022a07f408b876b04b2254208bc1670e0502a6481894d124e06bc0ca81d3071a217c12a40a383f2080c13080b7048a045c0af833d078e096c0548115039e049c19483a701461b32054c33d04c223e44848a9901520b9212dc903129e2ccc4934117816e018410181f9048a049c204828b08fa0ba419e8261052e0f1c1688117022a096c382838d0e061174160841b09a5045e0e783c70eb6242454c81170bde1b32168c1cf12061da44a7892702260e9c10d86cc852f077412a830b022a0e3438182c108360a2c23e840905d22a8428483730961057e0ee8b1511fa24140af831105e909564818baf1295080e03082450296169a0fcc20304aa07e213ac3671045095605b806104aa080c122827510460dbc00a837484ab018405b836d1045080e10180f900c1052e0a582d0848b02dc03082d50b4d025604a837907ae2f520bbc2d302ed081e243882307162d320e8c48916322fd40f3824b03a102de05b806105c2095410340b7816e0a5c030826105c223ec199891f048a24d40d78c090ec1091612289368667022c10342e1816e0a5c1708260863b1e0458642459302162c1a9837b17aa0914290852f09fd0b865ec8332852f) (ReplayFast.packedGroup 6 0x4741668418829700340c340c9835e2c2201bc3c5173e00dc064412d80222302084c1810022263206ec44502220b04202846b085503660a081d0817f01743c240b7802226ba053caf3043e0eac05f837b01ca04b4053407b82ea267a03cc13f02d501b61e48096808f05040b54011830200440028959002200b6002827e802301b40fe84490022011c0368345005a06441c9406d80da0494224808b005901b62248011008e256c02e8964808f11240928011183e011a008c01102121df2008c01100f607f4008c125005a01b400882df00c201e41398b45044e28a203cc2df1532018413980b7043e2d142828964802301b409280790021022e045814a8023036406e8011168a229c53f88fa80230e8454c8321006a0e14175830500210376462899f03d2261206cc967044e28a447b4079824a00b403c80b785aa052a03cc27300f22d14185407992ca2f0c47b406d80da09cc3858c1880db0494016816d064201e2016c02d000a0492016c02d0091011e124807a805b07c40238125016e0364016806d05be01845ce80dc816f07b4124895c80db307c0ea402d81b204940238c1f00c207b40b682a10752086405f80e5005a29243b9402d875200544af80b7005a01b206cc1f1008e049406c8be103da079c3a680cb0eed079e60f81ed183e075400a80dd92ae089c50c40d9824a011c60f80d90ef60c9c3bf8369038a1cb206cc125008e0c9c60f80dd06d2036405bc1c5016d075645d80cb12f5036602e82dd1355011e0c08047010b001414f4047810a011c434823103ce2ba439e408583e2075406c808503db00944ca408583da0364042822902d903660f6804701b217bc524895c81b3075404281ed008e03640fc8bc081b323ec0f488a6810b07540238085004a2654480800301b22e2a042c047039e07b40ea8085148e05b210ec1451005021619080030a3211dc0428ab103f30dec5794085829a021448185ef08da1b5a0f6c977134e011c48481d5030208640ba899f03da000c2bf880c83ab06044c4804711fa264c45c83ab03aa29fc4bc41d5830225ac45c8989008e23f40ea81811326261c4c08353178e263c20481f9001a0aac1798b6083ab06044c9804711fa07e40c0896b1172264c4c4804711fa2f1c4c7840903a907e603b8ad6809301240f3c013002a215205bc0150ff501260fc8772808f011c0f3821d0092009413983a717422cfc05b421d83ce011c10e81f1004a09cc114c981044e00545c28776844f22d41ad8956843b079c02381f104e600941d380f314f2019a0f3c047030225ac0c08993043626241d38ba110b60b9c1638134808f011c0248869043606ac5248854808f079c023816c83e31dd400a8954808f07c4190803305fa011c00841f1830225ac4c9834f12b107b64c989a7130a23140f4c32115c9079e0b68181053e0786190800300cd076603b813282e70a441c580ed022e1e8a0b6c77b01bb00544ad40d385220cfa041c03505220f0407680d30106037203cc0ed0e6a1e9c0c1816d04520542023c28f06ca03b401b87350f4e011c03c8173018902de42a80b712cd07565398353145107360a281d8836310242408c1682cf003c14581668353148c2214167806a0022092c27f143d041e58c81e701da07840e1810681f70f041b38bfe810f123c1c580fb06a1008e58a8087024a008c012851902ce0c245868a0482cf021c16f87990046049401282a100c2004c193887a824b049404389f9023a008c01282df051a09645c88a010026235c204837910f6003c2b382f306ca0cd2092c799010f008c0438519061201740928025161a009428c830900020b4c16f828d0542004c173806110fa0e84076831e810f0174092802502ce004c0d682df03522e440ca8061023a074c0438875052a162a0b3c05d0046059c0128a4705be0a3443e88d9001e0d941994167802604920a7c11d02cd049602e8025148e1e6a011cb150045042e1ac83388047042c16f8025051a008c0ba80610b760d6c0928013029e2db417c87cb104209dc076821b074e01b20a7c30111b2086c1d387a90f710496146874f04fa0c04397402385be042c0928025051a05d40308023029e0df45b6414f8602017446b412580ba1e62085c78b051a042c4e9821b002621b4092811715e22042092ca611191042e02e89d0804706b41ad80228003000409d4025800a00945938005004a2572084c01512b9009601281250216042400a814e8213001440b813f0f22004c439803304822be44674025824a04240858015000a272440b86fb004a265a085c125021200140858b83002a233a085c22502490426002828d0f22042439883010215007e021801f0df50496002812512ba06860028b26829f001458a8790824b0b7c17a40f98e421c12047c08f008902b609f826280ff1c8c08686f880a70e345d3404983da215a002c26b071200145e0807f00a60124130407f8712053c002404980a601fc16880f900a609bc25180ad133a28fc5c08048815b297400a821d0f7d01fe02989b704de014c25189eb12b62e044f4405384d615b402982df094601fc0568061062a0682056c0ad00ff001407c8389051a03b401983650eae2bbc0ff81e9050209c413480650e1a01fa056c05301f20e240d881d5024a02b400a875105361e12056c1db015906c616f806100a6)))) (q (q (ReplayFast.packedGroup 6 0x7e113895b04d601e44e3801f046a279200fc079138e0934466897f06f6007c59e89e880f309ac04b80790b75025e135827912b626dc149886113aa02ac43080dd13a901e6139835913d20d6c466835312b60bbc0e181230906025c0058815090601e204bc4050972093c134809710c22754146825d0182142c119427384e6256a06ec15901b909e606588cc84e727940b5878e8277098c08d401f8276205409f878f046a279400b89d505a60dcc15182f3003d08d609d881502be1e3a09dc235001a04ec135425987fe0c02126c24d046b256c11a89e4849b02cc135423596ba1e3a113c9e3000a09aa0bbc0130235055608d828d051e0cb40aa864e800f001c5f34171803605944ed415582aa275418b89da82ab0c6418989e6829f097c0b88ad48237046c436814f10e20bdc171829906120b0415782bb10dd046e0bb887502aa08d408d886b04f6212439f8ba5009105de11a804902aa053c438811b02ee008c435415584f61d1c424827310e60d740aa8875029e21c413f822710f62da43e08981034a0ea443e871f1099089e0aa8235011609fa0aac14f10e2096411a414f844e09cc439814f001e2124024815510fa2ccc4358231008e120c3a3414f829e08d2118c35d04610556126827710da1cfc024886b17060554424424d849a1f2c0018226849b01242468078844f09dc436411b8812046c1138c0d10e201740bb887a844f046c024848305a6093443881a1044d09361398873057a21f2113c0790f95046e43a811b001a01243e5815f0e7d046e08d8871029f1cfc1138048823709cc4398409029e0e4408d414f809221d4204814f10fa1cfc204827310e6047c126831b1099053e43b887504e621cc4c083530552053c39f4227844e1f2c0a3813b169621d20aac27902a909ee11a8279816621d439f8049023a09e437d87ca84f30a2c139887300060c0443881751099096620382d304e621cc14582df04b221ac15d8309161a0cac1c1887c84b3124413c886d04b20b5413d427f90d6096639f825910e909ee011804884f31d1c1398bab10e509de13b873f03ee1f2c17f81450b3509de424827310e62a0c065886e84e7001411a425984b20122138c005040608d2136c01502a908fe0c48b6683f707ec5fc4155802e05520fcc01112c1044e0028a42816f00cc0344063802a1e1c0fc801500c6005402a87bf0f4a2ec40114063832204b43cd401980320a4c05b806302262e44096411380d60a4c05b826d000608fc3f34063822a044c3e34019802a018c16980190e920aec07983090aee1ce2031c271002a018c3df427185a61c0c14382d31682015414b829305a609c4011812c84e302dc5a0804884db1ec4035875884af003c13341f586ca1d720f5c0170f2500f616283810686006c1aa8347056a00f414c407f80fe04b20b9c04b02e60034001830f05e905ce0a0828d02e60c040fa8257002607aa12bcaf90e9d05ce0a0838d02e6095c382832105e9095e0a0801310da07ac5d381f710e107ae57c884882e71e2c57c8ba70e9e07dc3c7404b809605cc0c3ca4301e621ba0b9c04b001a0a2c186801716ca1d72025c1eb0282290c437804b13ae05cc5c5890e80970504521886f0f1a27145b2890f01da012c4ea82f712e62d4c4ec88cb013609ec0c389dc8097012c59989e083d7095c00b8b8316ca1d3c0f5875c84af005c3ca87910f160504587849f02221e5c082826d04ae1e4a137cb65170622a208dc11b10f9037606e878e804b001401289e284db069423682c511122df420a8353096909ae43089d481bb004c43840ab902a271c3c7800513c6300424f816b028e1bec05589e901ba27920aac15510dd082e00b820a84cf005c3a74265802e1e6212aca43046b2a0c437422993c2087600b879a83d31e5c0098878834300340d0412d962a04b20d0c303074504b612a8375046a01240d08265064204b410e822905de0834524805507dd04b6024805503d204b2132c26500aa098211ac04906ea08d4133815904c1099e1a28267002a09f4396426784c2099603581b284c300441f740b7930a01ac05b4235846a01241ba8b4105820984133815904ca2a5c45d426780922d0416082670156200a133c04916d62d02130c04906ea08d4130826701e625ea133c26100920a340ba8061181600340d94261868a012412dc1750396018211ac375000a0d8a118c1b7131508a600a8782844f00c417e421d86b21de2028c2fb00a107f600282e083eb0e3460c41cb864a019a09bc0d7005e2fa4384405180a20b9203dc43505d101ae58a802d00f62c5412480490516003c1ba836500c204dc1c3837704922c54024896d100608742bf840f14ce08340a9899900d61bf209bc07b162a0924024828b001e0dd41b2806103aa05d41a5407b80f604dc0fa8407039504de0fe80f3026d072e1b78005001e089c1fa8a8107960a9209bc07b001e07f40d8800505160d9400e81370afe072a113c36f000a003c16d82a883fb01ec00281fc82db05b444b407b962a01ea0fec019167107e600c80150e9107c60b3804880f701ec13f41ed86ca018203dc04902ce0124145800f06ca018454c80f300f607c410f81ec83e32e54172407b80f6269a0f6c21d0265079e149837c83ab00140f6407780ee299a0e8c14705fe010a0c3c20d14b505b600987bc82d7) (ReplayFast.packedGroup 6 0x2b40a440e580fe28f407281e282ab25644c986ff1321054600282910092045c084414d80fe1ef20a5c137000a0a4400a826d00bf004c08b805e827b0a4400b87cf003606b4102811b0e5e04e608b874e824f060400e810380760644002801702060b7c041815b0286073c10d8a5b00a6002c3e7813305b21e2c093879301fa0b143654103820600741ab801d0272014c198801e827300ec00e8103002e0a440d78b090272045c1ab879302fa1d3a09cc01d0af5040e00e803b040e002c07980530192016201dc01d0302005c0a5820b081a00ec37a86f70522040c0d6874f022e0dc439783a1157208140a14103820a040c0ca8197027a04e40f78b4880771bd437b819100a600ec53a8a5b1662040c09e8139042a0e520a5c1910302052c00e80170f16002c079803b16121cba0a5c01d0415034e069801282930b7c0a3c20b0287007c0ad80128277001419e805b00d625e202fc05f0f9d04de0028184825702b44ab4113867a028c02d40f9828e0bfc2da81050932111a071c81b000e234a050c0a10e5d030606088d081bb23240038810819f1e244b989ba8183206400389148143001c3a740658072244a020c0dd05e100e640b8007119d004e060800192ce08a401c89f300821e6c0098001023500e64e9896700ca00e402081a7003d0196032882080830874020882113c202844e9803912cd02863cd80f900aa27fc0208821064214644b389fb024e11dc0a3811d08da053436440418082274c032c1130451010607983a48073278400289f3007223641ad80408073278403289c30072007c17c80a08073278403289c3007204fc0678b8b1239033e07c80918642019a032c06500a6070c601820d15e1000609580f3104204fc0008821027e024409940018f36003c46c80f310420cf400f891d17920f1c00080cf13f6049c08e86bf01c61b1a095c01f006605d448e404193c20014020406593c200144f9835900c9044e00289f30b7600144f9835b11b2056407c401980aa006207cc203074903b60e3812c81cb04ac09640e183ba080205dcba9025901964f080418b7627ca000c3a9019e04fc02080bb016a005c03780e502a627840008064806700cc17e40dd81360a74082849900a5035e02a81d4819b01540fc40c589b6132204bc097003d02ae0558053018a031e2418046818b2d944d940ab82822d5c4d98ad701b2274a04bc2ad0156028201fc0af0e0e0b7c011817316ca018401187110df600fc0b28096815f1e245ae89ba80b72574002895880870c24021813100de016c0a980ae816f02dc57b8798816f0a2c1b2800f0e9d02be05b811a813f22d417b809f118e028607c8022813f022c46b8a53000a233c1d3805d11b1013e4dd82b9137900be00285aa8017002c240823680170db42048169066e0034027802f001612041e6839d097201840d28b25025a007c0b7880e809f0ecc0b4402f805e06f41b68bff001613d424081b1015e07940e0804f163a2b4c050404f805e0db44328bff000a06c400583b302960f3c0c8818d01c2027c0628061018e04b4027801e818f007400b886102de1cba017c36d17fe120420483cd0971002e017800b01830014114402f801600bc049c11304e100be079802e80bf232c0d689b4805f00140ad836d0dda01840d8801f005e013e40988cb14a22562017c15b06da1bb403081b10302007c00b872f14a21d3a005c01d162a00143874007805e001c39d83cb0016013c384824b026d002e003873b07960894005402f800e1cec1e887368017002c01780d7018e001c0cd80c1019a08ac0c1818f06020fec02f84650125033600383d10e75030601780d71575002e01780d7018e03b41014007841e001c005830f04060952049c11b02e20552003c02f000e094407681fb0512146c11f400781da001a027c259009e030404980d7005e088c123819f03fe0a22060c0d7005e06ec0df8259048e0a24027c04f01ae00bc1e580c701da02b4005811b061e290a027c0d7005e002c02781890e7502b60c8812c81570bdc1be89c5148e05042b480ab07421eaa055c02302e6147c3cd80131762046a04bc2dd023501c626484cb092e13f41a0406d80e2055c0b083970081014e4b187970d7a277402989fd00aa007c04b80ab139e01b41838176815700141d78a18812f02ac40e805313fa1af44ee8055003e025c13e89ce81571af44ee879702b205da04bc2410d7a27743cb800116ba27da029c96300da1e5c0bb807913e21af44ee8097003e014c40e81a1051a2f0408b837b17f60d0a029c6bd13ba025c00f879700a6258c09f80130236307c56b8a02812f1af44ee805300f227c41d480970156207455c82a1139d02ae35e89dd012e014c3cb807913e2004c08d828d05da045c5fd8142812f258c036c17b161d014e48c896300a601b435e89dd0156207409f8097027502ae00289f1051a273c1808bfb0b75025e019809702a62d9c0378963027e04cc1068041019a052204bc0b512c501b6036811b12c60da4056881c80db280c4b180f3103a1af44ee800513e2078400f818b02f61bea003c1170016035c036800680a707a448c803300a6273c1888241137e03c40cb8091841a0542029c91901da00cc4b186bd13ba2f8417e801f00a6008c4df848d157a08b438f825315120242029cbe100a6007a03cc0050d89)) (q (ReplayFast.packedGroup 6 0x31c0c2404f848a014c1228959001200f401580130e36232c007828b027e04cc10f890f16120d9408d81b5016a084c38c806d0f1900ae122802b00a609144ac8009007a04fc099820d01922c240e48184805713d41228959001200f409f84910056232c2d180c305e626d45b2808f180d00ae015824517062562015c245030a03644ac400980121c3c58a8009800a002416f89d7030e27145aa802b11950026004801f009e000c4e2404f8012007c018804f0026015c0fb88ca80af001421a80f713ad013e0028009009e27144eb89590f1a09b45c7890f000e232c1ad834306f63062027c0090006007a004c009065100f64098b15100100360eb88ca80130054124814c800304b43c68009025a007c000804f0f321bdc37a803d001a1e2a01ec009025a013c00f879907021dcc2d880610f1202dc025400d81b600f2000c005009e04b40048799003e1e4c3c68789001a1e2c1a68bdb0002014c59b82b300c22d643a7400d803e1dcc3c48407001a0a2c08f81f4809f001409687908013013c02b8009025a1e3402d8b370f120e045618053080a0d0c1a9874f0246070c0e980c5162d016e002879080af04b43c587890ee60e14006c00f001a1d3c397813f008b2acc0254009808a002409687988013049401a812d0f1a1e243c580050f220a3c004825715ee012e0638052808b00140228035009e04b43c6804b0f21013e3dd801d0f31012e36d82c507020bcc15a83091775011609687928077018c4d7402d806e243a015c00513ae007c0038b63121d00860f68048800b0014049400b8436087c4854005800a2c540168005800a287c010800b00a600ac01d801f028626a429182f3180d00ee0a082df007601840228ad700250116025848f008a0084015805d057204a440f879902be27e2025c0450042002c02982df007601845ab802b0892203c37d816f0026122c027811d0f1100ee01080450076034c0058053165a2b14407403b8016014c00280ef0026148c4b882b68043011402b804b0042028c0954021808a00ec02b804b0042044a01dc04500ae012c0158811064600ec00f4057808a001402b881302061fea02bc57f008a086410d80d3000a1fac4868021121d012e4d9880f004204da022c04b00ae016c2d4805b00ae081c132805700be01143e78012808b011402b802e80bf0a44079811700b6011402b801f01e20e74030805f00ba004a02fc3ad027a0e7a02dc04500ae007c0258207000a0a4419e89b513be016c02e805e80af012c10380050522015c248812d022e0074058405781e607f40228005003a14cc58a8331130d012e056804b02250116015803b876629f2017c05d003d00ae015802f007601142d4804b005d011600e802f800a00bc2be89da805f00bc0228baf02a10116022802f000a081c19e801f13be044c3c6805b00ba052a022c02f000a081c06f80570026277c298804500f2148c5e985010742083410f8591121d011619e848100ea011409b4075800a2ccc4ac405781be001409680150f7a1bfc3dd402f840e00bc02b8249000a04b403a81db045e20ea03ac005025a08bc37c883c80af0014409814505be098c08d814301062b5c487402f805e001400f8813028a0bec2e6402f800a01da015c02f091e00ac0238084805f00ac017800b026e015c5c68b1500a5015e01782930056001409d8108805f00bc015812d022604da022c04700b500be017802b000a01144ec89db138a256400282911706058c4f6813910250116017802b000a015c0ad8b1503c601141108151038a200202bc0050056081c0728154808b0ca400f402f805600bc101804504e2080c00281650412243c2ce8285003d0116015800513b500be0158005005e28ec44a80ed13b500be015802f000a06ac44288930e8605ac024402f800a05b2015c01d0416049c0c0814100560074017801f008a060402b801300ba02bc00e818100ea04a44fc407596ba021c3cc4057813a30440d48ab308da0302017c02f0056011400e820b03020b7c0a1814115ae015c23681a880af272c4dd80fb122901160c0802b005e0074029800b0902011402389b2808b05041318044805700ac0058057003a014a02bc1810056050402b806b06c1015e55988d311e62c14096402b805e00aa025c48f00e900be03e8057005e060402580df0119012e0c0807d00ae00bc025808d803a04f44fd404b800a2c54025801f00ba27e203ec12d005e07aa02bc02f0042005c399402f8042015c017848f091601f4588818080fb203c40d80130356011202bc057090200be0178075808e0602017c075003601f4096802e80fb0074093827680eb1144430405780ea060402b805280eb060400d829100ae046c0bc816b0271015e08a8b7c808b049c08d4021828a0bfc03a80570b6a0a64223835f0a4a03fc02280d10abe152c010407585fe0514022805701aa0bfc03a829914aa17142a58239004300842074075828a0bfc07f84450afe13e427d821705fe0a6416180b9067605fc2a180f5081e006c03a823d0a9e152c22785650b1a039c15883ec80af0bfc14e805700fa023419e82ff028a04cc223829904220b0c52780ea80fb005c17f81450b6a1b6c2238299092603fc207844500360ac403e844d0989015e00e808d028e025417c80571592270204ac0ad0292025400f4149811a) (q (ReplayFast.packedGroup 6 0x1609680018002000e0248003030200245d88007000a01ac13040058ee6005c00281f900922ec40014005800a001c005801f001e2574024800d00660cca006c005000e002c00f800f12ba0a2c00482b30041002e0f880068007002c002800303020024024800700d6003c2d1816712ba007c01982f30669002e008800b07de2582005c011000e000c0c08009009203cc02a81dd064a019c030800b0ff622d400f80bd12cd002e0c0800900aa01241928007000603cc033806103ba0afc1bd812d00762bcc06b40038016001c001806b002204b40c080090492006402a80a50f9d002e003800300d600440c08009068a01fc01d8015017d000e00180490302002400381670199000e00280070016259c0c080090092257400f8b0d0612000c199400b92ca06040048049183e00ba003c00712ae002c00f818116de0022005c005009225740068124800f001c0028b26800f06cc1ba8049001a0d1416f800700c20acc0054007836600540098049003a00240e5800716aa1d32009c3ef05be04b4009821900c200540088007045e1cb2009c2df002602ec0304013830200240968049033200540e981db063a1e12006c0350e25002e0ba8008800703cc0334001800a002c0018001008627240a0800d0012008c00f8275002604cc023820d0912120c5b989d100a606941c0801b03390036006801f0047002c00180010086011c241848d16e6014c00981b7158a0372006c00b000600040a08055008e0fe409883e502b9002e00280030002010c4e4800d05ae2e0c06e8af1039a08340098037012d000e001801f0052009c004802300160b541c68705061200fc0708b0d0025000e01380030011008e0028029004e00240a089b9004a2e0c02a88cf13de059c03981308017009c004800b003e000e02a81410006008c5c1802b0236098c5df402b804e00240b38c1f0fba073400940238052009c0048055028226f4131811b06421464057400b8052009c00481410046270402e8013026601440058369101d00a601380c7005a007c0158039007a02a4018811b01e6016417d87b9005100f600482a112fe0184143808909120dac2388abf086d00e6015802d003e009c004808b007200c408d80f304b500e60638053004e00241458141080e0e0c04c801308d606a2018c031018e014c0a08ab300b500c6015802d003e031c013800902ea01840038b5b00b100ae0028349000a031c029802700120504059802a805b031c029802d0236009c0048055028200c413187948063031c0298177005b009c004814102ce307c0098b8f03c22acc454402b9566233a013c2ad007a011c0c882ad091200aa00dc1d300e1005e00b8008800300040138141003600b40098ad7008a22a2016c0d9004d006e013801b00530364009401b82822c3c0408027005a00a40258ad702220d6429181a90ec6126c23584110582136c21780c08003009c0168141005200040038b0f020a04440d2871f0026006c02983590a4606a43b1849b08d6104416084db085e206200dc0c7004d000601381410052000402287dc8003009c0a08105034a1c7c009804d003e00a4018800904ce00240138141020a069438f8013032200b4118835b00a62ca400d811b020e0002018c04500aa038c131811b06422eda013c02d028200a40068031093e2e0c58780530072010404f801f004e015403d80e30026098c10d811b025e0c841534041807200c45c1800d028200a4003872f02d62064027801f03ce0104011404f80aa038c1318091023500e60188b6500521fac13781f700c100c60a08031002600e4005813280730034014880f005a001c06588c6806300a4407802d0062014c53280e9003d00c60068029101e05041498031003e0bdc02e80cf01362702018c07b006100b60028029007226e4002802c80730014014804709061234029801316fe00e45c789128053051402782ff020a0a64222810103e6048401480fe809f0bfc0a28057009e007c2a0870680af003407c804a809f0504131811b006a0c84207815300d201bc0e8403183ee0924018804f086a017c0578b8300ae232202fc2490062013c21a8275008603dc02dc8d116ba1d3a02bcb0f01ee009a027c00504920d22021c0ab121900ae004801b002e000408d400d801200ac2d5803d06ae005c2a6800d0026081405080a70b590036004800d0b56006c08d801f16ca2bec2d6820d078a2c0a01ec0090b52003400f8b830012006c00b811b006a09043a7402d97062d94032400d80120034015c005059d003616f8009001a005c15980610e5e0da4050854d0f15003600485a9027e0b7c17d8b6505c6010c0304009801200f41228959027e00ac4e2804f005a0be400689b504320b8c021890e801b0014122802b138a002401e89d7005a042c029804f041a0bbc006402d800a09143c6801f009e08344ac802b138a002401e813f0e321c5c4eb81050df6069411d81f3023202d40a7825f0ade15c459781df00ae277c0168185008a17240dc80130ec601c416482cb06fe0fc2016c04f041a09144ac8009007a081410c802d0025015e00282450f1a275c4ac8009007a00ac4e2813f020a013c37d87170e3202d40f9823b029e15c40ef811d13b206941068bf5136a2cc410282190346090c029404f80120762015c245009e256401580131666) (ReplayFast.packedGroup 1 0x6001400080070536002407e810f033100260018001000a0a6c08681930269001e0008b130005))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21074 : (runProg 6 (evenMask 217) (s21074,get4 s21074 0) p21074).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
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
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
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
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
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
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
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
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2479 := (m.upC 47 1 [45, 63] (by decide))
  have Z2480 := (m.upC 47 1 [45, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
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
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3140 := (m.upC 60 1 [61, 52, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3146 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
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
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 44] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 62] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5973 := (m.poolC false [3, 17] [15] 0 0 (by decide))
  have Z5977 := (m.poolC false [3, 18] [15] 0 0 (by decide))
  have Z5979 := (m.poolC false [3, 18] [63] 0 0 (by decide))
  have Z6045 := (m.poolC false [5, 17] [15] 0 0 (by decide))
  have Z6177 := (m.poolC false [9, 17] [15] 0 0 (by decide))
  have Z6181 := (m.poolC false [9, 18] [15] 0 0 (by decide))
  have Z6293 := (m.poolC false [12, 17] [15] 0 0 (by decide))
  have Z6297 := (m.poolC false [12, 18] [15] 0 0 (by decide))
  have Z6349 := (m.poolC false [17, 18] [15] 0 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [63] 0 0 (by decide))
  have Z6357 := (m.poolC false [17, 24] [15] 0 0 (by decide))
  have Z6359 := (m.poolC false [17, 24] [63] 0 0 (by decide))
  have Z6361 := (m.poolC false [17, 33] [15] 0 0 (by decide))
  have Z6363 := (m.poolC false [17, 33] [63] 0 0 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6367 := (m.poolC false [17, 34] [63] 0 0 (by decide))
  have Z6405 := (m.poolC false [18, 24] [15] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 33] [15] 0 0 (by decide))
  have Z6413 := (m.poolC false [18, 34] [15] 0 0 (by decide))
  have Z6415 := (m.poolC false [18, 34] [63] 0 0 (by decide))
  have Z6421 := (m.poolC false [18, 40] [15] 0 0 (by decide))
  have Z6433 := (m.poolC false [18, 54] [15] 0 0 (by decide))
  have Z6435 := (m.poolC false [18, 54] [63] 0 0 (by decide))
  have Z6437 := (m.poolC false [18, 57] [15] 0 0 (by decide))
  have Z6497 := (m.poolC false [24, 34] [15] 0 0 (by decide))
  have Z6533 := (m.poolC false [33, 34] [15] 0 0 (by decide))
  have Z6637 := (m.poolC false [40, 54] [15] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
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
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  intro h3 h9 h21 h50 h51 h54 h57 h68 h73 h75 h82 h83 h85 h110 h115 h118
  have u3 := posOk (f:=f) (i:=3) ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mpr h3)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u83 := negOk (f:=f) (i:=83) (fun eq => h83 ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u3 (R u1 Z3 1) 3)
  have u5 := (R u3 (R u1 Z8 1) 3)
  have u17 := (R u3 (R u1 Z10 1) 3)
  have u33 := (R u3 (R u1 Z11 1) 3)
  have u67 := (R u3 Z88 3)
  have u11 := (R u75 Z512 75)
  have u32 := Z1625
  have u96 := Z1626
  have u46 := (R u110 Z2348 110)
  have u48 := Z2454
  have u112 := Z2455
  have u111 := (R u112 (R u110 Z2472 110) 112)
  have u108 := (R u112 (R u110 Z2477 110) 112)
  have u104 := (R u112 (R u110 Z2478 110) 112)
  have u128 := (R u112 (R u110 Z2479 110) 112)
  have u80 := (R u112 (R u110 Z2480 110) 112)
  have u49 := Z2488
  have u113 := Z2489
  have u53 := (R u54 (R u49 (R u21 Z2688 21) 49) 54)
  have u177 := (R (R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u53 53) u57 57)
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
  have u134 := (R Z3372 u194 194)
  have u138 := (R Z3412 u194 194)
  have u141 := (R Z3445 u198 198)
  have u146 := (R Z3488 u194 194)
  have u147 := (R Z3500 u196 196)
  have u149 := (R Z3521 u198 198)
  have u153 := (R Z3559 u200 200)
  have u162 := (R Z3632 u194 194)
  have u163 := (R Z3644 u196 196)
  have u165 := (R Z3665 u198 198)
  have u169 := (R Z3703 u200 200)
  have u175 := (R Z3752 u196 196)
  have u180 := (R Z3793 u194 194)
  have u182 := (R Z3810 u194 194)
  have u183 := (R Z3820 u196 196)
  have good : Claims4 f s21074 := ⟨⟨⟨⟨⟨⟨(R u65 Z20 65),(R Z6950 u82 82),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u96 Z1446 96),(R Z7630 u83 83),(R u96 Z1446 96),(R u96 Z1446 96)⟩,(R u113 Z2519 113),Z4138⟩,⟨⟨Z459,Z7120,Z459,Z459⟩,(R u96 Z1645 96),(R u113 Z2927 113),Z4550⟩,⟨⟨(R (R (R (R Z906 u2 2) u17 17) u50 50) u146 146),(R Z7404 u82 82),(R (R (R (R Z906 u2 2) u17 17) u50 50) u146 146),(R (R (R (R Z906 u2 2) u17 17) u50 50) u146 146)⟩,(R u110 Z1955 110),(R (R (R Z3127 u53 53) u57 57) u189 189),(R Z6297 u83 83)⟩,⟨⟨(R u96 Z1229 96),(R Z7527 u82 82),(R u96 Z1229 96),(R u96 Z1229 96)⟩,Z2203,Z3618,(R (R Z6802 u68 68) u82 82)⟩⟩,⟨⟨⟨(R u3 Z148 3),(R Z6970 u83 83),(R u3 Z148 3),(R u3 Z148 3)⟩,⟨Z1489,Z7715,Z1489,Z1489⟩,Z2671,Z4218⟩,⟨⟨(R u75 (R (R Z559 u67 67) u73 73) 75),Z7168,(R u75 (R (R Z559 u67 67) u73 73) 75),(R u75 (R (R Z559 u67 67) u73 73) 75)⟩,Z1756,(R (R (R Z2971 u50 50) u57 57) u186 186),Z4686⟩,⟨⟨Z1014,Z7435,Z1014,Z1014⟩,Z2016,Z3158,(R Z6437 u83 83)⟩,⟨⟨(R Z1305 u73 73),(R Z7546 u82 82),(R Z1305 u73 73),(R Z1305 u73 73)⟩,Z2295,Z3759,(R Z6831 u68 68)⟩⟩,⟨⟨⟨(R (R (R Z268 u2 2) u5 5) u134 134),Z7013,(R (R (R Z268 u2 2) u5 5) u134 134),(R (R (R Z268 u2 2) u5 5) u134 134)⟩,⟨(R u32 Z1523 32),Z7817,(R u32 Z1523 32),(R u32 Z1523 32)⟩,(R (R u54 (R (R Z2755 u50 50) u53 53) 54) u182 182),Z4350⟩,⟨⟨Z652,(R Z7211 u82 82),Z652,Z652⟩,Z1818,Z3009,Z5211⟩,⟨⟨(R u54 (R u21 Z1102 21) 54),Z7460,(R u54 (R u21 Z1102 21) 54),(R u54 (R u21 Z1102 21) 54)⟩,(R (R (R Z2105 u9 9) u33 33) u169 169),(R u48 (R u32 Z3274 32) 48),(R Z6738 u68 68)⟩,⟨⟨Z1340,(R Z7586 u83 83),Z1340,Z1340⟩,Z2339,Z3875,(R Z6863 u68 68)⟩⟩,⟨⟨⟨Z336,(R Z7089 u82 82),Z336,Z336⟩,(R u32 Z1575 32),(R Z2834 u115 115),Z4442⟩,⟨⟨(R u110 Z716 110),Z7245,(R u110 Z716 110),(R u110 Z716 110)⟩,Z1873,Z3061,Z5490⟩,⟨⟨(R u21 Z1162 21),(R (R Z7497 u82 82) u83 83),(R u21 Z1162 21),(R u21 Z1162 21)⟩,(R Z2158 u46 46),Z3456,(R Z6783 u68 68)⟩,⟨⟨(R u75 Z1389 75),(R Z7604 u83 83),(R u75 Z1389 75),(R u75 Z1389 75)⟩,(R u48 Z2403 48),Z4030,Z6907⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u73 73),(R Z6955 u82 82),(R (R (R u65 Z34 65) u67 67) u73 73),(R (R (R u65 Z34 65) u67 67) u73 73)⟩,⟨(R u96 Z1457 96),Z7690,(R u96 Z1457 96),(R u96 Z1457 96)⟩,(R u113 Z2556 113),Z4154⟩,⟨⟨Z478,Z7131,Z478,Z478⟩,(R (R u96 (R Z1658 u80 80) 96) u128 128),(R u113 Z2934 113),Z4602⟩,⟨⟨(R u3 Z942 3),(R Z7410 u82 82),(R u3 Z942 3),(R u3 Z942 3)⟩,Z1977,Z3133,(R Z6359 u82 82)⟩,⟨⟨(R u96 Z1241 96),(R Z7532 u82 82),(R u96 Z1241 96),(R u96 Z1241 96)⟩,(R u75 Z2230 75),Z3654,(R (R Z6807 u68 68) u83 83)⟩⟩,⟨⟨⟨Z160,Z6989,Z160,Z160⟩,⟨Z1504,Z7737,Z1504,Z1504⟩,(R Z2676 u115 115),Z4262⟩,⟨⟨(R Z588 u11 11),(R Z7189 u83 83),(R Z588 u11 11),(R Z588 u11 11)⟩,Z1762,Z2988,Z4706⟩,⟨⟨(R (R (R Z1039 u68 68) u82 82) u83 83),Z7441,(R (R (R Z1039 u68 68) u82 82) u83 83),(R (R (R Z1039 u68 68) u82 82) u83 83)⟩,(R (R Z2025 u104 104) u111 111),(R u110 Z3190 110),(R Z6714 u68 68)⟩,⟨⟨Z1312,(R Z7553 u82 82),Z1312,Z1312⟩,Z2313,Z3764,(R Z6841 u68 68)⟩⟩,⟨⟨⟨Z289,(R Z7040 u83 83),Z289,Z289⟩,(R u32 Z1535 32),Z2787,Z4366⟩,⟨⟨(R Z669 u73 73),(R Z7217 u83 83),(R Z669 u73 73),(R Z669 u73 73)⟩,Z1831,(R (R (R Z3023 u51 51) u57 57) u187 187),Z5323⟩,⟨⟨(R (R Z1142 u82 82) u85 85),Z7473,(R (R Z1142 u82 82) u85 85),(R (R Z1142 u82 82) u85 85)⟩,Z2130,Z3333,(R Z6747 u68 68)⟩,⟨⟨(R Z1354 u82 82),(R Z7590 u83 83),(R Z1354 u82 82),(R Z1354 u82 82)⟩,(R u112 (R u110 Z2375 110) 112),Z3879,(R Z6887 u82 82)⟩⟩,⟨⟨⟨(R Z349 u67 67),(R Z7094 u82 82),(R Z349 u67 67),(R Z349 u67 67)⟩,(R u96 Z1599 96),(R Z2839 u115 115),Z4462⟩,⟨⟨(R Z747 u11 11),Z7256,(R Z747 u11 11),(R Z747 u11 11)⟩,Z1918,Z3080,Z5505⟩,⟨⟨Z1194,(R Z7512 u82 82),Z1194,Z1194⟩,(R u110 Z2168 110),Z3515,(R Z6787 u68 68)⟩,⟨⟨(R Z1408 u83 83),(R Z7609 u83 83),(R Z1408 u83 83),(R Z1408 u83 83)⟩,(R u48 Z2410 48),Z4062,(R Z6932 u82 82)⟩⟩⟩,⟨⟨⟨⟨(R (R Z87 u68 68) u82 82),(R Z6961 u83 83),(R (R Z87 u68 68) u82 82),(R (R Z87 u68 68) u82 82)⟩,⟨(R u21 Z1474 21),Z7696,(R u21 Z1474 21),(R u21 Z1474 21)⟩,Z2647,Z4170⟩,⟨⟨Z502,Z7136,Z502,Z502⟩,(R u113 (R u65 Z1705 65) 113),Z2946,Z4618⟩,⟨⟨Z989,(R Z7415 u83 83),Z989,Z989⟩,Z1989,Z3146,(R Z6367 u82 82)⟩,⟨⟨Z1254,(R Z7537 u82 82),Z1254,Z1254⟩,(R u48 Z2243 48),Z3707,(R (R Z6811 u68 68) u83 83)⟩⟩,⟨⟨⟨(R u65 Z227 65),Z6997,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1514 u85 85),Z7753,(R Z1514 u85 85),(R Z1514 u85 85)⟩,(R u113 Z2718 113),Z4314⟩,⟨⟨Z618,Z7194,Z618,Z618⟩,(R u3 Z1774 3),Z2993,Z4802⟩,⟨⟨(R (R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53) u149 149),Z7446,(R (R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53) u149 149),(R (R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53) u149 149)⟩,(R u48 Z2035 48),Z3222,(R Z6724 u68 68)⟩,⟨⟨Z1317,(R Z7565 u82 82),Z1317,Z1317⟩,(R Z2319 u46 46),Z3830,(R Z6847 u68 68)⟩⟩,⟨⟨⟨Z298,Z7076,Z298,Z298⟩,(R u96 Z1556 96),(R (R (R Z2809 u51 51) u53 53) u183 183),Z4394⟩,⟨⟨(R Z694 u46 46),(R Z7221 u83 83),(R Z694 u46 46),(R Z694 u46 46)⟩,Z1844,Z3044,Z5436⟩,⟨⟨(R (R (R Z1146 u82 82) u85 85) u118 118),Z7483,(R (R (R Z1146 u82 82) u85 85) u118 118),(R (R (R Z1146 u82 82) u85 85) u118 118)⟩,(R Z2135 u73 73),Z3395,(R Z6753 u68 68)⟩,⟨⟨(R Z1359 u82 82),(R Z7595 u83 83),(R Z1359 u82 82),(R Z1359 u82 82)⟩,(R u112 (R u110 Z2385 110) 112),Z3974,Z6893⟩⟩,⟨⟨⟨Z354,(R Z7099 u83 83),Z354,Z354⟩,(R u96 Z1603 96),(R u54 Z2853 54),Z4514⟩,⟨⟨(R (R Z774 u80 80) u111 111),Z7275,(R (R Z774 u80 80) u111 111),(R (R Z774 u80 80) u111 111)⟩,Z1923,(R (R Z3103 u108 108) u128 128),Z5651⟩,⟨⟨(R u32 Z1206 32),(R Z7516 u82 82),(R u32 Z1206 32),(R u32 Z1206 32)⟩,Z2172,Z3575,(R Z6792 u68 68)⟩,⟨⟨(R u32 Z1420 32),(R Z7615 u83 83),(R u32 Z1420 32),(R u32 Z1420 32)⟩,(R u48 (R Z2471 u46 46) 48),Z4086,Z6937⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z100 1) 3),(R Z6965 u83 83),(R u3 (R u1 Z100 1) 3),(R u3 (R u1 Z100 1) 3)⟩,⟨(R u21 Z1483 21),Z7706,(R u21 Z1483 21),(R u21 Z1483 21)⟩,(R (R (R Z2651 u50 50) u51 51) u180 180),Z4194⟩,⟨⟨(R u75 Z544 75),Z7148,(R u75 Z544 75),(R u75 Z544 75)⟩,(R (R (R (R Z1735 u2 2) u33 33) u50 50) u162 162),Z2965,Z4658⟩,⟨⟨Z1001,(R Z7420 u83 83),Z1001,Z1001⟩,Z1996,Z3154,(R Z6415 u83 83)⟩,⟨⟨(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153),(R Z7542 u82 82),(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153)⟩,(R u48 Z2253 48),Z3735,(R (R Z6816 u68 68) u83 83)⟩⟩,⟨⟨⟨Z247,Z7006,Z247,Z247⟩,⟨Z1519,Z7781,Z1519,Z1519⟩,(R u54 Z2748 54),Z4334⟩,⟨⟨Z634,(R Z7206 u82 82),Z634,Z634⟩,(R Z1812 u115 115),Z2997,Z4900⟩,⟨⟨(R u21 Z1096 21),Z7453,(R u21 Z1096 21),(R u21 Z1096 21)⟩,(R u48 Z2048 48),Z3252,(R Z6730 u68 68)⟩,⟨⟨Z1330,(R Z7581 u83 83),Z1330,Z1330⟩,(R u110 Z2329 110),Z3860,(R Z6853 u68 68)⟩⟩,⟨⟨⟨Z309,(R Z7085 u82 82),Z309,Z309⟩,(R u96 Z1560 96),Z2822,Z4422⟩,⟨⟨(R u110 Z704 110),(R Z7226 u83 83),(R u110 Z704 110),(R u110 Z704 110)⟩,(R (R Z1867 u68 68) u104 104),(R Z3051 u115 115),Z5463⟩,⟨⟨(R u21 Z1152 21),(R (R Z7492 u82 82) u83 83),(R u21 Z1152 21),(R u21 Z1152 21)⟩,Z2144,Z3451,(R Z6763 u68 68)⟩,⟨⟨Z1373,(R Z7599 u83 83),Z1373,Z1373⟩,(R u112 (R u110 Z2389 110) 112),Z3998,Z6902⟩⟩,⟨⟨⟨Z382,(R Z7104 u83 83),Z382,Z382⟩,(R u96 Z1608 96),(R (R (R Z2890 u104 104) u118 118) u128 128),Z4534⟩,⟨⟨(R u48 (R u32 Z797 32) 48),(R Z7400 u82 82),(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,Z1931,Z3109,(R Z6045 u82 82)⟩,⟨⟨(R u32 Z1215 32),(R Z7522 u82 82),(R u32 Z1215 32),(R u32 Z1215 32)⟩,Z2182,Z3614,(R (R Z6797 u68 68) u82 82)⟩,⟨⟨(R u32 Z1432 32),(R Z7621 u83 83),(R u32 Z1432 32),(R u32 Z1432 32)⟩,(R u113 Z2515 113),Z4122,Z6945⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),(R Z6951 u82 82),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u96 Z1450 96),(R Z7631 u83 83),(R u96 Z1450 96),(R u96 Z1450 96)⟩,(R (R u113 Z2521 113) u115 115),Z4142⟩,⟨⟨Z471,Z7124,Z471,Z471⟩,(R u96 Z1648 96),(R u113 Z2928 113),Z4562⟩,⟨⟨(R (R (R (R Z907 u2 2) u17 17) u50 50) u146 146),(R Z7405 u82 82),(R (R (R (R Z907 u2 2) u17 17) u50 50) u146 146),(R (R (R (R Z907 u2 2) u17 17) u50 50) u146 146)⟩,Z1957,(R (R (R Z3130 u53 53) u57 57) u189 189),(R (R Z6349 u82 82) u83 83)⟩,⟨⟨(R u96 Z1235 96),(R Z7528 u82 82),(R u96 Z1235 96),(R u96 Z1235 96)⟩,(R Z2211 u11 11),Z3619,(R (R Z6803 u68 68) u82 82)⟩⟩,⟨⟨⟨(R u3 Z150 3),Z6982,(R u3 Z150 3),(R u3 Z150 3)⟩,⟨Z1498,Z7717,Z1498,Z1498⟩,Z2672,Z4234⟩,⟨⟨(R u75 (R (R Z560 u67 67) u73 73) 75),Z7169,(R u75 (R (R Z560 u67 67) u73 73) 75),(R u75 (R (R Z560 u67 67) u73 73) 75)⟩,Z1759,Z2978,Z4694⟩,⟨⟨Z1015,Z7436,Z1015,Z1015⟩,Z2019,(R u54 Z3163 54),Z6497⟩,⟨⟨(R Z1306 u73 73),(R Z7548 u82 82),(R Z1306 u73 73),(R Z1306 u73 73)⟩,Z2306,Z3760,(R Z6836 u68 68)⟩⟩,⟨⟨⟨(R (R (R Z270 u2 2) u5 5) u134 134),Z7015,(R (R (R Z270 u2 2) u5 5) u134 134),(R (R (R Z270 u2 2) u5 5) u134 134)⟩,⟨(R u32 Z1532 32),Z7819,(R u32 Z1532 32),(R u32 Z1532 32)⟩,(R (R u54 (R (R Z2756 u50 50) u53 53) 54) u182 182),Z4354⟩,⟨⟨Z660,(R Z7212 u82 82),Z660,Z660⟩,Z1820,Z3018,Z5215⟩,⟨⟨(R u54 (R u21 Z1104 21) 54),Z7465,(R u54 (R u21 Z1104 21) 54),(R u54 (R u21 Z1104 21) 54)⟩,(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169),(R u48 (R u32 Z3280 32) 48),(R Z6739 u68 68)⟩,⟨⟨Z1343,(R Z7587 u83 83),Z1343,Z1343⟩,Z2340,Z3876,(R Z6868 u68 68)⟩⟩,⟨⟨⟨Z346,(R Z7091 u82 82),Z346,Z346⟩,(R u32 Z1576 32),(R Z2835 u115 115),Z4450⟩,⟨⟨(R Z718 u80 80),Z7247,(R Z718 u80 80),(R Z718 u80 80)⟩,(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165),Z3075,Z5491⟩,⟨⟨(R u21 Z1163 21),(R (R Z7498 u82 82) u83 83),(R u21 Z1163 21),(R u21 Z1163 21)⟩,(R Z2159 u46 46),Z3458,(R Z6784 u68 68)⟩,⟨⟨(R u75 Z1396 75),(R Z7605 u83 83),(R u75 Z1396 75),(R u75 Z1396 75)⟩,(R u48 Z2405 48),Z4042,Z6909⟩⟩⟩,⟨⟨⟨⟨(R u65 Z66 65),(R Z6956 u82 82),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u96 Z1458 96),Z7693,(R u96 Z1458 96),(R u96 Z1458 96)⟩,(R (R Z2574 u82 82) u118 118),Z4158⟩,⟨⟨(R (R (R Z483 u2 2) u9 9) u138 138),Z7133,(R (R (R Z483 u2 2) u9 9) u138 138),(R (R (R Z483 u2 2) u9 9) u138 138)⟩,(R u113 (R u65 Z1695 65) 113),(R u113 Z2936 113),Z4606⟩,⟨⟨(R u3 Z944 3),(R Z7412 u83 83),(R u3 Z944 3),(R u3 Z944 3)⟩,Z1978,Z3140,(R Z6361 u82 82)⟩,⟨⟨(R u96 Z1242 96),(R Z7533 u82 82),(R u96 Z1242 96),(R u96 Z1242 96)⟩,(R u75 Z2231 75),Z3656,(R (R Z6808 u68 68) u83 83)⟩⟩,⟨⟨⟨Z161,Z6991,Z161,Z161⟩,⟨Z1508,Z7741,Z1508,Z1508⟩,(R Z2677 u115 115),Z4270⟩,⟨⟨(R Z590 u11 11),Z7191,(R Z590 u11 11),(R Z590 u11 11)⟩,Z1763,Z2989,Z4714⟩,⟨⟨(R u21 Z1044 21),Z7443,(R u21 Z1044 21),(R u21 Z1044 21)⟩,(R (R Z2027 u104 104) u111 111),(R u110 Z3203 110),(R Z6716 u68 68)⟩,⟨⟨Z1313,(R Z7555 u82 82),Z1313,Z1313⟩,Z2314,Z3826,(R Z6844 u68 68)⟩⟩,⟨⟨⟨Z291,(R Z7068 u82 82),Z291,Z291⟩,(R u96 Z1546 96),Z2795,Z4370⟩,⟨⟨(R Z670 u73 73),(R Z7218 u83 83),(R Z670 u73 73),(R Z670 u73 73)⟩,Z1833,(R (R (R Z3025 u51 51) u57 57) u187 187),Z5363⟩,⟨⟨(R (R (R Z1143 u82 82) u85 85) u118 118),Z7475,(R (R (R Z1143 u82 82) u85 85) u118 118),(R (R (R Z1143 u82 82) u85 85) u118 118)⟩,(R Z2131 u73 73),Z3335,(R Z6749 u68 68)⟩,⟨⟨(R Z1355 u82 82),(R Z7591 u83 83),(R Z1355 u82 82),(R Z1355 u82 82)⟩,(R u112 (R u110 Z2376 110) 112),Z3880,(R Z6888 u83 83)⟩⟩,⟨⟨⟨(R Z351 u67 67),(R Z7096 u83 83),(R Z351 u67 67),(R Z351 u67 67)⟩,(R u96 Z1600 96),Z2840,Z4470⟩,⟨⟨Z748,Z7265,Z748,Z748⟩,Z1919,Z3087,Z5506⟩,⟨⟨(R (R Z1195 u83 83) u85 85),(R Z7513 u82 82),(R (R Z1195 u83 83) u85 85),(R (R Z1195 u83 83) u85 85)⟩,(R u110 Z2169 110),Z3536,(R Z6789 u68 68)⟩,⟨⟨Z1413,(R Z7611 u83 83),Z1413,Z1413⟩,(R u48 Z2411 48),Z4070,(R Z6933 u83 83)⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z89 1) 3),(R Z6962 u83 83),(R u3 (R u1 Z89 1) 3),(R u3 (R u1 Z89 1) 3)⟩,⟨(R u21 Z1475 21),Z7697,(R u21 Z1475 21),(R u21 Z1475 21)⟩,Z2648,Z4174⟩,⟨⟨(R Z506 u73 73),Z7139,(R Z506 u73 73),(R Z506 u73 73)⟩,Z1712,Z2958,Z4630⟩,⟨⟨Z992,(R Z7416 u83 83),Z992,Z992⟩,Z1990,Z3147,(R Z6405 u83 83)⟩,⟨⟨Z1255,(R Z7538 u82 82),Z1255,Z1255⟩,(R u48 Z2247 48),Z3708,(R (R Z6812 u68 68) u83 83)⟩⟩,⟨⟨⟨(R u65 Z231 65),Z6998,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R Z1516 u85 85),Z7767,(R Z1516 u85 85),(R Z1516 u85 85)⟩,(R u113 Z2719 113),Z4318⟩,⟨⟨Z621,Z7199,Z621,Z621⟩,(R u3 Z1783 3),Z2994,Z4804⟩,⟨⟨(R (R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53) u149 149),Z7447,(R (R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53) u149 149),(R (R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53) u149 149)⟩,(R u48 Z2038 48),Z3229,(R Z6725 u68 68)⟩,⟨⟨Z1321,(R Z7578 u83 83),Z1321,Z1321⟩,(R u110 Z2326 110),Z3831,(R Z6848 u68 68)⟩⟩,⟨⟨⟨Z300,Z7081,Z300,Z300⟩,(R u96 Z1557 96),(R (R (R Z2810 u51 51) u53 53) u183 183),Z4402⟩,⟨⟨(R Z695 u46 46),(R Z7223 u83 83),(R Z695 u46 46),(R Z695 u46 46)⟩,Z1847,(R Z3046 u115 115),Z5440⟩,⟨⟨Z1148,Z7487,Z1148,Z1148⟩,Z2136,Z3397,(R Z6757 u68 68)⟩,⟨⟨Z1360,(R Z7596 u83 83),Z1360,Z1360⟩,(R u112 (R u110 Z2386 110) 112),Z3978,Z6895⟩⟩,⟨⟨⟨Z377,(R Z7100 u83 83),Z377,Z377⟩,(R u96 Z1604 96),Z2865,Z4518⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z7279,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,Z1924,(R (R Z3104 u108 108) u128 128),(R (R Z5973 u68 68) u82 82)⟩,⟨⟨(R u32 Z1209 32),(R Z7518 u82 82),(R u32 Z1209 32),(R u32 Z1209 32)⟩,(R u110 Z2179 110),Z3589,(R (R (R Z6793 u68 68) u82 82) u83 83)⟩,⟨⟨(R u32 Z1424 32),(R Z7617 u83 83),(R u32 Z1424 32),(R u32 Z1424 32)⟩,(R u113 Z2507 113),Z4094,Z6938⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z101 1) 3),(R Z6967 u83 83),(R u3 (R u1 Z101 1) 3),(R u3 (R u1 Z101 1) 3)⟩,⟨(R u21 Z1484 21),Z7709,(R u21 Z1484 21),(R u21 Z1484 21)⟩,(R (R (R Z2652 u50 50) u51 51) u180 180),Z4202⟩,⟨⟨(R u75 Z545 75),Z7150,(R u75 Z545 75),(R u75 Z545 75)⟩,(R (R (R (R Z1736 u2 2) u33 33) u50 50) u162 162),(R (R (R Z2967 u50 50) u57 57) u186 186),Z4662⟩,⟨⟨Z1002,(R Z7421 u83 83),Z1002,Z1002⟩,Z2001,Z3155,(R Z6421 u83 83)⟩,⟨⟨Z1281,(R Z7543 u82 82),Z1281,Z1281⟩,(R u48 Z2254 48),Z3737,(R (R Z6817 u68 68) u83 83)⟩⟩,⟨⟨⟨Z261,Z7007,Z261,Z261⟩,⟨(R u32 Z1520 32),Z7793,(R u32 Z1520 32),(R u32 Z1520 32)⟩,(R u54 Z2749 54),Z4338⟩,⟨⟨(R (R (R Z640 u5 5) u9 9) u141 141),(R Z7207 u82 82),(R (R (R Z640 u5 5) u9 9) u141 141),(R (R (R Z640 u5 5) u9 9) u141 141)⟩,(R (R Z1814 u67 67) u115 115),Z2998,Z4905⟩,⟨⟨(R u54 (R u21 Z1099 21) 54),Z7454,(R u54 (R u21 Z1099 21) 54),(R u54 (R u21 Z1099 21) 54)⟩,(R u48 Z2050 48),(R (R Z3260 u111 111) u128 128),(R Z6731 u68 68)⟩,⟨⟨Z1336,(R Z7582 u83 83),Z1336,Z1336⟩,(R u110 Z2330 110),Z3861,(R Z6854 u68 68)⟩⟩,⟨⟨⟨Z310,(R Z7086 u82 82),Z310,Z310⟩,Z1572,Z2823,Z4426⟩,⟨⟨(R u110 Z706 110),Z7238,(R u110 Z706 110),(R u110 Z706 110)⟩,(R (R (R Z1869 u68 68) u104 104) u108 108),Z3052,Z5476⟩,⟨⟨(R u21 Z1159 21),(R (R Z7493 u82 82) u83 83),(R u21 Z1159 21),(R u21 Z1159 21)⟩,Z2145,Z3452,(R (R Z6779 u68 68) u82 82)⟩,⟨⟨Z1375,(R Z7601 u83 83),Z1375,Z1375⟩,(R u112 (R u110 Z2390 110) 112),Z4006,(R Z6903 u82 82)⟩⟩,⟨⟨⟨(R (R (R Z401 u68 68) u80 80) u104 104),(R Z7105 u83 83),(R (R (R Z401 u68 68) u80 80) u104 104),(R (R (R Z401 u68 68) u80 80) u104 104)⟩,(R u32 Z1642 32),(R (R (R Z2892 u104 104) u118 118) u128 128),Z4538⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z7401 u82 82),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,(R u54 Z1934 54),Z3115,(R Z6177 u82 82)⟩,⟨⟨(R u32 Z1216 32),(R Z7523 u82 82),(R u32 Z1216 32),(R u32 Z1216 32)⟩,Z2189,Z3615,(R (R Z6798 u68 68) u82 82)⟩,⟨⟨(R u96 Z1440 96),(R Z7622 u83 83),(R u96 Z1440 96),(R u96 Z1440 96)⟩,(R u113 Z2516 113),Z4126,(R (R Z6946 u82 82) u83 83)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z29 65),(R Z6952 u82 82),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u96 Z1451 96),(R Z7632 u83 83),(R u96 Z1451 96),(R u96 Z1451 96)⟩,(R u113 Z2550 113),Z4146⟩,⟨⟨Z472,Z7128,Z472,Z472⟩,(R u96 Z1649 96),(R u113 Z2930 113),Z4570⟩,⟨⟨(R (R (R (R Z908 u2 2) u17 17) u50 50) u146 146),(R Z7407 u82 82),(R (R (R (R Z908 u2 2) u17 17) u50 50) u146 146),(R (R (R (R Z908 u2 2) u17 17) u50 50) u146 146)⟩,(R u110 Z1959 110),(R (R (R Z3131 u53 53) u57 57) u189 189),(R (R Z6351 u82 82) u83 83)⟩,⟨⟨(R u96 Z1236 96),(R Z7530 u82 82),(R u96 Z1236 96),(R u96 Z1236 96)⟩,(R Z2212 u11 11),Z3620,(R (R Z6804 u68 68) u82 82)⟩⟩,⟨⟨⟨(R u3 Z151 3),Z6983,(R u3 Z151 3),(R u3 Z151 3)⟩,⟨Z1499,Z7731,Z1499,Z1499⟩,Z2673,Z4246⟩,⟨⟨(R u75 (R (R Z562 u67 67) u73 73) 75),Z7172,(R u75 (R (R Z562 u67 67) u73 73) 75),(R u75 (R (R Z562 u67 67) u73 73) 75)⟩,Z1760,Z2985,Z4698⟩,⟨⟨(R (R (R Z1036 u68 68) u82 82) u83 83),Z7437,(R (R (R Z1036 u68 68) u82 82) u83 83),(R (R (R Z1036 u68 68) u82 82) u83 83)⟩,Z2022,(R u54 Z3176 54),Z6533⟩,⟨⟨Z1307,(R Z7549 u82 82),Z1307,Z1307⟩,Z2307,Z3761,(R Z6838 u68 68)⟩⟩,⟨⟨⟨(R (R (R Z272 u2 2) u5 5) u134 134),Z7021,(R (R (R Z272 u2 2) u5 5) u134 134),(R (R (R Z272 u2 2) u5 5) u134 134)⟩,⟨(R u32 Z1533 32),Z7827,(R u32 Z1533 32),(R u32 Z1533 32)⟩,(R (R u54 (R (R Z2757 u50 50) u53 53) 54) u182 182),Z4358⟩,⟨⟨(R Z665 u73 73),(R Z7214 u82 82),(R Z665 u73 73),(R Z665 u73 73)⟩,Z1821,(R (R (R Z3020 u51 51) u57 57) u187 187),Z5318⟩,⟨⟨(R u54 (R u21 Z1105 21) 54),Z7467,(R u54 (R u21 Z1105 21) 54),(R u54 (R u21 Z1105 21) 54)⟩,(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169),(R u48 (R u32 Z3283 32) 48),(R Z6740 u68 68)⟩,⟨⟨Z1349,(R Z7588 u83 83),Z1349,Z1349⟩,Z2341,Z3877,(R Z6870 u68 68)⟩⟩,⟨⟨⟨(R Z347 u67 67),(R Z7092 u82 82),(R Z347 u67 67),(R Z347 u67 67)⟩,(R u32 Z1577 32),(R Z2836 u115 115),Z4454⟩,⟨⟨Z724,Z7249,Z724,Z724⟩,(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165),Z3077,Z5492⟩,⟨⟨(R u21 Z1164 21),(R (R Z7499 u82 82) u83 83),(R u21 Z1164 21),(R u21 Z1164 21)⟩,(R Z2162 u46 46),Z3460,(R Z6785 u68 68)⟩,⟨⟨(R u75 Z1398 75),(R Z7606 u83 83),(R u75 Z1398 75),(R u75 Z1398 75)⟩,(R u48 Z2406 48),Z4050,Z6914⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),(R Z6958 u82 82),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1466,Z7694,Z1466,Z1466⟩,Z2628,Z4162⟩,⟨⟨Z497,Z7134,Z497,Z497⟩,(R u113 (R u65 Z1701 65) 113),(R u113 Z2937 113),Z4610⟩,⟨⟨(R u3 Z953 3),(R Z7413 u83 83),(R u3 Z953 3),(R u3 Z953 3)⟩,Z1980,Z3143,(R Z6363 u82 82)⟩,⟨⟨(R u96 Z1245 96),(R Z7535 u82 82),(R u96 Z1245 96),(R u96 Z1245 96)⟩,(R u75 Z2235 75),Z3680,(R (R Z6809 u68 68) u83 83)⟩⟩,⟨⟨⟨(R u65 Z221 65),Z6993,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1511,Z7745,Z1511,Z1511⟩,(R Z2678 u115 115),Z4286⟩,⟨⟨Z591,Z7192,Z591,Z591⟩,Z1765,Z2990,Z4722⟩,⟨⟨(R (R u21 (R (R Z1063 u5 5) u17 17) 21) u149 149),Z7444,(R (R u21 (R (R Z1063 u5 5) u17 17) 21) u149 149),(R (R u21 (R (R Z1063 u5 5) u17 17) 21) u149 149)⟩,(R Z2029 u111 111),(R (R Z3206 u118 118) u128 128),(R (R Z6717 u68 68) u82 82)⟩,⟨⟨Z1315,(R Z7561 u82 82),Z1315,Z1315⟩,Z2315,Z3827,(R Z6845 u68 68)⟩⟩,⟨⟨⟨Z294,(R Z7069 u83 83),Z294,Z294⟩,(R u96 Z1547 96),Z2796,Z4386⟩,⟨⟨Z671,(R Z7219 u83 83),Z671,Z671⟩,Z1834,Z3031,Z5368⟩,⟨⟨(R (R (R Z1144 u82 82) u85 85) u118 118),Z7476,(R (R (R Z1144 u82 82) u85 85) u118 118),(R (R (R Z1144 u82 82) u85 85) u118 118)⟩,(R Z2133 u73 73),Z3339,(R (R Z6750 u68 68) u82 82)⟩,⟨⟨(R Z1357 u82 82),(R Z7593 u83 83),(R Z1357 u82 82),(R Z1357 u82 82)⟩,(R u112 (R u110 Z2377 110) 112),Z3881,Z6890⟩⟩,⟨⟨⟨(R Z352 u67 67),(R Z7097 u83 83),(R Z352 u67 67),(R Z352 u67 67)⟩,(R u96 Z1601 96),(R u54 Z2841 54),Z4494⟩,⟨⟨(R u75 Z761 75),Z7269,(R u75 Z761 75),(R u75 Z761 75)⟩,Z1920,(R (R Z3099 u108 108) u128 128),Z5583⟩,⟨⟨(R (R Z1196 u83 83) u85 85),(R Z7514 u82 82),(R (R Z1196 u83 83) u85 85),(R (R Z1196 u83 83) u85 85)⟩,Z2170,Z3543,(R Z6790 u68 68)⟩,⟨⟨(R u32 Z1414 32),(R Z7612 u83 83),(R u32 Z1414 32),(R u32 Z1414 32)⟩,(R Z2427 u175 175),Z4078,Z6935⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z91 1) 3),(R Z6963 u83 83),(R u3 (R u1 Z91 1) 3),(R u3 (R u1 Z91 1) 3)⟩,⟨(R u21 Z1477 21),Z7704,(R u21 Z1477 21),(R u21 Z1477 21)⟩,(R (R (R Z2649 u50 50) u51 51) u180 180),Z4178⟩,⟨⟨(R Z507 u73 73),Z7141,(R Z507 u73 73),(R Z507 u73 73)⟩,Z1723,Z2959,Z4642⟩,⟨⟨Z993,(R Z7417 u83 83),Z993,Z993⟩,Z1991,Z3152,(R Z6409 u83 83)⟩,⟨⟨(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153),(R Z7539 u82 82),(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153)⟩,(R u48 Z2248 48),Z3710,(R (R Z6814 u68 68) u83 83)⟩⟩,⟨⟨⟨(R u65 Z233 65),Z7000,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1517 u85 85),Z7769,(R Z1517 u85 85),(R Z1517 u85 85)⟩,(R u113 Z2724 113),Z4326⟩,⟨⟨Z622,(R (R Z7202 u82 82) u83 83),Z622,Z622⟩,(R (R (R Z1786 u33 33) u51 51) u163 163),Z2995,Z4806⟩,⟨⟨(R (R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53) u149 149),Z7450,(R (R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53) u149 149),(R (R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53) u149 149)⟩,(R u48 Z2041 48),Z3235,(R Z6727 u68 68)⟩,⟨⟨Z1322,(R Z7579 u83 83),Z1322,Z1322⟩,(R u110 Z2327 110),Z3832,(R Z6850 u68 68)⟩⟩,⟨⟨⟨(R u3 Z306 3),(R (R Z7082 u82 82) u83 83),(R u3 Z306 3),(R u3 Z306 3)⟩,(R u96 Z1558 96),Z2815,Z4406⟩,⟨⟨(R Z697 u46 46),(R Z7224 u83 83),(R Z697 u46 46),(R Z697 u46 46)⟩,(R (R Z1865 u104 104) u108 108),(R Z3047 u115 115),Z5441⟩,⟨⟨(R u21 Z1149 21),(R (R Z7490 u82 82) u83 83),(R u21 Z1149 21),(R u21 Z1149 21)⟩,Z2138,Z3433,(R Z6758 u68 68)⟩,⟨⟨Z1364,(R Z7597 u83 83),Z1364,Z1364⟩,(R u112 (R u110 Z2387 110) 112),Z3986,Z6898⟩⟩,⟨⟨⟨Z378,(R Z7101 u83 83),Z378,Z378⟩,(R u96 Z1605 96),Z2873,Z4526⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z7291,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,(R u54 Z1927 54),Z3105,(R (R Z5977 u68 68) u83 83)⟩,⟨⟨(R u32 Z1210 32),(R Z7519 u82 82),(R u32 Z1210 32),(R u32 Z1210 32)⟩,(R u110 Z2180 110),Z3591,(R (R Z6795 u68 68) u82 82)⟩,⟨⟨(R u32 Z1430 32),(R Z7619 u83 83),(R u32 Z1430 32),(R u32 Z1430 32)⟩,(R u113 Z2508 113),Z4102,Z6939⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z104 1) 3),(R Z6968 u83 83),(R u3 (R u1 Z104 1) 3),(R u3 (R u1 Z104 1) 3)⟩,⟨Z1485,Z7711,Z1485,Z1485⟩,Z2666,Z4210⟩,⟨⟨(R u75 Z548 75),Z7151,(R u75 Z548 75),(R u75 Z548 75)⟩,(R (R (R (R Z1737 u2 2) u33 33) u50 50) u162 162),(R (R (R Z2968 u50 50) u57 57) u186 186),Z4666⟩,⟨⟨Z1005,(R Z7422 u83 83),Z1005,Z1005⟩,Z2002,Z3156,(R Z6433 u83 83)⟩,⟨⟨(R Z1301 u73 73),(R Z7544 u82 82),(R Z1301 u73 73),(R Z1301 u73 73)⟩,(R u48 Z2255 48),Z3741,(R Z6829 u68 68)⟩⟩,⟨⟨⟨Z262,Z7008,Z262,Z262⟩,⟨(R u32 Z1521 32),Z7796,(R u32 Z1521 32),(R u32 Z1521 32)⟩,(R u54 Z2750 54),Z4342⟩,⟨⟨(R (R (R Z643 u5 5) u9 9) u141 141),(R Z7208 u82 82),(R (R (R Z643 u5 5) u9 9) u141 141),(R (R (R Z643 u5 5) u9 9) u141 141)⟩,(R (R Z1815 u67 67) u115 115),Z2999,Z4957⟩,⟨⟨(R u21 Z1100 21),Z7455,(R u21 Z1100 21),(R u21 Z1100 21)⟩,Z2083,(R (R Z3261 u111 111) u128 128),(R (R Z6734 u68 68) u82 82)⟩,⟨⟨Z1337,(R Z7584 u83 83),Z1337,Z1337⟩,(R u110 Z2331 110),Z3873,(R Z6855 u68 68)⟩⟩,⟨⟨⟨(R u3 Z319 3),(R Z7087 u82 82),(R u3 Z319 3),(R u3 Z319 3)⟩,(R u32 Z1573 32),Z2827,Z4430⟩,⟨⟨(R u110 Z707 110),Z7240,(R u110 Z707 110),(R u110 Z707 110)⟩,(R (R (R Z1870 u68 68) u104 104) u108 108),Z3054,Z5480⟩,⟨⟨(R u21 Z1160 21),(R (R Z7494 u82 82) u83 83),(R u21 Z1160 21),(R u21 Z1160 21)⟩,Z2146,Z3454,(R (R Z6780 u68 68) u83 83)⟩,⟨⟨Z1378,(R Z7602 u83 83),Z1378,Z1378⟩,(R u110 Z2399 110),Z4014,(R Z6904 u83 83)⟩⟩,⟨⟨⟨(R (R Z403 u80 80) u104 104),(R Z7106 u83 83),(R (R Z403 u80 80) u104 104),(R (R Z403 u80 80) u104 104)⟩,(R u96 Z1643 96),(R u113 Z2921 113),Z4542⟩,⟨⟨Z894,(R Z7402 u82 82),Z894,Z894⟩,(R u54 Z1936 54),Z3121,(R Z6181 u83 83)⟩,⟨⟨(R u32 Z1219 32),(R Z7524 u82 82),(R u32 Z1219 32),(R u32 Z1219 32)⟩,Z2192,Z3616,(R (R Z6799 u68 68) u82 82)⟩,⟨⟨(R u96 Z1444 96),(R Z7627 u83 83),(R u96 Z1444 96),(R u96 Z1444 96)⟩,(R u113 Z2517 113),Z4130,(R Z6948 u82 82)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z30 65),(R Z6953 u82 82),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u96 Z1452 96),Z7689,(R u96 Z1452 96),(R u96 Z1452 96)⟩,(R u113 Z2551 113),Z4150⟩,⟨⟨Z475,Z7130,Z475,Z475⟩,(R u96 Z1652 96),(R u113 Z2933 113),Z4594⟩,⟨⟨Z941,(R Z7408 u82 82),Z941,Z941⟩,(R u110 Z1968 110),Z3132,(R Z6357 u82 82)⟩,⟨⟨(R u96 Z1238 96),(R Z7531 u82 82),(R u96 Z1238 96),(R u96 Z1238 96)⟩,Z2229,Z3652,(R (R Z6805 u68 68) u82 82)⟩⟩,⟨⟨⟨Z158,Z6984,Z158,Z158⟩,⟨Z1502,Z7735,Z1502,Z1502⟩,(R Z2675 u115 115),Z4254⟩,⟨⟨(R u75 (R (R Z564 u67 67) u73 73) 75),(R Z7188 u82 82),(R u75 (R (R Z564 u67 67) u73 73) 75),(R u75 (R (R Z564 u67 67) u73 73) 75)⟩,Z1761,Z2987,Z4702⟩,⟨⟨(R (R (R Z1038 u68 68) u82 82) u83 83),Z7438,(R (R (R Z1038 u68 68) u82 82) u83 83),(R (R (R Z1038 u68 68) u82 82) u83 83)⟩,(R (R Z2024 u104 104) u111 111),(R Z3181 u46 46),Z6637⟩,⟨⟨Z1309,(R Z7551 u82 82),Z1309,Z1309⟩,Z2312,Z3763,(R Z6839 u68 68)⟩⟩,⟨⟨⟨Z284,Z7035,Z284,Z284⟩,(R u32 Z1534 32),(R (R u54 (R (R Z2759 u50 50) u53 53) 54) u182 182),Z4362⟩,⟨⟨(R Z666 u73 73),(R Z7216 u83 83),(R Z666 u73 73),(R Z666 u73 73)⟩,Z1822,(R (R (R Z3021 u51 51) u57 57) u187 187),Z5322⟩,⟨⟨(R u54 Z1114 54),Z7471,(R u54 Z1114 54),(R u54 Z1114 54)⟩,(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169),(R u48 (R u32 Z3284 32) 48),(R Z6745 u68 68)⟩,⟨⟨Z1352,(R Z7589 u83 83),Z1352,Z1352⟩,(R Z2347 u111 111),Z3878,(R Z6873 u68 68)⟩⟩,⟨⟨⟨(R Z348 u67 67),(R Z7093 u82 82),(R Z348 u67 67),(R Z348 u67 67)⟩,(R u32 Z1582 32),(R Z2838 u115 115),Z4458⟩,⟨⟨(R Z745 u11 11),Z7254,(R Z745 u11 11),(R Z745 u11 11)⟩,(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165),Z3078,Z5499⟩,⟨⟨Z1173,(R (R Z7500 u82 82) u83 83),Z1173,Z1173⟩,(R u110 Z2167 110),Z3510,(R Z6786 u68 68)⟩,⟨⟨(R u75 Z1402 75),(R Z7608 u83 83),(R u75 Z1402 75),(R u75 Z1402 75)⟩,(R u48 Z2408 48),Z4058,Z6916⟩⟩⟩,⟨⟨⟨⟨(R u65 Z70 65),(R Z6960 u83 83),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u21 Z1471 21),Z7695,(R u21 Z1471 21),(R u21 Z1471 21)⟩,Z2646,Z4166⟩,⟨⟨Z501,Z7135,Z501,Z501⟩,(R u113 (R u65 Z1704 65) 113),(R u113 Z2939 113),Z4614⟩,⟨⟨(R (R (R Z958 u17 17) u51 51) u147 147),(R Z7414 u83 83),(R (R (R Z958 u17 17) u51 51) u147 147),(R (R (R Z958 u17 17) u51 51) u147 147)⟩,Z1981,Z3144,(R Z6365 u82 82)⟩,⟨⟨(R u96 Z1247 96),(R Z7536 u82 82),(R u96 Z1247 96),(R u96 Z1247 96)⟩,(R (R Z2236 u108 108) u111 111),Z3684,(R (R Z6810 u68 68) u83 83)⟩⟩,⟨⟨⟨(R u65 Z225 65),Z6994,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R Z1513 u85 85),Z7747,(R Z1513 u85 85),(R Z1513 u85 85)⟩,(R Z2679 u115 115),Z4294⟩,⟨⟨(R (R (R Z617 u68 68) u80 80) u108 108),Z7193,(R (R (R Z617 u68 68) u80 80) u108 108),(R (R (R Z617 u68 68) u80 80) u108 108)⟩,(R u3 Z1772 3),Z2991,Z4730⟩,⟨⟨(R (R (R u21 (R Z1064 u17 17) 21) u53 53) u149 149),Z7445,(R (R (R u21 (R Z1064 u17 17) 21) u53 53) u149 149),(R (R (R u21 (R Z1064 u17 17) 21) u53 53) u149 149)⟩,(R u48 Z2032 48),Z3211,(R (R Z6718 u68 68) u83 83)⟩,⟨⟨Z1316,(R Z7563 u82 82),Z1316,Z1316⟩,(R Z2318 u46 46),Z3829,(R Z6846 u68 68)⟩⟩,⟨⟨⟨Z295,Z7072,Z295,Z295⟩,(R u96 Z1549 96),Z2797,Z4392⟩,⟨⟨Z676,(R Z7220 u83 83),Z676,Z676⟩,Z1840,Z3035,Z5409⟩,⟨⟨(R (R Z1145 u85 85) u118 118),Z7478,(R (R Z1145 u85 85) u118 118),(R (R Z1145 u85 85) u118 118)⟩,(R Z2134 u73 73),Z3392,(R (R Z6751 u68 68) u83 83)⟩,⟨⟨(R Z1358 u82 82),(R Z7594 u83 83),(R Z1358 u82 82),(R Z1358 u82 82)⟩,(R u112 (R u110 Z2378 110) 112),Z3882,Z6892⟩⟩,⟨⟨⟨Z353,(R Z7098 u83 83),Z353,Z353⟩,(R u96 Z1602 96),(R u54 Z2852 54),Z4506⟩,⟨⟨Z764,Z7271,Z764,Z764⟩,Z1922,(R (R Z3101 u108 108) u128 128),Z5640⟩,⟨⟨Z1201,(R Z7515 u82 82),Z1201,Z1201⟩,Z2171,Z3566,(R Z6791 u68 68)⟩,⟨⟨(R u32 Z1418 32),(R Z7614 u83 83),(R u32 Z1418 32),(R u32 Z1418 32)⟩,(R u48 Z2460 48),Z4080,Z6936⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z92 1) 3),(R Z6964 u83 83),(R u3 (R u1 Z92 1) 3),(R u3 (R u1 Z92 1) 3)⟩,⟨(R u21 Z1481 21),Z7705,(R u21 Z1481 21),(R u21 Z1481 21)⟩,(R (R (R Z2650 u50 50) u51 51) u180 180),Z4182⟩,⟨⟨(R Z510 u73 73),Z7144,(R Z510 u73 73),(R Z510 u73 73)⟩,(R (R (R Z1733 u33 33) u50 50) u162 162),Z2962,Z4654⟩,⟨⟨Z999,(R Z7419 u83 83),Z999,Z999⟩,Z1993,Z3153,(R Z6413 u83 83)⟩,⟨⟨(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153),(R Z7540 u82 82),(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153)⟩,(R u48 Z2249 48),Z3716,(R (R Z6815 u68 68) u83 83)⟩⟩,⟨⟨⟨(R u65 Z238 65),Z7003,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R Z1518 u85 85),Z7775,(R Z1518 u85 85),(R Z1518 u85 85)⟩,(R (R Z2731 u85 85) u118 118),Z4330⟩,⟨⟨Z628,(R Z7205 u82 82),Z628,Z628⟩,Z1796,Z2996,Z4825⟩,⟨⟨Z1095,Z7452,Z1095,Z1095⟩,(R u48 Z2047 48),Z3248,(R Z6728 u68 68)⟩,⟨⟨Z1327,(R Z7580 u83 83),Z1327,Z1327⟩,(R u110 Z2328 110),Z3859,(R Z6852 u68 68)⟩⟩,⟨⟨⟨Z308,(R Z7084 u82 82),Z308,Z308⟩,(R u96 Z1559 96),Z2821,Z4414⟩,⟨⟨Z702,(R Z7225 u83 83),Z702,Z702⟩,(R (R (R Z1866 u68 68) u104 104) u108 108),(R Z3049 u115 115),Z5460⟩,⟨⟨(R u21 Z1151 21),(R (R Z7491 u82 82) u83 83),(R u21 Z1151 21),(R u21 Z1151 21)⟩,Z2140,Z3434,(R Z6761 u68 68)⟩,⟨⟨Z1369,(R Z7598 u83 83),Z1369,Z1369⟩,(R u112 (R u110 Z2388 110) 112),Z3990,Z6900⟩⟩,⟨⟨⟨Z379,(R Z7103 u83 83),Z379,Z379⟩,(R u96 Z1607 96),(R (R (R Z2887 u104 104) u118 118) u128 128),Z4530⟩,⟨⟨(R u48 (R u32 Z796 32) 48),(R (R Z7398 u82 82) u83 83),(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,(R u54 Z1930 54),Z3108,(R (R Z5979 u68 68) u83 83)⟩,⟨⟨(R u32 Z1212 32),(R Z7521 u82 82),(R u32 Z1212 32),(R u32 Z1212 32)⟩,(R u110 Z2181 110),Z3596,(R (R Z6796 u68 68) u82 82)⟩,⟨⟨(R u32 Z1431 32),(R Z7620 u83 83),(R u32 Z1431 32),(R u32 Z1431 32)⟩,(R u113 Z2510 113),Z4114,Z6940⟩⟩⟩,⟨⟨⟨⟨(R u3 Z147 3),(R Z6969 u83 83),(R u3 Z147 3),(R u3 Z147 3)⟩,⟨(R u21 Z1486 21),Z7712,(R u21 Z1486 21),(R u21 Z1486 21)⟩,Z2668,Z4212⟩,⟨⟨(R u75 Z557 75),Z7152,(R u75 Z557 75),(R u75 Z557 75)⟩,Z1752,(R (R (R Z2970 u50 50) u57 57) u186 186),Z4674⟩,⟨⟨Z1009,Z7434,Z1009,Z1009⟩,Z2015,Z3157,(R Z6435 u83 83)⟩,⟨⟨(R Z1304 u73 73),(R Z7545 u82 82),(R Z1304 u73 73),(R Z1304 u73 73)⟩,(R u48 Z2261 48),Z3758,(R Z6830 u68 68)⟩⟩,⟨⟨⟨Z267,Z7009,Z267,Z267⟩,⟨(R u32 Z1522 32),Z7815,(R u32 Z1522 32),(R u32 Z1522 32)⟩,(R u54 Z2754 54),Z4346⟩,⟨⟨(R (R (R Z644 u5 5) u9 9) u141 141),(R Z7209 u82 82),(R (R (R Z644 u5 5) u9 9) u141 141),(R (R (R Z644 u5 5) u9 9) u141 141)⟩,(R (R Z1817 u67 67) u115 115),Z3005,Z5083⟩,⟨⟨(R u21 Z1101 21),Z7458,(R u21 Z1101 21),(R u21 Z1101 21)⟩,Z2084,(R (R Z3262 u111 111) u128 128),(R (R Z6735 u68 68) u83 83)⟩,⟨⟨Z1339,(R Z7585 u83 83),Z1339,Z1339⟩,Z2338,Z3874,(R Z6862 u68 68)⟩⟩,⟨⟨⟨Z335,(R Z7088 u82 82),Z335,Z335⟩,(R u32 Z1574 32),Z2833,Z4434⟩,⟨⟨(R u110 Z715 110),Z7241,(R u110 Z715 110),(R u110 Z715 110)⟩,Z1871,Z3060,Z5481⟩,⟨⟨(R u21 Z1161 21),(R (R Z7495 u82 82) u83 83),(R u21 Z1161 21),(R u21 Z1161 21)⟩,Z2156,Z3455,(R Z6782 u68 68)⟩,⟨⟨(R Z1381 u11 11),(R Z7603 u83 83),(R Z1381 u11 11),(R Z1381 u11 11)⟩,(R u48 Z2402 48),Z4022,Z6906⟩⟩,⟨⟨⟨(R (R (R Z405 u68 68) u80 80) u104 104),Z7118,(R (R (R Z405 u68 68) u80 80) u104 104),(R (R (R Z405 u68 68) u80 80) u104 104)⟩,(R u96 Z1644 96),(R u113 Z2924 113),Z4546⟩,⟨⟨(R (R (R Z905 u17 17) u50 50) u146 146),(R Z7403 u82 82),(R (R (R Z905 u17 17) u50 50) u146 146),(R (R (R Z905 u17 17) u50 50) u146 146)⟩,(R u54 Z1943 54),(R (R (R Z3126 u53 53) u57 57) u189 189),(R Z6293 u82 82)⟩,⟨⟨(R u32 Z1221 32),(R Z7525 u82 82),(R u32 Z1221 32),(R u32 Z1221 32)⟩,Z2201,Z3617,(R (R Z6800 u68 68) u82 82)⟩,⟨⟨(R u96 Z1445 96),(R Z7629 u83 83),(R u96 Z1445 96),(R u96 Z1445 96)⟩,(R u113 Z2518 113),Z4134,(R Z6949 u82 82)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21074 ok21074)
