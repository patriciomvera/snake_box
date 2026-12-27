import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H1_R1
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
private def s16849 : Store4 := (node (node (node (node (node (node (lf 172045) (lf 17249026170) (lf 172045) (lf 172045)) (lf 1613893) (lf 2023543) (lf 8043555121041219354652)) (node (node (lf 981886983952629915) (lf 573454) (lf 981886983952629915) (lf 981886983952629915)) (lf 5436416017) (lf 14093889002893308837950) (lf 8855220874082240544808)) (node (node (lf 846773498580074636) (lf 84667093270554) (lf 846773498580074636) (lf 846773498580074636)) (lf 138003407855771) (lf 3227955) (lf 9298239979323086733370)) (node (lf 16711622825) (lf 136904835670185) (lf 3178869) (lf 137449758998550))) (node (node (node (lf 42333143965709) (lf 1125976880844013580) (lf 42333143965709) (lf 42333143965709)) (lf 14027399365) (lf 140204310323415) (lf 9150422815860589019164)) (node (node (lf 52231030431771) (lf 90162503909396) (lf 52231030431771) (lf 52231030431771)) (lf 51132995625029) (lf 3416479) (lf 7600878309163263246382)) (node (node (lf 7583703081) (lf 107756837699622) (lf 7583703081) (lf 7583703081)) (lf 6376087639) (lf 3162439) (lf 9298276025712291807322)) (node (lf 137451705688218) (lf 1941613) (lf 3441021) (lf 141300398063654))) (node (node (node (lf 1216014783430770703) (lf 107761535320076) (lf 1216014783430770703) (lf 1216014783430770703)) (lf 128657491869899) (lf 9445854496202495295672) (lf 8043555122140730982430)) (node (node (lf 1319057) (lf 909834881834975252) (lf 1319057) (lf 1319057)) (lf 65426780905495) (lf 3424537) (lf 9372026949020989390894)) (node (node (lf 64324987412501) (lf 909834881834991684) (lf 64324987412501) (lf 64324987412501)) (lf 729121) (lf 3490125) (lf 1157559254048997388)) (node (lf 12684992669) (lf 1080994218401956012) (lf 8043618164838932889616) (lf 1062957275004371012))) (node (node (node (lf 1252047979033067543) (lf 163854) (lf 1252047979033067543) (lf 1252047979033067543)) (lf 8707854109071898132620) (lf 9372076526007534436538) (lf 8043618172535514284062)) (node (node (lf 11879653541) (lf 1126029657402867732) (lf 11879653541) (lf 11879653541)) (lf 14564368585) (lf 3408169) (lf 9372026953419035902006)) (node (lf 93696104730989123407855638) (lf 1925351) (lf 3162467) (lf 10805100564)) (node (lf 466993) (lf 16577880275) (lf 6641539521041959993372) (lf 17248698450)))) (node (node (node (node (lf 565269) (lf 76970511679500) (lf 565269) (lf 565269)) (lf 13691846853) (lf 69826975031351) (lf 8043564128240474112028)) (node (node (lf 51129237069845) (lf 2550317076) (lf 51129237069845) (lf 51129237069845)) (lf 16174948559) (lf 2105473) (lf 9297996775047603634216)) (node (node (lf 3288719399) (lf 11006165028) (lf 3288719399) (lf 3288719399)) (lf 6241869901) (lf 3391797) (lf 9298077857433082495048)) (node (lf 67624059232283) (lf 1117024664621220008) (lf 3408249) (lf 1157552657918656538))) (node (node (node (lf 112710479126669) (lf 9395421196) (lf 112710479126669) (lf 112710479126669)) (lf 1663051) (lf 9372063017957968363702) (lf 8043699236229295472668)) (node (node (lf 86441664369572614550765582) (lf 4697931796) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 64327135043605) (lf 3547567) (lf 9297996778346138517550)) (node (node (lf 11879686313) (lf 135247849635878) (lf 11879686313) (lf 11879686313)) (lf 8523604055) (lf 3293511) (lf 88520082333708)) (node (lf 8389107771) (lf 68726792233005) (lf 3359103) (lf 141303753916454))) (node (node (node (lf 936845490254913676) (lf 1125976880844423180) (lf 936845490254913676) (lf 936845490254913676)) (lf 114912724082885) (lf 69827377979451) (lf 8043564129339985739806)) (node (node (lf 3557138469) (lf 111055641034772) (lf 3557138469) (lf 3557138469)) (lf 1108007568621101266) (lf 3244315) (lf 7822257255745224917044)) (node (node (lf 93091568025198314593222676) (lf 129755526299716) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (lf 1827033) (lf 3342675) (lf 141298250317838)) (node (lf 4228341791) (lf 62129722695729) (lf 6862891440528599253016) (lf 141302814277702))) (node (node (node (lf 10330573028833030774806) (lf 111055640641550) (lf 10330573028833030774806) (lf 10330573028833030774806)) (lf 43435743043599) (lf 114852675792889672658419804) (lf 9371783745845017919518)) (node (node (lf 7181131823) (lf 11006148630) (lf 7181131823) (lf 7181131823)) (lf 67626206978075) (lf 3522857) (lf 8043699252721969889338)) (node (lf 3825655861) (lf 16577798375) (lf 3309923) (lf 129753177489428)) (node (lf 1564833) (lf 68727597867061) (lf 7526983236581629083676) (lf 1157560359734657128)))) (node (node (node (node (lf 1646761) (lf 1107962482066046988) (lf 1646761) (lf 1646761)) (lf 179225630408775) (lf 136905775538391) (lf 8043600157037493141532)) (node (node (lf 85837127663781805736230924) (lf 129749620015124) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 185823237144659) (lf 1056881) (lf 9371927866530652176424)) (node (node (lf 12752126127) (lf 11006263332) (lf 12752126127) (lf 12752126127)) (lf 6241820701) (lf 3350935) (lf 9372081008709192351820)) (node (lf 8254873651) (lf 893035) (lf 3506553) (lf 1157562553523453978))) (node (node (node (lf 112160656195725) (lf 90169349013516) (lf 112160656195725) (lf 112160656195725)) (lf 1486246157188956235) (lf 66528440393833) (lf 8855419025868775440412)) (node (node (lf 1318945) (lf 311316) (lf 1318945) (lf 1318945)) (lf 134704470319301) (lf 3440913) (lf 9150485876150976970798)) (node (node (lf 168228903354419) (lf 16375513126) (lf 168228903354419) (lf 168228903354419)) (lf 14967070927) (lf 3490121) (lf 134151224172660)) (node (lf 8389107757) (lf 139104127639725) (lf 3539327) (lf 141302814277682))) (node (node (node (lf 3556974613) (lf 129751768203276) (lf 3556974613) (lf 3556974613)) (lf 130305886871693) (lf 13946306040904549089338) (lf 6863008537417445982238)) (node (node (lf 12080971941) (lf 1044946171204288532) (lf 12080971941) (lf 12080971941)) (lf 5973385289) (lf 3490077) (lf 8043618185729653817398)) (node (node (lf 1098981675520925860) (lf 137452107808836) (lf 1098981675520925860) (lf 1098981675520925860)) (lf 2105565) (lf 3318163) (lf 2105358)) (node (lf 4228243487) (lf 1153054011597586608) (lf 8043492068447412797464) (lf 2105414))) (node (node (node (lf 32437673631771) (lf 11006148622) (lf 32437673631771) (lf 32437673631771)) (lf 122059751022794) (lf 114852675792886373586534460) (lf 8043744273325080887326)) (node (node (lf 163834346553388) (lf 945863679390810134) (lf 163834346553388) (lf 163834346553388)) (lf 67626072694811) (lf 3260715) (lf 8043735281518988918842)) (node (lf 8120639541) (lf 62129453998121) (lf 3178861) (lf 141303619682324)) (node (lf 2105533) (lf 139104664576213) (lf 8043492070646436053020) (lf 1157559260491448428)))) (node (node (node (node (lf 109962438312080) (lf 76969169551372) (lf 109962438312080) (lf 109962438312080)) (lf 48933166964805) (lf 140204444672183) (lf 7822257242551085383708)) (node (node (lf 34636696870935) (lf 84664945688596) (lf 34636696870935) (lf 34636696870935)) (lf 133055538430163) (lf 2105585) (lf 8043618180232095678508)) (node (node (lf 3288703017) (lf 111061680865316) (lf 3288703017) (lf 3288703017)) (lf 14832853205) (lf 3473729) (lf 9298140915524447191126)) (node (lf 104466222637210) (lf 16846266603) (lf 3244411) (lf 1157552658589745188))) (node (node (node (lf 43432789811215) (lf 9395552268) (lf 43432789811215) (lf 43432789811215)) (lf 1053962173398221003) (lf 113643749955257345633878072) (lf 9372080982320913285148)) (node (node (lf 270353) (lf 127550328553492) (lf 270353) (lf 270353)) (lf 1761367) (lf 3211543) (lf 9371873826633658515502)) (node (node (lf 64325255864371) (lf 573490) (lf 64325255864371) (lf 64325255864371)) (lf 778329) (lf 3293515) (lf 88520081440780)) (node (lf 16980091067) (lf 132507057627309) (lf 6862900443329807499280) (lf 137449758998578))) (node (node (node (lf 30238650343447) (lf 1476558862) (lf 30238650343447) (lf 30238650343447)) (lf 121509793800333) (lf 9372081034555501134010) (lf 7527109338470707314718)) (node (node (lf 161631833538599) (lf 1126010965704917012) (lf 161631833538599) (lf 161631833538599)) (lf 5973286937) (lf 3178789) (lf 9371864823832450269238)) (node (node (lf 34638307680279) (lf 129755928952906) (lf 34638307680279) (lf 34638307680279)) (lf 2105553) (lf 3473761) (lf 88521021014036)) (node (lf 516153) (lf 16577896691) (lf 9372080980121890029592) (lf 13557309514))) (node (node (node (lf 1270046982769180699) (lf 107756837699598) (lf 1270046982769180699) (lf 1270046982769180699)) (lf 5436448841) (lf 9445872513899808129212) (lf 9371927861033094037534)) (node (node (lf 7315234853) (lf 15838576662) (lf 7315234853) (lf 7315234853)) (lf 122610245066907) (lf 3457325) (lf 8855419042361449857082)) (node (lf 12416639145) (lf 132506789404841) (lf 3457393) (lf 141298250317846)) (node (lf 1450145) (lf 139104664330421) (lf 9371657643955939688476) (lf 1157562559026380908))))) (node (node (node (node (node (lf 303117) (lf 1157562559697469558) (lf 303117) (lf 303117)) (lf 46734412161093) (lf 69827109511255) (lf 9297933718055750565916)) (node (node (lf 119859250954395) (lf 137447141326862) (lf 119859250954395) (lf 119859250954395)) (lf 7583965201) (lf 9445881521099733975230) (lf 9150368779262130241576)) (node (node (lf 1062952877965025444) (lf 1062934181702844442) (lf 1062952877965025444) (lf 1062952877965025444)) (lf 138003407790235) (lf 3277107) (lf 9298276008120105762874)) (node (lf 1531963) (lf 1117024664621465800) (lf 3211639) (lf 141304022384662))) (node (node (node (lf 42334217707533) (lf 693631310174011404) (lf 42334217707533) (lf 42334217707533)) (lf 14564270277) (lf 140204310323383) (lf 9297996768450533867548)) (node (node (lf 52228882882575) (lf 90163309215764) (lf 52228882882575) (lf 52228882882575)) (lf 64327135158341) (lf 3449251) (lf 7896026214343152943150)) (node (node (lf 7583703057) (lf 1062957271447273510) (lf 7583703057) (lf 7583703057)) (lf 6376087631) (lf 3211591) (lf 9372063002007264231514)) (node (lf 4094124085) (lf 68727060930637) (lf 3473789) (lf 141302814277670))) (node (node (node (lf 82209907429036952849072140) (lf 909804095509413900) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 1679437) (lf 2056315) (lf 6862972508620426952734)) (node (node (lf 1351717) (lf 945863679390810132) (lf 1351717) (lf 1351717)) (lf 135804653068499) (lf 3473689) (lf 9372062977818008420398)) (node (node (lf 33538661720085) (lf 111063828348996) (lf 33538661720085) (lf 33538661720085)) (lf 1056849) (lf 3195219) (lf 1125988426924900364)) (node (lf 16980091053) (lf 1135037413930401964) (lf 9372026932528314974224) (lf 1157554859760517188))) (node (node (node (lf 1252047979033116695) (lf 137447140917262) (lf 1252047979033116695) (lf 1252047979033116695)) (lf 8707854109071898083468) (lf 2072701) (lf 8855274911780210950174)) (node (node (lf 12416524453) (lf 16778215444) (lf 12416524453) (lf 12416524453)) (lf 16711885013) (lf 3424553) (lf 9372062982216054931510)) (node (lf 12752191671) (lf 1990887) (lf 3195235) (lf 111061479538708)) (node (lf 1056825) (lf 16846315731) (lf 6715326497336932417564) (lf 1157554862176436328)))) (node (node (node (node (lf 565285) (lf 1044912086343335948) (lf 565285) (lf 565285)) (lf 14228717765) (lf 1684412239320891446) (lf 6862999529118679597084)) (node (node (lf 33537051025421) (lf 107756703105044) (lf 33537051025421) (lf 33537051025421)) (lf 14027432137) (lf 1056895) (lf 9371783751342576058408)) (node (node (lf 3154436111) (lf 1107975676205776932) (lf 3154436111) (lf 3154436111)) (lf 8389369947) (lf 3424565) (lf 9298239987019668127816)) (node (lf 34638576115739) (lf 1925227) (lf 3424633) (lf 1157554856941944858))) (node (node (node (lf 112711552868493) (lf 1125976880844029964) (lf 112711552868493) (lf 112711552868493)) (lf 50033081294923) (lf 9372063017957968232630) (lf 8043708243428550230044)) (node (node (lf 999903581619609754) (lf 111055640772628) (lf 999903581619609754) (lf 999903581619609754)) (lf 102762974726248130400632852) (lf 3211535) (lf 9371783754641110941742)) (node (node (lf 16174686381) (lf 13556596774) (lf 16174686381) (lf 16174686381)) (lf 8523604047) (lf 3342663) (lf 10805583892)) (node (lf 4094074909) (lf 13429788191944845393964) (lf 3383707) (lf 141304022384678))) (node (node (node (lf 1946361877) (lf 111060070252556) (lf 1946361877) (lf 1946361877)) (lf 121509793849541) (lf 68727731871803) (lf 9297942726354516951070)) (node (node (lf 1315079681447624741) (lf 573460) (lf 1315079681447624741) (lf 1315079681447624741)) (lf 135254830153943) (lf 3391773) (lf 8043618184630142189620)) (node (node (lf 103366442524836) (lf 9003074065242245660740) (lf 103366442524836) (lf 103366442524836)) (lf 2105567) (lf 3391829) (lf 107762944606222)) (node (lf 8523341883) (lf 13577380161132188794928) (lf 8043483061248158040088) (lf 129753177489478))) (node (node (node (lf 10330573028833030774804) (lf 180238) (lf 10330573028833030774804) (lf 10330573028833030774804)) (lf 52232104501263) (lf 114852675792889672658419772) (lf 8043681222930297585694)) (node (node (lf 163831125229612) (lf 107756703236118) (lf 163831125229612) (lf 163831125229612)) (lf 67626341195803) (lf 3162411) (lf 8855355991966666555450)) (node (lf 3825655833) (lf 1908841) (lf 3342691) (lf 141303082745876)) (node (lf 2105535) (lf 66528305913909) (lf 7600770212876601507868) (lf 1126027460996972648)))) (node (node (node (node (lf 13490135185) (lf 1125976880843964428) (lf 13490135185) (lf 13490135185)) (lf 179226167279687) (lf 136905775538359) (lf 9371765730346996776988)) (node (node (lf 990895282853224602) (lf 180244) (lf 990895282853224602) (lf 990895282853224602)) (lf 185823505580115) (lf 2105599) (lf 9372026945722454507560)) (node (node (lf 12752126127) (lf 107763145932836) (lf 12752126127) (lf 12752126127)) (lf 8389369933) (lf 3375425) (lf 9372026966613175435342)) (node (lf 67623924949019) (lf 8255266891) (lf 3539321) (lf 141298250334244))) (node (node (node (lf 112161729937549) (lf 882782497342275596) (lf 112161729937549) (lf 112161729937549)) (lf 1486246157188972619) (lf 66528306077785) (lf 9150566931048665137180)) (node (node (lf 270367) (lf 107756703334420) (lf 270367) (lf 270367)) (lf 990910679573217476) (lf 3457297) (lf 8855364992568851546158)) (node (node (lf 168229171789875) (lf 16778215462) (lf 168229171789875) (lf 168229171789875)) (lf 14967038159) (lf 3539273) (lf 137449759055994)) (node (lf 8389107741) (lf 130307900154029) (lf 5829873768000938803216) (lf 141303082745906))) (node (node (node (lf 5704458261) (lf 9076861010750892507148) (lf 5704458261) (lf 5704458261)) (lf 130306155323589) (lf 140204713140467) (lf 8043600158137004769310)) (node (node (lf 12081004709) (lf 1062960569982205972) (lf 12081004709) (lf 12081004709)) (lf 8120901717) (lf 3359007) (lf 9297996782744185028662)) (node (node (lf 1499191) (lf 1062960569982206022) (lf 1499191) (lf 1499191)) (lf 1810593) (lf 3375457) (lf 137449758998542)) (node (lf 8523341871) (lf 1153054011597390000) (lf 7895990173451506008088) (lf 137449758998598))) (node (node (node (lf 50029859676187) (lf 4697931790) (lf 50029859676187) (lf 50029859676187)) (lf 14899871951) (lf 139105067245805) (lf 8855419026968287068190)) (node (node (lf 163834346553390) (lf 1062957271447273494) (lf 163834346553390) (lf 163834346553390)) (lf 67626072629275) (lf 3309867) (lf 8043744288718243676218)) (node (lf 3825541145) (lf 66527500509225) (lf 3285391) (lf 137447141023764)) (node (lf 1515697) (lf 139104933028053) (lf 8855148809891132719132) (lf 1108015261510713452)))) (node (node (node (node (lf 1155085) (lf 882782497342128140) (lf 1155085) (lf 1155085)) (lf 57729259987013) (lf 136905775440055) (lf 7896044218846057807900)) (node (node (lf 52228882915351) (lf 882790193923571732) (lf 52228882915351) (lf 52228882915351)) (lf 133055538446547) (lf 3219847) (lf 9297996777246626889772)) (node (node (lf 3288702993) (lf 115459727441956) (lf 3288702993) (lf 3288702993)) (lf 14832853197) (lf 3506497) (lf 9371927891819419615318)) (node (lf 137451705696443) (lf 15906726091) (lf 3375485) (lf 11007172644))) (node (node (node (lf 43433863553039) (lf 882782497342373900) (lf 43433863553039) (lf 43433863553039)) (lf 119860593524939) (lf 136905775554793) (lf 6862945487022662680606)) (node (node (lf 1319071) (lf 129749620244500) (lf 1319071) (lf 1319071)) (lf 65426781003847) (lf 3277079) (lf 9150548926545760272430)) (node (node (lf 64325524299827) (lf 13556596786) (lf 64325524299827) (lf 64325524299827)) (lf 761945) (lf 3342667) (lf 882794047046451212)) (node (lf 12685058221) (lf 139104127393965) (lf 8043492064049366286352) (lf 141304022384690))) (node (node (node (lf 47830836387863) (lf 3355607054) (lf 47830836387863) (lf 47830836387863)) (lf 130305886822541) (lf 9372081034555501002938) (lf 7600896314765679738910)) (node (node (lf 1384489) (lf 1126015363751493652) (lf 1384489) (lf 1384489)) (lf 8120901657) (lf 3211559) (lf 9371873831031705026614)) (node (node (lf 30239992635415) (lf 137452510462026) (lf 30239992635415) (lf 30239992635415)) (lf 1712289) (lf 3490145) (lf 10804838420)) (node (lf 516145) (lf 16846332147) (lf 6198817663272125448220) (lf 17248632906))) (node (node (node (lf 1270064576834273307) (lf 909834881834975246) (lf 1270064576834273307) (lf 1270064576834273307)) (lf 7583965261) (lf 9445872510601273245884) (lf 9372080983420424912926)) (node (node (lf 7315234829) (lf 7231862351899992031258) (lf 7315234829) (lf 7315234829)) (lf 138003676356811) (lf 3506477) (lf 9150566947541339553850)) (node (lf 16711622839) (lf 136905372803273) (lf 3482023) (lf 141302814277654)) (node (lf 2105521) (lf 1135043461982863572) (lf 6862945485923151052828) (lf 17248977012))))) (node (node (node (node (node (lf 565261) (lf 76967290454028) (lf 565261) (lf 565261)) (lf 5704851525) (lf 69827109511223) (lf 6862972507520915324956)) (node (node (lf 15944730714125) (lf 14093533198) (lf 15944730714125) (lf 15944730714125)) (lf 14027448525) (lf 1153061709118423230) (lf 9371765736944066543656)) (node (node (lf 1062952877965025420) (lf 882795691481808932) (lf 1062952877965025420) (lf 1062952877965025420)) (lf 9224371956933029675210) (lf 3309875) (lf 9372062984415078187066)) (node (lf 33539064487963) (lf 1117024664621465768) (lf 3252619) (lf 141297579343898))) (node (node (node (lf 5167620109) (lf 76968364261388) (lf 5167620109) (lf 5167620109)) (lf 15638012101) (lf 140204310192311) (lf 9371783744745506291740)) (node (node (lf 52231030431767) (lf 11006148628) (lf 52231030431767) (lf 52231030431767)) (lf 64327135158293) (lf 3482023) (lf 9150404811357684154414)) (node (node (lf 11879702701) (lf 13153894438) (lf 11879702701) (lf 11879702701)) (lf 8523604059) (lf 3227975) (lf 9372063014101892137072)) (node (lf 4094124077) (lf 68727060930605) (lf 3506557) (lf 1318950))) (node (node (node (lf 10035389090458612408334) (lf 1062926485121712140) (lf 10035389090458612408334) (lf 10035389090458612408334)) (lf 100344827939109294114947084) (lf 69827377979499) (lf 7600842271570151194654)) (node (node (lf 3020234789) (lf 13153894420) (lf 3020234789) (lf 3020234789)) (lf 1108007568621101266) (lf 3490073) (lf 9372080992216517935150)) (node (node (lf 64324987297813) (lf 9002956971651933814852) (lf 64324987297813) (lf 64324987297813)) (lf 106390194915959185433296928) (lf 3227987) (lf 10804690958)) (node (lf 4228341815) (lf 1135039063399170220) (lf 9372080975723843518480) (lf 17248583748))) (node (node (node (lf 10330428900450345598996) (lf 90162369576974) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 1695823) (lf 68727732084845) (lf 9150422816960100646942)) (node (node (lf 15637749925) (lf 882795691481792534) (lf 15637749925) (lf 15637749925)) (lf 1794139) (lf 3457321) (lf 9372080996614564446262)) (node (lf 135252682408119) (lf 1990891) (lf 3228003) (lf 115459526115348)) (node (lf 96718788214909369626001440) (lf 2007157) (lf 6862900449926877265948) (lf 17248878696)))) (node (node (node (node (lf 1384593) (lf 1062926485121253388) (lf 1384593) (lf 1384593)) (lf 14228750533) (lf 1684415537855774774) (lf 8043591149838238384156)) (node (node (lf 51129237069837) (lf 4697800724) (lf 51129237069837) (lf 51129237069837)) (lf 16174948553) (lf 1056893) (lf 9371846801737359360040)) (node (node (lf 11142112670088899641358) (lf 882795691481907236) (lf 11142112670088899641358) (lf 11142112670088899641358)) (lf 6241869853) (lf 3359031) (lf 9372026963314640552008)) (node (lf 4228341787) (lf 8255283307) (lf 3449251) (lf 10805788698))) (node (node (node (lf 112711552966797) (lf 693631310979350540) (lf 112711552966797) (lf 112711552966797)) (lf 58829979623499) (lf 9372063017957162926262) (lf 8043735265026314502172)) (node (node (lf 999903581619609754) (lf 127550328455188) (lf 999903581619609754) (lf 999903581619609754)) (lf 119311307530437) (lf 3375377) (lf 7600959373956556062766)) (node (node (lf 16174686377) (lf 14093533222) (lf 16174686377) (lf 16174686377)) (lf 8523603999) (lf 3424585) (lf 141302814277665)) (node (lf 8389107765) (lf 132507057873101) (lf 3408255) (lf 17247551538))) (node (node (node (lf 29139004497941) (lf 9224281840953506480140) (lf 29139004497941) (lf 29139004497941)) (lf 130305886871749) (lf 69827243499579) (lf 6862999530218191224862)) (node (node (lf 99517413531813) (lf 137447141326868) (lf 99517413531813) (lf 99517413531813)) (lf 5973401685) (lf 3440925) (lf 9297996781644673400884)) (node (node (lf 1098981675520925860) (lf 9224434994127162933316) (lf 1098981675520925860) (lf 1098981675520925860)) (lf 1826977) (lf 3539285) (lf 141302814277646)) (node (lf 4228309023) (lf 13577380161131920359472) (lf 6420178589958019465240) (lf 141303082745926))) (node (node (node (lf 118759605141657) (lf 882795691481792526) (lf 118759605141657) (lf 118759605141657)) (lf 122059751022794) (lf 114852675792889672658288700) (lf 8043699237328807100446)) (node (node (lf 1342130966965370924) (lf 311318) (lf 1342130966965370924) (lf 1342130966965370924)) (lf 67626072694859) (lf 3195179) (lf 9298077849736501100602)) (node (lf 3825639465) (lf 66528037642313) (lf 3178857) (lf 1318932)) (node (lf 1548465) (lf 68727329169461) (lf 7822131141761518780444) (lf 1157562558757945448)))) (node (node (node (node (lf 13490266257) (lf 693631310173995020) (lf 13490266257) (lf 13490266257)) (lf 179226167328839) (lf 140204444672231) (lf 7379535384781250838556)) (node (node (lf 990895282853224588) (lf 137447140933652) (lf 990895282853224588) (lf 990895282853224588)) (lf 185823505596499) (lf 2105597) (lf 9372080988917983051816)) (node (node (lf 3288719401) (lf 1062939679261245476) (lf 3288719401) (lf 3288719401)) (lf 6241755165) (lf 3408193) (lf 9372081009808703979598)) (node (lf 8254873627) (lf 1007723) (lf 3187075) (lf 882795697723179044))) (node (node (node (lf 918828892453732493) (lf 76970511876108) (lf 918828892453732493) (lf 918828892453732493)) (lf 120410416455883) (lf 113643749955258445950812216) (lf 9298140883638609985564)) (node (node (lf 270365) (lf 4698030100) (lf 270365) (lf 270365)) (lf 1098999269854716114) (lf 3490065) (lf 9150512897748741242926)) (node (node (lf 168229171806259) (lf 1126034055449444390) (lf 168229171806259) (lf 168229171806259)) (lf 17114587351) (lf 3195211) (lf 76968028651532)) (node (lf 12685107381) (lf 139104396091597) (lf 6862891436130552741904) (lf 2105394))) (node (node (node (lf 46732801155093) (lf 9224434963340837355532) (lf 46732801155093) (lf 46732801155093)) (lf 114912724033677) (lf 140204713140459) (lf 9371765731446508404766)) (node (node (lf 161631296618535) (lf 13556596756) (lf 161631296618535) (lf 161631296618535)) (lf 5973385241) (lf 3473695) (lf 9371783759039157452854)) (node (node (lf 31339772796951) (lf 15838576710) (lf 31339772796951) (lf 31339772796951)) (lf 2105561) (lf 3408225) (lf 10804707348)) (node (lf 8523341855) (lf 1153054011328954544) (lf 9371765728147973521432) (lf 1044946175029739594))) (node (node (node (lf 50031738724379) (lf 311310) (lf 50031738724379) (lf 50031738724379)) (lf 7583965263) (lf 139105067180253) (lf 9150566932148176764958)) (node (node (lf 1417261) (lf 1126007667169984534) (lf 1417261) (lf 1417261)) (lf 104576584825608357357895706) (lf 3326251) (lf 9298122885732774887482)) (node (lf 8120639529) (lf 1621357445551554600) (lf 3408241) (lf 137449758998548)) (node (lf 1515681) (lf 139104933028021) (lf 9150296715071022415900) (lf 1157560360003092588)))) (node (node (node (node (lf 3020038157) (lf 1062926485121302540) (lf 3020038157) (lf 3020038157)) (lf 12101532535098593321028) (lf 136905775308983) (lf 8043618171436002656284)) (node (node (lf 34636696870927) (lf 10334978068) (lf 34636696870927) (lf 34636696870927)) (lf 1744981) (lf 3252619) (lf 9298140892434703007788)) (node (node (lf 7583703085) (lf 137449960325156) (lf 7583703085) (lf 7583703085)) (lf 14832804045) (lf 3522881) (lf 9372081014206750490710)) (node (lf 1126004373065261210) (lf 16846250187) (lf 3391869) (lf 1157559255659610148))) (node (node (node (lf 43433863667727) (lf 1062926485121548300) (lf 43433863667727) (lf 43433863667727)) (lf 128656686547147) (lf 9445854497302812229816) (lf 8043537107742221467678)) (node (node (lf 1319069) (lf 409620) (lf 1319069) (lf 1319069)) (lf 47834326425623) (lf 3293463) (lf 9371909855430677545006)) (node (node (lf 29140480991253) (lf 15570108466) (lf 29140480991253) (lf 29140480991253)) (lf 761937) (lf 3391821) (lf 10805673996)) (node (lf 12685058205) (lf 1135039063399416012) (lf 7600842263873569800208) (lf 107762944622660))) (node (node (node (lf 47832447000599) (lf 4697784334) (lf 47832447000599) (lf 47832447000599)) (lf 8707854109071898132676) (lf 9372081034554964132026) (lf 7822257243650597011486)) (node (node (lf 57727112241189) (lf 15570108436) (lf 57727112241189) (lf 57727112241189)) (lf 14564384981) (lf 3309863) (lf 9371900852629469298742)) (node (node (lf 65424633258023) (lf 137454792163436) (lf 65424633258023) (lf 65424633258023)) (lf 9445732885817342951584) (lf 3514795) (lf 17247289364)) (node (lf 499769) (lf 16443662547) (lf 6346391615862070296604) (lf 1157552661676752978))) (node (node (node (lf 1270064576834289691) (lf 13153894414) (lf 1270064576834289691) (lf 1270064576834289691)) (lf 5436448785) (lf 115457138711704186634616894) (lf 7379481348182792060968)) (node (node (lf 90673421238059478307602444) (lf 90170288537626) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (lf 138003407855819) (lf 3359023) (lf 9298140900131284402234)) (node (lf 12416622761) (lf 136905372803241) (lf 3506545) (lf 1318934)) (node (lf 2105505) (lf 1135043461982863540) (lf 8043537106642709839900) (lf 17248993398))))) (node (node (node (node (node (lf 303125) (lf 76969169502220) (lf 303125) (lf 303125)) (lf 117111747322053) (lf 66528440148023) (lf 7600842270470639566876)) (node (node (lf 33537051025429) (lf 90162369576980) (lf 33537051025429) (lf 33537051025429)) (lf 14027448521) (lf 1153061708849987774) (lf 8043618178033072422952)) (node (node (lf 8707709976289488437388) (lf 909817289648685092) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 6241869909) (lf 3326259) (lf 8855355999663247949896)) (node (lf 4094124059) (lf 1080992019110232232) (lf 3375481) (lf 882794047985975322))) (node (node (node (lf 95118293082253) (lf 76970511745036) (lf 95118293082253) (lf 95118293082253)) (lf 1044953874766045380) (lf 9372063017957968363734) (lf 8043681221830785957916)) (node (node (lf 86441664369572614550798358) (lf 107756703236116) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 64327672045589) (lf 3514795) (lf 7600896323561772761134)) (node (node (lf 16174686383) (lf 573478) (lf 16174686383) (lf 16174686383)) (lf 6376087583) (lf 3260743) (lf 9372081032898448162936)) (node (lf 4094124061) (lf 62129722466349) (lf 3539325) (lf 2105382))) (node (node (node (lf 10035389090458612408332) (lf 9395814412) (lf 10035389090458612408332) (lf 10035389090458612408332)) (lf 100344827939109294114897932) (lf 69827377979483) (lf 7895990176750040891422)) (node (node (lf 3557105701) (lf 1126007667169984532) (lf 3557105701) (lf 3557105701)) (lf 122060287959250) (lf 3522841) (lf 9371765743541136310324)) (node (node (lf 93091568025198314593337364) (lf 9224317900536851087428) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 1827037) (lf 3293523) (lf 17247141902)) (node (lf 4228341807) (lf 1974385) (lf 5829873772398985314328) (lf 141301337702470))) (node (node (node (lf 84628054252200188107210772) (lf 107756703105038) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 44535523106831) (lf 68727329366109) (lf 9297996769550045495326)) (node (node (lf 1044936280432255140) (lf 90164651393046) (lf 1044936280432255140) (lf 1044936280432255140)) (lf 51133398212635) (lf 3506473) (lf 8043681238323460374586)) (node (lf 135252682408119) (lf 16242262246) (lf 3260771) (lf 141302814277652)) (node (lf 1564861) (lf 68727597867093) (lf 7379409283991684235292) (lf 1157559260223012968)))) (node (node (node (node (lf 1646737) (lf 9395355660) (lf 1646737) (lf 1646737)) (lf 1468220762757857351) (lf 140204444672243) (lf 6863008536317934354460)) (node (node (lf 85837127663781805736280076) (lf 111055640641556) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 1728595) (lf 1056889) (lf 9298140890235679752232)) (node (node (lf 12752126127) (lf 90164651507748) (lf 12752126127) (lf 12752126127)) (lf 8389369941) (lf 3391803) (lf 9372081006510169096264)) (node (lf 3959840795) (lf 7315742795) (lf 3473785) (lf 17248239642))) (node (node (node (lf 94568470151309) (lf 738667309400621068) (lf 94568470151309) (lf 94568470151309)) (lf 1486246156383649867) (lf 2039929) (lf 8043744272225569259548)) (node (node (lf 122058542678175) (lf 129749620146196) (lf 122058542678175) (lf 122058542678175)) (lf 121510330785989) (lf 3408145) (lf 8855337970971087274030)) (node (node (lf 32439284441139) (lf 15838576678) (lf 32439284441139) (lf 32439284441139)) (lf 14967070935) (lf 3457353) (lf 2105377)) (node (lf 4094009373) (lf 132507057873069) (lf 3506559) (lf 127554154201138))) (node (node (node (lf 46731190542357) (lf 9224317869750525509644) (lf 46731190542357) (lf 46731190542357)) (lf 112713566560397) (lf 13946297033705294348346) (lf 8043591150937750011934)) (node (node (lf 11544101029) (lf 945866977925742612) (lf 11544101029) (lf 11544101029)) (lf 5973401625) (lf 3473693) (lf 9372080995515052818484)) (node (node (lf 134153036562613) (lf 134153572876356) (lf 134153036562613) (lf 134153036562613)) (lf 1810641) (lf 3391835) (lf 1318926)) (node (lf 8523341879) (lf 111225898279994892218925104) (lf 6862900447727854010392) (lf 1318982))) (node (node (node (lf 1269787) (lf 90164651393038) (lf 1269787) (lf 1269787)) (lf 122059751022794) (lf 114852675792889672121417788) (lf 8043735266125826129950)) (node (node (lf 163834346455084) (lf 107756837699606) (lf 163834346455084) (lf 163834346455084)) (lf 50033349713947) (lf 3244331) (lf 8043708259921224646714)) (node (lf 3825639449) (lf 66528037642281) (lf 3309929) (lf 2105364)) (node (lf 1548449) (lf 1675407238955171892) (lf 7895918118056491204636) (lf 17248911468)))) (node (node (node (node (lf 13490266265) (lf 76968364245004) (lf 13490266265) (lf 13490266265)) (lf 1646665) (lf 140204444672215) (lf 7527109337371195686940)) (node (node (lf 17044242358287) (lf 738675003700232212) (lf 17044242358287) (lf 17044242358287)) (lf 133055269994707) (lf 2105593) (lf 9371765739143089799212)) (node (node (lf 7583703087) (lf 11006427172) (lf 7583703087) (lf 7583703087)) (lf 8389369885) (lf 3440961) (lf 9372081013107238862932)) (node (lf 94905178124558541550665754) (lf 876619) (lf 3219847) (lf 909817295487451172))) (node (node (node (lf 25840603766799) (lf 945832893064986636) (lf 25840603766799) (lf 25840603766799)) (lf 129207314784459) (lf 113643749955258445145505848) (lf 9371927859933582409756)) (node (node (lf 270361) (lf 111055640870932) (lf 270361) (lf 270361)) (lf 1098999269854716100) (lf 3522833) (lf 9298086850338686091310)) (node (node (lf 1482805) (lf 13153894450) (lf 1482805) (lf 1482805)) (lf 778333) (lf 3244363) (lf 76974471102476)) (node (lf 12685107373) (lf 139104396091565) (lf 8043483056850111528976) (lf 141303619682354))) (node (node (node (lf 5704687637) (lf 137448349712396) (lf 5704687637) (lf 5704687637)) (lf 130306155323533) (lf 9372081034555501134042) (lf 7379535385880762466334)) (node (node (lf 161631833489447) (lf 1098989367538040852) (lf 161631833489447) (lf 161631833489447)) (lf 8120901705) (lf 3490079) (lf 9371846809433940754486)) (node (node (lf 34638307680295) (lf 1126029657402867782) (lf 34638307680295) (lf 34638307680295)) (lf 1777825) (lf 3440993) (lf 17247158292)) (node (lf 17114325167) (lf 9445818463007429755056) (lf 8043618169236979400728) (lf 1157552661139882058))) (node (node (node (lf 50031738740763) (lf 409614) (lf 50031738740763) (lf 50031738740763)) (lf 5436465169) (lf 9445872513900345000124) (lf 9298140884738121613342)) (node (node (lf 3020201997) (lf 13556596758) (lf 3020201997) (lf 3020201997)) (lf 138003542139083) (lf 3391789) (lf 9371909862027747311674)) (node (lf 8120639513) (lf 1621361843598065704) (lf 3441009) (lf 137447611514900)) (node (lf 2105529) (lf 136905641074869) (lf 9297870667660967264284) (lf 1126029660020228204)))) (node (node (node (node (lf 24740957921293) (lf 9395404812) (lf 24740957921293) (lf 24740957921293)) (lf 128107132035269) (lf 140204310421719) (lf 8855274910680699322396)) (node (node (lf 52228882915343) (lf 1125984577425457172) (lf 52228882915343) (lf 52228882915343)) (lf 48933972369477) (lf 3350935) (lf 9372080991117006307372)) (node (node (lf 3288670225) (lf 409638) (lf 3288670225) (lf 3288670225)) (lf 16980353237) (lf 3547567) (lf 9298239996915272777818)) (node (lf 137451571470490) (lf 137454793089226) (lf 3416479) (lf 107762944606246))) (node (node (node (lf 1216014783430656015) (lf 9395650572) (lf 1216014783430656015) (lf 1216014783430656015)) (lf 128657491853515) (lf 9445854497302006923448) (lf 6862963501421172195358)) (node (node (lf 1319065) (lf 137447141163028) (lf 1319065) (lf 1319065)) (lf 65426781003799) (lf 3408153) (lf 9150666020136072118318)) (node (node (lf 64324987412517) (lf 15838576690) (lf 64324987412517) (lf 64324987412517)) (lf 1056857) (lf 3457357) (lf 17248124940)) (node (lf 16980091061) (lf 1135039063399415980) (lf 9371765723749927010320) (lf 945863684692525124))) (node (node (node (lf 47832447049751) (lf 111055640625166) (lf 47832447049751) (lf 47832447049751)) (lf 8117504253868195217548) (lf 9298289549712696230074) (lf 7896044219945569435678)) (node (node (lf 10920940896786848227364) (lf 15838576660) (lf 10920940896786848227364) (lf 10920940896786848227364)) (lf 14564384969) (lf 3326247) (lf 9371927874227233570870)) (node (lf 65424633258007) (lf 2900074) (lf 3539297) (lf 107762944606228)) (node (lf 499761) (lf 16846348531) (lf 6420178592157042720796) (lf 1157554860700041298))) (node (node (node (lf 119857371906203) (lf 129749620408334) (lf 119857371906203) (lf 119857371906203)) (lf 7583965257) (lf 14093889002893577273406) (lf 7600842277067709333544)) (node (node (lf 130303739076749) (lf 882790193923670042) (lf 130303739076749) (lf 130303739076749)) (lf 120410684874907) (lf 3195187) (lf 9371927876426256826426)) (node (lf 16711622837) (lf 132506789159081) (lf 3539313) (lf 2105366)) (node (lf 9445588753034933305504) (lf 1135043461982617780) (lf 6862963500321660567580) (lf 16778535034))))))
set_option maxRecDepth 524288 in
private def p16849 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x1b8c049836f00221a12052c49509261b94244834b03fa07ac18b81b3068a023c0f280a500de02ac32a4093827a124c24b86e309321b8424a86e506b20d541a881fd03ee1b6c1d283a30d2e1b643db83ff09f2098c00d802b005a16fc30980b902460c5c0d982b3095e1284265808f01221e6404947b78926125c3f686e287ff124c24b86e30dba0b4c24a86e507ce122421c858f094a13942c584a30962126437086db07461b641d28697027a0d641a881fb03e21edc1598263020e089406187e701be0ffc06686848567006c01585bf01720aca36dc493092e1b8c24c86e1092a1b9424487b70db615dc251858b0fda1f5c36e83e705a610e23ebc493092e1b8c09e87ed0fc6089424c86e10f6e1b6c2bb84a309c61f0c3eb82db0baa005c342800b01bd1fb60ba81770d0a005c2ea47d7827a1f8c112849309321b843db86db0aee128c2c584970dc612241aa835108720f9415b46db89261264370848906b20d2c1e7827504e61b6a3dbc12102461a1400a85be89f304f424984990dc2125437282070db20e8c11287e2812701bc09e8493092e1b8c24c86e1092a1b94244835906aa0d440fe81f1056e024c1f2861308721ec4042858b074a0e8c25186970db212c4131802b0b7e13de09182b38506011a09ec13d0926125c3718499092a0d541a883bd09f213dc16982d70dba1b5c10382b28b3b048c14183ce8aeb06b423844f789f2126424a813d077a0efc249835103fa07c43db84f70c2600b404a44f789ee0e8424984970dc6126437084950dca122418b81b308e21ec42ce81e102ea05dc25086850baa15d41e7801704fe1b5a3dbc493092e1b8c24a86e506aa0d441f283e713291ec60d98317087211c42c487418b3e167227cc499092a04f41de83bf09ee0e8424984970dc61b84372848906a207f40f884f90d0a05d409087410f6210e42c4858b0942128c2ce8577079e0cf414184710b7e06cc01589cc8f63124c24b86e306aa07f40fb879985b601b603685d48e83125424984970dc61b940fb81f107ca0fa40a786c689f3126424a813d077e125c0fb81f109f20f740a583fc8dbf1e64003876689f3124c24c8495027a0efc0fb81f109f21b5626386c689f3124c24b86e3092a1b941f487fa89ef124c24b86e309321b841b7868506da004436b44c7819a05420d8c4a9098d039e06680e6829703340a5413d892e12540fb81f106ca06c44be813c861f1f5c3f6849306a20d2c18287dd05da1b7a0d8c1f703e20c3c0d883e5029d06c636a80c30742124c24c86e1092a1b94244801b01fe1a5c08e81b101fa13dc27c84a1094a15d42d18471067a0f2a36ac30f07320e6c1b283610742124c24b86e309321b8424a86e509120d641a881fd03e202543098317036611c42ce84a10aea1d041fd86d513820f1436c80cd04f61a14090836f079d0c3e1b28493092e1b8c24a86e50d8e0ff41f4830f0e811b5624981eb03e2066c36a84970dc6126437086d707060db43d881910fd90c3e00d83a10926125c37184990dc21254372848906aa0d4409e80c301fe1a5c1e2811d036203f412d84f9056e129436e85a307ce0c3c238413d8926125c37184950dca07dc0f881510d8e0fa43ce8771027a1eda3a0c77100021d024e7c35503fa07dc03649cd812a184a24dc15b0935272e07a896493930df42204603939206a40d28602939317fc0d88622938f0d2c13940ad83d60d2c05649c5868a11f42d48552930f0b8415a4235850e0cc44df898706ba08d44e1c2e104192706103831d04bd0f5e24c83d6937f0c6418d820c8a2b14540f2496586be259407749bd821603524c3c28704dd10b64de81e4885710ac1b1842c8ab712a42af44b9930e12e22a5c4a30b1515062cf854a894f129c2ad8344848f06c418983a901fa091c27d855d0a8126f628985a98b5616a24ddc597097114262cf850880fb01f42a284c98b0a13224dcc399078526de1c08440936b0e641e0450b873a0972266c091029213342c6850a932f0f7c1b3414d819a06ec0a6475d87320d9a3adc269042107fe3ad875d03fd15ce4cb84b889e315cc27849b3872e03ba4d8c39101e126be29b85448a6b257c29a4999857a26641094481891612024d6c48d062e079404885151357167c26549a989220f344d3c1e50af215ec28c49a58a8a16142cc44eb89d615c62ca85709347263c06a45638ac60d7a25dc573097526860fd81eb022114a62a8852889eb042c079449f893e13d226fc49f09bd267e26f8215093e14aa255c5970955126e24d80d8933b126424b8383070a085c06d821101aa14a42a884dc9337148c10a4999852a148e29189978b2e150a29bc5850a6d265615a86dc931b126424a898c9327093c10649918aa2151a39fc2510f8a001439f498f86be136c2cb8562931b09341de498b852a04d44c4c5470aa214124c3c59709fd26160ae897786be25dc09a449b89b6126c27f81349307257c27f4981826213fc24d84db01ad159e2b3835e89b3165426c497f92ee0d7a4bec14b07f9258e4b1853692f705044bcc35f026625de2b389758ae6140a4b9c96701e11b0e20486c2846725cc11945398aa214e24b9c49d0a6d25c63fe815d0f6925be103825c92db158c4b5c5970a4513be2c284ee893b12744b4c56506bd259e1af896589de258e2c2856492c313b44afc59709b5) (q (ReplayFast.packedGroup 6 0x176400b869502ea037c061876702a2051436740af8986163c39687c9092a124c24b872709120d541a5817705b610dc034840105821b02051c4b7092a124c09081230d2a00542e24093801e1254249835506a2080415484b4807717141ac834b03f607ac01d406d892a124c387800f03fa0d2c0f580af0cf6273c2ec806d0fce1d34051877a80db124c24a89cf0bb21c3c24c84970712039404984950926125c3938177001e12dc244835506a207dc0f881510d9e09fc03687710402015425a4093892612544e785d9069607ac0fe80af0cf61c3c00780930ef2028c3a4427f892a124c1a581eb03fa02bc33d81450eae1d1c051c0a30166125424984970e4e0b5c25b836d04fe003c244835506a20d2c0bb805b0e3a0b2c20084370b16163c2c8858d0af615742ab852f098a0d1410e806b054e080425ac2b70e2d00ee1398113092a124c38a803b0d8900f62ae84b4801f125424984970e4e12dc24483e50caa0dac4e785d9016e05dc16d84390b161634258803d003613dc24c8497001e00341c446c782460a0c021403d892a124c36385c5096e048c24484950926125c39383e5139e17640bb865506d60b6c21c858b0b1a0a0c25880b703fa0d641a581fb03d601140578273022619ec38a803d0d891b1e0fe835903f6012227bc4f70b891b06165871c8d2f0f64213465583fa125424984970e4e12dc1a581f703d6273c2ec80af0cf61954387836d0ef601640b186e48cab125424984970e4e12dc1ac83550696089c00885c30d2a0b1c1b7865480db09fc1b682d700d919563e487dd0ef60af438e463787b20da41b34625862e15d423885a509a3157426845f98caa18dc31280770bf1195632a866900e61bfa349c20704c51a363468195031e1eea346c79103221e12345c9a7079d1a1625b849709261c141b7868a8cab01d403886788c2707dc0f581628bab02dc18b804d0ae913962bd84e4827b02dc09e45c3892e125415883dd07f513062c684c08a2f145c0f244b78b86124c24b84990e4a07ec0f5800f001a12dc1c4874d0f46043c08586c08b870d644e384930932170c38989a10d8200ee01d87508b7f02dc03580470b1313042c684b08a1b16ac28645838aba13122bbc7d104361f922bac1b30121132e1f48574896f126424984b706da132a25bc499092612dc3864561868a12ce260858d0aad129625284b289a716ac269413d80d604f404845338b2e160a214c497092a124c1ec842708520ff415c8153026e13e61488989026113363e687df05761fd2265c3730d2512de1b7868c8953089410444a3895212da107c20f094325b41af43ff816a1332187c56106bd0ace1af8963045d04f6265859f097d04762528578815707dc0f881508127126424b87e70f3a03941c4406d887208742c7857b0a5d00b624c8497092a124c244835506a21b9437086e301261b5c13f82d706da02ac036802d0d2e04741d283cf0aee128c29680a5814a0872037c0c302a100b6249806d09321b8424b86e301261b5c1b6813d092a1b940fb81f100de0fa4363802d0db20e8c3f181510932125c0668388814b080415b402d8926125c37189cf0baa05dc05b80930dae0b5c24c86e104fe0c3c00d802d0056184c2df8123056612bc25884b30942128c25284cb098214642ac80a500d10c3e24984970dc61254372806f07d21b1c4e785d502ee126437080930dae0db416b827f027a0d641a881fb03e2098c08382010186033410e86850a66048406f82d3895213a2037c493092e1b8c4e785d502ee01b424c86e101261b5c1b682d704fe04f424a86e509120d641a887f108720e8c2c786d9094a14bc10e806f0402098a0a5c0e5019d01b624984990dc2125c37180930dae0db416b827f092a1b94244835503fa07dc1f2814b0d2e04741d283cf0aee128c2c5843902ee01b20a5c14b092e125424c809307060d8c1fe8389027a07ec0f88203819a040a037c01b0926126437084970dc6024c36b836d05ae09fc24481770872162c251806f016e12c430980270b7e048c023406f8036124c24c86e1092e1b8c04986d706da0b5c24a86e509121ec403783a30b7e00ac36c414b87ca124c24c86e1092e1b8c04986d706da0b5c09e84950dca0d641a887e3074a0e8c34b86d90296098c00d802b005a16fc309806f02ea05c434286c7019a1b7a0a5c49309321b8424a86e5027a125c37180930dae0db43f183a30db20e9434b83e501560b5c0fb81f10562080c00d824f005600b418785bf0c260f6c03783fd02ea052c34242038926126437084970dc6024c36b836d092a1b9409e87e3074a1a5c0fd81f1020902ae049820b092a124c37284970dc61b741f384990dc2024c36b836d027a0d641a881f703e2080c36c826300360ffc16987f1074a1a5c015802d0b7e184c055817502e21b5434243ff86a20d6409e8493092a1b9424c86e101261b5c10186d904c6006c24b86e306da07dc0f887e3074a1a5c015802d0b7e184c055817502e21a140a586c685a7126424b849507f60d8c1c142038746080c3e1406f892a124c37281b3062e12643708283024602e424b86e3091207f403740ab892a124c37281b3062e12643708283024602e424b86e3091207f41f382d300df10e42c4858b0942128c26584b10aae023c021834500de027c05686548127124c24c86e1092e) (ReplayFast.packedGroup 6 0x9a402b44e981e213a4099405780ae084212cc2af04b11a8e026806a8d43001c46545718ae20c3a34fc2b104191a761f1829a846308c414a44b584d212d234ac13702611a46112820a8d1b244c341c00911491a0600388a688bb127c077445b88ba0d9422d467d8012228226bc4d703c919ee08580d88b0312842c0820b053a1672325c4a10425191614e820a8c4b23ec00488968c27042c077459f81ea167c2d5c0db019d167e12183a70412085c1ba459d89720d7a2ccc209041a085c14e82130b2f148c148459592d2159c27789750abd1636098805505211616229836684b309641064581842e084a2bdc2bb057e239a2bac009114508c64d782308adb070c23d455f831e157a0dbc1b7020915a600088b08acb129c2d7455f826603c409b80f501a512e64c8829080af08bc10b82430411014e02b8053026212e4030455d85de0a522adc11d0aa502de00388b0804f02dc01340b5816a18921ffc1ab07fd156624687b08aa302d44d640af85aa02ba13ac2d504e9012624680488997123c2654531816a15d20bcc4971391058e0bc816288ff125c4db4439891e10e221bc48f086d023e05a808e812302d4048447d891611f2235c48b08fd10d624784348173123423540478172011a021c0b900850f3e24883ce80d702dc0354067816e019a032c0b700c901a605b806888db12342364471891a11c2234c48d08d111be246846e879712441e545118aba14c226bc55d09ad141e2888506897b154425e453f8af614fa296c58d0a59153e2cf854e8a7b167c29e450f8b3e143a2abc5950b0115562ca856c86bf15a41af43458abe0d122a9c5590689151e2ab83448a3715541a245198aa60d120f2c51b03c902ce28c81e4814f02cc053404581720112054c0b301510dc61ce8370812b125404a451f81721b1a28ec4910b3905360be814c87ab12641ea43d389320f4a1e8c49907a108c61cb82308a270e6c4c6447b892a11ea220c4970881121e2498486887f125c21f443d892e10f2242c4930909120e249848288f3125423c4477892a11da271c58d09c5140e09a84e901e113f60f283450ab61472278c51303c913b60f2851f0a3913a6278850285830d7c4bb85690aca15442c285470b320b0414a44db92e21e9a262c5ab09f9005e24a8493002d10261c687ee86e31254249830307be115a1b1c137026507f6056899c81e70bc414a40ad815a036c262875106c20d641a581fb03e207ac08783630336184c139858f03fa15e43d3867f01e603520fec49509261a9c35c86b70d42112427487aa815b02b40fe8363898a0d8c1b08495092607c40f5845908ae0c040cc41fd8ea2163c1a5835904e607ec0f5810f098a0d8424a849303ee07c40cd84090cfe15e435c86b70d4e1f9422483691006059433e40f389b6165c276880103e207ac0ce868d0b1e07ec0f5810f092a124c35486ab088a03ca056c1fb03d61d44087858f06e20dac262836106b20d2c13985d90af219ec33f834b06b21d4413981fd015a0d54113864b0bb219143c480970ef5192e26285c30ea20d842bc898d03fa02b424a88010f1e1dfc3fd87ef012e1194325467f85fe090233ec6a1092e124c35c84050d6919ee262836306c2195624a849305fa115a31cc00b0f41176624c84970cfe1ad41b786b28b17162c3fe44c5898a17621b8c49706e117663a88355069607ec0fb81eb058a0594089858f005a1ff22e2c0db134515e62bc87d086e7259c27a437186e60dc4341836d0cf9163e08587a68b171f4415d87e08af309a43ed456b892e124c25b872306de1a42297c499092a12dc38f84490df113de172829485af125424982d705521bdc22386f485af125424982d70de5127624e8598898b125c2498355069613121b9c499092e0dca274c7bb02b61e0a262c613058e10aa25ac5290429114622889a505290dc61b783710d610dce35f868106e61aba259c9770f69102620483690fc9102634688010f4e0e543fe89850f69101e4c780d687e3056c4bb402d892e124c01641458932125c35a86b306da1ab2016c145005a101420186a2805b124c24b8145005a101c35e43cd933e036216bc71908921c6a165c56b06bd0b06204845085531134225800e854f042c4b2428b8d32112434e427f86be25b41084275816a013c0b9806a82eb0fc41b341458d4a1b0c35d412192c203b2055c28b06360d72051c491079902561fc831f08ed024e24a817f07ea10f2036c0bd012901260d9846e80770f7c1b4875c80570b7c199828706b900a605a81af003e0242013c17705b60d142598066802f0f7c22c401582ea037a009c24f0061003e2498495096e125c393800f06da1c3c1b78695002a00ea007c493092a00ec0368017044a028c00784950926125c39381fd06b207ec02480150026006c34a85d902ea02dc16d802900561c5c049869f004e18e402780af00d606ac26286cf0aba02ac27380c301bd024e24984950e22003c25b849901ea0e9c1e287f10f86024c3b5402b801e0d541a882b68053125424984970e4e0b6c00d800f06aa0d4401580290d3e18e40d784b5015f013c188813c802f01b405184b7092a124c24481fd06b20d541a581fb044e005c1e6828304ea09ec2e287150e220124127826e802f01b400787e70146125424984970e4e07dc0f885790afe15ec28f84e9015e))) (q (ReplayFast.packedGroup 6 0x2ae14283e301560f8c34e819905310bb6260851685bf06cc23642dd818202fc06d8018858b03fc06942c182460a0c05142a982ee0b6c03485890089074601b81d101510a360bb8434846b093c1044095837e02520fdc2bd052100ce12880ff006507de22d846107b611ea0f8c20d047e0824170833106320a1c00b400f865e003a0f5c46507dd079e2ec846c81c7038c06741a1851a0f520cfc2fd0d39003e16f800e824f0a2409383d483330b74199801683070e54289418182f6104c20d875c82e30cec19f83410892072c3634169830211fa0b2c1c502d21452047c3170e8226ac2378195011d054e0b883e9086904e617e823e815b096c10440ab86360c7414c400f801e02aa015c00f005500b60078234802f003c1ae4011833e079c0d0400f801e00441ed87fb0306003c1ce801703ee07ac0b2802d0b1e02b42188183001e0e7400b84971342136c352402d8b1e00b2056c183001e0e7400b87fc805b1a141c88183001e0e7400b80ad0932125c01687a9060a1fa2016c183001e0e7432a801706aa0d2c4d082c5005900460c1800f073a125424981f103d6115c22c83030331003e09c88010022102400783d90ffa1ed40c889850f4d003e4008153001e004415487ee82a707c40f5813903f6066c1ec82c1100200442048497092a1fbc3fd87b508ca06443818497092625dc16581530a0e10ac09982b907d616720fdc7fd03f6101417680111002102425941fb85da125c24a81f103d6066c0fd870285db1b7c40041fb8582200422381fa858304e400887e107ba1fec3f788010f6a064423281f103d604e43f0819b07c212540fb816509b61b4a154c4650ff509ee180867683f7004420487fd05821ed209dc0730c4503b62d580ec82731a14400813908ca1fec3da8497092a0ff409b880103220e344bc413990021ed40c881f103d6066c1d3838d002212540fd869b02060bb424a880103221a6c24b870309321c04007872f071a1224172832507521bb4184827b07f60aa41e482cb019a127c1fe86cd01da1fec09c813b03a610cc27e43fb892a1264380800f0e5e02b424b87e5070a03344d087a707fa1b3435481090ff604e409d81d313510ea6400838d048615c21d3c3a70f6a06441d484951342163c35443a9830612641d283a9096e1bac22382370a5d0e9e0568366871f141c099421184ca08421acc32d03aa27121a8c1d508d509be314866d00e21ba20fec5dd0c8201d431f418383061f6c1ac834b04de0d442bc81fb03d6043c0088499092a163c0fe86b30d6e1f341d2838e8307060c3d18497093202b41c280e5093202b424b83830f26089431c439f82b604c21c7c37107461aca1a8c1830fc90c162e2838486031bf4038863485db127422742d78a96151a159c2ff047d0a4e32f865100ba173a13fc4470cd108c6127823c83071f6c0c182b30fa208c41c7827e846309a43a84183802208c43f887db072e0acc3d982cb0526141c3b582b90022125c24a8493028204c40998153030606440c7842b0ff21e2c266830108b50a4e00883970c961f32118c7db00220a4c3e682d70b860c141188011015a125c24982b90d2e1332118c0110b861f7c24b84950b32090c103823107f60bb41ed87f8860b0a4c16b85c30fb60e5c105829d00221ecc00887df015a10a41af84cd09710b5e00882930f8600243b5429385660dac0088499092a0d641aa835105260b5c2e1825d044e0c141d383a90e150c1624c84950e0e0e9438442d7892e125415987db05ae0fec14e838f015a124c182842705721284056839f0852084c3e3439f84261eb2182c7db05ae125c24a83fb053a0e3c3f0858b0b390b5e0f881eb07b20f6c1ee819b06a20d2c182834b06aa0b1416b429386aa0d441a581f103d60a4c1ec83db07ba0b14182819b05af162c16b880085270a4c2e186dc85271f6c1c787e112d20d7c277899101e2060c24b849507f60a7400880ad09260d9c1cf868f0525083e201820e8567085c1b580110aee1fbc3ed87c5071e082412182b30af315e43a8468f85ca116a344c40108f91a1600887ee8ae315c41d545578aae0c3a0aec15d0799135625284d48ad7037406a4371872e0dc222ec0db0d690dc622e822e85530dc434282a90ad50dc624c8497092a0dc415484470e021c0c1b7868886e31254297837106de1a3c224868686e3125c24a872108921bea00bc1f103d6005c1b881988dc3086c13f465587c61952008c9a100211b7e0c887b48b1f163c3a845d98e82146a289c19112ed05164bf81308023144c00887d10f4e1d442bc858f03f900463f283590696144c13687510af2163c0a280110bb11b763e280090edd1b6e1cd82510479144e289839b0932125439f83bc8383070408246d987c60c0414c46d78012206236ac00911111b3e06780d101ea04dc27446c788da1b163a085148d7b042c35e46c381f625ca1b1c96909de03c407a856712ea0d8c06946c1821624922d5c0f50b5507ce0f681f3029d1afe0af81348d7b17144e580ce8d770d4c1ad80bd0182097401846b982560f4a35ac13701a11a5606b80db0d291ac64b4835f0a6e14a402b46af81ca03422c0c2bb0b011a5634a80d08d5b23fc00488988d5723bc004888c8a7709a4117442d885a11aa22ec45d0a7506e62308457037211ea353c1bf08f505ee0bd843c80af) (q (ReplayFast.packedGroup 6 0x1be200ac28b018202ec05880bd06ca053403881a70b76005419c833f06760b5416782d905b619bc338866b0cea05840e385f9070a105c276811f024618f42138672882f0d5c05d817302de18f432783f702d10e161ab81f5017616c42d3847d080210f41f283f30865071e1a681e9082e121a0b0c0bb017a07140e5865300df10642fc40158176053403880c10b76069c1b281f5016202f40f781610c7a047c0b981c70bf20fec339849105060bb40e28653083219d41b783850b7e011c02684b10c9e152c2718439002a0f94037438582e6047c05d80bd03de07e400d801f010a07f403581070986030c272801485db05cc08f81e5070a00f417641c786ca05cc06080bb00e216ec08f81a701620d6c0fc848b03960e140f28085007a011c141843082c302ec0a68071018216ec1b2828b016202f40f7835302c2071c0ec816b02ee05bc32986750c9e0d743398283083217e40bd8401083a19c4194847d0b5e129c1c082c187ea11ea0bdc0bb00e203042dd81a706ae07d4049843f02f60e0433b836b07ca11b42d1811d058110661a681e90832121a0e3c14d00e202ec21481c706aa1922214c14d00e2030405d85bb06b607e4214812308630f4c3394429829a01c40b080c1017616ec0d3836505160d5c05884ed0a2e07942d384c1007a102433584310c9e10a433a816907ca0fd41c0843388da19da214c14d00e202ec218864f06ca03042dd80b102c2069c28b84c103ca00f4204866b084e19cc27685a703de0d4c214847b07f210ac3374431816205340388161034e145c26086a306c910ae027806a885305340d38071051602ec05e81ef03f20e0433b804908da0fa41d2864f040607f2213c35b03f20dfc1eb44098502100e03582ed810a011a0b0c0bb0922123c339835d0ce905361b280c1017602c405e81ef06a617c42db81c9029a18d423d816107ea0fcc306862d034605bc02a82d50e560e142fe835d0c62048c1764385823e0bb6176806a82c30d4c0f780bd029a18d423d80bb0be207241b2835b03f218cc0bb82db02c20f5c3188385080606940d181850c02183420485fd06de1eba20dc01b008d10260f781f90405100e05e80c10b6e048c16d8177091e0f941a680b103d213b42c98408870b02f406085b703f20d6c0a6863506ca18cc0bb82db02c20f5c3188123091e02ec2f881c9051602c42fc832d030e10b20b0c0bd0c66123c1a981ef08f211ec1ed83e5017617c40e480c10b6e02c41ad81f906d610e41e985930c62048c27681a503461804306815308c20d84101838482a70d340f484550c6e121a0a6c0bb017a17c40e480c10b6e0d941ad81a902c218cc0bb82db029a106c1b5815308c6116c16d8177091a0d3405881e909da164c201441b88c605dc16d814d08b6123405e80c10b6e0d34058835b03f207a41eb8631024613b40f28593007a160c20d8403880610da20dc5a7017a07e41ad83d70c62118c22d828b01760d4c1b68627083602e4237843107ce0c4c3f9862d04de0f7c103850b08bd106e05e81f906b60f5c3188593018216dc14182db02ee123405d85f10162106c1a2809f0136147c000806688370b6c1a681e908ce102614684038802121a0a6c48d017a03042db80bb0be20a2c1a680b106b607e40f487f7029a120c2fc832d08060dac1eb8631024610b2201c0bb017a17c4196848d018216dc05883fb0c62048c14184ed09fa164c233843887f70d6c0fc83d2829b123405e80c10b6e02c41ad8401029a0dac21b859309da054e08d81230c021ae4318414d88020a2c3fb848d017a03042db80b106b607e41eb87eb0c62048c1b783a509da17f43008593086a054c1f2814d0c190586231816108b60fea1fec3f70c590fee14580bd017617c43a983ef812e1e020b0c34d03d2121c0d4848d017602f42f881c9018216dc1b280b106b607e420084190c2201640b583d30c62048c0c784f10a1a0582145c34d03d2110c242828a87d7030405d85b90246198a1ecc0bb017a19940398620827702ec05e813a879302ec05e80bf0b9201cc2e743a98a3e021403343a78c6601c433a438180e20c5c33b4365817602f405f85d100e2172a166c48f02ee0b6c16b843685170d4c0f7844308f2030405d80bd06b617e41a081d70b820b3408d812305161ae437c42cd817a18741a981ef088611e437e8317036602ec330832d03aa02fc2eb80c10b82122c058835b03f20b340f284ed0b62164c240840106ca1be41eb836b07021bec1bd86e705020b6427e4381817a18741a981ef088611e437e8317088a02ec330832d017e175c06085c1091602c416d84a708720a0413b8465041e1f2a1b2c0b109da15fc05f85d7018217041ab81f505060b0427e836b05b610fc37d42cd8176198419681d5017e175c06085c109160d5c0fa80b102e605ac0bb816f0d0e1b4437d86cb06ba1be41418365087e0cbc200841d0de2120437982cd0ac90d961b5838101461b9c2be82d9094d0d761ad81f906fa0f5a1aac1f903d204421a5c045094a02ca054c05902d6135c0544341817602f4226844904f5075e05d80bd088e04ee09d86668227075c08943338436192a197c17f07ee110218ec24d047d0c6e1ef839908c101f607982f100f90c661cc83db08e6117a144c28907a90c1633f82ff04770d9414d41b9849e08ea0ccc39d0371) (ReplayFast.packedGroup 6 0x7bc1a981f70ffd023614581ef06a6028c23d808d017a005402f8077017601d41a981ef08f617dc0d4830b014203042d983fb0be60a0c091849105160d34058835b03d2121c24280cd07be117c28d8553073a1d04252846f074617a420d8260819b02f405d80bf0b8e0b3c16d85ef038e17d2051c0a1017a005402f8077018202ec03a85b307f617cc1418123092202fc2e3828b01620f9405185f7061606a423685a5094e0b5416782db0bda17bc2fa83f7038e17842fc816f02e1028e05080bd002a017c03b80c1017601d42d983fb0be60a0c0918491017e171c05881ef06a611e41ed80a307ea0fe42fa85ed06ce05dc16d830708aa129c2fc81cb030e0792051c0a1017a005402f8077018202ec03a85b307f617cc0918491017e171c14580b10bc2068c0b780a30bf2072c21640a386a607bc23c83db08aa0d9a050c01500be01dc05e80bb00ea0d340f48321064a0c8c2f785f9014617aa02fc0c101760d6c0fc805f0b72028414183d30cc502861ad81f907a600541e480a107b20b6c05880bb017a017c2f2830d019a041c2fc832502c1041e00a83c901420f6416d8177019a02ec05e805f0bca0c3406085b901620d6c0fc8107068a0f4c0a94161868a05dc06085b902a70fac089c1b10946100a083c0150176017c19083230cbe196c1a681e90147121c2428421083e028c1ce836681470d341ad826c8143033405d805f002a02f408380a301420c84192865f038e17e2066c0bb00be0a2c05e81ef06b60d4c0fc84910916123439986630bf2199c1eb815308f5028e05d805f017a179400a83c906ae07d416a82cf05b2197432f8657038e17e406683eb0226028c21f8441065e10741f9864d0ca204ec0d6804d02de073c2a840a3819a0fac05d8663020e03042dc836b008e00f42be80a2829b04443214113817603042dc80bd0bca0d6c1a9801b00421a4c32c40cd86b607e40664107817603042dc835b03f20a0c14086630cae03361bd83d68143005405d80bd00be179418680c10b720f24058835b03f2129c28d83450b4a139c4d584a30362028433183d706ba0dec31d8657023e05cc20440a1802a02ec05e805f0bca0c3406085b907920a2c1ab81f503de0d6c1a983c7024602841f2847b088210f409d836b06d201241d183a50cb207f4089865d019a19340b785d50812006c3498656819b02ec06085b9083607bc1ad835303f2041c13180cd040e0e1a089c0bb017a17940f781f9009e0fb4298864d0036041c06180cd0c7605cc06f40a1817602f42f281ef06a60b7c333847b07e60fd432e864d02de10aa02fc0150792030405d80b1017a07bc1a98073064e16d402f85f909160fec30f8283022611e423d81f707ca0e7405083d907e60fd430c860b060e0b5402a851b0ec6150417782aa81430d4c0f7811308f2017c0fb839d06c211ec1f280c1017a005403985b507f6187c14180bb0bf2122c19383c906b605dc16d816102ea0db430a814d017a005403983fb0c3e0c9c05d805f0bf2122c06085b505060f2416d828b0162129c2d780a082eb02c43ea843905ce0b5a0b0c42f018202f42da861f050602c41ad835306d60e0c21c8591094e053618483070c2e25bc30c411380be0a2c046c45b0ffd017e05e801500e60d6c0fc805f07a6187a02fc01500e602f40898605018216d419383c9069a07bc1a981e9090e12140b0840107b20b6c046830b0c4611ec22a83e5029a0a3421084230b0e186c30784d300be0742089c1f90225023600a83c905b605dc06080bd00e616d414181230922023419380b103de0d4c0fc82cd09fa129c1b785910bf610d41f2847b0276180c0d682030c15058605e80730792106430780590ef9053605e81ef06a60c2c18386230c3205d423d408d818202f400a80730b6a0f2405d81db03aa027404c81cd0bf2183c1fd84190c3e0f6414182a8802b00541ad81f9011a0582050c32d06a1023605f80150bae053437d82db02ee10a405e861d0182170405d86610162048c141808d00ce021c04585be811b02fc2eb80c10b8202ec3308089813a0264154406781420a0c09184fd03ca0224046803d0b06147c04b80668143048c050408582460b6c0bb81b3010a0286050809f0136079401e8583075102160d983170506048c16d817709fa0d1404e80990946147c0428026829b10a400a80bf0bae02f430e80c10b8202ec330828b06ae07d405881ef06a60b040a6817302d605bc34386d10d960d7420c86f90bf20a0c19681e708f610f40b4830108021b9c18b82d906b1079e05f85d7017a187405d866101620f941fb83f50de20c0418882d503cd10a600a835b03f212440b0c3d30df1053600a84310582053405f85d7017a187406085c101761984145835703ea02c40f7835303f2079428a8517007a160c213874109c61b9c214868704ea1bc40b0847b08820c041b5837b062e012406f86f901860a0c1d280470d32006c0834429802a10c4160814d01821704145835d08520a0c37c44318176198405e81d5039a17e420c86d0858302f400a861d017619840f78353035606cc36582c1060110a605f85d7017a187406085c1017619841ab80b103ca14542c18741084e1b9c0b481610de20c4416a804f09fa026c03344278b0600f416c840882c30f941f98301062e11b20a6c0c10b82047c091868706ba)))) (q (q (ReplayFast.packedGroup 6 0x2f4248848d039e19dc1da83b70cda00d4010872880cf030405d805d005201c42dd8015069a02f40f4811b024607f40e783af076e019c2428487010f0f7c22f4067818202ec02e802900e216ec09181cf002a02f408d81fd076e058422d805f031e1ee201cc0bb00ba00a403881a706ca02c405e81ef06a600e419c833b059e0b5416d82d90ce219bc0a9866b038e105c2fc84ed070a110c1a083f308ed00e605d805d005201c41b28015074202f401c816b02ee05bc32981530c9e10642fc804302c20e041a080490b4a166c2d48067065219c420e818702f6073a033c0c10176017401480710b7602c4253828308fa073c2008186808700541ab81ef06a6024c1fa831b08ed00e606080bb00ba00a403885bb034e0d9405880b30a2a079408e842700720bb402e802900e202ec31e866b002a0e841ad81f90796073c1bf83d48077033422f4039818202ec02e802900e216ec0d38015074202f413e828304de073c1da83b902c207f400f808e805302fc2eb804302a60b6c2478039010e03042e080bb0cc2017405880290df2048c141808900cd00a605d866100ba00541a680bd06b607e40f4802903aa17e41ea84850076121a027c3df0eb900a605f85d70086054c16d80390052021c06085c1002a02c41ad81f9009e02161b583d4809f123c1d0855908721bf42c983b709da046c34c4043807200a404380c10b8202fc02e801507420d5c0fa80b10862010c398844106d6098437c81790031010e02e8431007200a404380c10b8202fc2eb80bb0cc200541d080b1017a0c6405085f90916073437c812300ce13b419d82d50b4e1bc423883f30df900e601480870182170405f85d70176198402e8015074202c405e81e302d605dc0b7810702a61b2c20c85f9065a00e41fa83f702c21bc418b82d5009e11c405a85a5003e0084253869904de0a0c1dc86f8807302fc2eb817702a605ac08381730d0e078400a835703ea07bc1a9817903021be423b808502c100a605f85d7002a0d5c0f7835307ca010c37e8477005205ac0bb81070302054a014c1ef07ca02fc2eb81f5005201340d640298182170401c86990236021c05f85d700ba02c4045833f06760b6c014815309a210c40f2408b8182170401c8699003e046c05f85d701160cf42df408b8182170405f85d700721a6400f80870279010e045815307ce1bc41f486cb017e175c0bb80430182170401c8699003e046c1f2808700ba00541d0835703ea07bc1a98151056e030c10380fd0dce109c27d408b87ca03042e080390d32046c04286f9091a021c05f85d700ba0d5c0fa80b1088210c40bc837b0d0e1b9c0b9842703c9010e1f280c10b8200e434c811b010a1be41ab81f50dd2010c0a9844102f20dec16e8686808703042e0827d00721a6400f811b07ca0d5c0fa81ef06a60fa41f386cb0de2054415b80c30402091a01cc3e5018217041ab81f503de06ac0b08039023e048c34386f902f2054c1f484c70d9500e60d58161062e03042e080bb0cc200541d0834d06b6021437c83b90dd209f401081dd094a14fc02182450072022a0eec0c10b8200540d58161010a1be41dc86e9004202fc2eb81f503de133c2ea81ad829e1b2a042c317091a021c06085c1017e175c05d866100ba00541d0835703ea02c405e80850506054c220843106d614742be857f023a00f427681ad02d61a1c083816908321b9c2fc82d9065a154a0d5c0870182170405f85d7002a0edc1dd86f90dd2008418a81ab099e02440ee804d0d9507760fa81ef029d06ae06085c10506048c00a83a1023a0f2a045c22904e21bba043c05d002a07740ef81af011606ac04381b30d321b2c37e83b70df203042e08283017e175c00a83a106ae011c2df803d05aa0b6c2be86f102a60f3c1b5832e84f711c413e85d884c3048c141868a840702f406085b70c3a017400a811b024618041db81ce83ef0ed40eb41e78506156c28e41db84fa008428d853d048905d605d805d002a0c640e8805500e60c341e483e507e60fd432e864d05aa013c0b781da80ab01740e883c9002a0c641f283a1017602f405085f902ea0fcc1fa86190c160c1c16a816f00aa076e3ba82f1055615340d8806a82eb02ec05e85e503aa0c9c06085b506ae07d405f813b03ae0c2c234859b0b4616a408e847d080210fc1b5851d02ea187a0e8c01506320f9402e83a106ae07d406080bb017a02fc03a80770b6602842fc844d064a072c0e885f7035202e42cd85a30b52047423e8401087e0dac28e81750be5074605d80bf017a171c1f983f50bda178402a8774828f02ec05e805d002a0c6405085f90be207241b283e5016206241a0819307e60fd4316860d02de015428a8509028d073e05d80bd0c6201c433941cd82e2061a0d6c173008e022c276418786ae07d421f80c1017e05d61be801986f600620b8c35b03f210ec1ea415380ba054c37d416180ba02ec05e827a82bb0d5c0fa81ef06a6013c026814f056a1b220a9c0bb017a0e9a083c05d017602f4368865100e6183a066c3990b09028e1cd8251047d02861a681e90909023606080bd005d020615d815c80bf017c22584490cf1017e13f866080bb02ec05e80810f19005605d80bd01021e3405d80bd002a017c03b8075017e171c1a681e9011a02842438421084617bc2f1805d0ef9028604683610516) (q (ReplayFast.packedGroup 6 0x3042dc801900ba0f240bb82db091e00541d080b1007217e4192803b0cae015402f802704fa0a0c13b86590cc6196c1dc83b5024e07f409d8643035e11bc0e986c4804f017401480bb017a17e402f83250bca0c3400c83c905b6123c00a83a106ae0d340fa80b103de0d4c0f480bf094e1694024813b08ee0e6418d846107c60574013816705920a4a02fc1ef06a6110c23b81d680ab02ec06085b901620dac1bf805e80770a0401d4039805202ec05e85e5061a03042dc801900ba0f240bb82db091e00541d080b1007201541b5804f00bf079c331404f869a07a41bc8487009e121202ac0bb017a179406085b906b607e402a83d50cc50156058804d850600ee0898344807302ec0148015069a07a4190865f090e121420f8421073200ea01bc35b03f20f5200cc02900ba00541d0835703ea030405d80b1017a02fc00c8073061a01d42dc85cf0cca00e40268169088205e432b836b006e198c1f582d9092214742be8427094e05ac192806f020d013601c802900ba006403980bb00ea19941ad81f9009a0fac1be83d4809b0f9400c805d005201d403980bb0cca05d409d81b3061a00541d084710b4604742cd85a9017a0c6405085f903ae0c9401c80c10b720d5c0fa804d03b211f4200843f06d60df401b83cf0cc501361f2801900ba00a403a8073017619940ba813b03660c3400a83a108e2169c05e8319014217e424580bb016207e40f484ed03a6053201cc02900ba006403980bb00ea199405f85cf061a00541d080bd0c7600e41f28319014205d42fc813b03ae06cc23885a1098209d432e83f70c9a01343ba403980ba00a400c8075017e02ec03980c10b72047c332801507420d5c0fa80bd087a11041b480370072011c00f802103fa19641dd83b306ce04ec207841308220f7c02f82930f0100e605d80c10b7207d41ab8441006e0dac05f85cf023e0d4c258803d098214b42be8275079e1974331837b0cae0b64052403785060a04331837b0cad0066014805d002a0e841ab81f5018202f401c8055088200dc03383c90b6a006403282830502187c1bd861480cb030405e85b50bf6047c03880448033030405e85b50bf6047c0b980bb0bca07d41ab844106d60e8405881ef012e027400c861f09221474130857d0afe160c169806501be030c0a181510c15006606080bf003101c606080bd0b6a17ec08f81f506ae11041b580bf007a15f41e780190c3d019e0fa835700520154220836b00ba030405d80bd017e01dc2ed8067003217ca033c0bb017e02f402e802900ee171c06085b3023e05cc00a83a1050614742be857f007a0b4c023800301bd00de02e8029007207d41ab805508820dac00a83a1006e05a403880c1017a0f242da861f00ce1852038c1f506ae00a402a844106d6017400a83a1018202ec05e80bf00ee16cc2e385f30bce019e09182830a3a0b642be803d0a22011c002821c807302ec05e83d900ee17d201bc02906ae07d405e80370c4201540bc4037805201741ab81f5017602f403b85f503a205e2014c05d06ae07d406080bd005218742db8037023e048c2fe81cf0072054c0bc837d02e210fa01cc029006e02f406085b7023e17f40f080bb0be202fc2e581e905b600e4034805902c6184201cc029006e080c0b080bd018216dc08d8601002a017430e8123039e0ee4314831303be0e8425f8741007211ba021c097013e15840344037817a00a402180bb0be2030401b85b680b71304034404380e2019c05e80290c3a017405d85f1039202fc2e580c10b6e02c40f783530086110c0c48477014217e424581470111010e0388067017a00a430e80bb0be2072406085b7002a0d5c0fa80b1008a00f4021805b02a610f404580930632183439981a303c9016e05e80c1005216dc03380bb0be202fc2e581f503d20aa402c81670c21010e05e80c1005216dc0338045095a16a401e861d017617c40e480bf0b960174200804302a60aa402c805b01361844317847d084a17e2021c071017a00a430e80bb0be2072400a80b1011602a40f281a50346180430683b10086103c04740a9817a017400a80bb09161ccc2fc839908a6023e20a8366811702fc05e80290b9605ac0b786110c1a1064021407180ce02f4014861d00ba02ec2f881c9018216dc03883370072022c2fc808f008a12b405485a90d1102a601c80bd005218740b081a9091a02ec2f881c9017e172c00a83a106ae07d405884af007a1d040f280b902ee0f9421e8152811f022c22d80bb017a017401c802907de17c2045c0bd017600a42f880c10b6e022c01bc03706aa1822045c029017a058403880bb066e18740d4848d00ce17c40e480bf0b9603042db80b10152184420c808982a605dc1a5407182c201c401cc443069a07a405d80bd00ba058401480390c3901c605e80290c3a06a42468067017617c40e480bf0b96017400a83a106ae07d4058846f0b3616942d385a909da05ac0bb816f0c22054c30684190bf20cb423e84a708020b541fe843c80cf02f4014861d017617c40e480bf0b9603042db805d002a0e8405881f906860cf413e828304ee09bc0e7862b07720ed40b0860300ce11bc2d384ed02e605dc2fe815306fa0a22033c05d069a02ec05e81e9088600e62248035890a17e2014c05d0052019c01a818d007100d606080bb00ba00a403885bb002a) (ReplayFast.packedGroup 6 0x131408640b582b62282059c21b00b902c600286d6815f050409940ab81f626c2054c0011165029600180071035028615181fa813f017429181fa813b0e443614071857a0a8c2cb805c8087010c4c18070812723ec003889a811f042c24d408b801619f2044c3030481021e0058085800e22ca03ac18f071d01ce1c8894880e30374038404d82b6018c25d89bb0a4e150c026407182b6035a037c52b0a920132034c391127d019e15e821480cb0af44cd81fa80bf0024443405d857a084a02dc989052101560c18882809f15cc030404d842a099427b824080930bf401480ab048101164dd8060808704fc1cf403d83260bc44c5403b872e1af201cc1a302c900de0f8823c803f0a1400f403587360c72014c39d0271009e1cb822e80470b9415c829a803f0a1c104401d824a043a00cc0ff019d00561a680bb017a07a400a805d004617e400c8485090e0e640434019817602f402e80230bf200a400e807700ea005400f8019064217bc01380cd0141009e1a681e90842121a00fc4430141006602e801d031a02ec05e805d003200a400e8075017e01dc2e3817705b603042d9848f002a0e841ab80b106b6009c01a81fd034a007c1858309060e17dc2f485ed076a17cc130836b06da179c1038226803f169c1d080bb016202f41a2846f003e17da01ac0bd018202ec2d980b1006a0d1413e82830bd20ee42f94035817602f401b402780320174014801d00ea02ec05f80bd00ee171c0bb80c10b66123c00a80b1006a07f4013803786160c242fb83bb0bd1009e02e80bd017600a400e8077016200642478075018216cc05f85c702ee00d40fe82db002a0e840fa81f9004e17dc00f8553023a0edc2f9812303ce013c27e836b0bb6068c07385e0806b069408d84ec804f006402e8029003a01d405d80bf017a01dc2e3817705b603042d9848f002a0e8405881a908de13b42d281230236129c2f981fd04fa0ee42f4402380320174014801d00ea02ec05f80bd00ee171c0bb82db018216cc2478015074202c422683250396008c2fb830b035211bc2d285a7094e13b413e8283023617a42f983b903f9008e00e81cb00520c94226801900ba01d405d80bf017a01dc2e38177018216cc24780150162008c18485e9076a0eec2f981fd024606942164023802a0174014801d00ea01dc00f81cb064a113400c80bb017e02f42e382db091e07d405881e90a3216a423e8401080a059c2f1401f817a030405d85b304fa0a0c2f483b50be5007600c848f0052017400a83a1018202ec05880bd07920b6c0bb801d07ca0c6400f8073061a16e405085f9064a009c140803b0046129c0ef811b0b4a11c40fe83b70275009e01480bb017a017400a801d0632007c03980a10bf20c9406085b9061a0f9400c83c905b6123c1d080b1004e09f40ed84a705e608ac1168591051a083c3e940278052017400f8073017602f400a801d063202842fc8325061a0f9400c83c902ee0b6c24783a106b607e432c8023076a04ec0428558804702ec06085b90162198c1f5804c803f02ec05e805d002a007418c80a10bf200a42f28327018216d41f28019079205dc16d848f074202c400f80230c3e009c0ef811b0bfe0ee41db861704f604ea013c0bd01620f2406085b50176179419380230c3e075401c827d004e07dc30b402382460a0c01c401f817a017400a801d063200a41e4830b060e0ba409d861907f2182c0288774803b006402e8029079205dc16d848f002a030405880bd003e0c9c03985b50046187c0918283003a17fc01c830b061204ec1dd8616803b005402e8029006a007c03980bd0612185c1838619018216d4011861f0506048c00c83c902ee0b6c1d08037012e01a426184a5003a011a01bc0c1017a16d4141812306ae0d4c022803d0afa14741b682b7040e185201ac0c1017a00a402e801f00e616d4011861f0506048c1938019079205dc16d848f016200e2011c0bd0052017400f8073064e00641e482db091e00541a680bb016207a402480430bf600dc1a284a70946169402d85ff0046185c1da8055006a04ea02dc049017a0e840fa81ef076e04ec26584c70c15008e06080bd0b6a046c011804680ab01241d080bd07720ed4301846f027500de014805d003e01cc05e80430bf603042da82810c2a0dfc01b4043802a017401480730092030405e85b5064e00641e4817705b6123c1a680bb016207a4021827d0c2e0ed409d8055006b110c223803480ab01cc05e80c10b6a02c41e483270092010c13e8617076a04ec1dc8603023e0e84013846f0132016c2d04049817a0c2c184813b076a185a021c11f0073010c1a284a30089009e06080bd0b6a0e84058833d04fa185c1dc83b50c0604ec27685a708dd007e00c805d00520f240bb801506ae030405d80bd06a616e42f280390bf2009c02f827d0506196433183b9076a07f422d81af003e1d0c057825b056e197201cc0bb007218ec06085b9003200a402e8015069a07a4024827d050619643318487090a0eb41da808680930f2405d80c10b72047c05e85e5061a05dc16d848f07420d3405881ef06a607a408985a70afe0d141758049027611dc229804f0cc600dc3ae8369090d013e1b7851c807302ec06085b900ba005405e835b03f200e41f5811b03fa0ee432c827d004e013c1ea4039805202ec05e85e5061a))) (q (q (ReplayFast.packedGroup 6 0x88400b408f8322023a064c0c912f1029e1ca837280c7025c15e806280c304fc053404b80960182053c0f9014d03560008832819f001c46340b98d8221f2056c39101dd02561f180b8811b02b412d80ff00320b1404689b50129009e085826901aa14d40134095819e08341048095011a0f1201cc1c50071039e11082530411037e09583d481b70e7417e8238806709344e18090801b00640068032819b1b54475408b81161a04482402181ca0894010402f88e608240a0802f0779032e00188148183092400b406f856201ba05fc0ff04ae050203ec2f900f902f602e82170c8a07ea053c395032213a202bc5290a72015a01cc1a3025e00e42878196808f011c26a80a68177096c254401f81461b6c19882510122007c10682e1137e005a05cc2fd053101661ce8058811b04b41bf81a080ff01fc48a80fb105d01fe07c80f7108901f61f082c305350196143801680b30bdc11f404b89fe150c2c64049843e0822009c3dd0562003e14b8013001d00de00980488063004c01b402b802600aa016c0130059005e0098016805f04ac0d04021819e0344104820b07720e1c1c4836905c60fdc0bf843c803b0e440324015849a0e6c1de4013803a005405e80c1002600ba00ec76d00021cf200ac031004200541ad8353003a0234131401d809600c4128801c80970d4c1ad8031005e097a010c0b90e7601643df80c1017a1d2c025878700fe0082025c77d012e1d7c05d80bd03f207a405f810f0f3e042c2ef804b0b99016605c80590e7600be06080bd0043008401740598e761d2c04680f5006209443e0828f0efa0d5c1a680bb03f207a405f83910f3e043c3de82c702160af403e864700b2174a018c0c1017a032c06680310e75033605c80cb800a030405e803100121ce200ec01d000a02e6000875e816b0e6c1e1401d803a1cea03fc0bb017a0bfc03f40b381ba032a050c0f712e50246126820880fb184c4b0867a804301f404880ff069a0d6c13681f903d2044407a80c1017a1f6405087cf0f4a1d3c39e82690216181c01085bc814302843e7409183de07e408280c1017a00c412180f50f9e02843ec407d83de07e4080807d018202f4018407d802a07e40f781030202096c3ca80070ebd005600a801d8012001439c4015840203d40f4807d01fe1aec00a801d016a024410086bb05fe0bf40f481ef033a00240fa80bb03de07e40f4874503fe1dd43aa87590216065404b8642812302e400480b30eaa1d8404884f2816b080407f80b50d7502e60048764816b09041a6835b04e502ce0fa81ef03f207a43b4874503fe0e44309401583de07a411b839d0336005203ec0b303de07e4081825100f902ce1a9835b040208a412f825d01fe002c3cd40a18e9e09a41b8810b0f4901f6005879680f3083411340758a36153c17a407182520702036c1bd00d901be1ee829880b70f041de81c3063e11da007c20b041a003c14c405580b60e2c1ce839b00fa056c0c1805500ea255a035c4dd0a0a03ca02dc15b00e201bc02d806b110201d44aa406f800a056c423880f057a01bc26f867a80eb0e44086406b857a01bc03e84df0a0e01aa038c00b0d0501961cb895880930e7402440458722053201ec075057a0284061803d043602cc004809f133201c429085250a4e0a8414f80650aaa132427784bb12ea0014066815502b605640c78133026e0ffc068807901b6025c069837506ee03d421a80eb0b0e045c05c403d80ea00f402280091159028603a82bd0142086c05980091332149c25d8975001602d406640a1814201d206bc009102d02660698151019d01ee1cb839112a501d64938005001603f403a818f10fe0e441f84075901221bc439805b82b6054a01ec36b02ba011403a803d01ca034409b807a807b0024005890b007a019402d8219013d01d60ae836b0012011403a80991156048c073407b831e01ea04cc36b008a002c483839700f901d60ae8075013218da050c045011501ee09980910a0901d61b5815d008a00241b48401057a022c072813901a204dc03a82a3054224d41ca807a80eb07ec03a8548808b002400582bd02b6024426e850501b2035c09a8131022a06140b680df09ce13842c18509029202840388543043201120aec0091195048e1cb8122828311cc4dc4107872e2352074c39111bd01ae0ad80d901d204d2022c06b008902261ce810680ef0e740444065857a057c10280911332017428285270d7e12ec03b806280b701940fd85430a6626ec15e805b02be062c206840b00c20cac0a0846a82430da44cb40f382b61a52076c0f3026e04cc27f850112be13bc07680d481e7034406980db01ea048406a409b842e017204cc38b00f90246294899100ba08140fd403d8af6057c01e407d857a05742ce407b85e20654079807d08a2151404c809b099213bc240807b01e200142d681af135602420aec56312d6081402e4153858a00640a8c13701b626020a0c177028105361ca895c828f238c1c988d482870e54471414180d606c42d8413d8722165209dc0091161016e15f805b0d7d04e61ce8996824715140918548824f05040f54125931e056c0a2845d01ad048e27785070abd047e0da814e823b05040a240ef81f203ba08dc3030145044e085856a821b263c33d4107860608fa07ec18f011d039e15e855c819b018c03b81348173) (ReplayFast.packedGroup 6 0x39402d838b07860efc12b83d480b7016c00486bd10f5024e037808d00f3018c020801d008f049435e88688083018c49d403f872e25a429b84ef0ac6257c255896b02160a9c33d84f500f20374134853b0eb626f40ad8157031e0c8401f804104f204640234083801224da031c083072e00ec031409189e615bc2cf8612811306441cb836280df012c41f80011179019e004807280bf08dc4df805d8186082202dc6bd10bd005e0758016809b012c41f8001009a1af442d4021804203940a586af044a1a4408080fd07ee03ca025c05d0112012c02f803300b6000403280e880b700cc02d8065804200ba02fc05d072e0294425405d824a20a400088928097012c0a183950002215a025c04b015a0174000889f0122218a02ec04b015a215a025c0650112026c037804b072a0e4402f800111c1012e04d8229012a019c02588db0ee61ddc44a805d10c5019e0c880671052000404e889080cb019404940ad815a165444e40ad80ce00042ca882280cb051c00080648127024c0568001016902b6057884c80970004427804b1055024e0c88067015a024c0008804812b0254466800110910256033888d0002209a049c0b310bd012e0ad804a8113024c044406f813601bc0364033802600ca041c03b10ed00ce1f1802900660252038c03b10b901b602882ff00e2040403680e3010502d6431803b11b102ce01d886081570e342ab80b48153252c054894c80d7251c4a280a91185010e0ad82bd008602f4035409b873609340184065872a0192048c18f015901c606980d100e2036c0414075832202aa033c1910109018e092886a80bb056c02e806a80a30abc028405d857a14a425e899100ce0174031829100ea0a5203cc269046501961cb884c802b039c00a4061872a0e444a6405f872a0e4442a405b87222142026c395117d008e1cb802280670abc17e819f025a019200ac02901660244019824d002a01e418f847700b607b4030402f81ce0244019824d002a00bc0268078804709a406e8023046500ae12782ff00be096401581b880a70af41af859d0a52026a00ac05301be005204dc29d0136082a025c2bd0095000e00180071041031605c8916805f093401740c3930e0832024c255009102e634680b9123221c4060c3970d6100a61268028817708440dc40b99212244401680b1005a24740c883f111d101be17f806e816b0a9409340b3849a1a7a058c395123902be01d8812815b042c076408582b60212054c191015d01de03b891881330e5c04c40a58002235204cc39512b5025e1ca80f0802f030400b40938012001440f408990820004462408781aa229a042c50301ea0262040c0b1015220ea03fc00501ad01c6068807101a501de1c9891c80cb0ab4032405b849a016a030c1a10209017e17f810c80a7093405a40518496083201cc0c3007100be1cc802e809f0184457404b80a613e41488051009d010e293896b0976012a01cc00710c201fc0168077016600e4042805f000e020446788d1111e1b64158804311ad017e042802d00be01541cb8391010e001c4698117111d021e001884a80bf001c0168081119100e6003802d0072021446a810b072e015c02f4085800e002c0168055072e230203ac26704d60b4403a4039800600b40428055072e0e4401c8952810b002c016894101030e5c02ac10b00a901fe003885b005a021c0038003116e20641cb88b5010a020403f4085872e02ec02b80971175020602b84dc80ef00b401e800700ee22f203fc113117101de1cb818f0191017e26e84f3137a03144d940558246268a01ec00711a900e605d8842805b00dc084891b00fe00f401c802d0112093c03b826500aa21b4486810b0196239202ac03d0102015402f4081807a15d203fc03d007200b4044824f122600f403f805511cd01fe487803d807200b4044824f0236002c05c8073010a158c165895f093e03640ad80ac805b00e41ce802d007a189401c8059007a024a01cc0391062047c01cc07f007a000c098807701120994052824d01ee110c0408007022a1cdc39a880d10160e4401c411581f22072040c39d02420204406812b102102060858081025d03de40380f7022a20f2065c15b057a0f3203fc0a5007a032c0018089049a211403f8115101104c6065803d807a01640848132809b11d44c3403d826a04c4084839d007a0134474403d90da00f443241358212245a099c11f106104c60848910823f000445241098262047c02cc39d049e08fc17d80590211047e0058007118902b6479811f10cd025e08584f30159013615e8097009904c60018007103d04be07c8852825b0cd40cc412b87221602091c0c5054d029600580a4823f042c056410981d608d207cc0f9022900b611a824f046200b411f40cb800e032a078c1910191037625a835e81930b2c24f80c901e102ce47e8007113900e606e80f9061e25a44d1840709b213bc08480b3007226c2049c00b012502f64c880bc822f0af412d859881d7088c075411587220a9a088c6a1122d029e0c880a681ef03e407b883c821f001c45e410d84760aca02dc39b00b5041604883d082070d1c1a482b4820307cc07ec1bb0209038e06980e3023d03ce095838881b704a40db402b805608d2060c2550411019606082af01b6019410440c18496030203ac30700e903be003881681d7)) (q (ReplayFast.packedGroup 5 0x15c4334035806a006436a8035003223ac024803c806b00f401a8889110e00e404b8894807b23b400c804b11cd00b60ad803d018e00b202cc01d10c5015e053802080ab023c0104053803224aa001c191000603ba01dc013007624c201ac0070171005e00c88ec801f119407d807509d600d2000c3e1001e01f415682af1152005c000403f82be00fa026c0190091012e003888c8093030443a400380060282023c00300a9011600180c88087000c37040418006165201fc003023900f600181448077000c4bd403580060eaa018c0e5005500be0018052805b000c203402b80061b3a014c2ff002600d4015806c803f000c1994001800220d2001c029000600640168039072e2462001c0290006006403b83970079000e0228029003203141ca802f0062007c0014031872a033a017c019001602c200ac24d09520052014c02900622492014c029072224bc1cb892b072a24cc12684a9005d00c61c8892f072e24ac0058005018a003441c4029872e24ac1c8892f072a24cc01482fd124a028c03f40278ada1a9c0694021821e006a00ec0390037031400cc01b117a0064037800d00be006e00d801900de007402c802100121af4092886680430064037800d00cd007600d801900de003404a401b803201bc00680928033006c0188079003a03fc0a5801b0082008400e80790032023404c8071004e2374370826910c100c645b8107024a223a013c8c703220214445401d8096010200dc031003a023400d8026803b006c49d801d0036011a013c0091285006e01d801b004e0e5c09286aa807700c400d808d00f61af4440401b804e00c401d8009003600fa00cc39908e6006407f80bf077e03841ea403f807e21f201dc02700b600ec442804310d5009e0188027010600840468049029603943578691044a1ae402640279272020c018808d00d221dc49f893d0216015c134802680af015c048405b80260082013c0270b560dc2026c3f7071100c602580628043016c018800d0096008402680650101008602d8031001a012c040800d00420052018c05d0062017e07481250d7a216202ec8bd00630024049804b00b600c402c807300d6016c01880930096016435e88788063016c049804b013600c40308567014a25d40544031849e264c018805d0206017c1a78273037101ae02d8093009601ac02c80730d7a21f2052c12511e101ae022809b0126012c02d85630ace25ac4ba80a500d602a6054894f01562542052c24f046a00c410b805f0175026e02d80370126025602281250d7a21aa049c0690d7a21da031c001107d016e0378063012601e4162801901fe07cc0be814f037e) (ReplayFast.packedGroup 4 0x600140008045000e06440238059000b02dc000c009000a0314000804d00a500060058001018a00640028009002e08d44c98217053a027c496400b8016031400c85688017000406280050012006441b802f10490016002868d00322492002c0050d19002649380190221001600c813a80030004001c021123d000600580010036002c01180018002002400280c5000600dc4994005801200040068839002a0014043400d801200040068443003a004c02889310052009c008801f001e04f4416400f8322003c015401f8082240a007c19101f61194007869b004a04a40e08622803b00340c88839000a0274491400d926600cc03f89248013000401b893300120314003808b0026005402789308013000401b8933124e003400e81910062080400488ad115e007c021813d0572099418286ac803b000401b8933032222c401d8924800300d400e802d001622a40048921002624c4000803f125100d600e802d1202063c454800900762482016c01d0016006e00d8039000e217402a88cc803b002c00e8023803200b405c401d92560074044893307c6008c43a401d92560124045400b806a002c47b801510d623e400b88e901f223b2005c017019a031400e800b11ea)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok16849 : (runProg 6 (evenMask 217) (s16849,get4 s16849 0) p16849).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H1_R1.H2 := by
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
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z883 := (m.sepC 17 (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1478 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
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
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1646 := (m.upC 31 1 [30, 15] (by decide))
  have Z1647 := (m.upC 31 1 [30, 63] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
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
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
  have Z2468 := (m.upC 47 0 [39, 63] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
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
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3107 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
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
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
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
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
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
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5938 := (m.poolC false [54] [15, 63] 0 1 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z6029 := (m.poolC false [5, 6] [15] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 6] [63] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [63] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [15] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [15] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [63] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6229 := (m.poolC false [9, 60] [15] 0 0 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6231 := (m.poolC false [9, 60] [63] 0 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [15] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6510 := (m.poolC false [24, 51] [15] 1 0 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 60] [15] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [15] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [15] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 60] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 60] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 60] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 60] [] 0 0 (by decide))
  intro h2 h3 h9 h21 h50 h51 h55 h57 h67 h68 h74 h83 h85 h89 h114 h119
  have u2 := posOk (f:=f) (i:=2) ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mpr h2)
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := posOk (f:=f) (i:=67) ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mpr h67)
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u83 := negOk (f:=f) (i:=83) (fun eq => h83 ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u5 := (R u2 (R u1 Z4 1) 2)
  have u17 := (R u2 (R u1 Z6 1) 2)
  have u33 := (R u2 (R u1 Z7 1) 2)
  have u66 := (R u67 (R u65 Z19 65) 67)
  have u69 := (R u67 (R u65 Z24 65) 67)
  have u73 := (R u67 (R u65 Z25 65) 67)
  have u81 := (R u67 (R u65 Z26 65) 67)
  have u97 := (R u67 (R u65 Z27 65) 67)
  have u71 := (R u68 (R u67 (R u65 Z115 65) 67) 68)
  have u75 := (R u68 (R u67 (R u65 Z116 65) 67) 68)
  have u99 := (R u68 (R u67 (R u65 Z118 65) 67) 68)
  have u4 := (R u68 Z141 68)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s16849 := ⟨⟨⟨⟨⟨⟨(R u2 (R u1 Z40 1) 2),(R (R Z6700 u55 55) u119 119),(R u2 (R u1 Z40 1) 2),(R u2 (R u1 Z40 1) 2)⟩,Z1712,Z2999,Z5097⟩,⟨⟨(R Z668 u69 69),(R (R (R (R Z7141 u55 55) u71 71) u99 99) u119 119),(R Z668 u69 69),(R Z668 u69 69)⟩,(R u48 Z2048 48),(R Z3236 u55 55),Z5336⟩,⟨⟨(R Z1142 u85 85),(R (R Z7414 u83 83) u99 99),(R Z1142 u85 85),(R Z1142 u85 85)⟩,Z2340,Z3557,Z5748⟩,⟨(R u96 Z1457 96),Z2674,Z3842,(R Z6290 u75 75)⟩⟩,⟨⟨⟨Z262,(R Z6916 u74 74),Z262,Z262⟩,(R u68 Z1857 68),Z3042,Z5145⟩,⟨⟨Z740,(R (R Z7202 u74 74) u83 83),Z740,Z740⟩,Z2141,Z3331,Z5524⟩,⟨⟨(R u32 Z1219 32),(R (R Z7588 u83 83) u99 99),(R u32 Z1219 32),(R u32 Z1219 32)⟩,(R u48 Z2402 48),Z3642,Z5866⟩,⟨(R (R Z1518 u85 85) u89 89),Z2734,Z3876,(R Z6412 u83 83)⟩⟩,⟨⟨⟨(R (R Z326 u3 3) u5 5),(R (R Z6997 u55 55) u119 119),(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,(R (R Z1923 u69 69) u97 97),Z3104,Z5217⟩,⟨⟨(R u112 (R u96 Z823 96) 112),(R Z7249 u74 74),(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,Z2209,Z3434,Z5583⟩,⟨⟨Z1317,(R Z7733 u99 99),Z1317,Z1317⟩,(R u48 Z2467 48),Z3677,Z6092⟩,⟨(R u96 Z1559 96),(R Z2783 u114 114),Z4854,Z6550⟩⟩,⟨⟨⟨(R (R Z536 u3 3) u9 9),(R (R (R (R Z7049 u55 55) u71 71) u74 74) u119 119),(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,Z1974,Z3157,Z5263⟩,⟨⟨(R u68 Z1027 68),(R Z7286 u74 74),(R u68 Z1027 68),(R u68 Z1027 68)⟩,(R u112 Z2279 112),Z3509,Z5704⟩,⟨Z1383,(R u113 Z2511 113),Z3765,(R (R Z6198 u74 74) u99 99)⟩,⟨(R u32 Z1636 32),(R u113 Z2933 113),Z5060,(R (R Z6640 u55 55) u119 119)⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z44 1) 2),(R (R Z6892 u71 71) u99 99),(R u2 (R u1 Z44 1) 2),(R u2 (R u1 Z44 1) 2)⟩,(R (R (R Z1761 u66 66) u97 97) u114 114),Z3018,Z5110⟩,⟨⟨Z678,(R (R (R Z7175 u74 74) u75 75) u83 83),Z678,Z678⟩,(R u112 Z2064 112),Z3264,Z5371⟩,⟨⟨(R u21 Z1149 21),(R (R (R Z7497 u55 55) u83 83) u119 119),(R u21 Z1149 21),(R u21 Z1149 21)⟩,(R u48 Z2350 48),Z3564,Z5759⟩,⟨Z1476,(R Z2680 u114 114),Z3859,Z6328⟩⟩,⟨⟨⟨Z288,(R (R (R Z6928 u55 55) u75 75) u119 119),Z288,Z288⟩,Z1871,Z3047,Z5160⟩,⟨⟨Z749,(R (R (R Z7218 u74 74) u83 83) u99 99),Z749,Z749⟩,Z2156,Z3339,Z5540⟩,⟨⟨(R u96 Z1238 96),(R (R Z7603 u83 83) u99 99),(R u96 Z1238 96),(R u96 Z1238 96)⟩,(R u48 Z2407 48),Z3649,Z5879⟩,⟨(R u32 Z1523 32),Z2754,Z3880,(R Z6444 u83 83)⟩⟩,⟨⟨⟨(R Z403 u71 71),(R Z7008 u99 99),(R Z403 u71 71),(R Z403 u71 71)⟩,Z1951,Z3109,Z5230⟩,⟨⟨(R u2 Z900 2),(R (R Z7257 u74 74) u99 99),(R u2 Z900 2),(R u2 Z900 2)⟩,(R Z2238 u75 75),Z3445,Z5601⟩,⟨⟨Z1333,(R (R Z7759 u55 55) u119 119),Z1333,Z1333⟩,(R u112 Z2473 112),Z3706,(R Z6116 u71 71)⟩,⟨(R u32 Z1575 32),Z2853,Z4910,(R Z6580 u99 99)⟩⟩,⟨⟨⟨(R Z590 u4 4),(R (R Z7060 u71 71) u75 75),(R Z590 u4 4),(R Z590 u4 4)⟩,Z1990,Z3179,Z5267⟩,⟨⟨(R u21 Z1057 21),(R (R (R Z7316 u55 55) u75 75) u119 119),(R u21 Z1057 21),(R u21 Z1057 21)⟩,Z2305,Z3515,Z5720⟩,⟨(R u32 Z1414 32),(R u113 Z2603 113),Z3773,(R Z6214 u74 74)⟩,⟨(R u96 Z1646 96),Z2959,Z5064,Z6668⟩⟩⟩,⟨⟨⟨⟨(R u68 (R u67 Z177 67) 68),(R Z6899 u71 71),(R u68 (R u67 Z177 67) 68),(R u68 (R u67 Z177 67) 68)⟩,(R (R (R Z1788 u3 3) u33 33) u51 51),Z3028,Z5133⟩,⟨⟨Z697,(R (R Z7183 u74 74) u75 75),Z697,Z697⟩,(R (R (R Z2107 u9 9) u33 33) u57 57),(R u48 (R u32 Z3284 32) 48),Z5411⟩,⟨⟨(R (R (R Z1196 u83 83) u85 85) u119 119),(R (R (R Z7518 u55 55) u89 89) u119 119),(R (R (R Z1196 u83 83) u85 85) u119 119),(R (R (R Z1196 u83 83) u85 85) u119 119)⟩,(R u48 Z2361 48),Z3613,Z5816⟩,⟨(R u21 Z1484 21),(R u49 (R u21 Z2688 21) 49),Z3863,Z6348⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),(R (R Z6955 u55 55) u119 119),(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,(R (R Z1896 u5 5) u33 33),Z3054,Z5183⟩,⟨⟨Z777,(R (R (R (R Z7223 u55 55) u74 74) u83 83) u119 119),Z777,Z777⟩,Z2170,Z3394,Z5548⟩,⟨⟨(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z7627 u55 55) u83 83) u119 119),(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,(R u112 Z2429 112),Z3658,Z5943⟩,⟨(R u32 Z1534 32),Z2769,Z3886,(R Z6512 u89 89)⟩⟩,⟨⟨⟨(R u2 Z473 2),(R (R Z7027 u55 55) u119 119),(R u2 Z473 2),(R u2 Z473 2)⟩,Z1960,(R Z3131 u57 57),Z5247⟩,⟨⟨(R (R (R Z933 u66 66) u81 81) u114 114),(R Z7266 u74 74),(R (R (R Z933 u66 66) u81 81) u114 114),(R (R (R Z933 u66 66) u81 81) u114 114)⟩,(R u48 Z2253 48),Z3456,Z5658⟩,⟨⟨(R Z1359 u74 74),(R (R Z7765 u55 55) u119 119),(R Z1359 u74 74),(R Z1359 u74 74)⟩,(R u112 Z2479 112),Z3756,(R (R (R Z6156 u55 55) u71 71) u119 119)⟩,⟨(R u32 Z1580 32),(R Z2888 u119 119),Z4932,(R (R (R Z6588 u55 55) u99 99) u119 119)⟩⟩,⟨⟨⟨Z621,(R (R (R Z7091 u55 55) u71 71) u119 119),Z621,Z621⟩,(R (R Z2027 u71 71) u119 119),Z3184,Z5298⟩,⟨⟨(R u21 (R (R Z1067 u5 5) u17 17) 21),(R Z7355 u75 75),(R u21 (R (R Z1067 u5 5) u17 17) 21),(R u21 (R (R Z1067 u5 5) u17 17) 21)⟩,Z2314,Z3522,Z5733⟩,⟨(R u32 Z1426 32),Z2647,Z3810,(R Z6224 u74 74)⟩,⟨(R u96 Z1651 96),Z2978,Z5068,Z6680⟩⟩⟩,⟨⟨⟨⟨(R u68 (R Z193 u66 66) 68),(R (R Z6906 u74 74) u89 89),(R u68 (R Z193 u66 66) 68),(R u68 (R Z193 u66 66) 68)⟩,Z1820,Z3032,Z5141⟩,⟨⟨Z736,(R (R Z7189 u74 74) u83 83),Z736,Z736⟩,(R (R Z2134 u73 73) u97 97),(R u112 (R u96 Z3310 96) 112),Z5459⟩,⟨⟨(R u32 Z1212 32),(R (R Z7542 u55 55) u119 119),(R u32 Z1212 32),(R u32 Z1212 32)⟩,(R u112 Z2375 112),Z3617,Z5855⟩,⟨(R (R Z1513 u85 85) u89 89),(R u113 Z2712 113),Z3869,Z6380⟩⟩,⟨⟨⟨Z309,(R (R (R Z6967 u55 55) u83 83) u119 119),Z309,Z309⟩,(R Z1918 u97 97),Z3078,Z5192⟩,⟨⟨(R u48 (R u32 Z797 32) 48),(R (R Z7242 u74 74) u89 89),(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,Z2189,Z3424,Z5565⟩,⟨⟨Z1311,(R (R (R (R Z7701 u55 55) u89 89) u99 99) u119 119),Z1311,Z1311⟩,(R u48 Z2457 48),Z3668,(R Z6034 u74 74)⟩,⟨(R u96 Z1549 96),Z2776,Z4773,(R Z6530 u89 89)⟩⟩,⟨⟨⟨Z518,(R (R (R Z7037 u71 71) u74 74) u75 75),Z518,Z518⟩,Z1968,Z3153,Z5259⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),(R Z7271 u74 74),(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,(R u48 Z2260 48),Z3488,Z5679⟩,⟨⟨Z1372,(R (R Z7808 u55 55) u119 119),Z1372,Z1372⟩,(R u112 Z2484 112),Z3761,(R Z6174 u74 74)⟩,⟨(R u32 Z1628 32),(R u113 Z2921 113),Z5056,(R (R Z6614 u55 55) u119 119)⟩⟩,⟨⟨⟨(R (R Z639 u5 5) u9 9),(R (R Z7128 u71 71) u99 99),(R (R Z639 u5 5) u9 9),(R (R Z639 u5 5) u9 9)⟩,(R u48 Z2041 48),Z3208,Z5306⟩,⟨⟨(R u21 Z1102 21),(R (R (R Z7388 u55 55) u75 75) u119 119),(R u21 Z1102 21),(R u21 Z1102 21)⟩,Z2334,Z3531,Z5743⟩,⟨(R u96 Z1444 96),Z2661,Z3829,(R Z6240 u75 75)⟩,⟨(R u96 Z1655 96),Z2991,Z5072,Z6688⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u2 (R u1 Z41 1) 2),Z6712,(R u2 (R u1 Z41 1) 2),(R u2 (R u1 Z41 1) 2)⟩,Z1723,Z3005,Z5100⟩,⟨⟨(R (R Z669 u69 69) u73 73),(R (R Z7144 u71 71) u99 99),(R (R Z669 u69 69) u73 73),(R (R Z669 u69 69) u73 73)⟩,(R u48 Z2050 48),Z3260,Z5337⟩,⟨⟨(R Z1143 u85 85),(R Z7418 u83 83),(R Z1143 u85 85),(R Z1143 u85 85)⟩,Z2341,Z3559,Z5750⟩,⟨Z1466,(R Z2675 u114 114),Z3852,(R Z6292 u75 75)⟩⟩,⟨⟨⟨Z263,(R Z6917 u75 75),Z263,Z263⟩,(R u68 Z1859 68),Z3043,Z5146⟩,⟨⟨Z742,(R (R Z7204 u74 74) u89 89),Z742,Z742⟩,Z2144,Z3333,Z5526⟩,⟨⟨(R u32 Z1221 32),(R Z7592 u83 83),(R u32 Z1221 32),(R u32 Z1221 32)⟩,(R u48 Z2403 48),Z3644,Z5867⟩,⟨(R u32 Z1520 32),Z2748,Z3877,(R Z6428 u83 83)⟩⟩,⟨⟨⟨Z377,(R Z7001 u99 99),Z377,Z377⟩,Z1924,Z3105,Z5224⟩,⟨⟨Z883,(R Z7250 u74 74),Z883,Z883⟩,Z2227,Z3436,Z5585⟩,⟨⟨Z1324,(R (R Z7744 u55 55) u119 119),Z1324,Z1324⟩,(R u48 Z2468 48),Z3699,Z6098⟩,⟨(R u96 Z1560 96),(R Z2785 u114 114),Z4900,Z6552⟩⟩,⟨⟨⟨(R (R Z538 u3 3) u9 9),(R (R Z7052 u71 71) u74 74),(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,Z1976,Z3158,Z5264⟩,⟨⟨(R u68 Z1029 68),(R (R (R Z7289 u55 55) u74 74) u119 119),(R u68 Z1029 68),(R u68 Z1029 68)⟩,(R u112 Z2280 112),Z3510,Z5706⟩,⟨(R (R (R Z1407 u75 75) u83 83) u89 89),(R u113 Z2512 113),Z3767,(R Z6202 u74 74)⟩,⟨(R u32 Z1638 32),(R u113 Z2936 113),Z5061,Z6656⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z45 1) 2),(R Z6895 u71 71),(R u2 (R u1 Z45 1) 2),(R u2 (R u1 Z45 1) 2)⟩,(R (R (R Z1762 u66 66) u97 97) u114 114),(R (R Z3023 u51 51) u57 57),Z5116⟩,⟨⟨Z679,(R (R Z7178 u74 74) u75 75),Z679,Z679⟩,(R u112 Z2067 112),(R u48 (R u32 Z3274 32) 48),Z5372⟩,⟨⟨(R u21 Z1160 21),(R Z7499 u83 83),(R u21 Z1160 21),(R u21 Z1160 21)⟩,(R u48 Z2351 48),Z3566,Z5784⟩,⟨Z1478,Z2681,Z3860,Z6332⟩⟩,⟨⟨⟨Z289,(R Z6931 u75 75),Z289,Z289⟩,Z1873,Z3048,Z5167⟩,⟨⟨(R Z773 u75 75),(R (R Z7219 u74 74) u83 83),(R Z773 u75 75),(R Z773 u75 75)⟩,Z2159,Z3384,Z5541⟩,⟨⟨(R u96 Z1242 96),(R (R (R Z7608 u55 55) u83 83) u119 119),(R u96 Z1242 96),(R u96 Z1242 96)⟩,(R u48 Z2409 48),Z3651,(R Z5887 u74 74)⟩,⟨(R u32 Z1531 32),(R Z2759 u50 50),Z3881,(R Z6448 u83 83)⟩⟩,⟨⟨⟨(R u2 Z470 2),(R (R Z7012 u55 55) u119 119),(R u2 Z470 2),(R u2 Z470 2)⟩,Z1955,Z3115,Z5233⟩,⟨⟨(R (R Z905 u17 17) u50 50),(R (R (R (R Z7261 u55 55) u74 74) u99 99) u119 119),(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,(R (R Z2240 u75 75) u99 99),Z3452,Z5603⟩,⟨⟨(R (R Z1354 u74 74) u89 89),Z7760,(R (R Z1354 u74 74) u89 89),(R (R Z1354 u74 74) u89 89)⟩,(R u112 Z2475 112),Z3708,(R Z6130 u71 71)⟩,⟨(R u32 Z1576 32),(R Z2864 u55 55),Z4916,(R Z6582 u99 99)⟩⟩,⟨⟨⟨(R Z591 u4 4),(R (R (R (R Z7064 u55 55) u71 71) u75 75) u119 119),(R Z591 u4 4),(R Z591 u4 4)⟩,Z1995,Z3180,Z5272⟩,⟨⟨(R u21 (R (R Z1063 u5 5) u17 17) 21),(R (R Z7322 u75 75) u83 83),(R u21 (R (R Z1063 u5 5) u17 17) 21),(R u21 (R (R Z1063 u5 5) u17 17) 21)⟩,Z2311,Z3517,Z5721⟩,⟨(R u32 Z1419 32),Z2628,Z3774,(R Z6216 u74 74)⟩,⟨(R u96 Z1647 96),Z2962,Z5065,Z6670⟩⟩⟩,⟨⟨⟨⟨(R u68 Z185 68),(R Z6900 u71 71),(R u68 Z185 68),(R u68 Z185 68)⟩,(R (R (R Z1789 u3 3) u33 33) u51 51),Z3029,Z5137⟩,⟨⟨(R Z720 u74 74),(R (R (R (R Z7184 u55 55) u74 74) u75 75) u119 119),(R Z720 u74 74),(R Z720 u74 74)⟩,(R (R (R Z2108 u9 9) u33 33) u57 57),(R u112 (R u96 Z3300 96) 112),Z5414⟩,⟨⟨(R (R (R Z1199 u71 71) u83 83) u119 119),(R (R Z7527 u55 55) u119 119),(R (R (R Z1199 u71 71) u83 83) u119 119),(R (R (R Z1199 u71 71) u83 83) u119 119)⟩,(R u48 Z2362 48),Z3614,Z5834⟩,⟨Z1485,(R u49 Z2698 49),Z3864,(R Z6352 u83 83)⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),(R Z6961 u83 83),(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,(R (R Z1897 u5 5) u33 33),Z3066,Z5184⟩,⟨⟨(R u48 (R u32 Z787 32) 48),(R (R Z7238 u74 74) u89 89),(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,(R Z2184 u74 74),Z3395,Z5562⟩,⟨⟨(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z7629 u55 55) u83 83) u119 119),(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,(R u112 Z2432 112),Z3660,Z5951⟩,⟨(R u32 Z1535 32),Z2770,Z4751,(R Z6516 u89 89)⟩⟩,⟨⟨⟨(R u2 Z474 2),Z7029,(R u2 Z474 2),(R u2 Z474 2)⟩,Z1962,Z3132,Z5253⟩,⟨⟨(R (R (R Z934 u66 66) u81 81) u114 114),(R Z7267 u74 74),(R (R (R Z934 u66 66) u81 81) u114 114),(R (R (R Z934 u66 66) u81 81) u114 114)⟩,(R u48 Z2254 48),Z3460,Z5661⟩,⟨⟨Z1360,(R Z7771 u99 99),Z1360,Z1360⟩,(R u112 Z2480 112),Z3758,(R Z6166 u71 71)⟩,⟨(R u32 Z1581 32),(R Z2890 u119 119),Z4973,(R Z6598 u99 99)⟩⟩,⟨⟨⟨Z622,(R (R (R Z7098 u71 71) u83 83) u99 99),Z622,Z622⟩,(R (R (R Z2028 u71 71) u99 99) u119 119),Z3189,Z5303⟩,⟨⟨(R u21 (R (R Z1068 u5 5) u17 17) 21),(R Z7357 u75 75),(R u21 (R (R Z1068 u5 5) u17 17) 21),(R u21 (R (R Z1068 u5 5) u17 17) 21)⟩,Z2315,Z3524,Z5738⟩,⟨(R u32 Z1430 32),Z2648,Z3823,(R Z6229 u74 74)⟩,⟨(R u96 Z1652 96),Z2984,Z5069,Z6682⟩⟩⟩,⟨⟨⟨⟨Z247,(R Z6907 u74 74),Z247,Z247⟩,Z1821,Z3034,Z5142⟩,⟨⟨Z737,(R Z7192 u74 74),Z737,Z737⟩,(R (R Z2135 u73 73) u97 97),Z3320,Z5462⟩,⟨⟨(R u32 Z1215 32),(R (R Z7548 u55 55) u119 119),(R u32 Z1215 32),(R u32 Z1215 32)⟩,(R u112 Z2376 112),Z3618,Z5856⟩,⟨(R (R Z1514 u85 85) u89 89),(R u113 Z2713 113),Z3873,(R (R Z6386 u55 55) u119 119)⟩⟩,⟨⟨⟨Z310,(R Z6982 u89 89),Z310,Z310⟩,(R (R Z1919 u69 69) u97 97),Z3080,Z5197⟩,⟨⟨(R u112 (R u96 Z813 96) 112),(R (R Z7243 u74 74) u89 89),(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,Z2203,Z3427,Z5574⟩,⟨⟨Z1314,(R (R (R Z7708 u55 55) u89 89) u119 119),Z1314,Z1314⟩,(R u48 Z2461 48),Z3670,Z6062⟩,⟨(R u96 Z1556 96),Z2780,Z4779,(R Z6532 u89 89)⟩⟩,⟨⟨⟨Z519,(R (R (R Z7042 u71 71) u74 74) u89 89),Z519,Z519⟩,Z1969,Z3154,Z5260⟩,⟨⟨Z989,(R Z7277 u74 74),Z989,Z989⟩,(R u48 Z2261 48),Z3500,Z5686⟩,⟨⟨Z1374,(R (R Z7814 u55 55) u119 119),Z1374,Z1374⟩,(R u112 Z2485 112),Z3762,(R (R Z6182 u74 74) u83 83)⟩,⟨(R u32 Z1629 32),(R u113 Z2924 113),Z5057,(R (R Z6616 u55 55) u119 119)⟩⟩,⟨⟨⟨(R (R Z643 u5 5) u9 9),(R Z7129 u71 71),(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,(R u48 Z2044 48),Z3210,Z5312⟩,⟨⟨(R u21 Z1105 21),Z7401,(R u21 Z1105 21),(R u21 Z1105 21)⟩,Z2335,Z3533,Z5744⟩,⟨(R u96 Z1446 96),Z2671,Z3830,(R Z6272 u75 75)⟩,⟨(R u96 Z1656 96),(R Z2993 u114 114),Z5077,(R (R Z6692 u55 55) u119 119)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u2 (R u1 Z42 1) 2),(R (R Z6885 u71 71) u75 75),(R u2 (R u1 Z42 1) 2),(R u2 (R u1 Z42 1) 2)⟩,(R u2 Z1727 2),Z3006,Z5104⟩,⟨⟨Z676,(R (R (R Z7154 u55 55) u71 71) u119 119),Z676,Z676⟩,(R u112 Z2058 112),(R Z3261 u119 119),Z5362⟩,⟨⟨(R Z1145 u85 85),(R Z7491 u83 83),(R Z1145 u85 85),(R Z1145 u85 85)⟩,Z2342,Z3560,Z5751⟩,⟨Z1472,(R Z2676 u114 114),Z3854,(R Z6308 u89 89)⟩⟩,⟨⟨⟨(R u2 Z265 2),(R (R Z6919 u75 75) u83 83),(R u2 Z265 2),(R u2 Z265 2)⟩,(R u68 Z1860 68),Z3044,Z5147⟩,⟨⟨Z743,(R (R (R Z7211 u55 55) u74 74) u119 119),Z743,Z743⟩,Z2146,Z3335,Z5529⟩,⟨⟨(R u96 Z1229 96),(R (R (R Z7593 u55 55) u83 83) u119 119),(R u96 Z1229 96),(R u96 Z1229 96)⟩,(R u48 Z2404 48),Z3645,Z5870⟩,⟨(R u32 Z1521 32),Z2749,Z3878,(R (R (R Z6434 u55 55) u83 83) u119 119)⟩⟩,⟨⟨⟨(R Z378 u4 4),(R Z7004 u99 99),(R Z378 u4 4),(R Z378 u4 4)⟩,Z1948,Z3107,Z5227⟩,⟨⟨(R u2 Z895 2),(R (R (R Z7253 u55 55) u74 74) u119 119),(R u2 Z895 2),(R u2 Z895 2)⟩,(R Z2236 u99 99),Z3437,Z5586⟩,⟨⟨Z1327,Z7751,Z1327,Z1327⟩,(R u48 Z2471 48),Z3701,(R (R Z6102 u71 71) u74 74)⟩,⟨(R u32 Z1573 32),(R Z2786 u114 114),Z4903,(R (R Z6556 u55 55) u119 119)⟩⟩,⟨⟨⟨(R Z586 u4 4),(R (R Z7054 u71 71) u75 75),(R Z586 u4 4),(R Z586 u4 4)⟩,Z1977,Z3163,Z5265⟩,⟨⟨(R u68 Z1031 68),(R Z7310 u75 75),(R u68 Z1031 68),(R u68 Z1031 68)⟩,Z2295,Z3512,Z5707⟩,⟨(R (R Z1408 u83 83) u89 89),(R u113 Z2515 113),Z3769,(R Z6206 u74 74)⟩,⟨(R u32 Z1642 32),Z2946,Z5062,(R (R Z6660 u55 55) u119 119)⟩⟩⟩,⟨⟨⟨⟨(R u68 (R u67 Z173 67) 68),(R Z6896 u71 71),(R u68 (R u67 Z173 67) 68),(R u68 (R u67 Z173 67) 68)⟩,(R (R (R Z1763 u66 66) u97 97) u114 114),(R (R Z3025 u51 51) u57 57),Z5122⟩,⟨⟨Z680,(R (R (R Z7179 u74 74) u75 75) u99 99),Z680,Z680⟩,(R u112 Z2073 112),(R u48 (R u32 Z3280 32) 48),Z5381⟩,⟨⟨(R Z1173 u55 55),(R Z7512 u89 89),(R Z1173 u55 55),(R Z1173 u55 55)⟩,(R u48 Z2352 48),Z3572,Z5785⟩,⟨(R u21 Z1480 21),(R u49 Z2686 49),Z3861,(R (R Z6334 u55 55) u119 119)⟩⟩,⟨⟨⟨Z293,(R Z6933 u83 83),Z293,Z293⟩,Z1879,Z3050,Z5173⟩,⟨⟨(R Z774 u71 71),(R (R Z7221 u74 74) u83 83),(R Z774 u71 71),(R Z774 u71 71)⟩,Z2164,Z3392,Z5543⟩,⟨⟨(R u96 Z1245 96),(R (R (R Z7614 u55 55) u83 83) u119 119),(R u96 Z1245 96),(R u96 Z1245 96)⟩,(R u48 Z2411 48),Z3654,Z5930⟩,⟨(R u32 Z1532 32),Z2763,Z3882,(R (R Z6500 u89 89) u99 99)⟩⟩,⟨⟨⟨Z471,Z7015,Z471,Z471⟩,Z1956,Z3121,Z5236⟩,⟨⟨Z920,(R (R Z7264 u74 74) u99 99),Z920,Z920⟩,(R u48 Z2243 48),Z3454,Z5606⟩,⟨⟨(R Z1355 u89 89),Z7762,(R Z1355 u89 89),(R Z1355 u89 89)⟩,(R u112 Z2476 112),Z3715,(R Z6148 u71 71)⟩,⟨(R u32 Z1578 32),(R Z2865 u55 55),Z4923,(R Z6584 u99 99)⟩⟩,⟨⟨⟨(R (R Z614 u74 74) u75 75),(R Z7085 u71 71),(R (R Z614 u74 74) u75 75),(R (R Z614 u74 74) u75 75)⟩,(R (R Z2024 u99 99) u119 119),Z3181,Z5280⟩,⟨⟨(R u21 (R Z1064 u17 17) 21),(R (R (R (R Z7328 u55 55) u75 75) u83 83) u119 119),(R u21 (R Z1064 u17 17) 21),(R u21 (R Z1064 u17 17) 21)⟩,Z2312,Z3519,Z5723⟩,⟨(R u32 Z1424 32),Z2645,Z3793,(R (R (R Z6218 u55 55) u74 74) u119 119)⟩,⟨(R u96 Z1649 96),Z2965,Z5066,Z6672⟩⟩⟩,⟨⟨⟨⟨(R u68 Z186 68),(R Z6902 u74 74),(R u68 Z186 68),(R u68 Z186 68)⟩,(R (R (R Z1791 u3 3) u33 33) u51 51),Z3030,Z5138⟩,⟨⟨(R Z723 u74 74),(R (R Z7187 u74 74) u75 75),(R Z723 u74 74),(R Z723 u74 74)⟩,(R (R (R Z2109 u9 9) u33 33) u57 57),(R u112 (R u96 Z3306 96) 112),Z5417⟩,⟨⟨(R u32 Z1206 32),(R Z7534 u99 99),(R u32 Z1206 32),(R u32 Z1206 32)⟩,(R u48 Z2363 48),Z3615,Z5837⟩,⟨(R u21 Z1486 21),(R u49 (R u21 Z2699 21) 49),Z3866,Z6362⟩⟩,⟨⟨⟨(R Z299 u66 66),(R (R Z6962 u83 83) u99 99),(R Z299 u66 66),(R Z299 u66 66)⟩,Z1899,Z3075,Z5185⟩,⟨⟨(R u48 (R u32 Z793 32) 48),(R (R (R Z7239 u74 74) u89 89) u99 99),(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,(R Z2185 u74 74),Z3397,Z5563⟩,⟨⟨(R (R (R Z1280 u9 9) u17 17) u57 57),(R Z7631 u83 83),(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,(R u112 Z2433 112),Z3663,(R Z6029 u71 71)⟩,⟨(R u96 Z1546 96),Z2774,Z4757,(R (R (R Z6520 u55 55) u89 89) u119 119)⟩⟩,⟨⟨⟨Z475,Z7030,Z475,Z475⟩,Z1963,Z3133,Z5257⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z7268 u55 55) u74 74) u119 119),(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,(R u48 Z2255 48),Z3464,Z5662⟩,⟨⟨Z1363,(R (R (R Z7787 u55 55) u99 99) u119 119),Z1363,Z1363⟩,(R u112 Z2482 112),Z3759,(R (R Z6170 u74 74) u75 75)⟩,⟨(R u32 Z1582 32),(R Z2891 u119 119),Z5001,Z6606⟩⟩,⟨⟨⟨Z628,(R (R (R (R Z7103 u55 55) u71 71) u83 83) u119 119),Z628,Z628⟩,(R u48 Z2038 48),Z3192,Z5304⟩,⟨⟨Z1095,(R Z7361 u75 75),Z1095,Z1095⟩,Z2319,Z3525,Z5741⟩,⟨(R u32 Z1431 32),(R (R Z2651 u50 50) u51 51),Z3827,(R Z6230 u74 74)⟩,⟨(R u96 Z1653 96),Z2985,Z5070,Z6684⟩⟩⟩,⟨⟨⟨⟨(R u2 Z259 2),(R Z6912 u74 74),(R u2 Z259 2),(R u2 Z259 2)⟩,(R Z1844 u4 4),Z3035,Z5143⟩,⟨⟨Z738,(R (R (R Z7198 u55 55) u74 74) u119 119),Z738,Z738⟩,Z2136,Z3322,Z5501⟩,⟨⟨(R u32 Z1216 32),(R (R Z7563 u55 55) u119 119),(R u32 Z1216 32),(R u32 Z1216 32)⟩,(R u112 Z2385 112),Z3619,Z5862⟩,⟨(R Z1516 u85 85),(R u113 Z2724 113),Z3874,Z6392⟩⟩,⟨⟨⟨Z320,(R Z6987 u89 89),Z320,Z320⟩,(R (R Z1920 u69 69) u97 97),Z3101,Z5203⟩,⟨⟨(R u112 (R u96 Z819 96) 112),(R (R (R (R Z7244 u55 55) u74 74) u89 89) u119 119),(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,Z2204,Z3428,Z5576⟩,⟨⟨Z1315,(R (R (R Z7719 u55 55) u89 89) u119 119),Z1315,Z1315⟩,(R u48 Z2462 48),Z3672,(R (R Z6086 u55 55) u119 119)⟩,⟨(R u96 Z1557 96),(R Z2781 u114 114),Z4818,(R Z6534 u99 99)⟩⟩,⟨⟨⟨Z522,(R (R (R Z7044 u71 71) u74 74) u99 99),Z522,Z522⟩,Z1971,Z3155,Z5261⟩,⟨⟨Z993,(R (R (R Z7279 u55 55) u74 74) u119 119),Z993,Z993⟩,(R u112 Z2269 112),Z3505,Z5692⟩,⟨⟨Z1375,(R (R Z7845 u55 55) u119 119),Z1375,Z1375⟩,(R u112 Z2487 112),Z3763,(R (R Z6184 u74 74) u83 83)⟩,⟨(R u32 Z1632 32),(R u113 Z2927 113),Z5058,Z6632⟩⟩,⟨⟨⟨(R (R Z644 u5 5) u9 9),(R (R (R Z7133 u55 55) u71 71) u119 119),(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,(R u48 Z2045 48),Z3234,Z5330⟩,⟨⟨Z1121,(R (R Z7407 u55 55) u119 119),Z1121,Z1121⟩,Z2338,Z3536,Z5745⟩,⟨(R u96 Z1450 96),Z2672,Z3831,(R (R (R Z6278 u55 55) u75 75) u119 119)⟩,⟨(R u96 Z1657 96),(R Z2994 u114 114),Z5083,(R (R Z6696 u55 55) u119 119)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u2 (R u1 Z43 1) 2),(R (R Z6890 u71 71) u89 89),(R u2 (R u1 Z43 1) 2),(R u2 (R u1 Z43 1) 2)⟩,Z1749,Z3009,Z5107⟩,⟨⟨Z677,(R (R Z7174 u74 74) u75 75),Z677,Z677⟩,(R u112 Z2061 112),(R Z3262 u119 119),Z5368⟩,⟨⟨Z1147,(R Z7493 u83 83),Z1147,Z1147⟩,(R u48 Z2349 48),Z3561,Z5757⟩,⟨(R u21 Z1474 21),(R Z2677 u114 114),Z3858,Z6310⟩⟩,⟨⟨⟨Z287,(R (R Z6923 u75 75) u99 99),Z287,Z287⟩,(R Z1865 u99 99),Z3046,Z5152⟩,⟨⟨Z747,(R (R Z7217 u74 74) u83 83),Z747,Z747⟩,Z2155,Z3337,Z5534⟩,⟨⟨(R u96 Z1236 96),(R (R (R (R Z7601 u55 55) u83 83) u99 99) u119 119),(R u96 Z1236 96),(R u96 Z1236 96)⟩,(R u48 Z2405 48),Z3647,Z5872⟩,⟨(R u32 Z1522 32),Z2750,Z3879,(R (R (R Z6436 u55 55) u83 83) u119 119)⟩⟩,⟨⟨⟨(R Z379 u4 4),(R (R (R Z7005 u55 55) u99 99) u119 119),(R Z379 u4 4),(R Z379 u4 4)⟩,Z1950,Z3108,Z5229⟩,⟨⟨(R u2 Z897 2),(R Z7256 u74 74),(R u2 Z897 2),(R u2 Z897 2)⟩,(R (R Z2237 u75 75) u99 99),Z3439,Z5597⟩,⟨⟨Z1330,Z7753,Z1330,Z1330⟩,(R u112 Z2472 112),Z3704,(R (R Z6104 u71 71) u74 74)⟩,⟨(R u32 Z1574 32),Z2840,Z4904,(R Z6576 u99 99)⟩⟩,⟨⟨⟨Z588,(R (R Z7058 u71 71) u75 75),Z588,Z588⟩,Z1984,Z3175,Z5266⟩,⟨⟨(R Z1037 u83 83),(R (R Z7311 u75 75) u99 99),(R Z1037 u83 83),(R Z1037 u83 83)⟩,Z2304,Z3514,Z5712⟩,⟨(R (R Z1409 u75 75) u89 89),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114),Z3771,(R Z6212 u74 74)⟩,⟨(R u96 Z1643 96),Z2958,Z5063,Z6664⟩⟩⟩,⟨⟨⟨⟨(R u68 (R u67 Z174 67) 68),(R (R (R Z6897 u55 55) u71 71) u119 119),(R u68 (R u67 Z174 67) 68),(R u68 (R u67 Z174 67) 68)⟩,(R (R Z1786 u33 33) u51 51),Z3026,Z5127⟩,⟨⟨Z695,(R (R Z7180 u74 74) u75 75),Z695,Z695⟩,Z2083,(R u48 (R u32 Z3283 32) 48),Z5410⟩,⟨⟨(R (R (R Z1195 u71 71) u83 83) u85 85),(R (R Z7513 u89 89) u99 99),(R (R (R Z1195 u71 71) u83 83) u85 85),(R (R (R Z1195 u71 71) u83 83) u85 85)⟩,(R u48 Z2360 48),Z3591,Z5788⟩,⟨(R u21 Z1483 21),(R u49 Z2687 49),Z3862,(R (R Z6336 u55 55) u119 119)⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),(R Z6950 u99 99),(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,(R (R Z1894 u5 5) u33 33),Z3052,Z5178⟩,⟨⟨(R (R Z775 u71 71) u75 75),(R (R Z7222 u74 74) u83 83),(R (R Z775 u71 71) u75 75),(R (R Z775 u71 71) u75 75)⟩,Z2167,Z3393,Z5547⟩,⟨⟨Z1255,(R (R (R Z7623 u55 55) u83 83) u119 119),Z1255,Z1255⟩,(R u112 Z2428 112),Z3656,(R (R Z5938 u55 55) u119 119)⟩,⟨(R u32 Z1533 32),Z2764,Z3885,(R Z6510 u89 89)⟩⟩,⟨⟨⟨Z472,Z7021,Z472,Z472⟩,Z1957,(R Z3130 u57 57),Z5242⟩,⟨⟨(R (R (R Z932 u66 66) u81 81) u114 114),(R Z7265 u74 74),(R (R (R Z932 u66 66) u81 81) u114 114),(R (R (R Z932 u66 66) u81 81) u114 114)⟩,(R u48 Z2249 48),Z3455,Z5652⟩,⟨⟨(R (R Z1356 u74 74) u89 89),(R (R Z7763 u55 55) u119 119),(R (R Z1356 u74 74) u89 89),(R (R Z1356 u74 74) u89 89)⟩,(R u112 Z2478 112),Z3735,(R (R (R Z6154 u55 55) u71 71) u119 119)⟩,⟨(R u32 Z1579 32),Z2866,Z4926,(R (R (R Z6586 u55 55) u99 99) u119 119)⟩⟩,⟨⟨⟨Z618,(R (R Z7086 u71 71) u99 99),Z618,Z618⟩,(R (R Z2025 u71 71) u99 99),Z3182,Z5293⟩,⟨⟨(R u21 (R (R Z1065 u5 5) u17 17) 21),(R (R Z7353 u75 75) u99 99),(R u21 (R (R Z1065 u5 5) u17 17) 21),(R u21 (R (R Z1065 u5 5) u17 17) 21)⟩,Z2313,Z3521,Z5727⟩,⟨(R u32 Z1425 32),Z2646,Z3799,(R (R (R Z6220 u55 55) u74 74) u119 119)⟩,⟨(R u96 Z1650 96),(R (R Z2971 u50 50) u57 57),Z5067,(R (R Z6676 u55 55) u119 119)⟩⟩⟩,⟨⟨⟨⟨(R u68 Z187 68),(R (R Z6904 u74 74) u83 83),(R u68 Z187 68),(R u68 Z187 68)⟩,Z1818,Z3031,Z5139⟩,⟨⟨Z735,(R Z7188 u74 74),Z735,Z735⟩,(R (R Z2133 u73 73) u97 97),(R u112 (R u96 Z3309 96) 112),Z5453⟩,⟨⟨(R u32 Z1210 32),(R (R (R Z7535 u55 55) u99 99) u119 119),(R u32 Z1210 32),(R u32 Z1210 32)⟩,(R u48 Z2364 48),Z3616,Z5852⟩,⟨Z1489,(R u49 (R u21 Z2700 21) 49),Z3868,Z6370⟩⟩,⟨⟨⟨Z308,(R Z6964 u83 83),Z308,Z308⟩,Z1905,Z3077,Z5186⟩,⟨⟨(R u48 (R u32 Z796 32) 48),(R (R Z7240 u74 74) u89 89),(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,(R Z2188 u74 74),Z3399,Z5564⟩,⟨⟨Z1307,(R (R (R Z7693 u55 55) u89 89) u119 119),Z1307,Z1307⟩,(R u48 Z2456 48),Z3665,(R Z6031 u71 71)⟩,⟨(R u96 Z1547 96),Z2775,Z4763,(R Z6524 u89 89)⟩⟩,⟨⟨⟨(R u2 Z479 2),(R (R Z7033 u55 55) u119 119),(R u2 Z479 2),(R u2 Z479 2)⟩,Z1966,Z3152,Z5258⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),(R Z7269 u74 74),(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,(R u48 Z2259 48),Z3465,Z5671⟩,⟨⟨Z1371,(R Z7790 u99 99),Z1371,Z1371⟩,(R u112 Z2483 112),Z3760,(R (R Z6172 u74 74) u75 75)⟩,⟨(R u96 Z1607 96),Z2892,Z5007,Z6608⟩⟩,⟨⟨⟨Z634,(R (R (R (R Z7124 u55 55) u71 71) u89 89) u119 119),Z634,Z634⟩,(R u48 Z2039 48),Z3207,Z5305⟩,⟨⟨(R u21 Z1101 21),(R (R (R Z7373 u55 55) u75 75) u119 119),(R u21 Z1101 21),(R u21 Z1101 21)⟩,Z2329,Z3528,Z5742⟩,⟨(R u32 Z1432 32),(R (R Z2652 u50 50) u51 51),Z3828,(R Z6231 u74 74)⟩,⟨(R u96 Z1654 96),Z2988,Z5071,Z6686⟩⟩⟩,⟨⟨⟨⟨Z261,(R (R (R Z6913 u55 55) u74 74) u119 119),Z261,Z261⟩,Z1856,Z3037,Z5144⟩,⟨⟨Z739,(R Z7201 u74 74),Z739,Z739⟩,Z2138,Z3328,Z5508⟩,⟨⟨(R u32 Z1218 32),(R (R (R (R Z7584 u55 55) u83 83) u89 89) u119 119),(R u32 Z1218 32),(R u32 Z1218 32)⟩,(R u112 Z2386 112),Z3620,Z5864⟩,⟨(R (R Z1517 u85 85) u89 89),(R (R Z2731 u85 85) u119 119),Z3875,(R Z6410 u83 83)⟩⟩,⟨⟨⟨(R (R Z323 u3 3) u5 5),(R (R (R Z6988 u55 55) u89 89) u119 119),(R (R Z323 u3 3) u5 5),(R (R Z323 u3 3) u5 5)⟩,(R (R Z1922 u69 69) u97 97),Z3103,Z5211⟩,⟨⟨(R u112 (R u96 Z822 96) 112),(R (R Z7247 u74 74) u89 89),(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,Z2205,Z3433,Z5581⟩,⟨⟨Z1316,(R (R (R Z7723 u55 55) u89 89) u119 119),Z1316,Z1316⟩,(R u48 Z2466 48),Z3675,(R (R Z6088 u55 55) u119 119)⟩,⟨(R u96 Z1558 96),(R Z2782 u114 114),Z4848,Z6542⟩⟩,⟨⟨⟨Z531,(R (R Z7045 u71 71) u74 74),Z531,Z531⟩,Z1972,Z3156,Z5262⟩,⟨⟨(R Z1015 u4 4),(R (R (R Z7283 u55 55) u74 74) u119 119),(R Z1015 u4 4),(R Z1015 u4 4)⟩,(R u112 Z2273 112),Z3506,Z5701⟩,⟨Z1376,(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),Z3764,(R Z6194 u74 74)⟩,⟨(R u32 Z1633 32),(R u113 Z2930 113),Z5059,Z6636⟩⟩,⟨⟨⟨(R (R Z666 u69 69) u73 73),(R (R Z7140 u71 71) u99 99),(R (R Z666 u69 69) u73 73),(R (R Z666 u69 69) u73 73)⟩,(R u48 Z2047 48),(R Z3235 u55 55),Z5332⟩,⟨⟨Z1140,(R Z7413 u83 83),Z1140,Z1140⟩,Z2339,Z3555,Z5746⟩,⟨(R u96 Z1452 96),Z2673,Z3832,(R (R (R Z6280 u55 55) u75 75) u119 119)⟩,⟨(R u96 Z1658 96),(R Z2998 u114 114),Z5091,(R (R Z6698 u55 55) u119 119)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p16849 ok16849)
