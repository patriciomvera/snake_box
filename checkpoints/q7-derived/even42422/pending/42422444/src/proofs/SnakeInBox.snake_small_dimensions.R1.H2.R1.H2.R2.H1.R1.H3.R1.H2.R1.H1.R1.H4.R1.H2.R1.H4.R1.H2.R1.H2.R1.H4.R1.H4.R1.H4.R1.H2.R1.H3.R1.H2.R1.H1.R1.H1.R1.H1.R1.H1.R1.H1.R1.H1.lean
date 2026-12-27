import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s36043 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 819744752982736926) (lf 57349) (lf 57349)) (node (lf 3288719401) (lf 666609719321985036) (lf 3288719401) (lf 3288719401)) (node (lf 7583965257) (lf 78069889286158) (lf 7583965257) (lf 7583965257)) (node (lf 115457138711704186634747998) (lf 1108015258624950310) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 25840603766799) (lf 963865988708352046) (lf 25840603766799) (lf 25840603766799)) (node (lf 104465954168982) (lf 639585918440816648) (lf 104465954168982) (lf 104465954168982)) (node (lf 5973286937) (lf 945837291111497748) (lf 5973286937) (lf 5973286937)) (node (lf 3211559) (lf 1108000964973576260) (lf 3211559) (lf 3211559))) (node (node (lf 100615985504407) (lf 963882481382768716) (lf 100615985504407) (lf 100615985504407)) (node (lf 4228309039) (lf 1062924286098292744) (lf 4228309039) (lf 4228309039)) (node (lf 15906726091) (lf 909809593067388950) (lf 15906726091) (lf 15906726091)) (lf 3391835)) (node (node (lf 3020201989) (lf 7822239228152575868956) (lf 3020201989) (lf 3020201989)) (node (lf 114912455614601) (lf 76972793577484) (lf 114912455614601) (lf 114912455614601)) (node (lf 139104664330421) (lf 1062958370958917668) (lf 139104664330421) (lf 139104664330421)) (lf 900809545336029200))) (node (node (node (lf 4630814725) (lf 1144003926154002462) (lf 4630814725) (lf 4630814725)) (node (lf 11879653521) (lf 3355738145) (lf 11879653521) (lf 11879653521)) (node (lf 1522263958689046546) (lf 1098956382188945422) (lf 1522263958689046546) (lf 1522263958689046546)) (node (lf 1056881) (lf 134148203773994) (lf 1056881) (lf 1056881))) (node (node (lf 9346855575561) (lf 963869287243235380) (lf 9346855575561) (lf 9346855575561)) (node (lf 12416639145) (lf 9002677715489687502856) (lf 12416639145) (lf 12416639145)) (node (lf 6241869853) (lf 1098959680724041748) (lf 6241869853) (lf 6241869853)) (node (lf 3326259) (lf 1071965570348154950) (lf 3326259) (lf 3326259))) (node (node (lf 101715094462601) (lf 981901277938794580) (lf 101715094462601) (lf 101715094462601)) (node (lf 516157) (lf 8781559980984648679432) (lf 516157) (lf 516157)) (node (lf 1135039063399416012) (lf 1071939182069088278) (lf 1135039063399416012) (lf 1135039063399416012)) (lf 3375473)) (node (node (lf 26940786647049) (lf 7379508364282998194206) (lf 26940786647049) (lf 26940786647049)) (node (lf 59928551710789) (lf 76972793823244) (lf 59928551710789) (lf 59928551710789)) (node (lf 140204310192311) (lf 137447141605412) (lf 140204310192311) (lf 140204310192311)) (lf 878288798956634136))) (node (node (node (lf 79791760605869319544422404) (lf 981891932425502760) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 64325524299827) (lf 6979633185) (lf 64325524299827) (lf 64325524299827)) (node (lf 16376307922) (lf 8707754993589701623822) (lf 16376307922) (lf 16376307922)) (node (lf 3547567) (lf 1108016358136594474) (lf 3547567) (lf 3547567))) (node (node (lf 7674638256168252850312) (lf 1080971125167358006) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 11585104751533025091634) (lf 74771354386440) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 8523603999) (lf 9076897043945958047764) (lf 8523603999) (lf 8523603999)) (node (lf 3522881) (lf 1098993765584797778) (lf 3522881) (lf 3522881))) (node (node (lf 10478164982626875768844) (lf 1144034163059310682) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 2105529) (lf 8781289767206029213708) (lf 2105529) (lf 2105529)) (node (lf 1144046262788374702) (lf 137447141064740) (lf 1144046262788374702) (lf 1144046262788374702)) (lf 3539321)) (node (node (lf 26941055131685) (lf 8043735271623384268840) (lf 26941055131685) (lf 26941055131685)) (node (lf 1695823) (lf 9076861010750892507148) (lf 1695823) (lf 1695823)) (node (lf 140754200461496) (lf 111055640870950) (lf 140754200461496) (lf 140754200461496)) (lf 1080953530968047640))) (node (node (node (lf 15944059559947) (lf 963864889196724268) (lf 15944059559947) (lf 15944059559947)) (node (lf 31339772796967) (lf 630578717038575624) (lf 31339772796967) (lf 31339772796967)) (node (lf 118211661586583) (lf 675621310516346900) (lf 118211661586583) (lf 118211661586583)) (node (lf 3473689) (lf 1098993765584617522) (lf 3473689) (lf 3473689))) (node (node (lf 117110136348821) (lf 918844288233209928) (lf 117110136348821) (lf 117110136348821)) (node (lf 12685107381) (lf 1062924286098194440) (lf 12685107381) (lf 12685107381)) (node (lf 133056612024482) (lf 909809593067290646) (lf 133056612024482) (lf 133056612024482)) (lf 3391821)) (node (node (lf 12819095695) (lf 9297978747454954586128) (lf 12819095695) (lf 12819095695)) (node (lf 1468216364308684806) (lf 76968364376076) (lf 1468216364308684806) (lf 1468216364308684806)) (node (lf 1153054011597390000) (lf 6979731492) (lf 1153054011597390000) (lf 1153054011597390000)) (lf 3473791)) (node (node (lf 26941189316623) (lf 9298239977124063477814) (lf 26941189316623) (lf 26941189316623)) (node (lf 113813078204559) (lf 8781325797102559870990) (lf 113813078204559) (lf 113813078204559)) (node (lf 2072701) (lf 108858631045158) (lf 2072701) (lf 2072701)) (lf 927848736091652124)))) (node (node (node (node (lf 155659) (lf 900827138461597726) (lf 155659) (lf 155659)) (node (lf 3288702993) (lf 76970377617420) (lf 3288702993) (lf 3288702993)) (node (lf 14027448521) (lf 1062927584633077774) (lf 14027448521) (lf 14027448521)) (node (lf 115457138711701987074490430) (lf 1108019656671526950) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 81605370651179753903570950) (lf 1080959579020197934) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 1515577) (lf 8707502788712033533960) (lf 1515577) (lf 1515577)) (node (lf 52232909905995) (lf 1107966880112754708) (lf 52232909905995) (lf 52232909905995)) (node (lf 3326247) (lf 135247849914436) (lf 3326247) (lf 3326247))) (node (node (lf 100066162573463) (lf 1135019267223158860) (lf 100066162573463) (lf 100066162573463)) (node (lf 8523341871) (lf 1125974681821003784) (lf 8523341871) (lf 8523341871)) (node (lf 1941613) (lf 1071939182068645910) (lf 1941613) (lf 1941613)) (lf 3318163)) (node (node (lf 30239321546759) (lf 9298077833243826683932) (lf 30239321546759) (lf 30239321546759)) (node (lf 1663051) (lf 76970377691148) (lf 1663051) (lf 1663051)) (node (lf 1135041812513849524) (lf 111057654333476) (lf 1135041812513849524) (lf 1135041812513849524)) (lf 927848735286345744))) (node (node (node (lf 4764803079) (lf 810740302842593320) (lf 4764803079) (lf 4764803079)) (node (lf 32439284441139) (lf 17247535140) (lf 32439284441139) (lf 32439284441139)) (node (lf 1089988771796639938) (lf 78072305303566) (lf 1089988771796639938) (lf 1089988771796639938)) (node (lf 2105585) (lf 1107994367903711274) (lf 2105585) (lf 2105585))) (node (node (lf 82209907429036952849055752) (lf 1135006073083625524) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 12416622745) (lf 675614714251886600) (lf 12416622745) (lf 12416622745)) (node (lf 8389369933) (lf 9002902902068126203924) (lf 8389369933) (lf 8389369933)) (node (lf 3359031) (lf 9076861042636729712710) (lf 3359031) (lf 3359031))) (node (node (lf 828750302635262088) (lf 1135023665269669972) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 499745) (lf 1071931485487693832) (lf 499745) (lf 499745)) (node (lf 1135039063399170220) (lf 9224443976037650251798) (lf 1135039063399170220) (lf 1135039063399170220)) (lf 3482023)) (node (node (lf 101166882300040) (lf 7600878300367170224158) (lf 101166882300040) (lf 101166882300040)) (node (lf 59929625468997) (lf 1125976880844406796) (lf 59929625468997) (lf 59929625468997)) (node (lf 1144050661371592886) (lf 1126029657402867748) (lf 1144050661371592886) (lf 1144050661371592886)) (lf 783715955561054232))) (node (node (node (lf 110512261243017) (lf 1134999476013858856) (lf 110512261243017) (lf 110512261243017)) (node (lf 64324987297813) (lf 17247387690) (lf 64324987297813) (lf 64324987297813)) (node (lf 1761367) (lf 909805197034340366) (lf 1761367) (lf 1761367)) (node (lf 3293455) (lf 129749620391986) (lf 3293455) (lf 3293455))) (node (node (lf 3422740499) (lf 900822190994817082) (lf 3422740499) (lf 3422740499)) (node (lf 137451705696443) (lf 74773770305544) (lf 137451705696443) (lf 137451705696443)) (node (lf 1056863) (lf 82467935780886) (lf 1056863) (lf 1056863)) (node (lf 3227975) (lf 1108015258624950376) (lf 3227975) (lf 3227975))) (node (node (lf 10537312397) (lf 1144046257687216240) (lf 10537312397) (lf 10537312397)) (node (lf 1663171) (lf 666609713483513868) (lf 1663171) (lf 1663171)) (node (lf 62129856946281) (lf 111055640805412) (lf 62129856946281) (lf 62129856946281)) (lf 3342715)) (node (node (lf 59926403964941) (lf 9150395803058917769260) (lf 59926403964941) (lf 59926403964941)) (node (lf 52232104534031) (lf 666610813532012558) (lf 52232104534031) (lf 52232104534031)) (node (lf 69827243499579) (lf 130849266090022) (lf 69827243499579) (lf 69827243499579)) (lf 734173611149213724))) (node (node (node (lf 42334217707533) (lf 1135001675037114412) (lf 42334217707533) (lf 42334217707533)) (node (lf 34638307680279) (lf 630578719186059272) (lf 34638307680279) (lf 34638307680279)) (node (lf 118211594469526) (lf 81368424153108) (lf 118211594469526) (lf 118211594469526)) (node (lf 3391773) (lf 134148204068914) (lf 3391773) (lf 3391773))) (node (node (lf 116560313417877) (lf 954873085252239432) (lf 116560313417877) (lf 116560313417877)) (node (lf 12685058221) (lf 1125974681820905480) (lf 12685058221) (lf 12685058221)) (node (lf 860197) (lf 1071939182068547606) (lf 860197) (lf 860197)) (lf 3195219)) (node (node (lf 270365) (lf 7600770210677578252312) (lf 270365) (lf 270365)) (node (lf 113263121064130) (lf 891789696731217932) (lf 113263121064130) (lf 113263121064130)) (node (lf 16577880275) (lf 108856349327396) (lf 16577880275) (lf 16577880275)) (lf 878285499884830736)) (node (node (lf 61027123585067) (lf 9371846811632964010042) (lf 61027123585067) (lf 61027123585067)) (node (lf 936862535504150670) (lf 78068681310222) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 114852675792889672121417788) (lf 111057654333478) (lf 114852675792889672121417788) (lf 114852675792889672121417788)) (lf 1080953531236483100)))) (node (node (node (node (lf 1409359877) (lf 954852741804097566) (lf 1409359877) (lf 1409359877)) (node (lf 7583703057) (lf 78073983025166) (lf 7583703057) (lf 7583703057)) (node (lf 16174948557) (lf 1125977980355788814) (lf 16174948557) (lf 16174948557)) (node (lf 140204310388927) (lf 129749620244522) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 113810124972175) (lf 1135014320159031342) (lf 113810124972175) (lf 113810124972175)) (node (lf 8120639543) (lf 5534689829625983565832) (lf 8120639543) (lf 8120639543)) (node (lf 138003407855819) (lf 945837291111530516) (lf 138003407855819) (lf 138003407855819)) (node (lf 3260715) (lf 909835983359918150) (lf 3260715) (lf 3260715))) (node (node (lf 1253401) (lf 981897979403911246) (lf 1253401) (lf 1253401)) (node (lf 12819325087) (lf 1062924286098440200) (lf 12819325087) (lf 12819325087)) (node (lf 68727060930605) (lf 1107967979624628246) (lf 68727060930605) (lf 68727060930605)) (lf 3473761)) (node (node (lf 1324087980348203014) (lf 6420223629252828135454) (lf 1324087980348203014) (lf 1324087980348203014)) (node (lf 1486237360156401674) (lf 1071933684510441484) (lf 1486237360156401674) (lf 1486237360156401674)) (node (lf 69827109511223) (lf 115455700910116) (lf 69827109511223) (lf 69827109511223)) (lf 1080953530431176720))) (node (node (node (lf 2617434119) (lf 918826693899681832) (lf 2617434119) (lf 2617434119)) (node (lf 1378131176279400466) (lf 10805379108) (lf 1378131176279400466) (lf 1378131176279400466)) (node (lf 51132995625029) (lf 891790796243107854) (lf 51132995625029) (lf 51132995625029)) (node (lf 3260675) (lf 1108000964973576234) (lf 3260675) (lf 3260675))) (node (node (lf 114908697059465) (lf 918834390481076278) (lf 114908697059465) (lf 114908697059465)) (node (lf 16711622809) (lf 675614717875765256) (lf 16711622809) (lf 16711622809)) (node (lf 6376087631) (lf 9002956945263654748180) (lf 6376087631) (lf 6376087631)) (node (lf 3506491) (lf 1071967769371410506) (lf 3506491) (lf 3506491))) (node (node (lf 14698373279) (lf 1080981571400237142) (lf 14698373279) (lf 14698373279)) (node (lf 1564861) (lf 9224434961141814099976) (lf 1564861) (lf 1564861)) (node (lf 62129856700463) (lf 4563714084) (lf 62129856700463) (lf 62129856700463)) (lf 3252619)) (node (node (lf 101166882300040) (lf 9298086841542593069086) (lf 101166882300040) (lf 101166882300040)) (node (lf 130306155323595) (lf 8707773006888699510796) (lf 130306155323595) (lf 130306155323595)) (node (lf 66528306077785) (lf 1108019656671526948) (lf 66528306077785) (lf 66528306077785)) (lf 837759151089598488))) (node (node (node (lf 109962438312073) (lf 810742501865848876) (lf 109962438312073) (lf 109962438312073)) (node (lf 93091568025198314593222676) (lf 10805379140) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 47834326425623) (lf 1071934784022577166) (lf 47834326425623) (lf 47834326425623)) (node (lf 3457297) (lf 108858631045170) (lf 3457297) (lf 3457297))) (node (node (lf 29139004497941) (lf 963872585778118714) (lf 29139004497941) (lf 29139004497941)) (node (lf 4094124061) (lf 1107960283042971656) (lf 4094124061) (lf 4094124061)) (node (lf 729121) (lf 82470351699990) (lf 729121) (lf 729121)) (lf 3424585)) (node (node (lf 1302559) (lf 5829855753602429288464) (lf 1302559) (lf 1302559)) (node (lf 42336097181701) (lf 8707529812508821061644) (lf 42336097181701) (lf 42336097181701)) (node (lf 111225898279994892218925104) (lf 130849266024484) (lf 111225898279994892218925104) (lf 111225898279994892218925104)) (lf 3441021)) (node (node (lf 103365905588364) (lf 9298113870836938735660) (lf 103365905588364) (lf 103365905588364)) (node (lf 100949364644900102929465358) (lf 675618011847245838) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 140204713140411) (lf 111055641018406) (lf 140204713140411) (lf 140204713140411)) (lf 783715955829489692))) (node (node (node (lf 112711552868493) (lf 837765199141748782) (lf 112711552868493) (lf 112711552868493)) (node (lf 65424633258007) (lf 8707493781512778776584) (lf 65424633258007) (lf 65424633258007)) (node (lf 5973401685) (lf 81370840072212) (lf 5973401685) (lf 5973401685)) (node (lf 3359007) (lf 1108016358136594482) (lf 3359007) (lf 3359007))) (node (node (lf 47832447000599) (lf 1080973872671359048) (lf 47832447000599) (lf 47832447000599)) (node (lf 16980091053) (lf 909801896485928968) (lf 16980091053) (lf 16980091053)) (node (lf 958501) (lf 82466727870486) (lf 958501) (lf 958501)) (lf 3342675)) (node (node (lf 1319069) (lf 7600842268271616311320) (lf 1319069) (lf 1319069)) (node (lf 48933166964805) (lf 1062926485121433612) (lf 48933166964805) (lf 48933166964805)) (node (lf 68727597867061) (lf 129749620391972) (lf 68727597867061) (lf 68727597867061)) (lf 756694357259911184)) (node (node (lf 131403519221903) (lf 630578723279699976) (lf 131403519221903) (lf 131403519221903)) (node (lf 1712209) (lf 945833992576598030) (lf 1712209) (lf 1712209)) (node (lf 139105067180221) (lf 1071972167417741350) (lf 139105067180221) (lf 139105067180221)) (lf 1144021518205829148)))) (node (node (node (node (lf 2483134469) (lf 1080953531370700830) (lf 2483134469) (lf 2483134469)) (node (lf 16174686383) (lf 81366276644884) (lf 16174686383) (lf 16174686383)) (node (lf 16174948497) (lf 909805195020812302) (lf 16174948497) (lf 16174948497)) (node (lf 1153061708850118846) (lf 115454224400426) (lf 1153061708850118846) (lf 1153061708850118846))) (node (node (lf 113260302041231) (lf 900818892459933748) (lf 113260302041231) (lf 113260302041231)) (node (lf 3825541145) (lf 666607516205088776) (lf 3825541145) (lf 3825541145)) (node (lf 137453652033738) (lf 81370840186900) (lf 137453652033738) (lf 137453652033738)) (node (lf 3195187) (lf 945864780378947654) (lf 3195187) (lf 3195187))) (node (node (lf 84628054252200188107210760) (lf 1135020366734786638) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 17114325175) (lf 8707754990291166740488) (lf 17114325175) (lf 17114325175)) (node (lf 139104396091597) (lf 9224263832052555104278) (lf 139104396091597) (lf 139104396091597)) (lf 3244399)) (node (node (lf 22542605918217) (lf 7895963155152276619294) (lf 22542605918217) (lf 22542605918217)) (node (lf 1053962173263995074) (lf 1062926485121548300) (lf 1053962173263995074) (lf 1053962173263995074)) (node (lf 1684415537855774774) (lf 129749620686884) (lf 1684415537855774774) (lf 1684415537855774774)) (lf 1144003925214478352))) (node (node (node (lf 22541666230281) (lf 954870334661230632) (lf 22541666230281) (lf 22541666230281)) (node (lf 31339638579237) (lf 135247849357345) (lf 31339638579237) (lf 31339638579237)) (node (lf 64327135043605) (lf 1071934784022282254) (lf 64327135043605) (lf 64327135043605)) (node (lf 3350935) (lf 135247849914410) (lf 3350935) (lf 3350935))) (node (node (lf 114910844559501) (lf 963870386754863158) (lf 114910844559501) (lf 114910844559501)) (node (lf 67624059232299) (lf 9076473698983914684424) (lf 67624059232299) (lf 67624059232299)) (node (lf 8523604055) (lf 9003074038853966594068) (lf 8523604055) (lf 8523604055)) (node (lf 3408193) (lf 9076861044835752968266) (lf 3408193) (lf 3408193))) (node (node (lf 14631256220) (lf 1080983768276009050) (lf 14631256220) (lf 14631256220)) (node (lf 1548473) (lf 639588115316588556) (lf 1548473) (lf 1548473)) (node (lf 140203907735727) (lf 129749620146212) (lf 140203907735727) (lf 140203907735727)) (lf 3424633)) (node (node (lf 1342097980676988938) (lf 9297978760649094119464) (lf 1342097980676988938) (lf 1342097980676988938)) (node (lf 129756332400842) (lf 1098955282677825548) (lf 129756332400842) (lf 129756332400842)) (node (lf 136905775554745) (lf 111055640805414) (lf 136905775554745) (lf 136905775554745)) (lf 927831143637172248))) (node (node (node (lf 2885804043) (lf 918828892922937388) (lf 2885804043) (lf 2885804043)) (node (lf 134153036562613) (lf 115455700910113) (lf 134153036562613) (lf 134153036562613)) (node (lf 65426780905495) (lf 9224434964440348983310) (lf 65426780905495) (lf 65426780905495)) (node (lf 3277079) (lf 1062960569982206002) (lf 3277079) (lf 3277079))) (node (node (lf 46732801187861) (lf 1116994973108994106) (lf 46732801187861) (lf 46732801187861)) (node (lf 8389107765) (lf 891787497707978760) (lf 8389107765) (lf 8389107765)) (node (lf 1925283) (lf 1125982378402283542) (lf 1925283) (lf 1925283)) (lf 3244363)) (node (node (lf 10551960982613844549646) (lf 7600743184681767469072) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 11953868503918762827780) (lf 7748308127873434304524) (lf 11953868503918762827780) (lf 11953868503918762827780)) (node (lf 1153054011731837136) (lf 4563812388) (lf 1153054011731837136) (lf 1153054011731837136)) (lf 3359103)) (node (node (lf 129754989961356) (lf 7896107283534492270646) (lf 129754989961356) (lf 129754989961356)) (node (lf 114912858300559) (lf 7305586271203111387150) (lf 114912858300559) (lf 114912858300559)) (node (lf 9372081034555501134042) (lf 134148203773990) (lf 9372081034555501134042) (lf 9372081034555501134042)) (lf 837759151358033948))) (node (node (node (lf 112161729937549) (lf 927837191689322542) (lf 112161729937549) (lf 112161729937549)) (node (lf 93696104730989123407855638) (lf 639585916293333000) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 5973385289) (lf 1107966880112738324) (lf 5973385289) (lf 5973385289)) (node (lf 3490079) (lf 1126008766681628740) (lf 3490079) (lf 3490079))) (node (node (lf 30238650327047) (lf 1135017070347386952) (lf 30238650327047) (lf 30238650327047)) (node (lf 4228341815) (lf 74771354501128) (lf 4228341815) (lf 4228341815)) (node (lf 62129453998121) (lf 1071939182068580374) (lf 62129453998121) (lf 62129453998121)) (lf 3539285)) (node (node (lf 3020234789) (lf 9371657643955939688476) (lf 3020234789) (lf 3020234789)) (node (lf 57729259970569) (lf 1125976880844144652) (lf 57729259970569) (lf 57729259970569)) (node (lf 68727329169461) (lf 137447141310500) (lf 68727329169461) (lf 68727329169461)) (lf 878297594512916496)) (node (node (lf 130853696299150) (lf 74775448141832) (lf 130853696299150) (lf 130853696299150)) (node (lf 5436465169) (lf 1098956382188896270) (lf 5436465169) (lf 5436465169)) (node (lf 1153060609204256956) (lf 130849266532390) (lf 1153060609204256956) (lf 1153060609204256956)) (lf 878296495940796446))))) (node (node (node (node (node (lf 155653) (lf 837759151492251678) (lf 155653) (lf 155653)) (node (lf 3288719377) (lf 675616918576742412) (lf 3288719377) (lf 3288719377)) (node (lf 5436416017) (lf 891790796242862094) (lf 5436416017) (lf 5436416017)) (node (lf 115457138711704186634747966) (lf 1099009158747635750) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 43432789811215) (lf 963877534318641198) (lf 43432789811215) (lf 43432789811215)) (node (lf 135252682408119) (lf 7305550239107557474312) (lf 135252682408119) (lf 135252682408119)) (node (lf 8120901657) (lf 81370840088596) (lf 8120901657) (lf 8120901657)) (node (lf 3227943) (lf 129749620686916) (lf 3227943) (lf 3227943))) (node (node (lf 118208171548823) (lf 981896879892283468) (lf 118208171548823) (lf 118208171548823)) (node (lf 4228309023) (lf 1071931485487251464) (lf 4228309023) (lf 4228309023)) (node (lf 16846282987) (lf 945838390623223830) (lf 16846282987) (lf 16846282987)) (lf 3440987)) (node (node (lf 3557072901) (lf 9297978754052024352796) (lf 3557072901) (lf 3557072901)) (node (lf 13960290502) (lf 1062926485121449996) (lf 13960290502) (lf 13960290502)) (node (lf 1135043461982863572) (lf 1098987168514752548) (lf 1135043461982863572) (lf 1135043461982863572)) (lf 900827137522073616))) (node (node (node (lf 1006706695) (lf 774711505823563816) (lf 1006706695) (lf 1006706695)) (node (lf 16174686377) (lf 4563697697) (lf 16174686377) (lf 16174686377)) (node (lf 1522266157712302098) (lf 1107963581577904142) (lf 1522266157712302098) (lf 1522266157712302098)) (node (lf 2105599) (lf 135247849619498) (lf 2105599) (lf 2105599))) (node (node (lf 82209907356971112272592904) (lf 981883685752750132) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 12416639129) (lf 9076464691784659927048) (lf 12416639129) (lf 12416639129)) (node (lf 6241820749) (lf 1107966880113000468) (lf 6241820749) (lf 6241820749)) (node (lf 3375413) (lf 1098987168515031110) (lf 3375413) (lf 3375413))) (node (node (lf 720660063086346376) (lf 1080980469741125716) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 516145) (lf 9002920909869565952008) (lf 516145) (lf 516145)) (node (lf 1135039063399415980) (lf 1107967979624923158) (lf 1135039063399415980) (lf 1135039063399415980)) (lf 3408241)) (node (node (lf 57727112224777) (lf 7600869293167915466782) (lf 57727112224777) (lf 57727112224777)) (node (lf 42336231399437) (lf 1062926485121695756) (lf 42336231399437) (lf 42336231399437)) (node (lf 1144050661371822294) (lf 1071986461069115428) (lf 1144050661371822294) (lf 1144050661371822294)) (lf 756694357796782104))) (node (node (node (lf 92919001391241) (lf 1080956280485314600) (lf 92919001391241) (lf 92919001391241)) (node (lf 29140480991253) (lf 130849265991713) (lf 29140480991253) (lf 29140480991253)) (node (lf 14295908500) (lf 8781541969884674048014) (lf 14295908500) (lf 14295908500)) (node (lf 3178761) (lf 108856349327410) (lf 3178761) (lf 3178761))) (node (node (lf 7674638256168252833928) (lf 1116992774085738550) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 11585104751533025091626) (lf 891787497707962376) (lf 11585104751533025091626) (lf 11585104751533025091626)) (node (lf 778333) (lf 82465922514966) (lf 778333) (lf 778333)) (node (lf 3547567) (lf 1108000964973756498) (lf 3547567) (lf 3547567))) (node (node (lf 10478164998020239958036) (lf 1117024659922944112) (lf 10478164998020239958036) (lf 10478164998020239958036)) (node (lf 2105521) (lf 9076437672385918910476) (lf 2105521) (lf 2105521)) (node (lf 1080995317913600174) (lf 3355787300) (lf 1080995317913600174) (lf 1080995317913600174)) (lf 3187075)) (node (node (lf 33538124898341) (lf 9371900844932887904296) (lf 33538124898341) (lf 33538124898341)) (node (lf 44535523139655) (lf 9224434963340837355532) (lf 44535523139655) (lf 44535523139655)) (node (lf 2056315) (lf 115454224252966) (lf 2056315) (lf 2056315)) (lf 1116982327987077144))) (node (node (node (lf 24740152582155) (lf 981879287706239020) (lf 24740152582155) (lf 24740152582155)) (node (lf 31339772698647) (lf 630578717172793352) (lf 31339772698647) (lf 31339772698647)) (node (lf 135804116164759) (lf 9076473705580984451092) (lf 135804116164759) (lf 135804116164759)) (node (lf 3490073) (lf 1108000964973576242) (lf 3490073) (lf 3490073))) (node (node (lf 98966516727957) (lf 927851485340483656) (lf 98966516727957) (lf 98966516727957)) (node (lf 12685107373) (lf 1071931485487153160) (lf 12685107373) (lf 12685107373)) (node (lf 893033) (lf 945838390623125526) (lf 893033) (lf 893033)) (lf 3457357)) (node (node (lf 855771900802154638) (lf 7822320286348798918672) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 1468220762355195910) (lf 76968632811532) (lf 1468220762355195910) (lf 1468220762355195910)) (node (lf 16846332147) (lf 129749620244516) (lf 16846332147) (lf 16846332147)) (lf 3506559)) (node (node (lf 61026184060967) (lf 9372080996614564446262) (lf 61026184060967) (lf 61026184060967)) (node (lf 131405532717199) (lf 9076473702282449567758) (lf 131405532717199) (lf 131405532717199)) (node (lf 114852675792889672658419804) (lf 1071965570347876390) (lf 114852675792889672658419804) (lf 114852675792889672658419804)) (lf 954852741669879836)))) (node (node (node (node (lf 1161938600137375748) (lf 918823944785068062) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 7583703085) (lf 891789696731193356) (lf 7583703085) (lf 7583703085)) (node (lf 16174948559) (lf 1071934784022036494) (lf 16174948559) (lf 16174948559)) (node (lf 140204578889967) (lf 108856349179946) (lf 140204578889967) (lf 140204578889967))) (node (node (lf 81605370723237347941498886) (lf 1080971124630487086) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 3825655861) (lf 8781289765007005958152) (lf 3825655861) (lf 3825655861)) (node (lf 67626072694859) (lf 1125981278890672148) (lf 67626072694859) (lf 67626072694859)) (node (lf 3522857) (lf 1071986461069115460) (lf 3522857) (lf 3522857))) (node (node (lf 117658348617879) (lf 1144026466477916236) (lf 117658348617879) (lf 117658348617879)) (node (lf 8523341855) (lf 891787497708224520) (lf 8523341855) (lf 8523341855)) (node (lf 7584194637) (lf 1098960780235522070) (lf 7584194637) (lf 7584194637)) (lf 3375457)) (node (node (lf 10846928735012546469894) (lf 9298086840443081441308) (lf 10846928735012546469894) (lf 10846928735012546469894)) (node (lf 50033081294923) (lf 891789696731267084) (lf 50033081294923) (lf 50033081294923)) (node (lf 1135043461982617780) (lf 1062960569982205988) (lf 1135043461982617780) (lf 1135043461982617780)) (lf 954852740864573456))) (node (node (node (lf 1543626759) (lf 819747502097350696) (lf 1543626759) (lf 1543626759)) (node (lf 32439150206995) (lf 108856349065249) (lf 32439150206995) (lf 32439150206995)) (node (lf 1089990970819895490) (lf 1062927584633176078) (lf 1089990970819895490) (lf 1089990970819895490)) (node (lf 3195139) (lf 1062960569982205994) (lf 3195139) (lf 3195139))) (node (node (lf 79724190736521) (lf 1144013272338382900) (lf 79724190736521) (lf 79724190736521)) (node (lf 16711622837) (lf 675614715459846152) (lf 16711622837) (lf 16711622837)) (node (lf 6241755165) (lf 7748542319452104507412) (lf 6241755165) (lf 6241755165)) (node (lf 3424567) (lf 9076870049835984470086) (lf 3424567) (lf 3424567))) (node (node (lf 12550660253) (lf 1144030864524427348) (lf 12550660253) (lf 12550660253)) (node (lf 1056829) (lf 1098953083654569992) (lf 1056829) (lf 1056829)) (node (lf 1957999) (lf 9076897045045469675542) (lf 1957999) (lf 1957999)) (lf 3506545)) (node (node (lf 12349472937) (lf 9297978755151535980574) (lf 12349472937) (lf 12349472937)) (node (lf 59928551661581) (lf 8707754992490189996044) (lf 59928551661581) (lf 59928551661581)) (node (lf 1144050111280234678) (lf 1099009158747635748) (lf 1144050111280234678) (lf 1144050111280234678)) (lf 878297595049787416))) (node (node (node (lf 92369178460297) (lf 1135014319756378152) (lf 92369178460297) (lf 92369178460297)) (node (lf 93089501971846011145191444) (lf 4563746849) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 48934106587207) (lf 8707773007988211138574) (lf 48934106587207) (lf 48934106587207)) (node (lf 3375377) (lf 130849266237490) (lf 3375377) (lf 3375377))) (node (node (lf 5570224147) (lf 918836589504331834) (lf 5570224147) (lf 5570224147)) (node (lf 1548349) (lf 1062924286098178056) (lf 1548349) (lf 1548349)) (node (lf 778273) (lf 891795194289356822) (lf 778273) (lf 778273)) (node (lf 3260743) (lf 1099009158747635816) (lf 3260743) (lf 3260743))) (node (node (lf 12684861589) (lf 1135043456478969976) (lf 12684861589) (lf 12684861589)) (node (lf 1728707) (lf 666609714020384780) (lf 1728707) (lf 1728707)) (node (lf 111225898279995991999184976) (lf 115454224187428) (lf 111225898279995991999184976) (lf 111225898279995991999184976)) (lf 3375485)) (node (node (lf 59926403915789) (lf 9297969755648862617644) (lf 59926403915789) (lf 59926403915789)) (node (lf 61028197556239) (lf 7305577264003856629774) (lf 61028197556239) (lf 61028197556239)) (node (lf 1702428837122097210) (lf 134148203626534) (lf 1702428837122097210) (lf 1702428837122097210)) (lf 878288799225069596))) (node (node (node (lf 42334217805837) (lf 1144008874291871788) (lf 42334217805837) (lf 42334217805837)) (node (lf 65425170161715) (lf 7305541231908302716936) (lf 65425170161715) (lf 65425170161715)) (node (lf 135254360342678) (lf 891794094777729044) (lf 135254360342678) (lf 135254360342678)) (node (lf 3473693) (lf 135247849914418) (lf 3473693) (lf 3473693))) (node (node (lf 1237015) (lf 963880282359513160) (lf 1237015) (lf 1237015)) (node (lf 12685058205) (lf 74770146476040) (lf 12685058205) (lf 12685058205)) (node (lf 892997) (lf 1098960780235423766) (lf 892997) (lf 892997)) (lf 3227987)) (node (node (lf 270361) (lf 6715371531134182948888) (lf 270361) (lf 270361)) (node (lf 117661167575234) (lf 909804095509135372) (lf 117661167575234) (lf 117661167575234)) (node (lf 16846315731) (lf 111055641018404) (lf 16846315731) (lf 16846315731)) (lf 734172510832263184)) (node (node (lf 61026049810447) (lf 8855355999663247949896) (lf 61026049810447) (lf 61026049810447)) (node (lf 1071971074416656526) (lf 78069889269774) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 114852675792886373586534460) (lf 1062960569982205990) (lf 114852675792886373586534460) (lf 114852675792886373586534460)) (lf 1116982328255512604)))) (node (node (node (node (lf 2483101701) (lf 954870333990141982) (lf 2483101701) (lf 2483101701)) (node (lf 11879702701) (lf 1071934784021995534) (lf 11879702701) (lf 11879702701)) (node (lf 14027432081) (lf 78068681359374) (lf 14027432081) (lf 14027432081)) (node (lf 1153061709118619886) (lf 130849266090026) (lf 1153061709118619886) (lf 1153061709118619886))) (node (node (lf 113811198713999) (lf 1144009973803499566) (lf 113811198713999) (lf 113811198713999)) (node (lf 3825639465) (lf 666607514057605128) (lf 3825639465) (lf 3825639465)) (node (lf 14698569931) (lf 1098959680723828756) (lf 14698569931) (lf 14698569931)) (node (lf 3309867) (lf 8707773038774536716358) (lf 3309867) (lf 3309867))) (node (node (lf 13745439023113) (lf 1080977171206242382) (lf 13745439023113) (lf 13745439023113)) (node (lf 17114325179) (lf 1071931485487398920) (lf 17114325179) (lf 17114325179)) (node (lf 62129722466349) (lf 7748524306153106620438) (lf 62129722466349) (lf 62129722466349)) (lf 3490145)) (node (node (lf 1384489) (lf 6715371534432717832222) (lf 1384489) (lf 1384489)) (node (lf 1486237360290619402) (lf 1098955282677317644) (lf 1486237360290619402) (lf 1486237360290619402)) (node (lf 66528440148023) (lf 1071972167417741348) (lf 66528440148023) (lf 66528440148023)) (lf 1080971122617221136))) (node (node (node (lf 4764917767) (lf 927833893154439208) (lf 4764917767) (lf 4764917767)) (node (lf 1378133375302656018) (lf 17247830052) (lf 1378133375302656018) (lf 1378133375302656018)) (node (lf 64327135158341) (lf 909805195021025294) (lf 64327135158341) (lf 64327135158341)) (node (lf 3293443) (lf 129749620686890) (lf 3293443) (lf 3293443))) (node (node (lf 114910844559503) (lf 927841589735833654) (lf 114910844559503) (lf 114910844559503)) (node (lf 9150418326558640242840) (lf 8707538817509052563464) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 8523604059) (lf 9076743921558627172372) (lf 8523604059) (lf 8523604059)) (node (lf 3522875) (lf 1107996566927245386) (lf 3522875) (lf 3522875))) (node (node (lf 12483543196) (lf 1117010366271782998) (lf 12483543196) (lf 12483543196)) (node (lf 1564857) (lf 9003083039456151584776) (lf 1564857) (lf 1564857)) (node (lf 69826438094895) (lf 111055640772644) (lf 69826438094895) (lf 69826438094895)) (lf 3277175)) (node (node (lf 101166882300040) (lf 9298113863140357341214) (lf 101166882300040) (lf 101166882300040)) (node (lf 114912724082829) (lf 8707809035685718540300) (lf 114912724082829) (lf 114912724082829)) (node (lf 113643749955258445950812216) (lf 3355787302) (lf 113643749955258445950812216) (lf 113643749955258445950812216)) (lf 878304192119652376))) (node (node (node (lf 1006739467) (lf 819749701120606252) (lf 1006739467) (lf 1006739467)) (node (lf 134702591025301) (lf 17247830084) (lf 134702591025301) (lf 134702591025301)) (node (lf 65426781003799) (lf 1098956382189453326) (lf 65426781003799) (lf 65426781003799)) (node (lf 3490065) (lf 1062958370958917682) (lf 3490065) (lf 3490065))) (node (node (lf 46731190542357) (lf 981886984287633466) (lf 46731190542357) (lf 46731190542357)) (node (lf 8389107771) (lf 1125974681820889096) (lf 8389107771) (lf 8389107771)) (node (lf 663585) (lf 1062931982679572502) (lf 663585) (lf 663585)) (lf 3457353)) (node (node (lf 10551816850933027094542) (lf 6346364587667236257808) (lf 10551816850933027094542) (lf 10551816850933027094542)) (node (lf 5704851525) (lf 8781316788803793485836) (lf 5704851525) (lf 5704851525)) (node (lf 132507192107217) (lf 134148203560996) (lf 132507192107217) (lf 132507192107217)) (lf 3473789)) (node (node (lf 129754989985965) (lf 9298276000423524368428) (lf 129754989985965) (lf 129754989985965)) (node (lf 100949364644900102929432590) (lf 675618011981463566) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 139105067032763) (lf 115454224400422) (lf 139105067032763) (lf 139105067032763)) (lf 878297595318222876))) (node (node (node (lf 112711552966797) (lf 900815593925050414) (lf 112711552966797) (lf 112711552966797)) (node (lf 34638307581975) (lf 8781280757807751200776) (lf 34638307581975) (lf 34638307581975)) (node (lf 5973401673) (lf 1062930883167944724) (lf 5973401673) (lf 5973401673)) (node (lf 3408159) (lf 1108019656671526962) (lf 3408159) (lf 3408159))) (node (node (lf 30238650327059) (lf 1080973874818842696) (lf 30238650327059) (lf 30238650327059)) (node (lf 16980091037) (lf 74773770354696) (lf 16980091037) (lf 16980091037)) (node (lf 565285) (lf 891795194289405974) (lf 565285) (lf 565285)) (lf 3391829)) (node (node (lf 1319065) (lf 6715326497336932417564) (lf 1319065) (lf 1319065)) (node (lf 57729259987013) (lf 1071933684510392332) (lf 57729259987013) (lf 57729259987013)) (node (lf 8121131061) (lf 130849266237476) (lf 8121131061) (lf 8121131061)) (lf 878294295977984016)) (node (node (lf 131404458745999) (lf 74769206878216) (lf 131404458745999) (lf 131404458745999)) (node (lf 5436465229) (lf 78072305188878) (lf 5436465229) (lf 5436465229)) (node (lf 1153060609606975724) (lf 1098993765584617510) (lf 1153060609606975724) (lf 1153060609606975724)) (lf 756694358199435294)))) (node (node (node (node (lf 4630618117) (lf 1116982328389730334) (lf 4630618117) (lf 4630618117)) (node (lf 11879686313) (lf 82470351675414) (lf 11879686313) (lf 11879686313)) (node (lf 8855378520966094717072) (lf 78072305238030) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 1056895) (lf 6979878954) (lf 1056895) (lf 1056895))) (node (node (lf 113261375783055) (lf 918833290969448500) (lf 113261375783055) (lf 113261375783055)) (node (lf 8120639529) (lf 7305577260705321746440) (lf 8120639529) (lf 8120639529)) (node (lf 6241869909) (lf 1062930883168059412) (lf 6241869909) (lf 6241869909)) (node (lf 3227955) (lf 8707809067571555745862) (lf 3227955) (lf 3227955))) (node (node (lf 84628054252200188107194376) (lf 1135020368882270286) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 12819226783) (lf 8781541966586139164680) (lf 12819226783) (lf 12819226783)) (node (lf 139104396091565) (lf 9076707893861119770646) (lf 139104396091565) (lf 139104396091565)) (lf 3285391)) (node (node (lf 57727112241189) (lf 6641611579735509680158) (lf 57727112241189) (lf 57727112241189)) (node (lf 1053962173398212802) (lf 1071933684510507020) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 140204444672215) (lf 130849266532388) (lf 140204444672215) (lf 140204444672215)) (lf 734172511369134104))) (node (node (node (lf 40133852274697) (lf 963862690173468712) (lf 40133852274697) (lf 40133852274697)) (node (lf 31339638579221) (lf 135248588226596) (lf 31339638579221) (lf 31339638579221)) (node (lf 102762974726248130400632852) (lf 1107963581578117134) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 3449251) (lf 1071986461069115434) (lf 3449251) (lf 3449251))) (node (node (lf 114910844559497) (lf 963877534855512118) (lf 114910844559497) (lf 114910844559497)) (node (lf 34638576115755) (lf 74769341120520) (lf 34638576115755) (lf 34638576115755)) (node (lf 6376054815) (lf 9076861015148939018260) (lf 6376054815) (lf 6376054815)) (node (lf 3440961) (lf 9076870052035007725642) (lf 3440961) (lf 3440961))) (node (node (lf 14631256222) (lf 1080983770423492698) (lf 14631256222) (lf 14631256222)) (node (lf 1548465) (lf 639588115450806284) (lf 1548465) (lf 1548465)) (node (lf 132507191861423) (lf 130849265991716) (lf 132507191861423) (lf 132507191861423)) (lf 3449251)) (node (node (lf 1342104577746755594) (lf 9150485872852442087464) (lf 1342104577746755594) (lf 1342104577746755594)) (node (lf 114362968260748) (lf 1107962482066784268) (lf 114362968260748) (lf 114362968260748)) (node (lf 140754200477940) (lf 115454224187430) (lf 140754200477940) (lf 140754200477940)) (lf 954852741401444376))) (node (node (node (lf 5033287691) (lf 918841537910636588) (lf 5033287691) (lf 5033287691)) (node (lf 134152768102548) (lf 135247849914401) (lf 134152768102548) (lf 134152768102548)) (node (lf 103367511432038939215151126) (lf 9003083042754686468110) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3375385) (lf 1071967769371164722) (lf 3375385) (lf 3375385))) (node (node (lf 99516339658901) (lf 1135009371618508858) (lf 99516339658901) (lf 99516339658901)) (node (lf 4094009373) (lf 909801896485896200) (lf 4094009373) (lf 4094009373)) (node (lf 1990851) (lf 82466727837718) (lf 1990851) (lf 1990851)) (lf 3293515)) (node (node (lf 86441664369572614550765582) (lf 6198817656675055681552) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 1630279) (lf 8707538819708075819020) (lf 1630279) (lf 1630279)) (node (lf 1153054011731837104) (lf 108856349179940) (lf 1153054011731837104) (lf 1153054011731837104)) (lf 3383707)) (node (node (lf 1433647) (lf 9298059833138968330294) (lf 1433647) (lf 1433647)) (node (lf 131405666967751) (lf 7453160223793056235534) (lf 131405666967751) (lf 131405666967751)) (node (lf 9372081034555501134010) (lf 135247849619494) (lf 9372081034555501134010) (lf 9372081034555501134010)) (lf 900809546141335580))) (node (node (node (lf 112161730035853) (lf 927848737299611694) (lf 112161730035853) (lf 112161730035853)) (node (lf 93696104730989123407757334) (lf 639585916427550728) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 8120901717) (lf 1125981278890655764) (lf 8120901717) (lf 8120901717)) (node (lf 3522847) (lf 945866977925742660) (lf 3522847) (lf 3522847))) (node (node (lf 47832447049751) (lf 1144024267454660680) (lf 47832447049751) (lf 47832447049751)) (node (lf 4228341807) (lf 891787497708077064) (lf 4228341807) (lf 4228341807)) (node (lf 66527500509225) (lf 1107967979624415254) (lf 66527500509225) (lf 66527500509225)) (lf 3359063)) (node (node (lf 3557105701) (lf 6862963500321660567580) (lf 3557105701) (lf 3557105701)) (node (lf 99135164195684672269221896) (lf 76969169698828) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 139104933028053) (lf 909835981346619428) (lf 139104933028053) (lf 139104933028053)) (lf 810737552788455440)) (node (node (lf 130854635823246) (lf 891787501667663880) (lf 130854635823246) (lf 130854635823246)) (node (lf 5436448841) (lf 1107963581577854990) (lf 5436448841) (lf 5436448841)) (node (lf 2089087) (lf 135247849914406) (lf 2089087) (lf 2089087)) (lf 783715955963707422))))) (node (node (node (node (node (lf 90119) (lf 878304192522305566) (lf 90119) (lf 90119)) (node (lf 7583703087) (lf 76968230133772) (lf 7583703087) (lf 7583703087)) (node (lf 7583965201) (lf 909805195020779534) (lf 7583965201) (lf 7583965201)) (node (lf 115457138711704186634616894) (lf 1108016358136594470) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 43433863553039) (lf 981880387217866798) (lf 43433863553039) (lf 43433863553039)) (node (lf 135252279746710) (lf 7453124191697502322696) (lf 135252279746710) (lf 135252279746710)) (node (lf 1794139) (lf 1071938082556919828) (lf 1794139) (lf 1794139)) (node (lf 3260711) (lf 130849266532420) (lf 3260711) (lf 3260711))) (node (node (lf 118209782161559) (lf 1080976071694614604) (lf 118209782161559) (lf 118209782161559)) (node (lf 8523341879) (lf 1098953083654127624) (lf 8523341879) (lf 8523341879)) (node (lf 16040943819) (lf 82470351814678) (lf 16040943819) (lf 16040943819)) (lf 3490139)) (node (node (lf 10773132750418941878276) (lf 9297996768450533867548) (lf 10773132750418941878276) (lf 10773132750418941878276)) (node (lf 13490503816) (lf 1071933684510408716) (lf 13490503816) (lf 13490503816)) (node (lf 1135043461982863540) (lf 1107994367903711268) (lf 1135043461982863540) (lf 1135043461982863540)) (lf 918823943845543952))) (node (node (node (lf 1543577607) (lf 783718705078321192) (lf 1543577607) (lf 1543577607)) (node (lf 16174686353) (lf 10805084196) (lf 16174686353) (lf 16174686353)) (node (lf 1522266157846519826) (lf 891790796242960398) (lf 1522266157846519826) (lf 1522266157846519826)) (node (lf 2105597) (lf 1062958370958917674) (lf 2105597) (lf 2105597))) (node (node (lf 82209907429036952849072140) (lf 1080962877555081268) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 16711622839) (lf 675614713312362504) (lf 16711622839) (lf 16711622839)) (node (lf 8389369941) (lf 1125981278890917908) (lf 8389369941) (lf 8389369941)) (node (lf 3391797) (lf 1107994367903989830) (lf 3391797) (lf 3391797))) (node (node (lf 828750302635278484) (lf 1080980471888609364) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 516129) (lf 945830695518486536) (lf 516129) (lf 516129)) (node (lf 1080994218401956012) (lf 9003083047152732979222) (lf 1080994218401956012) (lf 1080994218401956012)) (lf 3441009)) (node (node (lf 89464347826477860678582308) (lf 7896017198347805163550) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 59928551710733) (lf 1071933684510654476) (lf 59928551710733) (lf 59928551710733)) (node (lf 1144050661371822262) (lf 1099008059235991588) (lf 1144050661371822262) (lf 1144050661371822262)) (lf 774708756306296856))) (node (node (node (lf 110511187435657) (lf 1080971124227833896) (lf 110511187435657) (lf 110511187435657)) (node (lf 64324987412517) (lf 10804936746) (lf 64324987412517) (lf 64324987412517)) (node (lf 134154714497172) (lf 9002902898769591320590) (lf 134154714497172) (lf 134154714497172)) (node (lf 3211535) (lf 111055641018418) (lf 3211535) (lf 3211535))) (node (node (lf 3422724115) (lf 1135007172595253302) (lf 3422724115) (lf 3422724115)) (node (lf 16845873339) (lf 909801896485879816) (lf 16845873339) (lf 16845873339)) (node (lf 778329) (lf 82466190950422) (lf 778329) (lf 778329)) (node (lf 3342661) (lf 1071986461069115496) (lf 3342661) (lf 3342661))) (node (node (lf 10478164998020239958028) (lf 1135039058432458864) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 9445588753034933305504) (lf 666609713080860684) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 1144045712696787118) (lf 4563746852) (lf 1144045712696787118) (lf 1144045712696787118)) (lf 3219847)) (node (node (lf 24741897609229) (lf 9372062974519473537064) (lf 24741897609229) (lf 24741897609229)) (node (lf 61028197556295) (lf 9076870017950147264524) (lf 61028197556295) (lf 61028197556295)) (node (lf 69827377979451) (lf 6979731494) (lf 69827377979451) (lf 69827377979451)) (lf 1134996726496591896))) (node (node (node (lf 24740957921293) (lf 1080958479508570156) (lf 24740957921293) (lf 24740957921293)) (node (lf 65424767508519) (lf 630578717441228808) (lf 65424767508519) (lf 65424767508519)) (node (lf 135804116066455) (lf 81366410887188) (lf 135804116066455) (lf 135804116066455)) (node (lf 3522841) (lf 129749620686898) (lf 3522841) (lf 3522841))) (node (node (lf 116558702772373) (lf 927851487487967304) (lf 116558702772373) (lf 116558702772373)) (node (lf 12685107357) (lf 1098953083654029320) (lf 12685107357) (lf 12685107357)) (node (lf 958569) (lf 82470351716374) (lf 958569) (lf 958569)) (lf 3359055)) (node (node (lf 1318945) (lf 6198817661073102192664) (lf 1318945) (lf 1318945)) (node (lf 1468220762757849094) (lf 76969169682444) (lf 1468220762757849094) (lf 1468220762757849094)) (node (lf 16443662547) (lf 130849266090020) (lf 16443662547) (lf 16443662547)) (lf 3539327)) (node (node (lf 25841409253391) (lf 7600959380553625829434) (lf 25841409253391) (lf 25841409253391)) (node (lf 131405532684431) (lf 78067876003854) (lf 131405532684431) (lf 131405532684431)) (node (lf 114852675792889672658419772) (lf 1107994367903711270) (lf 114852675792889672658419772) (lf 114852675792889672658419772)) (lf 963859940924637212)))) (node (node (node (node (lf 1589410) (lf 918841536971112478) (lf 1589410) (lf 1589410)) (node (lf 3288670225) (lf 1062926485121409036) (lf 3288670225) (lf 3288670225)) (node (lf 14027448465) (lf 1098956382188912654) (lf 14027448465) (lf 14027448465)) (node (lf 140204578889919) (lf 111055640870954) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 81605370723245044522893318) (lf 1116988376039227438) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 3825655849) (lf 9002650693891923230728) (lf 3825655849) (lf 3825655849)) (node (lf 12765696389844770185298) (lf 81367216242708) (lf 12765696389844770185298) (lf 12765696389844770185298)) (node (lf 3195179) (lf 1099008059235991620) (lf 3195179) (lf 3195179))) (node (node (lf 117659959230615) (lf 954876381639639118) (lf 117659959230615) (lf 117659959230615)) (node (lf 12819325111) (lf 909801896486141960) (lf 12819325111) (lf 12819325111)) (node (lf 7584194605) (lf 1107967979624480790) (lf 7584194605) (lf 7584194605)) (lf 3408225)) (node (node (lf 1324083581899038726) (lf 9298113862040845713436) (lf 1324083581899038726) (lf 1324083581899038726)) (node (lf 43435877294091) (lf 909804095509184524) (lf 43435877294091) (lf 43435877294091)) (node (lf 2023543) (lf 1071967769371164708) (lf 2023543) (lf 2023543)) (lf 963859940119330832))) (node (node (node (lf 2617368583) (lf 837761900606865448) (lf 2617368583) (lf 2617368583)) (node (lf 32439284424723) (lf 115454224138273) (lf 32439284424723) (lf 32439284424723)) (node (lf 1089990970954113218) (lf 1071934784022134798) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 3219847) (lf 1071967769371164714) (lf 3219847) (lf 3219847))) (node (node (lf 97316511015053) (lf 837769597188259894) (lf 97316511015053) (lf 97316511015053)) (node (lf 12416524441) (lf 7305586267904576503816) (lf 12416524441) (lf 12416524441)) (node (lf 8389369885) (lf 8781559987581718446100) (lf 8389369885) (lf 8389369885)) (node (lf 3359035) (lf 9224480031222948347974) (lf 3359035) (lf 3359035))) (node (node (lf 14698143901) (lf 981902377450422358) (lf 14698143901) (lf 14698143901)) (node (lf 401441) (lf 1107960283043528712) (lf 401441) (lf 401441)) (node (lf 69826572574799) (lf 2818883620) (lf 69826572574799) (lf 69826572574799)) (lf 3539313)) (node (node (lf 11812544648) (lf 7896107270340352737310) (lf 11812544648) (lf 11812544648)) (node (lf 100344827939109294114947084) (lf 8781541968785162420236) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 2039929) (lf 1108016358136594468) (lf 2039929) (lf 2039929)) (lf 810737553325326360))) (node (node (node (lf 109961364504713) (lf 1144006675268616232) (lf 109961364504713) (lf 109961364504713)) (node (lf 93091568025198314593337380) (lf 6979665953) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 48934106587159) (lf 8781559984283183562766) (lf 48934106587159) (lf 48934106587159)) (node (lf 3408145) (lf 135247849619506) (lf 3408145) (lf 3408145))) (node (node (lf 5570453523) (lf 927843788759089210) (lf 5570453523) (lf 5570453523)) (node (lf 4094124085) (lf 1071931485487136776) (lf 4094124085) (lf 4094124085)) (node (lf 761889) (lf 909809593067274262) (lf 761889) (lf 761889)) (node (lf 3293511) (lf 1108016358136594536) (lf 3293511) (lf 3293511))) (node (node (lf 12684861581) (lf 1144050655733727352) (lf 12684861581) (lf 12684861581)) (node (lf 46734412161093) (lf 666609715228344332) (lf 46734412161093) (lf 46734412161093)) (node (lf 111225898279995991998988336) (lf 6979665956) (lf 111225898279995991998988336) (lf 111225898279995991998988336)) (lf 3391869)) (node (node (lf 130304007577741) (lf 7527172396562072010796) (lf 130304007577741) (lf 130304007577741)) (node (lf 61028197523471) (lf 8781316789903305113614) (lf 61028197523471) (lf 61028197523471)) (node (lf 1702429936633724986) (lf 135247849472038) (lf 1702429936633724986) (lf 1702429936633724986)) (lf 756694358065217564))) (node (node (node (lf 95118293082253) (lf 810743601377476654) (lf 95118293082253) (lf 95118293082253)) (node (lf 30239992635415) (lf 7453115184498247565320) (lf 30239992635415) (lf 30239992635415)) (node (lf 135254360244374) (lf 909808493555646484) (lf 135254360244374) (lf 135254360244374)) (node (lf 3490077) (lf 1099008059235991602) (lf 3490077) (lf 3490077))) (node (node (lf 30238650343447) (lf 963880284506996808) (lf 30238650343447) (lf 30238650343447)) (node (lf 16980091061) (lf 74771354435592) (lf 16980091061) (lf 16980091061)) (node (lf 892965) (lf 1107967979624382486) (lf 892965) (lf 892965)) (lf 3277139)) (node (node (lf 270353) (lf 7822176175558769311768) (lf 270353) (lf 270353)) (node (lf 117661570228418) (lf 945832893064970252) (lf 117661570228418) (lf 117661570228418)) (node (lf 2007157) (lf 115454224400420) (lf 2007157) (lf 2007157)) (lf 734173610343907344)) (node (node (lf 61026049777679) (lf 9298077857433082495048) (lf 61026049777679) (lf 61026049777679)) (node (lf 1071971074416623758) (lf 891790796242845710) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 139105067245805) (lf 1071967769371164710) (lf 139105067245805) (lf 139105067245805)) (lf 1134996726765027356)))) (node (node (node (node (lf 4630585349) (lf 963859941058854942) (lf 4630585349) (lf 4630585349)) (node (lf 11879702697) (lf 1071934785297694734) (lf 11879702697) (lf 11879702697)) (node (lf 16174948553) (lf 78069889318926) (lf 16174948553) (lf 16174948553)) (node (lf 1153061709118619838) (lf 134148203626538) (lf 1153061709118619838) (lf 1153061709118619838))) (node (node (lf 113811198828687) (lf 819754099167117364) (lf 113811198828687) (lf 113811198828687)) (node (lf 3825639449) (lf 666607514191822856) (lf 3825639449) (lf 3825639449)) (node (lf 16846119123) (lf 81368424267796) (lf 16846119123) (lf 16846119123)) (node (lf 3326251) (lf 9002920943954426413126) (lf 3326251) (lf 3326251))) (node (node (lf 84626873552489231146975240) (lf 1080977173353726030) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 12819292335) (lf 1125974681821151240) (lf 12819292335) (lf 12819292335)) (node (lf 7315497005) (lf 891795196571336726) (lf 7315497005) (lf 7315497005)) (lf 3514795)) (node (node (lf 26940786663461) (lf 7379454321087469649950) (lf 26940786663461) (lf 26940786663461)) (node (lf 120410416455883) (lf 1107962482066276364) (lf 120410416455883) (lf 120410416455883)) (node (lf 69826975031351) (lf 1098993765584617508) (lf 69826975031351) (lf 69826975031351)) (lf 1116982327450206224))) (node (node (node (lf 4765048839) (lf 927848736896958504) (lf 4765048839) (lf 4765048839)) (node (lf 1378133375436873746) (lf 129749620129825) (lf 1378133375436873746) (lf 1378133375436873746)) (node (lf 46734814781461) (lf 78072305451022) (lf 46734814781461) (lf 46734814781461)) (node (lf 3318163) (lf 130849266532394) (lf 3318163) (lf 3318163))) (node (node (lf 97316510998665) (lf 927848737836482614) (lf 97316510998665) (lf 97316510998665)) (node (lf 1531963) (lf 8781325793804024987656) (lf 1531963) (lf 1531963)) (node (lf 6376087583) (lf 1098959680724336660) (lf 6376087583) (lf 6376087583)) (node (lf 3350935) (lf 8781713139655863271498) (lf 3350935) (lf 3350935))) (node (node (lf 14631026844) (lf 1135024764781297750) (lf 14631026844) (lf 14631026844)) (node (lf 1564849) (lf 9076870015751124008968) (lf 1564849) (lf 1564849)) (node (lf 1648379043718479918) (lf 115454224154660) (lf 1648379043718479918) (lf 1648379043718479918)) (lf 3375481)) (node (node (lf 32438747504683) (lf 9372080983420424912926) (lf 32438747504683) (lf 32438747504683)) (node (lf 130305886871693) (lf 1062926485121990668) (lf 130305886871693) (lf 130305886871693)) (node (lf 113643749955258445145505848) (lf 4563746854) (lf 113643749955258445145505848) (lf 113643749955258445145505848)) (lf 900809545872900120))) (node (node (node (lf 2885787659) (lf 837764099630121004) (lf 2885787659) (lf 2885787659)) (node (lf 134702859460757) (lf 135247849619489) (lf 134702859460757) (lf 134702859460757)) (node (lf 65427317907527) (lf 1107963581578412046) (lf 65427317907527) (lf 65427317907527)) (node (lf 3522833) (lf 1071965570347876402) (lf 3522833) (lf 3522833))) (node (node (lf 29138736029701) (lf 1080966176089964602) (lf 29138736029701) (lf 29138736029701)) (node (lf 4094074925) (lf 74770146443272) (lf 4094074925) (lf 4094074925)) (node (lf 106390194915959185433296928) (lf 1071939182068531222) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3539273)) (node (node (lf 10551960966121102950414) (lf 6420151563962208682000) (lf 10551960966121102950414) (lf 10551960966121102950414)) (node (lf 4899512325) (lf 9002677717688710758412) (lf 4899512325) (lf 4899512325)) (node (lf 132507191877809) (lf 135247849406500) (lf 132507191877809) (lf 132507191877809)) (lf 3506557)) (node (node (lf 129754184654988) (lf 9297978763947629002798) (lf 129754184654988) (lf 129754184654988)) (node (lf 114912858300615) (lf 675618012249899022) (lf 114912858300615) (lf 114912858300615)) (node (lf 140204578660539) (lf 6979878950) (lf 140204578660539) (lf 140204578660539)) (lf 810737553593761820))) (node (node (node (lf 94568470151309) (lf 900827139535339566) (lf 94568470151309) (lf 94568470151309)) (node (lf 65425170161703) (lf 9076428662987640897544) (lf 65425170161703) (lf 65425170161703)) (node (lf 8120901719) (lf 1071938082556903444) (lf 8120901719) (lf 8120901719)) (node (lf 3440927) (lf 108858631045188) (lf 3440927) (lf 3440927))) (node (node (lf 47830836371475) (lf 1117002669690388552) (lf 47830836371475) (lf 47830836371475)) (node (lf 9298010295745849426076) (lf 1062924286098227208) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 66528037642313) (lf 945838390623158294) (lf 66528037642313) (lf 66528037642313)) (lf 3424597)) (node (node (lf 1319057) (lf 7822131141761518780444) (lf 1319057) (lf 1319057)) (node (lf 40136939708425) (lf 1098955282677268492) (lf 40136939708425) (lf 40136939708425)) (node (lf 66528305913909) (lf 134148203773988) (lf 66528305913909) (lf 66528305913909)) (lf 774708755769425936)) (node (node (lf 104465417232526) (lf 74769341095944) (lf 104465417232526) (lf 104465417232526)) (node (lf 5436465225) (lf 1062927584633061390) (lf 5436465225) (lf 5436465225)) (node (lf 1153060609606975676) (lf 1108000964973576230) (lf 1153060609606975676) (lf 1153060609606975676)) (lf 878294296917508126)))) (node (node (node (node (lf 2483200005) (lf 1134996726899245086) (lf 2483200005) (lf 2483200005)) (node (lf 11879686289) (lf 1107967979624341526) (lf 11879686289) (lf 11879686289)) (node (lf 1728595) (lf 1062927584633110542) (lf 1728595) (lf 1728595)) (node (lf 1056893) (lf 129749620391978) (lf 1056893) (lf 1056893))) (node (node (lf 113261375897743) (lf 927840490224205876) (lf 113261375897743) (lf 113261375897743)) (node (lf 8120639513) (lf 666607518621007880) (lf 8120639513) (lf 8120639513)) (node (lf 6241869901) (lf 1098959680723894292) (lf 6241869901) (lf 6241869901)) (node (lf 3277107) (lf 8781596043866528170054) (lf 3277107) (lf 3277107))) (node (node (lf 84122774184073) (lf 1144027565989544014) (lf 84122774184073) (lf 84122774184073)) (node (lf 17114325167) (lf 909801898499457032) (lf 17114325167) (lf 17114325167)) (node (lf 132507057627309) (lf 945838392099880982) (lf 132507057627309) (lf 132507057627309)) (lf 3309935)) (node (node (lf 57727649128487) (lf 9297942726354516951070) (lf 57727649128487) (lf 57727649128487)) (node (lf 1679437) (lf 1098955282677383180) (lf 1679437) (lf 1679437)) (node (lf 140204444672183) (lf 134148204068900) (lf 140204444672183) (lf 140204444672183)) (lf 878287699444989976))) (node (node (node (lf 40134926016521) (lf 963877533915988008) (lf 40134926016521) (lf 40134926016521)) (node (lf 64325255864371) (lf 137447141048353) (lf 64325255864371) (lf 64325255864371)) (node (lf 102762974726248130400518164) (lf 7748524301755060109326) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 3482023) (lf 1108015258624950314) (lf 3482023) (lf 3482023))) (node (node (lf 6493974569610265067656) (lf 981884785264377910) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 67623924949035) (lf 74769609555976) (lf 67623924949035) (lf 67623924949035)) (node (lf 8523604047) (lf 9003083046053221351444) (lf 8523604047) (lf 8523604047)) (node (lf 3473729) (lf 9076897073632771997770) (lf 3473729) (lf 3473729))) (node (node (lf 1286173) (lf 1117012565295038554) (lf 1286173) (lf 1286173)) (node (lf 2105533) (lf 639588115719241740) (lf 2105533) (lf 2105533)) (node (lf 140203773255855) (lf 134148203528228) (lf 140203773255855) (lf 140203773255855)) (lf 3473785)) (node (node (lf 1342104577880973322) (lf 7822338313941447966760) (lf 1342104577880973322) (lf 1342104577880973322)) (node (lf 129756131049612) (lf 8781713105571002810380) (lf 129756131049612) (lf 129756131049612)) (node (lf 1153058410315284664) (lf 4563812390) (lf 1153058410315284664) (lf 1153058410315284664)) (lf 963859940656201752))) (node (node (node (lf 5033517067) (lf 927836092177694764) (lf 5033517067) (lf 5033517067)) (node (lf 134153036538004) (lf 1108019657409740916) (lf 134153036538004) (lf 134153036538004)) (node (lf 103367511432038939215052822) (lf 9076870019049658892302) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 3408153) (lf 1107996566926999602) (lf 3408153) (lf 3408153))) (node (node (lf 117108525703317) (lf 1144016570873266234) (lf 117108525703317) (lf 117108525703317)) (node (lf 8389107757) (lf 945830694041731080) (lf 8389107757) (lf 8389107757)) (node (lf 1990819) (lf 82467935797270) (lf 1990819) (lf 1990819)) (lf 3342667)) (node (node (lf 10671546511) (lf 9297870661063897497616) (lf 10671546511) (lf 10671546511)) (node (lf 47834058006599) (lf 8781325796003048243212) (lf 47834058006599) (lf 47834058006599)) (node (lf 9445818464107209818288) (lf 111055640870948) (lf 9445818464107209818288) (lf 9445818464107209818288)) (lf 3408255)) (node (node (lf 26941189349415) (lf 9298086854736732602422) (lf 26941189349415) (lf 26941189349415)) (node (lf 114912858267791) (lf 7748308128972945932302) (lf 114912858267791) (lf 114912858267791)) (node (lf 9298289549712696230074) (lf 909835981346619430) (lf 9298289549712696230074) (lf 9298289549712696230074)) (lf 918823944650850332))) (node (node (node (lf 918828892453732493) (lf 954858789453594670) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 135802102669463) (lf 639585916695986184) (lf 135802102669463) (lf 135802102669463)) (node (lf 5973385241) (lf 81367216209940) (lf 5973385241) (lf 5973385241)) (node (lf 3309861) (lf 111057654333508) (lf 3309861) (lf 3309861))) (node (node (lf 84023517438318590189256710) (lf 927853684363739212) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 4228341791) (lf 945830694041829384) (lf 4228341791) (lf 4228341791)) (node (lf 16040960235) (lf 82467935895574) (lf 16040960235) (lf 16040960235)) (lf 3424599)) (node (node (lf 2751766533) (lf 9297933718055750565916) (lf 2751766533) (lf 2751766533)) (node (lf 99135754527527676485877768) (lf 76970377658380) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 139104933028021) (lf 945864778902454308) (lf 139104933028021) (lf 139104933028021)) (lf 819744752043212816)) (node (node (lf 1450033) (lf 74773770280968) (lf 1450033) (lf 1450033)) (node (lf 7583965261) (lf 78068144455694) (lf 7583965261) (lf 7583965261)) (node (lf 69827243729007) (lf 137447141605414) (lf 69827243729007) (lf 69827243729007)) (lf 878297595452440606))))) (node (node (node (node (node (lf 155655) (lf 900809546275553310) (lf 155655) (lf 155655)) (node (lf 3288703017) (lf 76974471397388) (lf 3288703017) (lf 3288703017)) (node (lf 14027448525) (lf 78072305205262) (lf 14027448525) (lf 14027448525)) (node (lf 115457138711704186097745982) (lf 1126030756914511910) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 43433863667727) (lf 981891932828155950) (lf 43433863667727) (lf 43433863667727)) (node (lf 135252682399894) (lf 639585920856735752) (lf 135252682399894) (lf 135252682399894)) (node (lf 51133398278219) (lf 1098959680723795988) (lf 51133398278219) (lf 51133398278219)) (node (lf 3309863) (lf 134148204068932) (lf 3309863) (lf 3309863))) (node (node (lf 118209782210711) (lf 1117004868713644108) (lf 118209782210711) (lf 118209782210711)) (node (lf 4228243487) (lf 1107960283043086344) (lf 4228243487) (lf 4228243487)) (node (lf 16846250187) (lf 1062931982679687190) (lf 16846250187) (lf 16846250187)) (lf 3539291)) (node (node (lf 30239724216359) (lf 7822338307344378200092) (lf 30239724216359) (lf 30239724216359)) (node (lf 13960290440) (lf 1107962482066243596) (lf 13960290440) (lf 13960290440)) (node (lf 1117027414004367540) (lf 945866977925742628) (lf 1117027414004367540) (lf 1117027414004367540)) (lf 927831143100301328))) (node (node (node (lf 2617319431) (lf 878297596123529256) (lf 2617319431) (lf 2617319431)) (node (lf 8855234388183685070992) (lf 8657600548) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 120410953392339) (lf 909805195020877838) (lf 120410953392339) (lf 120410953392339)) (node (lf 2105593) (lf 1071965570347876394) (lf 2105593) (lf 2105593))) (node (node (lf 82209907429036952849072136) (lf 1116991674574110772) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 12416622761) (lf 675614713446580232) (lf 12416622761) (lf 12416622761)) (node (lf 6241820701) (lf 7748524305053594992660) (lf 6241820701) (lf 6241820701)) (node (lf 3424565) (lf 8781713137456840015942) (lf 3424565) (lf 3424565))) (node (node (lf 828750302635278472) (lf 1117009266760155220) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 499761) (lf 1062924286098735112) (lf 499761) (lf 499761)) (node (lf 1135037413930401964) (lf 9076870023447705403414) (lf 1135037413930401964) (lf 1135037413930401964)) (lf 3457393)) (node (node (lf 89464347826477860678582280) (lf 7379517371482252951582) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 44535388872717) (lf 1107962482066489356) (lf 44535388872717) (lf 44535388872717)) (node (lf 1117028513516011702) (lf 1108015258624950308) (lf 1117028513516011702) (lf 1117028513516011702)) (lf 878296495538143256))) (node (node (node (lf 110512261177481) (lf 1116985077504344104) (lf 110512261177481) (lf 110512261177481)) (node (lf 64324987412501) (lf 8657453098) (lf 64324987412501) (lf 64324987412501)) (node (lf 16376307860) (lf 9076689875064563744782) (lf 16376307860) (lf 16376307860)) (node (lf 3244303) (lf 6979878962) (lf 3244303) (lf 3244303))) (node (node (lf 5570207763) (lf 1144014371850010678) (lf 5570207763) (lf 5570207763)) (node (lf 16845889723) (lf 945830694041714696) (lf 16845889723) (lf 16845889723)) (node (lf 778321) (lf 82466727821334) (lf 778321) (lf 778321)) (node (lf 3211591) (lf 1099008059235991656) (lf 3211591) (lf 3211591))) (node (node (lf 85837127663781805736230924) (lf 1135039060579942512) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1630403) (lf 666609713215078412) (lf 1630403) (lf 1630403)) (node (lf 1974385) (lf 108856349114404) (lf 1974385) (lf 1974385)) (lf 3244411)) (node (node (lf 59926403964965) (lf 7822230229749414133804) (lf 59926403964965) (lf 59926403964965)) (node (lf 43435743043599) (lf 9076897039547911536652) (lf 43435743043599) (lf 43435743043599)) (node (lf 68727731871803) (lf 129749620244518) (lf 68727731871803) (lf 68727731871803)) (lf 1144003925751349272))) (node (node (node (lf 42333143965709) (lf 1116987276527599660) (lf 42333143965709) (lf 42333143965709)) (node (lf 34638307680295) (lf 630578717978099720) (lf 34638307680295) (lf 34638307680295)) (node (lf 135254360342726) (lf 81367216193556) (lf 135254360342726) (lf 135254360342726)) (node (lf 3375389) (lf 130849266532402) (lf 3375389) (lf 3375389))) (node (node (lf 116560313385109) (lf 954873083104755784) (lf 116560313385109) (lf 116560313385109)) (node (lf 16980091067) (lf 1107960283042988040) (lf 16980091067) (lf 16980091067)) (node (lf 860229) (lf 1062931982679588886) (lf 860229) (lf 860229)) (lf 3457359)) (node (node (lf 270367) (lf 6420178589958019465240) (lf 270367) (lf 270367)) (node (lf 963883583378350274) (lf 76970377641996) (lf 963883583378350274) (lf 963883583378350274)) (node (lf 16846348531) (lf 135247849472036) (lf 16846348531) (lf 16846348531)) (lf 734170311808974864)) (node (node (lf 61026049810471) (lf 8855337977568157040698) (lf 61026049810471) (lf 61026049810471)) (node (lf 1071971074416656582) (lf 78068144439310) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 114852675792889672658288700) (lf 1126008766681628710) (lf 114852675792889672658288700) (lf 114852675792889672658288700)) (lf 981874339434151964)))) (node (node (node (node (lf 872488965) (lf 927831144039825438) (lf 872488965) (lf 872488965)) (node (lf 7583703081) (lf 78073982910478) (lf 7583703081) (lf 7583703081)) (node (lf 14027432137) (lf 1107963581577871374) (lf 14027432137) (lf 14027432137)) (node (lf 140204578824383) (lf 115454224252970) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 96217938927759) (lf 1135002774548742190) (lf 96217938927759) (lf 96217938927759)) (node (lf 3825655833) (lf 9076437670186895654920) (lf 3825655833) (lf 3825655833)) (node (lf 12765696389844770185290) (lf 81368424202260) (lf 12765696389844770185290) (lf 12765696389844770185290)) (node (lf 3244331) (lf 1108016358136594500) (lf 3244331) (lf 3244331))) (node (node (lf 117659959279767) (lf 963883580894396494) (lf 117659959279767) (lf 117659959279767)) (node (lf 12819325103) (lf 74773770567688) (lf 12819325103) (lf 12819325103)) (node (lf 68727060930637) (lf 891795194289618966) (lf 68727060930637) (lf 68727060930637)) (lf 3440993)) (node (node (lf 1324087979945549830) (lf 9372080982320913285148) (lf 1324087979945549830) (lf 1324087979945549830)) (node (lf 1486230763086635018) (lf 1062926485121482764) (lf 1486230763086635018) (lf 1486230763086635018)) (node (lf 69827109511255) (lf 1107996566926999588) (lf 69827109511255) (lf 69827109511255)) (lf 981874338628845584))) (node (node (node (lf 4764852231) (lf 900812295390167080) (lf 4764852231) (lf 4764852231)) (node (lf 1378133375436881971) (lf 6979616801) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 1744981) (lf 1098956382189010958) (lf 1744981) (lf 1744981)) (node (lf 3227907) (lf 1098993765584617514) (lf 3227907) (lf 3227907))) (node (node (lf 114908697059469) (lf 900819991971561526) (lf 114908697059469) (lf 114908697059469)) (node (lf 16711622825) (lf 7453160220494521352200) (lf 16711622825) (lf 16711622825)) (node (lf 6376087639) (lf 8781596016378737475604) (lf 6376087639) (lf 6376087639)) (node (lf 3391803) (lf 1062960569982451786) (lf 3391803) (lf 3391803))) (node (node (lf 14698373277) (lf 1080981569252753494) (lf 14698373277) (lf 14698373277)) (node (lf 96718788214909369626001440) (lf 1125974681821446152) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 69826572574767) (lf 3355754532) (lf 69826572574767) (lf 69826572574767)) (lf 3211639)) (node (node (lf 12349415560) (lf 9298059819944828796958) (lf 12349415560) (lf 12349415560)) (node (lf 100344827939109294114897932) (lf 909804097522712588) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 66528440393833) (lf 1126030756914511908) (lf 66528440393833) (lf 66528440393833)) (lf 819744752580083736))) (node (node (node (lf 109962438246537) (lf 783720904101576748) (lf 109962438246537) (lf 109962438246537)) (node (lf 93091568025198314593337364) (lf 135247849472033) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 65426781003847) (lf 1062927584633618446) (lf 65426781003847) (lf 65426781003847)) (node (lf 3440913) (lf 909835981346619442) (lf 3440913) (lf 3440913))) (node (node (lf 1220629) (lf 954865386523361338) (lf 1220629) (lf 1220629)) (node (lf 4094124077) (lf 1098953083654012936) (lf 4094124077) (lf 4094124077)) (node (lf 1056857) (lf 945838390623109142) (lf 1056857) (lf 1056857)) (node (lf 3342663) (lf 9224480053213180903534) (lf 3342663) (lf 3342663))) (node (node (lf 846764701413179532) (lf 1144052854756982908) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 5167980613) (lf 7453151215494289850380) (lf 5167980613) (lf 5167980613)) (node (lf 111225898279995991730552880) (lf 129749620178980) (lf 111225898279995991730552880) (lf 111225898279995991730552880)) (lf 3416479)) (node (node (lf 130304812884109) (lf 9150539918246993887276) (lf 130304812884109) (lf 130304812884109)) (node (lf 100949364644900102929465414) (lf 9002677718788222386190) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 140204713140443) (lf 108856349327398) (lf 140204713140443) (lf 140204713140443)) (lf 774708756574732316))) (node (node (node (lf 112710479126669) (lf 819750800632234030) (lf 112710479126669) (lf 112710479126669)) (node (lf 65424633258023) (lf 630578721601978376) (lf 65424633258023) (lf 65424633258023)) (node (lf 1108003719927611542) (lf 945837291111481364) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3522845) (lf 1099009158747635762) (lf 3522845) (lf 3522845))) (node (node (lf 47830836387863) (lf 981894680869027912) (lf 47830836387863) (lf 47830836387863)) (node (lf 12684992669) (lf 891787497708011528) (lf 12684992669) (lf 12684992669)) (node (lf 958533) (lf 1125982378402299926) (lf 958533) (lf 958533)) (lf 3293523)) (node (node (lf 1319071) (lf 7895963151853741735960) (lf 1319071) (lf 1319071)) (node (lf 1646665) (lf 76972793561100) (lf 1646665) (lf 1646665)) (node (lf 68727597867093) (lf 6979878948) (lf 68727597867093) (lf 68727597867093)) (lf 878288798419763216)) (node (node (lf 91277957943850287122169870) (lf 9298113888429124780108) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1071970524325265550) (lf 909805195020763150) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 139105067245757) (lf 115455700910118) (lf 139105067245757) (lf 139105067245757)) (lf 1144003926019784732)))) (node (node (node (node (lf 1409392645) (lf 981874339568369694) (lf 1409392645) (lf 1409392645)) (node (lf 11879702673) (lf 1098956383061966862) (lf 11879702673) (lf 11879702673)) (node (lf 14027399313) (lf 891790796242894862) (lf 14027399313) (lf 14027399313)) (node (lf 1153061709118554302) (lf 135247849472042) (lf 1153061709118554302) (lf 1153061709118554302))) (node (node (lf 95668115996815) (lf 837768497676632116) (lf 95668115996815) (lf 95668115996815)) (node (lf 8120639541) (lf 666607514997129224) (lf 8120639541) (lf 8120639541)) (node (lf 16846119115) (lf 945837291111596052) (lf 16846119115) (lf 16846119115)) (node (lf 3457327) (lf 9076707920249398837318) (lf 3457327) (lf 3457327))) (node (node (lf 84628054252200188107210772) (lf 1117005968225271886) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 12819292319) (lf 891787499989942280) (lf 12819292319) (lf 12819292319)) (node (lf 68726792233005) (lf 9076689879462610255894) (lf 68726792233005) (lf 68726792233005)) (lf 3539297)) (node (node (lf 31338833174565) (lf 7600815249972386922526) (lf 31338833174565) (lf 31338833174565)) (node (lf 1053955576194228418) (lf 1125976880844193804) (lf 1053955576194228418) (lf 1053955576194228418)) (node (lf 1684412239320891446) (lf 1108000964973576228) (lf 1684412239320891446) (lf 1684412239320891446)) (lf 1134996725959720976))) (node (node (node (lf 1122313) (lf 954855490918711336) (lf 1122313) (lf 1122313)) (node (lf 1482805) (lf 134148203511841) (lf 1482805) (lf 1482805)) (node (lf 64327135158293) (lf 1062927584633323534) (lf 64327135158293) (lf 64327135158293)) (node (lf 3326211) (lf 134148204068906) (lf 3326211) (lf 3326211))) (node (node (lf 114908697043081) (lf 954863187500105782) (lf 114908697043081) (lf 114908697043081)) (node (lf 33539064487979) (lf 9002686722688942260232) (lf 33539064487979) (lf 33539064487979)) (node (lf 6376054863) (lf 8781713109969049321492) (lf 6376054863) (lf 6376054863)) (node (lf 3375425) (lf 9003074068540780544074) (lf 3375425) (lf 3375425))) (node (node (lf 119859250970780) (lf 1144031964036055126) (lf 119859250970780) (lf 119859250970780)) (node (lf 2105535) (lf 9224443968341068857352) (lf 2105535) (lf 2105535)) (node (lf 140203907735759) (lf 6979633188) (lf 140203907735759) (lf 140203907735759)) (lf 3408249)) (node (node (lf 10994520702001000833034) (lf 7896026211044618059816) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 130306155323533) (lf 1071933684510949388) (lf 130306155323533) (lf 130306155323533)) (node (lf 113643749955257345633878072) (lf 108856349114406) (lf 113643749955257345633878072) (lf 113643749955257345633878072)) (lf 918823944382414872))) (node (node (node (lf 5033271307) (lf 900814494413422636) (lf 5033271307) (lf 5033271307)) (node (lf 103366442524820) (lf 108858631045153) (lf 103366442524820) (lf 103366442524820)) (node (lf 52232641372183) (lf 8781713106670514438158) (lf 52232641372183) (lf 52232641372183)) (node (lf 3211543) (lf 1107994367903711282) (lf 3211543) (lf 3211543))) (node (node (lf 46732801155093) (lf 1080971125435793466) (lf 46732801155093) (lf 46732801155093)) (node (lf 4094074909) (lf 74771354402824) (lf 4094074909) (lf 4094074909)) (node (lf 17181573280) (lf 1107967979624366102) (lf 17181573280) (lf 17181573280)) (lf 3195211)) (node (node (lf 10551960982613844549654) (lf 6862873421732043227152) (lf 10551960982613844549654) (lf 10551960982613844549654)) (node (lf 5704818693) (lf 675616912335618060) (lf 5704818693) (lf 5704818693)) (node (lf 132507057660081) (lf 137447141097508) (lf 132507057660081) (lf 132507057660081)) (lf 3539325)) (node (node (lf 1062952877965025420) (lf 9371900848231422787630) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 131405666967755) (lf 675618012786769934) (lf 131405666967755) (lf 131405666967755)) (node (lf 138004481663163) (lf 130849266237478) (lf 138004481663163) (lf 138004481663163)) (lf 819744752848519196))) (node (node (node (lf 112160656195725) (lf 918829992434565166) (lf 112160656195725) (lf 112160656195725)) (node (lf 65424633159703) (lf 5534662808028219293704) (lf 65424633159703) (lf 65424633159703)) (node (lf 5973401625) (lf 1098959680723779604) (lf 5973401625) (lf 5973401625)) (node (lf 3473695) (lf 1107994367903711300) (lf 3473695) (lf 3473695))) (node (node (lf 47832446984211) (lf 1135017068199903304) (lf 47832446984211) (lf 47832446984211)) (node (lf 1564735) (lf 1071931485487185928) (lf 1564735) (lf 1564735)) (node (lf 66528037642281) (lf 82470351749142) (lf 66528037642281) (lf 66528037642281)) (lf 3473749)) (node (node (lf 29140078370853) (lf 9297870667660967264284) (lf 29140078370853) (lf 29140078370853)) (node (lf 57729259986953) (lf 1107962482066227212) (lf 57729259986953) (lf 57729259986953)) (node (lf 8389566517) (lf 135247849619492) (lf 8389566517) (lf 8389566517)) (lf 783715955024183312)) (node (node (lf 130854635831471) (lf 74775448043528) (lf 130854635831471) (lf 130854635831471)) (node (lf 7583965263) (lf 1071934784022020110) (lf 7583965263) (lf 7583965263)) (node (lf 1153060609606910140) (lf 129749620686886) (lf 1153060609606910140) (lf 1153060609606910140)) (lf 774708756708950046)))) (node (node (node (node (lf 4630683653) (lf 1135014319085289502) (lf 4630683653) (lf 4630683653)) (node (lf 16174686381) (lf 2550431777) (lf 16174686381) (lf 16174686381)) (node (lf 50033618231379) (lf 1071934784022069262) (lf 50033618231379) (lf 50033618231379)) (node (lf 1056889) (lf 130849266237482) (lf 1056889) (lf 1056889))) (node (node (lf 1187857) (lf 954862087988478004) (lf 1187857) (lf 1187857)) (node (lf 12416639157) (lf 8781316786604770230280) (lf 12416639157) (lf 12416639157)) (node (lf 8389369947) (lf 81370840334356) (lf 8389369947) (lf 8389369947)) (node (lf 3309875) (lf 1062958370959196230) (lf 3309875) (lf 3309875))) (node (node (lf 101715094462613) (lf 963886879429279828) (lf 101715094462613) (lf 101715094462613)) (node (lf 17114325151) (lf 8707773004689676255240) (lf 17114325151) (lf 17114325151)) (node (lf 139104127393965) (lf 9076743922658138800150) (lf 139104127393965) (lf 139104127393965)) (lf 3342703)) (node (node (lf 57727112241161) (lf 6862999530218191224862) (lf 57727112241161) (lf 57727112241161)) (node (lf 51132458688581) (lf 1107962482066341900) (lf 51132458688581) (lf 51132458688581)) (node (lf 136905775308983) (lf 135247849914404) (lf 136905775308983) (lf 136905775308983)) (lf 734173610880778264))) (node (node (node (lf 40134926082057) (lf 981877088682983464) (lf 40134926082057) (lf 40134926082057)) (node (lf 33538661834789) (lf 3355754529) (lf 33538661834789) (lf 33538661834789)) (node (lf 134704470319253) (lf 891790798524825614) (lf 134704470319253) (lf 134704470319253)) (node (lf 3514795) (lf 1126029657402867754) (lf 3514795) (lf 3514795))) (node (node (lf 7674638256168252850316) (lf 1080963977066709046) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 94905178124558541550665770) (lf 74770146426888) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 6375989279) (lf 9076870022348193775636) (lf 6375989279) (lf 6375989279)) (node (lf 3506497) (lf 1071972167417921618) (lf 3506497) (lf 3506497))) (node (node (lf 10478020867438799912972) (lf 1135026963804553306) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 1515697) (lf 8707502790911056789516) (lf 1515697) (lf 1515697)) (node (lf 1144046262788374734) (lf 135247849373732) (lf 1144046262788374734) (lf 1144046262788374734)) (lf 3506553)) (node (node (lf 1417261) (lf 8043699242826365239336) (lf 1417261) (lf 1417261)) (node (lf 129756332400780) (lf 9003074034455920082956) (lf 129756332400780) (lf 129756332400780)) (node (lf 140754200477880) (lf 108856349179942) (lf 140754200477880) (lf 140754200477880)) (lf 981874339165716504))) (node (node (node (lf 1155085) (lf 954857689941966892) (lf 1155085) (lf 1155085)) (node (lf 1499191) (lf 5460866824533992112136) (lf 1499191) (lf 1499191)) (node (lf 135804116164807) (lf 9224443971639603740686) (lf 135804116164807) (lf 135804116164807)) (node (lf 3424537) (lf 1062964968028782642) (lf 3424537) (lf 3424537))) (node (node (lf 117110136316053) (lf 918844286085726280) (lf 117110136316053) (lf 117110136316053)) (node (lf 8389107741) (lf 74773770321928) (lf 8389107741) (lf 8389107741)) (node (lf 1597603) (lf 891795194289373206) (lf 1597603) (lf 1597603)) (lf 3375437)) (node (node (lf 12819095703) (lf 7527046280379342618640) (lf 12819095703) (lf 12819095703)) (node (lf 1468220762757857351) (lf 9076473701182937939980) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 1153054011731607728) (lf 115454224252964) (lf 1153054011731607728) (lf 1153054011731607728)) (lf 3441023)) (node (node (lf 26941189349391) (lf 9298113876334496874550) (lf 26941189349391) (lf 26941189349391)) (node (lf 131405666967695) (lf 675618016410648590) (lf 131405666967695) (lf 131405666967695)) (node (lf 9372076526007534436538) (lf 945864778902454310) (lf 9372076526007534436538) (lf 9372076526007534436538)) (lf 927831143905607708))) (node (node (node (lf 1171471) (lf 954870335063883822) (lf 1171471) (lf 1171471)) (node (lf 135802505322647) (lf 639585917232857096) (lf 135802505322647) (lf 135802505322647)) (node (lf 8120901705) (lf 81368424169492) (lf 8120901705) (lf 8120901705)) (node (lf 3162407) (lf 115455700910148) (lf 3162407) (lf 3162407))) (node (node (lf 84023517546408279781031942) (lf 954875282128011340) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 8523341883) (lf 74773770420232) (lf 8523341883) (lf 8523341883)) (node (lf 16846266603) (lf 891795194289471510) (lf 16846266603) (lf 16846266603)) (lf 3359067)) (node (node (lf 3557138469) (lf 9297942725255005323292) (lf 3557138469) (lf 3557138469)) (node (lf 99135754527527676485861384) (lf 909804095509151756) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 136905641074869) (lf 108858631045156) (lf 136905641074869) (lf 136905641074869)) (lf 837759150552727568)) (node (node (lf 3288719405) (lf 74775448584200) (lf 3288719405) (lf 3288719405)) (node (lf 5436448785) (lf 78068681326606) (lf 5436448785) (lf 5436448785)) (node (lf 69827243728991) (lf 1071986461069115430) (lf 69827243728991) (lf 69827243728991)) (lf 810737553727979550))))))
set_option maxRecDepth 524288 in
private def p36043 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x5ce1a4839a825305cc094412382e6048a092c17302490e661a483988bf318942fc45c18c4e170230cc6230c3116fe31385be8b7b189c2de45bb8c4e16ea30bc6230c2d185631186148c27188c30945f78c4a17da2fac6250be917ce31285f29f6305d47e049c582e63ec2360c32f09aa271436046b78d6e0cba7f1c32f0d861b0234ec235037a1a46348869c9fc3057404c43e587ca0db27efc0ab00f13f760ae813a9fb710bc7ecc485084536de227848b1b6e00140038fd787263ca42124db7889e122c6db80091e093b9627384e909c635c26dbc44f09163b920fdc1ed03d636da0fcc1f9066a07ea7d0c0351f413f5606684209fa700bc77246318c62002a384c4270b051a0e34181908c931c24324462f8c5e002a7e8c5af0b2d3f3e0cf818e8e67124c1cd471b8e361cca7e6cedd0d191c661b285350e321b22398c0350d9a3b4a38cc7310e313f2e77983929f930644319c00b0c661a1a4f5c03513d53f1e22880330e893ce60ae810e8d2b1a542e686b50e911d161b286c780161b1c3a2862a9de31d1479c4ee982ba02724f6c3c1072527ae7848190939b3ba40dd46d593da273428889ea8c8f02340058ef10c8d199608d837d0daa19927e2c03b041201947c64fc38c42083c27c85508e3b14d41c786db0e393f0620c8225018119c617985f6864f0564338875b0c96199c052832702893efe20784d68a9f18842a74fbd82e6040c0b14fbb882e02fa7dcc2050a993ede2c085f4829f05c40a74fb585be17a27d9cf7b0cb53ec608282a302493ebe20484d689fb13f42a24fad869a0fec1d7470782ce0fcc043865189aa19440ad437b88f20d341bd467b82ae1234383867a9f5711dc07781169f5305b403384ab028d3e9e0b482db00ca051a7d2c565069610fc2154fa38086025a7d0c689031d195632a86d58d861b527bcc0d3094e3de27cfc72b0ca71c543294f9d842210140524f7f895a3dfc7cb85ea9f37110c2c14f9982d60a7424181171f0616da31fc4ad05be18fa7cbc7550cdb1c5433646418c8219ea7cac4f7053619a678d8550828711ec0b4829d01a6046c33481429f270b7c25685e714a616ca7c8c16902853de60b58f788d770cbc08c86bb0cbf1cec32f4f8f8d760cba7aecf5d065d3e360b5811b01523e2e32f873b0c9d3e260a480e49f0f124c23446a98eb61aa27a0cf4102893e1614e85b302363e0e39f86638e2a198a7c0c105024d3dfe16f81469ecb15c47b246519ef61c2a31ec63d0ca11c1e32087068c7f17ac3aa863f0cda050a7bec7211ef71d6c3384f79823619a40a3472f8e8a1cba353c6a7049d3dde2458efa9eeb03842c14f73859204ca7b8c6410ca93dbe12886a50cb93db61338f1c8cd319a43a7865c8e4f18f43934f6b8e7a1b4e39486d29ed31b4439d87248d1719043454f67842210142a84f6585b217aa7b1c2df095a16dc2f58a538e6e1d363a7874c946728cc2798a528d4f1a9c39d87509e0f016c1c74efb857a257e0668efa8e871094376c00b0dda1c6c318467f87460714050895e8c8719fc3a186428d131a2478383629ec309b4340446188c20db24c2c62309ad25f610d81a892f725ec16982cf12f925ee4bd82dd13093d7e19785b51ebb18ec35d436d868e0db27adcf41028d3d660a481d09e7f135479f843c8b93186c24d85c91eab13547aa86049eaf13547908f558eb21c2a7a9c17109ad3d461a58468836308540d84f4f82e20b9418683449e9b0c541404f4b867e3d2619981f492cf0214041896683af084c0eb4f398d8e0d8a4b8c6291e711586314856092d325a404089708d731ae41974f478a9214d279dcf3b065d328e5d3814919453d161a3800c991309b46444f438ace168a4e2c6410e2d1ce630d861f138918ee31d87389e831354334874f0e192926524813e84970be41254f3f8e1a1bce3a786f28e2718fc38984d49b2f36142288d969e7b0cbc7908f3b8d6e1d663ad87588caf1d1432b424b859a0a2c114832f1e76092a352c74f0d493cee352874f0d7128a65148a2506893ce620a85609e6f13fc2934f3584360ba40e84f3385d20962798c2e904360d12797c40f070d2926336832f0c7e1afa522ca49148a0d12796c12701c53cae15681268d231c6c348412782e6049a794c6d90dd53c9e0468f250d911a0e04686831e4b1cc4323462d8d8e18b436b838e9e47182c2d546ad8eb61ab21b3c34706cd182630d84bd0c113c8630d86089e3f1d3c3344f1d8c42153c78dc32f0e4e1ca435e47478e621d1a37dc75b0df53c6639086e58eb61b92774cee91dd53c5e776868c9e2b1a1432cc71b0cb11b3636683609e270e4c788cee903793c3e02c81e5037918e631c86949e1b1a4c31ac00b0c6718d43194ee19dc20d82785c6390d113c2634483651e0f18e436746458e8a1912340c68103211b3636687090d0d3c162128f0386ca3c0636387450dd11b6639886d88ddf1c243774eff8e361bb277ec1e703713bee21282350dde1c2434f46818d0218b434c82349df33b5c34c4ef7848a08ca77ac71b0d393bce00586d91de31cc43174eef8156026a776ced703193bae02e83909dd31a4c36dc7090db53b9e1e28ee587263b8e1b28ee19dba1b5a76fc69303793b763a286c68d1f1cc43474edb83223b663468ed78e8a1a0276ac3c506c93b4e01a81909da3100410784f90a9d) (ReplayFast.packedGroup 6 0x1092857c40707d542b62e085a48083044c02050ab89163f5a854c317020e058a853c21b05c60972852c40b0a7608642af50a3882a1562850c60b0b45427e2488398a13b09b4064909b8c66063a84cc53f0126150280fc59f203d4236288908ca12f109c235509588d610fc09241a58d163f8c13381a48d730be414586b8a12712b40358517028a3e5c2f4509182020492847c2970ae216ca846c20b0a9905060338140a1170c642d08614a1130ac4094508788ca0db2842c31d0a7d420e03d8077043a0302817c0e901ca3f961548126866f0cdc8174fc1866e3f927dfc3371f813ebe19b8fbe9ea70cdc7d74f4f866e3d4a361c3370d85135e19b8f4e868b0cdc26b425d866e0d1212dc25d0672096a840c02f06c141fe42488430a22208a7aac4c106163d5283ec30b0c0d41ee3ac8606a0f3125409a5077825e176a83ac4d909ba41ce2ec81310bb541c6055804ca0df0514768906d8c7a19aa835c29d090616d4834c54f20cf1c9c39e474784da00c434045cb8e8e1a3c0dd85170b9541962a78f9f014d418e064826d0461195632a837ca0c318ec38549e9829201ea4f3c059011519260a480e8811b192404649e593ce279429689e8a0bf00ec7c64f07878e00bc7708f069e830b7c0338f408e6b1cd43ac8604a0bb053c099505b82d20b6c0358f40a0b3055c32084d49e2709bc4f54f1180ba3c448244a338c7a19da514c19b031914360d5804e866f0cdc519434380ba3c4a1a0c42709310cf602e850d071d0cde1a18341067a0cdc27384e914511a5634a81bca0af066c8035055884e1102829c843109a14bc4125051912614b4444504f8e9a1afa826c6291f3e3b42825c4990275412602e838ea08f3dec0ab50458e4e1d821dac501076a0e5a821c0550371410629e86188ad715ac24a842aa07f1b1c1b0503d862a40ee15182828a170f14285503985a6179c3a686b8a06f3c340dd5013892a404a81ac545081615825ebc27717ad40ce1a5800ca06312542ef502f85d2084c1a24f1987a63c642a7502d9e1a06e2815c4110ac140a62198c86a04f0e941d08b7ca04b1c6c34250078062063a7f4c44f1ff93cee0638f3a9f73102c1b44f3b804e3fa238fcf3b0c0d14d60df8fb88a2b150c112809a8a1b401c36e450b80ba143428585150a6a06e431cc6390e3d408e77a86308023408c00a801118d1408e560801f1525408617685f8a03f0a942de5019a03201da348c1bb0d2208ca143c8b9050b0a1c1998284a03b007c633501b890a0e74775501985de074a33dc4b50cf5405e1378aa8a02b007463f50138ad60e6a056c0ad00e918b61e2862d1da91576205855c9e530e4c7948422a0233ca41c946498c921a4a807c6ed0841143602e850ca01b138c6b7500b859a1b02804c21703ed1c7613b8031032114361c7871d0dba1434803c639037140162718d9aa00707ac0dc435f878a0d7a800c679065d3ffe33c86b09db70794016819084eb3b6c0dc426584ea09943604ffd806a0d8a7fdc6e70e193fe635786b89fef04740284ff58042004c56b4ff385063fc6151810a8b2f165c27d818e9fdf07940dc4ee3805e0f1c771838e9fdb18d434f82309fd7002c36e838e9fd300440054fe782ba025a7e0c2c51f813f962b185030bbe177430785ef06893f1611880d71fa93f0e20980c09f830b1c1a24fbb85e6053a7dcc2b503751cde39b874d0bcd3ede01983629f5b138c7d64fb5819a35627d6c4ed09d635ba7d5c44907820db27ccc2f10bf11c1e18387069de33bc43154f85805e3e127cac149027127b62a2848513d93e4e27684e91bed3e161e383649eff15347bcc7270e190c9e0b483268ccb1204332467b82ce19ea7b2c20f1f293d6e0b48f5a949305a452445c985fe17227b1c4031f893d3630e8f929e6305a47bf49698c3a3d8a4b3c61f1f091d6e1508f4c8e9f11f47bc4143894e050a31fc1690c7d1cee4b389688e5318847dc47178c3e3e621bdc3fb06f51c560b58faa8e23128c7d6470f8c3a3ed2382c61f1ec91b0e1538f308b6f187c2db45b58c3e16d20a2c169028904fe0b4813e828305a40a0414782d2051a302c61b0c09181e30d86068c03186c30046038c36180a051c16d014516ce30f85b28bcb18742f240a982da02a2052c16d0149152e310854a8aa318842a8411b82d6046a08bc16b022d04560b58114823305ac08c45e78c3a179a2f5c61d0bd5178e30e85e28bd318742f4454d8c421532359c6c30d6519be361866e8d6b1c5438246798e2a19e2005c6b500151a8635a86a08dcf1ca437346e38e521b8a34bc7290d2d1bf639d86fc8deb1cec37a46d18e761b42355c73b0d551c063a787008dc31d3c37046af8e9e1aba37fc75b0dfd135638b84d48e1b1c4426a470b8e1e135235fc70d09a91af638584d4865f1afc19746378d7a0cba005c637001518ae315800a82ab059c0aa415782ce055a0acc16702b1054e0b38152814f05b4053415b82ce056a7cec4011f8518963128fb68ce318943384f6782ea3eea0ebc2e303ad3b460b68f9c8c5318847b34627854e25f2311c40f0775030e0ba80c2817b05d405e40c182ea030205fc175017d0e5e1a4839682c705bc0b1455f8c52157a2aec6290ab9156e314855a8ab318a42ac4429869610a2216c6211da10dae1a3836a86d30d1c1b4442b869610aa1cdc34b0859)) (q (ReplayFast.packedGroup 6 0x120c4b351d3874607144e651a7806209b48d350bd80ba0af485e51a7857a469a8e8c48b239f0af41a146fb8df611728e6c05d072546f601682bd00b246f28e5c21d22cd47267ae85b2a31701648c54ad3857a2b4a5fec05d00b62ff2790cf2102b6471e3208764a38b110c2c351c386261862020c025008147062c48583055616fa7e4c03104da3f226c1c2471b05462e016918aa37f0c7429e8616a37b3c3478751bb84da3fb28dcc5b51ed73dac1be51b7876e0d128dac1c7037146ce21c8c9080830de402051b188be0db28d7c3dd068946b619a81d2a357125c1cc518b8c6a462a8d4cc430a9230fa862c0ab00ed42de30b85a487c307d42a14175a18a0f840ba90b6a34f079c34051a5833e06327e9c3c71fa5468e15e81bca343446c7c18118a33f1bd421d519d80661b1c7db4ee19dc20e3a8cdc01716cd465e00d9196a333182c2ef40178032005c6344e6d849239b28cbc01f1689393e7db8f011c9d3d9e0258f6700a13be621a8ef88d6b1ad43aa519584862d528c9c42d20af069c345872ca04b09141218c929e4f1bfc2474ef98866324a322d0251df2415a044c64501110d860178f2706c14076010901ca323008400f8c64a31f125c0b9518d84862a728c5c69314811c661e68718a0af09b482b51898156012a8c3c0ab00e93c0e7818420a30b0b443a7518386e62b228c0c44f06c545fe6b0819f1a5d45f6014837506c145be019916ea2f744d40275179824a012a8bbc19b03462b728bac21704b940b6018902ca2e7004c00e8a98a2e311440198364a05b079c816516f88a23c0c7274fb788a23eda8b6c3a1151145ae20383b8a2d3087c11280789f8701d47e1807aa2cf0ba40e9516584b20bac072516388a200cc782516185c209628afc3b7016e01e28aec30d04b9456e1d98344a2b30e0402651578666058a7b9c1631ee545568788344a2a7182c2ec515180ee0bbc03c514f888e10a28a6c3c51895452e18d8162a29330b41228c5a985f085c0604bc997922f3c1218c2ea28f101c1b4407d85c601f28a2c14d04b9450e18e8616a283073c0e6825c979309141248bc8a1cf182c2d24e4f8196393a831c19b1fa1409612290629fa300c413b818f204a3f4284fc3d707660e5a248c491213e439c0b9513188ca0daa0ddc05d037544ae10c81f48ddb1bb421141a5851a0692882c16b220943ae06690eaa23b11f488e416f8c4205ba35dc16b0d7519a60b686689eff05b47bf4f5f82d63d7a887c16d221d023602c808ca13b00c484e4f5582ce3d5282dc4ab20b519960b586649ecb187c7b245c98966172288fc2f9225543f60b6911ea0c305ac83050cd87ea43f27e0c16d21991ae616686b89dc7016c7714137826e3f027b1c4811ec53cc616f8f3092cf05ac4b35129842244c2890c2052251175e17185d6939b01744e6414189560502849c2dd212518fe30e863ea237120c89050dd880a446a0d7c4ad21b906b60d7833f0359432601790c8a1cb140c87250cb8906432a848c2a32121427e283909e9e47159c79150a18ace428289fc03503191cce1a587328e1f12b4387513d863e185289dc31f02c544e615885c0a26f0ac409250bb862642ea89ac2ad024944ce19a833f050144c620280a51f3e446a897c47f09ea16d2896c21303e944ae166828b0c6d44a6298854e989330fc62883c51891449e10a9125862a07d2891c33f0676095a2ebc5d70591448614e85b4a23f0b3c1048fe2a23b034c08d843d0de6197235dc483053a1aea7bcc4ad0bd519a610884050cd105c624f85e282df10147bc8628826f05bc0b881368d671acc3ab4f61806a3d8288dc2110a9944667cb81449eff08442028f7ea0db41b40545117893e171c247510f8532443a789c44f1e253d7e14e84831ebd44562b685c0a0fb130483e51138e6e16da888c59b0b7d443e01c820d221b438408d46a980be02a213cc6b70d5209e2885c70b22131bf422d50618c3e0a7424190610b69441e31e8636a20b03b4147900102b5440e30590ac9fdf3fbc63b84351ae93fbe219843718d1290602c8fee93fb0aa406f812893eb29044fe819b13e929060cc81a31481440617980dd029d43fe00c8021075d28e65278245147143f623984b709a943ee10e80c2a1f300d400550f786d610241b650f585d2095a879c2f104260742046c08d037943c61cc840702e543be27f85630bda1772876c40b0abd43ae34d86eb0466108c11b842f01d143a60ea8858a1cf101c1a250e58c1614fa0bac17502de0f8404c50e39f22055c7bd8666a1c3197c7c750df89820c2c0ac50dd85be179a86dc14520da029286cc63b0c9d42f68118234a0bb103485e41d982ba41720eac1d50676076286bc0510096105c1a250d58442085404d50d3842210142a750d1863614e430c4f8b853a120c08c8f8b014d433e040830702b543361ff84a30e1506c615081b0a1970a742d950c9805a008c56c50c78632168430c462585da1892862c3e1072d15864b88fb90ac1430e859855f0832013a72dc5ed0bb5393e22884208117022c79286c906c1309e6138e5b07960f347274e5b9cb60f1c72a50c1881a030a85fc5711a15309e6168c25078a309a85ec217012602fa85dc5d50c29410618e9040a1730c6430a50b79f5e0da285ac2a305013ca62458f28a16710542af4e519ca20dd472350b18916) (q (ReplayFast.packedGroup 6 0x46da79ec99b235d12464cd84909e1f266c8ad4ee19336450276fc99b21ad29664cd90a6866f266c19b4a5793363efa528c99b1f5d28f64cd8f52930b266c4c246c393361b0a1a2c99b068909764cd825c946f186c1828f8e946b01c487d4a3180b60f1c363c02f0d8e4202515c99b0886117c87b8344944b042c1518128944311443a14a198c6a3b7a506c1e5109d282e7d981529413159c2d3468d8aca10a2344ced3006a1a22319c0350c6644fa0dbc027038a066434681b6940b17b42c2499f933e3c3a4ecc3c51dc106360cc818c935b13dc38b49a5a04608ca4d1c257238926864d089d901de269a4d0c0f101da26b24cfced91db51a363468ed70315266e4cd8a2509d229424cdc4f309ce28c24cbc56722a50e3e064838e932b079c1e2833c932310fc0744957980a302c1e28c0292a712f430d82110a5a3cf240fc5a70c29203615480db024920162e886148f3b174489e424f851608a4127476981ba049232ac47f007a13ec32a80a68d17101c1dd44d38716127435f8701091d0df61ae837c87a70d741e944cd84324492192c4d3065a0c94265852d0a9e41143034165899a05940b481670f9240a2266c68b02d205ac0b2879b0f39059626683170ed205940ae828082cb20344028a4b02d6059419d82e5224a1eaa0b2c4cd0ed220344028317149605ac0b2812b04ba1ecc3d38217042a012a3b4c80d100a1da42668a4b067e0a847b3812b0096023c0b587ab8f661e9e3d387ab001920364028769099a0c5c0b282ef149a0cfc0e84805899a1a2e18b8804834f069c34587409013281451a81c514191da626683170ed220161518a568ed305ac0b6880501561da43b3800c900b133418b8165100a02d48a28a4b099a201405a812b00da0c5c0b587b3101200340fa87a690133d2c3d5c7a5036a1ea23d3c7a7036a1eaa3d9c7b10f660032402c4cd062e292c0b5816502da29640258953224e25540da812b12ad1e8617781d0899b059c0b584cd0f421e7c00647fd84360742266c80d099a03740a48a0902ca292c404841306891fe618682808feb0c548ba44d788260eea266c4d71f76133426b8167029e0bbc3fc476f843a0742266c2a31fd22034022804309ae27141518a4b02ce1dbc17284cd134226944cf81b5133641744d183670fe91dbe26b814e899b059c266881d103e0032266c2e502ce45741728331140a13341948325036a1dbc2f4874b0d5a0b043fe8177143228d451e824709fe28dc14185630b0a16742ed47fd82ce26544c8899920ba0d9c4cb87f586ba282c0e28a2a8edf059c15e8a2102ee1fcc3fa800c8d6b1ad42f344d7901a0a8c3b7923d029a292c0b28167016a135c12e8315247e20140da87fca47f059c525800d22ba06d43fd523d82ce1fe23b7c16d02ce01b43b74a0982ce1fe4406881385de087403681d0901b05b40b3876f8eda1dba404c167008a28244048813069a202c406800c9027204c408800c9013201c404800c941328240e28a22940b071c0e48a048ff31fdc3fc800ca2bb200c402800c94b3012c1508a4c8f3b1e740064a5394a616da52bc101050102fe20c80be9437295c50d845114b140a63e5800c9fd30bac12b476f8ede00327e7c31723e12936177825d043608740254a4b9496139c5264f8185d6053a6f9c2a31f0137ae18381589bb30a7c8ae472f83ce0632321c17f0465165e3978ed71dba00d4227826f0b2e3fa2020cfcf033e190c02040df81be04925bfcdeb1ba20eac5bf4dd39be6374c6ec843718fd37ce6f99029190137ce21c84351be548ee154810892d315c44b45237859a48da91cc4190abd48de14986b6817f089405f5235862a086412e523382520422918c5250a420bc42fa51538a06454a917c40d06d148b62c182ed04ad48ae48490e90a222412914c05707460e42913c14900ed489620a8520a4470c5c1415221a1e2261290fc5850b06169c175829f01c2095a6dac2b10b7d34b66da8d2ca43b0b241888134a28f166c1a2914708cd36d62798db4a437052409a5219913222741ae88a09c3f387c0f68db4a3f722244278511111d46ce21991b2a24307940f68e12a23b032c8fd4fa186ea06647d0510586064412383c4bf0e0d3f4e02d8fd29eff129c88e416f82da05ba7aac6211efd19a631086688a0f186c7aa44918a0e1242798c61d1e61005e00d8016a13f0fdc89045058a0a427a90bc0ab009d48560f28bf2a4270524099521185520962907c2bd1bcd48362798d9ea417139c564520983ca1a723a3c1e50e8d481e2f685d8a377139c6034ed589ce37821c7c03123750d7e1a4800c800b0f141af8ed5069e00141c74f378bda3cda900c35706aa4802902c4f309ce3342901c5ed0a45480601a84211e020d8a8eec56323b946ae28391aaa31f141c8c751fd89e648028fdd1fd006611448fd900e9edf3dbc08d520189ce35fa8ffcd6316ca0ed46ae516389160f148b151fd86ae0d5472751fb86a646728fccf7b02b547de2f68520a3eb13cc2738d60a3e7105c1c34041803e01028f8c2a1050547be18f8618a3db014402691eb844206aa8eac4e723a947a627991e789ce367a8f2c4e71b41478e27991e189ce34da8efc4e71a9947762f685889837079c60d4de989ce37a21acc38b06b13f3e0138fcea3b7139c6ce51d989ce2fca8ebc4e71b1147562758d9892cf) (ReplayFast.packedGroup 6 0xb24973857b085211b4075918525824bb408b865d1e3e1a9497787d9255e0b3412752ef85ae04fa976c47d0902239a8c2c82911321f5444f803f23094b9e26c92e6a5d7034479852e989b217b4973c52125cb10641a252e395224adc95a83690b72137426c82af05560a94158833906664b7480984950ad615ec2ec834508da186420c810902ba3d2c2a152dd85924b7444a8829112e226401f8ad325a24b7c0cd92e184de2cb296fcd2d057a2ba296ed2d7105620bc41682291ca22be457d837315fd3946728837706f2390a96dcabf1ab60ddc6b052d7a5ae215445688c902ee00fc55f92d995a209bc55d52d7a5ae31fc01f822910ae05dc8bf52d795a605dc42992d584524b4656a819b15fd2b4e55e8ad3157d4af64128177109d2a465488f7f88260d12631c26d04de318a63fc82b007e22ba548d2b70b7215b415782ab054a0ac41448339257a0da42218467021a2a443d787ad0f6a1edc3dd87bd0f720d341ae8c7f1a1e09b47214a9186d204347bf92d115222262968d2c525a600fc56184e9162d3dfe1b4921915223dfc961814f00da4b2c96792d125a720ac078883aa5a300fc0bb920b15814b3e42e835d10c12a46457882f11d6239c07892b901ae2a4463452cd90ae035c0bb8c68a5974b341ae883325962172966c83b10c24b2e01f81771549268623792c7258a2682963d2c7117203b440a52c982120da43d787b50f6e1eec3de87b90f3e0d341ae80fb1a1d4b1e07780f110014b166878d1506f22ab24d0c46f134220bc47592b9199606645564a9183322a427bfd2c506ba20cc47e8f7f12194b1641d891f12023dfe01f834d1efd4b0e3ed87e506ba1f7a960c0d701a21f8a95fc2d121c54af695b91f2a577017c0e8814f0f4a01ac3cd52b999be33b42278ce2a56f0ac41578edea56b105c1a252b39baa13a469852b18f46061c3d44c7f9a6231fc1218dbca30b1eb48c28896a55f214c03687d6a5570aec26092aaa5270a8494952ad844639a2955c2bd238f055c8e38604a553188410786b6a54f12ec2608936a54b15d414b85b2a547036c12b52a1861a40ea94fc13b253b0c3c78a529b84da21ba94cd12b0a7d4a5e26c810b207a043c2a2929585464a4e18c8282a5230e8c470528f9aaa13a471c528d842a07d2945c5cf0a414a261b483db068940f6085903d021d4a1e2788d2aa50b335c941c4e91a454a060cc80130c653c360e280191e1a410a93dc037007249ea93fc3ff095202942f4874d0c9949f60d68043055a06ac1a2821b080e01e293dc1ad105149e606c80d70f3549de26c83b3072e49d62068076a36746cc4285273929624a42ba88a8a45b137412d82a9245931a66328c69152631c41bc819f105d49c61c2926f24e62b04561837324e149ce937819f1a620de4938c8f509ee23c2937c843108e13d4417526d809a1f0c3da87a309f62b2401e87668c4f137493686270b0949b63cb894b11ee212401e84fb159149ae02684dd22ce074c071833905e206a43cb88f70b0a22a4424803d154149a648b835d11e9499e17382c8a4cb237429988709ac7091c6b1526398e607245a24fef9fde35b46ca843918dd38660ea82e31c313e5e7cb8f90a4c314dc30b525f8a12072c1d290e8a367217c06c87ce9c3301dc10e81d2991f46cc70c8437191d3be60358b8e9c433be4710525d80f62e8c5df843916a1496e10d925985c6074292bc2ad00f601dc10d9255808606a2734c2ad035532d628e81d49933326412182491cd1326665a82451931494e23f870494a7035c08d4705852e1c142b88a52a4a30cec19c81aa9cdb0bc428d8cb9843e074a64dcc9b048639b264dcc9b048a32e2927c4b1249b0fcc1c583d0a497084c0fb524985c604e2923c8490c7e1f32922c1e503322092921c8490a22210a119c0cd046549067728d98a3c347846984e599f2e06ba724ce49074639628a2d145038e2e241d08b8ca28b2d9c1d08b6a9aaf45146a74b979c3a45022e2c8cb1216171471f8b97039607246ab4e3fa45e38fc6d4523f8a2e18fa91ec4eb1a89444e0cd9112a46b0cbc3368f90972f2de40e38b96a45f2f0c5cc82bd171d236e46d88d90ade233a910c7e3069a1f728e5c049035946de42f806b11fd46be47f80d30f6d467e032806710b1466627c8b26a2eb1f343b587e906de00f427c804f15be37cc0c387d6a2b7087c28e9166a2a713648a981d4a2ab12bc20f8471233e1c2a8a9c521043e0742269c4b107e6134a715c077239601ea70ed147038a38ac1d18e1ca28f35c41d18d8aa28b13cc70e4e3f838a38fa8a0cba309e62dc263bc1ad10461e94433885f09ba21442c380e70aea035c5508c77034632d289fcadf165a09bc57f4a1f82ca27d450f819f13e5449e14d84f70b6943ee10880a6a1af05740854f15826a0b9416440ff8062064478a80fe9f8b031c34c86e91f893ade08e810a960b3adc1228d8a95432a8455f8acf048e2a4a550caa1160a092454b4aa1848a090c55050a796562b241228afe8acf159c2819198a08b00b40f2808c8f4f1e9c814c7b30e2e23623d3d0290f4e06d438b8866a0531ea438b888ca0470e0491791589c9f0dd47274f099e1244fa7f4c409082a4392470c8df11c213824cdc99b228d1fd64cd87f49f7f266c91a4fb3933648827d7c99b22a937664cd8dd8949b266c5264f539336)))) (q (q (ReplayFast.packedGroup 6 0x30e95b82a5055e16e4038834506660a2415882ab0ada068488b86b5098e131426c8339067e12c40618417081e402c3548397041a033c7c6811b00be19840e8863d014e01fc1e480851e964af456240c380e212c425b82a5055e16e41a2833305120ac4155856d256e068488b8339067e0da4548917f01862dfa8bfc4dd117a231c45c861508ce173c213858895230da495b82a5055e16e4038834506660a2415882ab0ada068488b86b508322a445bf88af117e460c27c918c952301c41a2841308320da4199828905620a9415582af0ada16e495b81a1098e136419c833f019e039c2bd843f0a42119c0e98a9111d5445e01f8039070e319425e84b12016105c63f88fb11de08a485d88c8a0171df43cc878f045242ec3bf4c6591c6105c3c34623833e09bc6cf4387a2fe06640d18dc48343132c26484c30f5e1eb43d187b9097a12c43e387bf0c2a42ec2e785c30f661f1411482f9059a1ad42f3917f0eae06847f14071a56e16e415782ab054a0ac419c833f00e2188c3d787ad0f461d9c3dc83f90bd61edc63287a503a6074403983b701c60e1c5bf8f2f807a1ed2632c2b10c4601c43dc876707f217ac3db82af0f460aac3d682a50f5e4adc2dc81771e5e0da43da803d25b24b6a5bfcaa30d692a5e632819f18e117ae1588767055e1e8c15587ad054a1ebc95b856d05120ce419f8333073a17ac2bd80e70f764aec54b87a500f205dc0a7927916892a5e0e98e6d0a1217b43e082c90f6608a417c82cd0d6a19a40d1917e8bd71d9c106816d05120ce419f87c50c3a0b6425489710f4a074c0e8850900be17ac3a987570c7a3f8c052830100fe3d2c3d44971873a13640df817700d2145c03c852716e1188e03892b70b720abc15582a505620ce419f91990c4620ac41488330ee20fe44b881d110460b54797883100d22dfc2bd8849152e145c5c18b9904de2f025bfc82901ce20dc0a7847d01ae128c3e68a011eb525c61578623106601c43b883f923324adc4b88f2f106125c61578771055620a4152882b02d64adc1448339067e0ccc1ce807903a62a5c2bd85ed1cda20dc164884308fa128c4168621042225c254bc39d09b2402a311ca97233201c495b84d905560a941448339067e0ccc01c877d0f0e188c797878500f20fcc0e98b7f0af6402e2908415070d2dfe3bd816b09ba16243c585ed1cda11f425182c90f221dfc310820f12e30be480546238ef607443ba817722fe08a43bf82c9231e25c4311878492e31dd41ce8f3712e21e442898d99033e34e254bd19900e24adc2dc84dd09b20abc15582a505620a2419c833f06661aa406780e701c610fc2bd8387070a103c20a90f708d60e5c29080eb0212074c08a80790cb604b437f812b0bba185454b86b5204e17145bf88b3113a08a446645c590b217144844b7f87162dfa813c8bd114608a44694b7f96fe2c74798c19b15892a5e4198849106220fc4168a958716445a354d2b70b720abc15582a505120ce419f8f310af61aa44158829106e2a8c06b8a968d531ad43548aa325aa22dc06b8a9d03362a4a354c6b5112a1dec44e92cd113e0fe41068ae7152a11f413880d302321f54330814f0c7a1aa2798c56d09b20d142078415072e14840e98079029e4b7435a8f31259a226c56d902715c13cc655188b10efa23143eb88bf233e03442878f30a5bb13642908829109220c442188230f9a143c70e92ea95474b541378aa315a14b5655d824315294b4601d87709f8b2b0c5688ac9158e09bc22785971f894b3644a8829227e09bc0cd8ad0a3330da403892b70b720abc15582a52332107496692af10561dc401d9183227e2be41218aa315292be657c837315f52a8e121826f15454b3644a8829134246148c192cb25c22b7a965c19b15ae0dcc56c52af934246148c18243153a47ce0cd8a94a3072b0c8c18ac0883b4adc15782ab054a22bc41788991342107446482290d6b4b4455f441d85562264157882f256e0ce419f8333059210742bd85ed11ce074c966441d8b8622642b684dd0b1223dc22182d9083a1254477849f0d6a12328ccc071256e16e415782ab054a0ac41448339067e030c1a24f59a5aa092a061c0e7087e038c06783690ada0fc4233810d1eb2030a732c833105e0d7441d49a1807200fc3c040c386d2030c732889924322682732c369152222bc42b88eb0f0205dc078803915492a46240803f0236197435289a1259e05dc16a8250934300fc5618ad903361992061c3691cc901c695b85b909b20abc15582a505620ce419f833300e2039c071843f0af647cc1b48a910186106420984670a4204340e989a11ccb20a441792d325964b124d0c36909b214840e992dd1cca268445888af10a622fc63f8513233139961b4889910a2226c90c88a5007e144c58c49a186d2137426c8e650bba27a409589a09ccb0da44f4812d134302f496389a100fe4b2c42b88f7100e0b54103861d22092a4607187af0f461ed473280c38292030a038d2b70b720abc15282b1256a01c43da87af0f462a442bd8e650689461696d8e5125a139963e284d90832104c3e087b70a42143c27c8ec91cca09bc6fb4a91a56a1ed43dd83450832104c3e087b709f20d346ea8b0f033235ba038ca91256a0da42dc856d09ba0abc15582a505620a2419c833f06664b8c0df81d303a201b402f807125d2) (ReplayFast.packedGroup 6 0x120444e82a5112a0fc413c807105120cfc199877b1f1a08347a581f700fe14ac05385bb0d6a192c32786530b1a1d6432f872b023210b413488a50c1214e4455500b85620aac1578ae5022a1eb4152889504f201c426c833f0666105c20a8f8d03ee14fc2dd859b021a228407885ea9f1b1dec44e886d0136061c0428a7a96ff0cfc1998f4b03ee01fc295906495cb012c20b8050956f2adc572841705620a9415782790ac201c419c83330b760e1c7f4822905922cce3bf80390f652b9655b82b1054a0abc13c856100e20ce419985bb070e08a4572803f1342232420c90e505912b963da87b3007a0b243b3841921c92ade15882a5055e09e42b08071067e0ccc0fb819d15222adc5728b230f521ed4298803d0f8210643b34b23807e268443984190a6223c2572c7b9007e238a55bcd2d1522105c04d8ab7159f1ea401c8776956f07ac5f284f118192a466fc81a31a7528de04289568ac31ebc63f8039082e1df20ced2b1030e00fc01c8873082e1dda08ac27900e20a94158833f06660454086819d03ee2a4412090a70d6a17ac0cd826d157a079c437419d85620a9408a810d00e2090413c84dd06720ccc2dd90a70d6a17ac2d5860b033609b41648ad311590456038856104f201c415282b1022a06724f9c8bf209a1df22b0c59b0b75090655b8ad4833b231c35a8ab7030e09b444985eb1e960574084411580e22a84067827909ba136415282b105120ce419f8333214e1ad455b819b033a27cc5678abd04820454548853f0aa6106420884150ac2074c1cb8079158a460c560929114c1045629581f703ce1ea4437826d146e197c08a4ab795ca091455d427980e209e42dd4a91959a2c8c581427984f20aac157882905621e8c038828906720cfc5488345081a1024205840707e2012c3b8882f10860684550848104220744067805f1f192a4615782b1156e2a4495a805095232adc13c82ab055e20a403882a505622a442cd8345109a429c41984d90832105c421853f06d220bc296918315f22c8e1228b32956f0abc4198279055620a403884d9054a0ac419f833300962a8485380e71522166c8058345082210541cb883106d220bc220918315f2109c122883f07162c8a554c771009620cc3d1882b02121fcc04c80ed010629da548c7a3021a4b4c5528aa9048a2ada13cc2af05621e8c0b582ab10520a94415807105120ce419f8333068a19944198a910b1a2dfc20b840f082a1dc4418884304221884805859b10764b4c23b90bb105a08a417c82cd04f142ee16485d50b86134c41f500b90861dc441984d9109a14fc29681f7104a026c042914917ed2dfe3d18665106605ac41584dd06d220bc240803b0ee210642098843106218847288229105a0b242e184d3107e175409884950b5604242344a9180e216ea4fbc26f04a333fc2278d028187343466b82451a5501c615782b100e2030c3d18251068a199620684090b731dc41e4c03b105d094615782b101861e8c038834507e210341288409090220ba128c0c3055e1dc4155882905621e8c03892b709b20a2419c833f0816101c42182110342074c0e8852100be15ec7c680d7106d068641888430ee2136403c88230a4a01a42898a708187030c2fd8071256e16e42b684dd09b20abc15582a505620a2419c833f066609441a283f1081a10242058407079226840d086650bd604243548b7f01ce038c2bd852103a604b409585d925ad1aa64d086b50efa22bc45f820d090213e456481770486214c7c6805f03a1199635a80eb0cc211b445788bf06b613e4332841d84862b220d0c40d0812268435a840b21ee043420e85eb048608fc9638163012a198445c88bf10de11dc29781a08cc309c41368ae68bd717ac558465d899244fc2f5caa503362a9a264c3870992330c265c1a319c913260cc862284a322543d68345081a102420589a11132132445240c380e24adc2dc82af05560a9415882890666030c1a2840d0812102c1e482511342226445284c911290946199828905620a9415582af0b724adc03880c3081a102420583c913420944944861911f6252446384c989f244fa128d2b706660a2415882a505560abc2dc80710186103420483c913421ad420e823f04a223ec46392cb227d10765688abb230609bc45743c980e2101c20683f1056217ac3db42518b720ccc30c852b00e24104204840b081a4adc2b682a50512268412881a1019e2dfc95788ae84a301c4204840d0b72131423b848125da23ac20e843f08cd06864d0811b0cba1984352872704a20684457842d117d06864d0913f2596066c3c0887313ee0c0488740c390561e8c414884d02d626148208619081a10241ed840b104a1dc441788430602080c240803b2306188489f8af9048608fc8864071a56e16e42b684dd055e0aac15282b105120ccc03884c3098a06840618829106612f425b84b1109a20ec41f86152176173c2e1882d0b1221241668427212e179c07587510cbe110c0678116818701c41a284cb0992130c2dc856d09ba0aac15282890666030c44a889d097a12dc25888ab1142228c30a90bb0b9e170c44b858911520be416984270bce119c3ab83691fc6105c106877a81870ccc14482b1054a0aac157856d0b724adc03881a1068a445c1e484bd01850f2635a88b304522dfc46680e3025e04ac48884b5101d)) (q (ReplayFast.packedGroup 6 0x3c5a801c215062a07da504c14900e916a62328a090c2e16a276cc72f1db24bfa7a3c26f031d18e60f590030c723d1a641c1990346320a6cacd95048e357a9afc1a319314d763af86fd08b94d6e20186bea58b0d740418c46879f0d741fa83ce93df0d74962498d8806262206cc57901b218fa4c4c4b9269d261e4c68987094a129c4c44987931a261c25689ee931b128c25484ab1319258e1fd83ff12c54d6616285daa6af05b438953558af611029a9c1a32595146e28d851905e63eec2fa807922d2182c91c5351868e3884354534f8c363d5a9a6c2ed0af94d2e473934110bd4d26455889d0ffe4d144365347a57a05dc3fb886b10ba4d161838f20a687239c42f889f268305dc3544aa993422a4a069c0d101a6227a2dcc1110b722aa299fc22303554cf603885be8d5347cc8c1837906ea35fa23ec47d0d5147ce5608d6f033e34c2549ca9d23e62a4a99dca6114de066c5314f3f87f6128c79f471f8c361c7a4b6c479090225b22ddc57b0b754ce615781aa8e23128c23c870d0dc61c4299bcaad15620dcc55551db8332066c5794e2f83ce07b45ea4e21993a2a445714c9d8332066c5944c95a3b635d2647cc8f1c4238ba219cc97193a10cc64a4cb198de32c41228c96a32b05dc5508b6f033e2d8283dc1771fdd2e765ba9195173927065c68bb1038e2daa4dfc61b05fe41ec91b49bd937a127425189c0937b26fc24d89bca66b00fc08d53338c3612e42ca8f56a663174c2fb457d855615f412c523d8616181272cce590289355e6ab84ed24794cbe51e8396937710441a245af8b5e066c2dd81ad13752bbe5778abd1a5a2bcc0d6838503364cb61b9882ea40f158c27f9206a2c7032c8b1532b9a5a2af40d6819b105d4ca62d293278626185a836c20920d94c968918dd8a647102420b8098a6430f641cb531f823a0422617c40d185d4c762278420a63718ac32b80fc899b140c87284cd0a894c660a480e28d230af434853179f62030498ac4130a494c4e00f801509ce2a72044c3a51dc5014e0298023014202243155311859a08a435c930f8d5e0b02986cdd303323fba985c20705aa0cba519c0a514664522984c28f01e2045a983c209095a41b27a0c30f14b137661708dd887e718741f98f40a60b173c7a15303880e0d12980cfad16214206198833b03e93f3680183cd1f9a4202617c093185d3d2610a8f4903514bfe0f39042a5fb0a7c141833104b14bee11080bca5f301c413e85a6a5ef09bc7d052f580a2012c20b8382a2cb459407352f3826a28d409c52f186760cfc12c4f0787423c1a977c43f0ad54bb60588098a22f43dc4c24fc781963f1a4b5c4b9222d1c5625c896a8cb71c5417e84bb01de411c32d52eb8202058a974c22305420972836cfa700ca41b2973c60b0a06150281cc61d05fa40e213dc28d030e09ea971c40322154b861fa83d2a5bb15d495741a789ee069c89350579f3a00f427c90569e43130404385331e414b6e15681a884d3427c043830704d13c661fb8f18828b12b416f814499130c0c25f815a98c700ec1478481023131866318c8918c14b6618e8614a5af14848798524a5ab0c3452c52d38c4218744a352bba1a63e7c6c052b7a092017477945658aca10fc2144f7985be3de21fec61b0a5e0ff47ab504f82d212b4827870ea563088c8594f3f88f20d3479f4f6b89ea3dac89752af852e16da952c21109ea3c72948c427088549ee03a83bc9eb7019c7ad52658b9e04e28ccc4d50cde3e428c6c57b0b8145fe2bd9138a2930bf40ac51178b1e1812887c57b0b79442e0408203014d43ee076828f0231436e23d92a4988b059c1fc808318893f0620f84af2215311625f8650987b08dc2d6842f0aea162c1a680d9194130c6158812697973f04368837a946b0c440b1468d979630c421a8439187a1a3462249b78a7a07e2191c3230642436a4ccc4131469264e7ef82ef00ed01f6172807c92df0ac42de496b8b2a18124b2c965132625bc07d896a932703b407789b692cb26644b280f11325438e1fe854c87a712dc1e9501782d6120c3894f4f8b3616f2712c4bb01f6438a402c3131009360620290fa96d32da45298e2503962e2a5b4cd8116d207246a34a53838e07145d546a9852a294a294c39d0a2e0d342948ba28b9b037409444fd880e3d3a152c3c503ce0d0a13ac05d04e909e600a801b14c109062e681bd0bf6076c27e41158b2a2202038c115147a0aac1528071112a0ac43d7811504f20abc1448339067e01441a283f1081a102c3544071822a09e403882af05560a94158834507e21034204840b0b762b9473382410ef6229480b84f91131405e1068adf16fe3cbe0c3886c84831ad41208aa104da039c2f5844108c60432765c7ad0f821ed427c90a69ccf26847978766991309c46444e038cc21ad2583cb0703363b2c1228e66960f380c1228dc895732c1c80b8ab8a21b083c1038864a0cb21e4489852f12394156613822924c9402e26c81731222409c6134b078cc209dc5834f7d9166061c43c4ab7a5621eba08ac1150689182629c81f684d33df40ad411584f20aac1588115156e1eb493d803f0ef6105c44c411585620abc572827900e213641558115113a402c1b4889904d2106420988a5072e226c27c8b0f162e2c741a692190716227c82a88a284d30ac415582af15ca04543d6900b1132) (q (ReplayFast.packedGroup 6 0x1f8c255906c8def0fec1a684a308f210f437c86f71ee21b4c1bf88750152467c03487ce90eb1e4427a87949097188430f8942908b237c42b88e70f02201c3ed88eb11e2129c25d84710a263d5221dc10f009e10ec6da8fe50b0d210641a922109560fec1a6885f13161e2a41ac6a9106a068c0cc8dd4906b20e4587443b809e043c21d882f106220dc3b889650f460d3401d8aaa8877043c21d42ab809e043c96488350b7105be8ee8ca702de158c2f6858305560ba468e483d863a0c3c2ed4839a596460a41ad2c707751fc625f82688aa3083c2a847e18a62021495d8793981606645fb47898a6202145e64783830e14c4605477982ce05b44ad46f5861a0a0a0b7c5ed23ba158c2c182ab02de16fa35fc31f0139138653d8a87033629e221dce670776380c96387ae8777399c2f5416f8bda13fc29091dd194e0ba42b1858305560bec0b7825d0c1a0b1c2ed436784221de217dc3b1068909ee53d8ae3079a2b620b8ca9319062a5a0b7cca704264b9c10e821b039a158c2f6858309fe14840b791dd05d20aac284856d0b8605c42ed93030b3616741dd8a5109c2095c1b383f1019e026c027827b05f624bc44088eb121e1e3441d853109f2021462842fb81360aac21d810d2546491c355863f125224644478797128a11c425384b705f51aae3f492c30fb61f443ef853109f23a8221dcc3122761e7c403880f258e27ba13dc15102ce10ec099810f09764a8c3c987cb04f624344f788e684f711c435f4171994e084c973821d043607342b185ed0b06163427f852102de477417482ab0a1215b40b8827b02a2138412b80cf077615ac203840f06d210ec2cf8469133603ac08492a30d5510ee0a88097125e2204475890f0f1a20ec29884f906570204628427b82e217b427f8521194e07340b791dd05d2158c2f68583055613fc284856d09c2095c06783bb0ad6103c13d863f0656166c40a812b0fc90cae2f685090ada481c4c1812f065509ee2f68935103a266c4c14171994e087410d82130ac617b42c184ff0a4205bc8ee82e9055614242b685c30892095c067827b0baa16742709117068a1e0c1f88407009e05c421d89291232223c3cb893f128a11c425b849b05f510ee31f87e108e212943c487510ea61bd4393843b083e24e44778f9d107d1f86408812b0fc505c6224815102ce12ec09a810f25461e4c30e87cb0fc20c0c0ab86730e9a05c43c489208fc322f445b87d3893645523e5c15108924b1c07d87ae8f2723dc48c88c501f627ba13dd1dd194e0ba42b185ed0b060aac12b80cf043a086c10981fd02de13fc2c685210a1215b42e19207130604bc1a2930314a20fc413d913309c203ac19586ab87a618fc48c894f268a223a1e9c7ef0fa24d143ef432b903a18fc3e4427b84f611c419587cb0d561e4c18287150eba1d843a686e70f1226bc4ce89b112ba021429983d28f9711c40b384bb01f61afc4ed89b913ba27544f0896113c60d74299808109f23c62195c47106561e4c0b384bb0d7e27744ea934513c51e4e4d3897286570cac35583050e2a12e4238875d0ebe1d3437e845d0f1226bc1ae89b08f1312942f146ab936a18fc4bc432b88e2059c25d83030d7e055c4bb8f7b094e389419586bc84f71e2425d879301f60c0c0ab86750cf21aac3b18715138609ec4eb4793930218fc4ef478992ea18fc4d946bf8c3a129435f47838706103c91246bf8d7e1d342f1477382da11cc9ad416f8ac617b42c191dd0556329c17484ff1a3a14840b7878306921dcc19a8313063e074403981328f070d2427f85ed0ac6176c16387739dc20eea0b7c5ed09fe158c2c191dd0556329c1748d1d0a4214242b6840708260edc207816f0bb6481c4c1853f058e04bc79a833721ea039402780cf186216fc425863f01d616343f887cb0fa64d143f0416f89fe14842078413080e0fc4969834b05d20aac284899b131e1b0c19b825d009e150c0fe85bf0b3a212c3b990f5019e05bc45a887b106a1e2448a8779851a061c82b416f8b8605bc2ea87930f06220c43f888710721de23c9c9250f2624c449d8839894a05b48aa47838a6215349a8872310821d340b8477391da23a447288750f0623cc25b8471111505be0b7883d108a20e4413877308e612dc445c4a505f714c47aa416f868e1aa49a889f505f6220c43f8779111611cc25b84a509f205ba17dc53111ae2304492893105a60bec14684a51fc64332425c8f9128e246c448884b0a624d424c7c2ab131d347627f85ed0ac6087c52b825d0bb6263e30685be931700f4836498389fe17b42b185db0262481a4bfca570bb5256635492cb15bd25562d585be92a3114c13b88b88e771cec4ac8951010e25524bbc98b131e25dc4bf8983060a3c8268dc4f31591341667e84e71a09343e2798d0e9923324479b4caf9d86139c7404cab9afa13a474c49ab999e13a468e49a99a2e346c1e38be2934f26a44d389ab096e0fd430e904e994f3cdc27f8c918bda26ec2914c8185c2095a152cc81192232bc65382a519554d8601f9193a3e62c3c0cd8ad6a237446c2418f839f06045a7fec3751ff92ce659c81c917e9091e5ce8247048a2d128c8c59d217115a62b4839a81bf0aa406f4ce580520dd41e2903e99bb33942738cdca02b464480a8d309e2f13e48c94ed9806a3b62020c26d008129060f28a41005a) (ReplayFast.packedGroup 6 0xf4c97343ed864a28f41b542ab81ba1112149cf4309860c941e98193254e059c9a680710b1a13642e183ef05260e641f685d3265e103402785c1231a1e4c30d830b247a0aac3b187590cf2141c867852f0f211e4e48588fb12560e561a6883485274a9c0b383251e86130c9a6858d0b860e5409a88f91156224c4a48293060e18840ab8679261621ac37dc51f00e607521e9c40b06890c967a184c3269a01c426e85ab0b1a13642e1836d064a177c0b982e7061a0a0407583450f26151404e83d32692059c95388f9123a224c6138307010e055c7bd86790df6213414987f51cda21ac9a38a0f26151fd6149891d1126021c18384d90a8a239448d823f17ed1bee26c8545061a09740fe92d525d221ac47282d5142a1bec5fb43d3813a13642a2830d050203ac12e817306da205c40a8821101e1ffc25787fb07a6309c18485330fe64b5497482210fee20643b682d502da02144a9823917ed1e4e3fa8fbf013243940fc43d3901e20841f881fd09b2151404e87fb061214cc30287610c7a1c9c1e9876d010a1e4c05348918332302a1e9c225112210b440c43259e86130c9a684dd0b56163426c85c30ba60c9417b8335062a151404e83d322ba2054410880f0ffe1fec25c8533099a1fcc10089bf1496284c0f28a42899b01c40d543d380e206ac953816709b215149a683d311ba2474455884d1126080404384cd246e3dec8a444cd82f6283a1e9c1670c3648f43b187590cf20f4c28380870a6613345fb8c0b185a225c416823f032a1bee11c86b68a0f21b44128931041e081c4448e6d109d1336043914887a7233444e883310f2080491b43258986174c7a1934d00e213742d5858d0b860a040758507064a059c95386fb124a186c185923d0ec61d6433c815b00fe13340fc83d326920bcc12e81fd12624d144669237106524c64389237104924962c688dd123a22ac3f7884d05fa0b341798293123639b47df886b112602749a38087036a2f9a48dc91d02ce43944a492a91ef6056c03f808703f2224a37dc32509863d0c03884dd0b56170c48d88dd123a1fbc179825d25d2086c10a90e511ca21ac449809d010e1bea48dc4dd0b5601c414080eb0b1a23e2192cf4309864d3403884dd0b5616342e1915d102a20843e4880f0ffe0bfc25c82f30c0a09743ac83250fe64ba410d8215044243943fb809d11ca1fec3b680850df706d460f432583fa186c17f923702da287c192876d044a20622acc0712319141e26185d3027b04f409944c780e2170222ec45d0dfa19d2261cf4300e213742d5858d09b2170c2ed85d9061a0a04075855926061bec0978a510986131c28388f7126a207448c847306ba4d7491e44c78f921f9426192c30fb648f4239935c8987130c26345078df61564981858d0b8612b4528891b098f131c25c84bd0a0e23aa48dcf4309b213742ed85ab061a01c414085592606294425681690df6186c075858d0b8621fc91e875d0e9a44540d7487f902a203c35e88068df7136426e85d91e8616ac03885db061a0a042ac80eb0b1a24dc410894f0976059c37d46bd88e60d741fa86bc8df71874981891d025e29441a287ef11f60fc4256847306ba1af637d86bc8ab313742d58f4300e213642ed830d050203ac2ec858d0b861564097891510fe23e443587ef2126253a48ac80b121623e6953830b238d145e2898517128923ce64d8c731ac6369246bc8d710ed23b642188f110ca4d0445248e9881a013a472d06520a214cc29889488a0f243c407891d08e6141a46bc82510da213c3bb8971111d230662b8b41075630e245ac76d0f324d146324891813e103420b8c65100e23ec9a2887290ff1fdc40e90930f9121d6426892b10d641ec455484588f211cc48f457d87be0d122acc2e3025e454c7708e18887712a425587ec88630eac8a2933b075300f43ba42ab8b1a0f3c305843b214201c4155836b02de170c2f7857d10ea15649738215009e10c42e98845106a0ea447f880b0f0a242c48184790806126c2834845906220dc3bc89bd107621341fd887e88631564973821503fa182c2c685c3108a10c441a83fb106e1de441d884d094621fe23c898890eb182c26c825d062a40d497348458c1616342e181fd0ab24b9c1d48215086115662aa83448863202c480890b119620c444d8167097626fa1e7c58d0556158c214816f0b8621141e7859d0b064c1444343cf86d610ec43a8431123e204447f8963125611cc25d923d0752141c3b0855908160e7c37383cf121910c61a684790862202c48087851216059c4c648759d7e0dcc74e43a987f60d3448f878b1022248c495847302da12ec91e89890ec20ea439390dc908b3eb4745443b91be239c3c0880711d623ec251816d07fe12ec238934e85570dac2b1810f08763c8c2d585a70c1a0d141558845115e201c47580fb1a4213a466a42ab80e2043c99f840b009e30c415548458836220c43a924b108921d62b1887510fe013440685891117173c443c5d10275220e01b81ad1862399c33287a290eb21d40679137009a21fe0d691831c42068243ac875009a039454f487580e230c402781ab042a211604b86f9a3560fba37bc90910b24c1c3ee443b8ada10ec0d68037009a0ab46da933f0356161c91681fd0436033c06d88450dee23fc42c87850fba100c253906c8def0fec37b885f0f16))))) (q (q (q (ReplayFast.packedGroup 6 0x1c0c0e28ea910d600d451088f8929f059c52e8bc7038a410c8c5894783ba40046f54941998205bc65d445d8dde18d42128423006200b401a847108ba055249dc29301ea34fc2788e0902de13b470047f582661fd449d8c7902922ddc00d8d769277007c6bb47f58032008400e8ca28ecb13742148cae8d4313cc740450789b2137422dc4970bbd0e9e149928e81eb051c953829309ba13642e183a701ea176c22d810f118e22e491e87630eca1d6433c928f115a1a843e580df112a0b34185861b02ce437c03f87f505120ab47a58fe303be141a3fac1250dfb037409946a1a55633ea22dc4d909ba03d42ef84850bb60e9c21781470526170c14280eb207a042c1518283221e0bdc953816711f2055c49b889311ba253433986751ef6187c23a86af0c761bf422d80cd08461bc43508231059a0a5c35b82c30b6607741228d3e81eb0a4c07a84c38986043a07ac2b5074e051c95381670526170c14288c71172186c185923d0ec61d9433c843d01ea1f2c06f889521be1fd4947893180b248223fac07f1a5a34fc11c823f058e3f8c0fe81df03ea21ba2b4c239047e1c7a21ec28511f2231a1d3c1470526097c181810f074e24dc07d8ced04c215a449b92a702ae19cc33a874d0c761fd42b689310af610f44a6493189ba13642e185d9129e04bc0d787ee8feb4a1c66b456989ba13642ed88dd045215a445546f381c2096a1d3c5c3074e23e221ec4750b650e9e13683259a7e13cc6ed41478526170c40a8821064a0a1440083050b2a1c543af865f0de61fd40a3879f258e11dc1479309023233b466b80cf0332090c3f987ff054e32020a3c2931042051c40883250de61fd440a85c3050a200418287150eca165430d80df0ffe10f413683a70e06379221ec28510020a2c50e8ced19ae08fc7f18cfb03ba07040ca87fb0fee1fcc1568f40874f205414288010b2a09b42288d3f087a090c1228c61087e0e9a3fac815050a20042ca8d0d0e06395c228901308791bce40a85c310420a4c192828510020c1438a87650b2a051c408861b09ba13642ed915d0de64b1c3cf80df0ffe0b341458229149e373470b8d671fc607f40e081950fee1fcc73692db00862064108876c8e0743dc1a246f3a2ba0a144008d0d04521ffc2b4c58104b603840994325828e2044410861b102a12e414984dd09b2170c075903d021e042c3fd825f05460c2437a85db0bbe457488784851036163c23a896b0ebe1d9431d86fd08b60c946e68e1703ce06d473887f7099b39b42a04325819a108c37886a104620a5c16685b3147209147f18d3f03ba35520a3c821102a0a4c26e84d9085e10a419281470bbe205c20f843d050a130e7f886f4887b205408788010b2a398c1dfcdf504da347a192c821102a0a4c26e84d90b86176c40e832500e21bd40878801060a165438a875d0ebe1d3432f83bf0ada15e48b087fe877f1bd4400881d08e210bc26e83a70b120b840d782570f92033c06d93090f3d0c9640e842f102a13742c1881b0ade163c19283a72542043a1d3ce731c120a14695826d10010c96085879f050a4b1c695414789ba10bc214881508e2208430d84b90526170c2e9915d05fe0c9440d858f12d61d743af87631e3e1bcc31d865f21b61ffc0a3810b0f3e0a1496390cb053a347c21b8116828f0bb4217922d0552033c06d82590f9215b42f6816905a2129c3898147087a0fc402f83a7077e202a192c821102a0a4c192859510020a146da810a864b4d343ff85d322ba0a4c192810f100208a468692c71b6a1e7a192c5c31042205425c85d322ba0bfc3028763269a1ffc03884710c360a4c142828301d640f40858331066a1fec4b785ed0fea074c94b880f0fee133429981b50fe64d1c6a8429389ba170c2c685ab1e8601c426183250526205441084b90c3615a440884710e06174c8ae82ff0c0a1d8c3fad303068a202c1f8840d09464d5c3b6470388e2208425c84dd09b2170c2ef8817061a126c20f8281091a03ac88487028ad30a4c410881509720c942618f4300e213742d5858d09b215ec3fa85df0ad20c342228281026a037408547f58af6186c9a687ff0b86174c981915d068a202c17f82cd08161034223860510321db4067875d0eca08440b68f1f1fc63ea414a87c901ba1e7a149c4c31e8601c426e85ab0b1a170c1498315050203ac49887f50ab223e4495493187e20d123fac4dd0b563d0c0388293062a0a0407581670986163426c85c30fea177c1738fbf11f224dc4a08949122b11c424d86211f811fd626e8f430b5601c41498315050203ac9538167064a130c2c685c30ba64c0c1a2840b11f2245449b88dd1292128c23882fd0c4241621f6c3d707b207e2149cf43098601c414985ef0b810a4e953832509863d0c03884dd0b5616342e187f5052624c42e9830d0502097409a80eb021607f41f688f91282224c426830725d208840ab8949012e1e64339867707de020420287010c7a0e24052848f00be126c880892a92630c943fa84dd09b2177c51e836b068a103404b8845892e0fba1e7c471108a23aa149c32507a60c947a184dd0b5601c414980eb05020c3451e836b05ee44cc0c984c30fea4a9c0b3934d0b1a170c1a28407081a17048c6804f0bda0f3c3c981d30c3648f447687590a5e141a149c32507da1fd41498925812e246e20683448feb) (ReplayFast.packedGroup 6 0x130e449858f111911760ab8fff0585116e46e858f11b10efe07a823b028e0a4c08782d7050e1c0c21e9013077d10f6227845319e50efe67a8db50f9508ee07a829304760a1416b933d050d08ee07a829309ba136481e810f02160a8c37a82830bb60cc419a823b0bda074c6da83bf087a163c46e81b5112510f646c81b5111908ee149810f02160a8c141833505ee1bd481e80eb01ea051c953816712de4bf4266823b0352116c30d858f11b2223421e884688b7059c46e8893129a213430f843d8402411c91b423b81ea0a4c085896f021e4bf4266870300c63adc11d8231089e0d461a88243048a32a21a8cd8318d508ee75b845a846332c46ca82431961018e07a8147254e059c14985c300c608c4227823b207a043c08582a30dea0a0c19a8351087a4bf422e90131abe39842618eb7192e0924266c8ab0b1e229a261cdc31abe06a457e84c303322132261c58f11b2223442388a703ce07744df445d852603d403182310476043c08582a305061bd421e833506a2113c6968e0f1a86116c75b81a915d60664426858f108d116e26e914e887b0a4c07a8063046208ec085810f05461bd41418331066a0d4426c84dd0bb6113c2f681d3077e10f46a184ed1c2110f621e90131cbd10f60e390131abd0efe435858f10cd0d4626c84dd0bb6113c4b7910f0bda10a472f84ed1abd08ee22784592026340a118c06301ea051c14982310e0608ea16bc58f0b26231a143c94d0b2a230a11dc28519fe08ec3e588c70b1e36d4461423180c603d414984dd09b240f4087810b05461bd414185db06620cd43818e0b1ab608c4449858f111a25bc2f68e5303a6071c42742319b7e382c26c81e703ca3954612857d0a89018e07a829309ba13640318231207a043c085888105461bd42ed88d10e06382c6df81b503ce21842668e54847733fc13b8dbe80c703d414984dd09b2018c118810f02160a8c37a845a81e7033c2b6857b0afe037449a88a10fca0a2c16c86a7035d018e07a829300c608ec81e828511720a1c079805b00b23832143cbd717fd03ce2e18147126e018c11d81f90a5641f43b1867906164a9c0ab8293047640f414288b900c63d2c07a814701e609dc0768d2f1b821ef416b8fd3024a0064242921b16f508ee031893701ea051c95382930b86220411d830b18262ffc0f3907d0ec619e40ad80eb04ee0a1a11dc1471102021c040890f12361e32118c23b126d018e07a8147052601fc031823106a240f41d34351800e24dc18592a70b860a1445c859101e624cc680815b00e23eb433c85bd1a0e1d8c9038607090a3b9a031c07f028e24dc18580f5254e0a4c26e84d90b86437c33986770cf21abc31e87630c0e14ac1d3903d050a22e42c8893300c607dc187883d11a24d3416082cd1141018e10b821304321e34430892f00c63b42118c23101ea0a4c1a882d7074f249404e42d7828e24dc185861b01ea4a9c0b3829309ba13642e181db207a0a1445c8591126601c42de856d074e14242f6816f240e176c49a883d0afe04bc45087e505160b5c7bc874b0eae1d647f1860703fa14ac0fb43a7874e3eb46e343a7806a09dc3178cf11a0e1a3c8da43519a5e00d431587451dae0f0404e81db207a1c74663423181ea0a4c1188344847b0a9c8b0423b850a22e42c8933d126508c649b84d9264623ac11883c10132104c20c8901213224bc1a8852d1c9508c699188eb0002243c1b28407081a1b3c48080971e160d440ed903d19fa1c746de40f9883214fa07ac29301ea37340a3823101f2043c68680fb258e1ef495385c3126e48f43818e570ec619e43ae870101e6359c70b90df202601fc0f280591cc622047a58127047a08ec1b78049233a05f441d423d81f203d4149810f1a1a4b1c0a3823101f61ef495385c3126e48f43b1867921be01fc6e68e1703ca22047a58263024a07e4295827302ce037c06e88a102661f9416b8a5703fa1c7a11dc8eb123e08ec7268e5d069a3b8a118c0f5052603e40878d0d1172404c73184510e06395a07cc29301ea051c2e1828502160a8c141833105ee1bd407592a711f2055c09988dd0ce64a8c35788ab059a0b0207ac147052603d411880f909860ad426e8429254e170c142843d118e22e4064923d0ec619e486f823d08a21c0c71489311bc908f671889311be903e60a392a70b860a4c07a8231056a097c087928501f624dc91e87630cf209b469f8d2d01f2137421483bf0606059c86f823d0042376a11ec059019a18c450c8ef503d6077c2b482328477170c1c48497125a126c24742318526137407a84290b86051c11d823104be043c099823d11a203ec942423d84524a1407680fb0f7a228406d9137245908ee06280c9019a32cc47c8d1f02662374085822b01b622aa118c4d909ba176c14985070462363c11d8eb90bda13c475e423b89da363a118c29301ea136426e85df074e1d942428147254e01743fa893b0266117434386930d3e08c411a82cd05fa250451d823d18f208ec4a3423d94760bf416684d909ba176c95385c30292253c2f68db1047a251e4a381b51da61c0c6c2494780ba059c8c589470371253e5bb805d254e059c0ea8da7039206e443592ff03ba23e44df900692834a9c26c84dd0bbe121402e845d0d3e08d417e8231059a1a4c2e182390486091427689410292253c0b781d51782)) (q (ReplayFast.packedGroup 6 0x2ffa0f1c81501da1ef417e816704c60a4c0f180bb0382025c440830ba242304a0f1ce13148e29140fb82cb11020afc0f18ff885270a4c0fb8881030e07940f3883b1f4630b2149c0bb0382220404b81e504c3079c61641c1817607e410a9323009d03d60ad806301e6183414088b90c16205406188d105fa03d46788cc719b634240f3888103ee492c10a82170432218441d878d125e071c0e1828d033619a207ac4dd01e6056c031860d0502169c06188d1117208a4450934d126a20542e180f5038234b207ac0c311a21374079815b00c6183414085a7117208a4450934d126a13642ee8703045a182c40a85c301ea0706130813302ce0bac12b825904ba03842b681fd123e129481c40f5890a337c6749013092e338c670842500ba0f1480840f382b6030c468881502ce018c2e18285117203d4499813b0b9e24d4079829304522284185813305d64a8c12b82590f7a0524070856d051e247c0b79285094a0754137903910c20704661430b9a5a09bc67d42938b86030c07a893300c604ec2e780f311a224d41698703102a33fc24282fd0b860b0424b86b11a0219e47e9815281e7234449a82d3050a22e440a84dd01da1ef44b791370ada033c14980f3123e1624252880d0bce3e5c3f24293902a0a1445c80ed0f7a23440ddc2291142203409940f582b6030c03181bb01ea173c09d40f58b5a0a1445c88d109ba24d414988a10b0a08a42b880f4852716b411b41bb8b5a056c06180630276173c1498237126a16b426e81bb11410a4e14288b911a208a445082378266077e26e82eb04ae3dd412c415b902a030c46882fd00c61374199833f067201c4499815b0f7a077c450829f054e22e496385a7107608ec11b82d1059e1f9443081d100da012c32e423b8402083c4408609125d08de30f84c90d75077e0ad87bd00e224cc30f833f0666205406188d105fa018c16681df050a0a842c6860b107607dc44082011ebe13dc27d892f216623aa0efc23702b61ef403889330186234403184dd11724b1c114813b0b9e24d40ddc585217d056e03889330186234403184dd05460aa445c85a7114208a409d85cf126a16142b88d0b01eb372c13b8e728187018c2e88935018606ec0ad92c70f7a077c03882a901e9077e06180630ba224d40dd815b258e1ef42b69161114215c489c8932837706ec061881500c60c4c2ea892d096a174449a849f0b86077c4998071050222e496383030f7a08e445082d90516051a11cc2e1254604d20efc1bb0186205403183130baa24b425a85d1126a127c2e1823911724b1c18182910f7a08ec0a382cb05b20b7c45092a30fc9051e30e81670bce1d2c3ab8f7b1fc605640fe807f03be051a11dc61d02ce0aa415688a110760b642f3874b0eae3dec7f181590402081c03f8881225a218211cc5d1126a18741898167050a44cc14082a10b1a182c6ec81f705120a8c41d88a111021ef416c830704023d7486541bb8186018c18985d5125a174449a849f09ba170c69681bb047224cc11d88b922660a041508dd905120a8c41d88a10b0a1ef416c8d530906444a11dcd2d09ba097c13682770b4e385a11ccd2d09ba01c414088b9258e09b43de8e15226e04d440680dd0b1106ee69680c300c6174449a84dd0ada056c45c92c704da09dc3de8e172272169a0adc285226616746ec80f5926615c445040c3818633142748cf68187205403185d5125a174449a80f5018622e42b68303096a127c2e181570ce61d347d685e28187018c40a80f51172030c66384f11a1503d62ea892d0ba224d424f831302ce13742e1828522660a042ce860b1bb207dc144893311421614440857105b20c1c11c8cea81870c0c12f85d5125a174449a849f0626059c2e180f519ba09840ad81bb1142030c16c860b0aee08e630e85e71a4a1d5c0f38fe3110207f40fb41bb89ba458412d807105520a9c06785a712661ef441d8cd70336446a0adc4b5126a127c15a856d02b619ec0ab82330ce61a6c3a687010d1e179c24782dd0375056e2b689350c3a059c26e823705b216142f380710e961d5c7bd8fe302b607f40ee807f028f0974840888081eb0c0c26e85d50736174449a82b504de330c67180cd01ea33ac1228ef711421a7c8b086ef00e23f542b7893281eb13742ea839b19c6330c49684b50ba224d424f82b509b2170c2b680f5046e0b642c485e7085e1d2c7ea91171f663dec3748cdf19c2056c76e8f8481eb08cc34f86ef1faa13b4217816f19cd018e14980f500c608e40a38285117209c41378cdc828f08ec0a38239126e0c2c953829309ba13642e180eb207a043c085888105461bd42ed88d1036a055c43086791cda1d8c497852f0c0d08ee0a38239126e0c2c07a8063254e0a4c26e84d90b8634b413788b9050a03ac08582a30dea176c468823b0a0e228211dc2a305060cc437a88d1050a03ac97e92a304ae16043f280cf123e129c95f423981ea018c0a392a70526137426c85c304760efc14280eb207a042c15186f50506176c17b8331066a1c0c809845b12de4d342f681d3099a1a9c11c88710a0e21b211cc0eb0472225c42882cf08b908e60758d2d047208fc22e8854847308e430d816705aa07fc2b486b703da47e2353cd47089e352a266c0eb254e237443588ab05aa117222dc10b01d64a9c22d813325461334283c2cd08b9) (q (ReplayFast.packedGroup 6 0x8dc0fc8239a1424a1211bc0c308ea08dc257834509b2018c2ea90f109ba0c4c2e8813d087a43dc1f882390556101c20784110a8617ac30c849f0b4e44cc14082a11bb20a241518ae503d21e8c9379060855711d430f84af1212202c9428877093e059c305830707de194404388fc8473030c23a861f046e0d1426c80630baa43c426e8313027a10f487b849d250a182c2d383ef05020a841518ae503821fcc4198707104908de03185d50ba210f41a283f10186205c49e893f02ce12ec30f8475046e240c25484d50e16190431d908f114604d40ab815503be0c1c181807f053e3d2c43742378186018c2ea8817097624f41a284d921e20c4c09e843d21ee101c2078411082624442838099047e42844d4413d887a0d141f880c300c6137426c85c301d6043c085831905460a0c305859d027a0e6c44385dd046e08e430e85850cce205c49e88a302ce12ec23a908f052e15c439f8f4d0e261f9c25282ab1241199e1f884af093e1a6c337847508e215a43539323082e199c0fc87951ef6433c446466f82ce127c257861d09aa1c2c7e0866f0c761a9c847889f088a033c06e87d505be3e42353c49f124e229c22282d9019e03747c887ea8d37206c3ff847505b2423c2b887368cd301a4304c03d2675181e250849d0fb9178e2988085189915a623a847311e9141e40b891111de24e42b4888484d31aac3e6423787e2137426c85dd127e252c11c84af0c3e11d42c28237080e103c208823f0bd508de40e8167121212747e08441125104f6031810f0632042c15182830b3a182c075843d068a030c2e185cf0baa404c2838269027a08da134c5e307e229442038411082608fc2d6884b0bd619a40b3860904d2249c30389168cd320443b684a502da21fa134c1670c1209a4491860712251826473887311c61e042528307188909a60b384f504d221f443c8607894a1af2134c167060e09a44868787094a020432845eb903a252c47b8919128a223c2b4c4f504d108de2f1810f02160a8c1f88237103a24a43f6894b1212059c25d84a303be187c38588a90c76436a11bc5e3021e042c1518569046e12ec2d6881b0f92202c205840903be206440387ff0a1e0c8627a8704846f043c08582a301d60fc411b85690642059c194881b10221ffc847856f0e6d178e23a8471124d16b625d84b7101d0c8630e856909aa1c2c38986410c761d54190881b211e1ffa190c15706420bf446d85e68ad3129425488fe8a0f137409980dd243e111221ec0630b1a10f40879295021510f6809843c899b1364203840b0a4110f62c68285068a43dc061806309b213241288801099a141c227843d0ad222cc2d68099013a104c20c80af25ae2da40ea88528b5b2f640f2808310de1df418e8577842e07d22b4c28520821034437809703ca2f62283c4c9050a33d46898507115e0d744599041081a21bc04b81e517b9141e4009323082e10242838bdc899b0d1487b84cd0185141e3be8083116513364a884591955132e1ba882e89934ae42648de508a237d2264c45308b2377a128c26f04ee0942253d2b913ee4a1211fc1f703f2085c04c41c18bd608fc0e043bf8f964b1c3cf41e9877e38840f485eb047f066426541e993ea212c22d820108ba34b40f484a701de206c3ff881909ee371411f8f5e894f212c3d687c30f8213dc8938dc50e8208fc7f1445d83ce476a22dc7fb01de1ea21dfc1c1087203bc40d87fb077e206221cc7c30f821ea41dfc4f71a9a366c0f38d36838317ac661819f19a1051e26e8587028e3fbc35488e6828f05c426e8587028e22649af8aa0828f13742c39185106a090c44f88a7087210d427d8ec081870d1403180c3021e0c6408582a30506182c0a381c103c734b40d6883b03c3476c55e819f1a99070640a8319050616342ce89330382220418383f10c3e059c0f1825d03520b2c41d829b047618dc7f1863d0e820efc49781e1225e0c2c99188ea877f48e4859878d11d600f488541e39102078c0d6883b05860c2e13081e503d62a42130c261033e068c5f242c38166025a131c1e503d637e2130cbf30332301a0f1c1ad110243dc40a883b03c2155c851840b11d6243c04e8839010e2a1a0f0c83b126624bc27b8b2903ce2b7a0e0c3f104be076c0fc900303ee085c10c807f2646026441d81fd0f1a24bc47583c10536195423f803d13d6069a0a3c0630186043c18c810b05460a0c30580f51102051c149815b82b606ee0dd826117fd06ee0f281eb1b91056e1858d2c828f018c061810f0632042c15182830c1603d44408eb70b3a24cc07588150b86051c0ad88d11a5a0c1c0dd88a104ae0bac12d82cb05da1f942b682c3126a1acc0d741bb860e187c0b38297059a0b0c35886ad0cf21adc0f0815282b724cc26e85d1264a24d42c288a10ae240946a94147902a018c061810f0632042c15182830c1603d444083071d6e167449985c302b623442e885d5264a24d449688a1093e0b642b884b5052e051a0adc03707e224cc30f881502ce0ad417e82b7036a218487a88a1052e056c12e81fd017618dc3c6863d2215056e177813281eb07040fb40f383f22202061c81500c613742e180c311a2056c079860d0c160a0445c85a701ea03b43de8c31068a06ec0f18d2d1b92098c0fb888103d62ffc149c0b1012d098e6e48d2d0176070404b888103d6) (ReplayFast.packedGroup 6 0x103c94284a70296264c458844f0efa1f5c0338b58857724cc41d892f0f1a070427b803725750a4e1ef84d9013610642a1423b87be08ea0d9c06323de0c7c87b80eb22760f7c2df81b304ba08ee0f880b3013506ce0319013063e0a0c2e1833b05960b140d581b311722344499883b05220be430f823b052609dc13882c1147e3fe2149c325037709b46b3819b1cd506ce07584c901ea4a3c6cb813d04da230c456882b0c3e11d414d82bb033606542da8a1b1eb904f672b84511cc503d6075895108b209446be8e99033620aa06ac1af095a3e5a031c0d500e2018c2df40c3842a06a497681f480c70354038813d068a43dc06180630c1a182c2ce81bb06fa03d40d982930a7b08540fb4293880e0aac37c41b3847e0aac149880f10f2244c310820503661e1c040845797aa2f4c0f38be0836722cc43c830102ce027c1108c6503660974239803700860b2c3dc90fb051e4382149c23f05560a4c8f5843d8cb61fec042876c852713645ec8bd317c20d741e28e2f17b621cc207839681eb0d1487b813d01aa018c306860b0b3a06ec1be80c309b2115c07a8293087a013c204840f0c6e0e5c0f486510a7a16b432d8bd103362f7a32dc08701061dda2d6cce1078e2f4a29ec78710f23df40408bd2887b04f406a8345018643dc031860b0b3a06ec306837d08ae2b9489b80cf01ea01c421e84dd09b2105c209840d017602dc2d6825d0b8217bc12a856d0a4216240ea80dd04d205a429e86512432196c1ae92cf1efa05dc661465b89ba136447b88e1247e215a328ccdf1996066c68a453d905e210c41988310c4210ec35e44579862115c20b840d038220bc4f7883288af136429e93230812103c0fc83970c6e194432d845700722b3c3c385310f21115e5538aad08ae2aba32dcab70e762f4a328cce919aa066455a463783f21fcc3b8884310662094298808317c114f61dd87a30ee220bc01d933686fb136420584110832105411f8397046e30c411c837d1cce2a9c5568aaf156a115e1e28f7c86fb16e43d1423980e24cfa11bc07103f74cfc0d341bb80c603542ce860b0c1a01c409e834521ee030c1df8c31006e03d414981bb0092010c99f82370ff6201c3b6881908e607ec407853106ba021462141fb8c42080c0b683f109b2170c20383ef101643c42e785d5103a4574254850f05a617a43a987550c7a1c9c38980a721c6115c0fd423787e213640b384bb01f621bc45f88af0efa1884239808125c6192c31e86e50e1a08dc459840707de22c487884a90b9e231211bc53125c106ee149803707e206ec0d381e901f621bc45f8237009e22bc206847309f222cc1be8f69213d08de26c84170812103c3be88b3072e020429892bb12ae08ae0cd8bf683d3136440087fb030e07a420b8409081e1db44078397146d07a640c8d2d100e13e41318c06834f106420a804e81ab04f421e834521ee030c03184dd01aa08ac0d3860d0c16169c0fc828105420a2414f82a308b62b9411b80ef08ee1fcc0f4840b083210544078e670eda201c1ae8085150508de57287a30f8611d40f4840b083210543dc8e6724da1ed41ae92cb162d069e11580d5027a10f41a290f70186018c14283bf034e0ab40938049008608dc07d88af0efa08e420592c5116508e645788c3117e06ac27a82151bf6315471c81e510dd08de400881b100e4cfc40c84f50a7a37ea0d3c285037608dc01b82391002206c14884750c6e1fec0c38201034e37ec40c84fb082a201a31bc291063a07e40fa853903fa206427b81a70a7b09b47354239806e03ec4618475047214f4437831d03f207d4820852b0a72085c45988bf0efa13dc04192ba8a7b0a6c01b81db040214f416585eb0c320cd486188bf09ee069c62a81e51c7117ae26c860f04ba155405d85430812013a29ec201060e0a6c30f816707e218dc7f1863d0e82442c893877d083222fa11cc16706660cfc19c82a91e96186444a823910dd08de14281bb024e0ccc19f833905523d2c30c823702ce03ec43788c3112a08e6183823910a605dc69f8bfb03ca355211cc3f109b207440e98509076e154c29088bf0ba23d9416688ac846f20043fd8e03030e34fc0d18dfa8457035409e843d068a43dc061806309b24c8c155831d0a0e42841ef81f10a720a149478099077e02c420980af024e06b496b833903a606ec11b80fb100e203c11587f6846f22cc457885304570d7452986a8837720ac07d87f281ab04f421e834500c6035499182ab063a141c85083df0a7202640588d23038206b493740d5827a10f403180d5063a07e40fa90a10a7a085410b8cd719da2f8c691819b0fe620cc041877081ab08dc09e843d068a43dc06180d519f60a146868cd71a2e33b45f1864100b221bc43887fb111a0c0c148822d045212ec23a928110da055c0998675101a197c08c87a881ab08dc09e83450186018c26e860d0c16169c14082a105120a7c1518ae503821fcc3d1882d1052209406a8d2d1c5e33e206ac1bb036a08ac32d824301aa330c8c58bd0846f04f421e834500c613741898239046e17ac44686410b4e0a0415082a3108e2b940e0464199f633b40f28be28bd708e411b834509b2018c2ea90f1027a10f487b81f9136e42844d4891684730d140318313027a10f415582390a0f137430c81f72266169a155c097081a027211bc13d087a)))) (q (q (ReplayFast.packedGroup 6 0x1c8c3a685e50e1e15c42b7876b0ef61bcc3c545b388321ab20ddc1b30672018c8f790f709b206ec2058411082a43442a98cb9072e01e404d9013057e164c4308901121e22042d6c069010a451459f45938b26215c42e884f259e02147d68c408b2713641cb84dd16d2129c470835d11f9129e03491450b690afe3c687750f0e1e0415dc35d16d106ee2b681b300e20a2419c833f00c647bc29590f707e2137415d85cf0bda0e6c0e981bb0f1a1e443ca877508ea082c12684f70ee20a84156877d021a1d9c07884a6849b41a42db41bb857617b42e780630f3a15b40d98339067e074c26e839b00e2018c8f7852b063e43dc2e182bf049a0a7c15482a7021a2b9489d807f037509362e1852b06720cfc0e982bf02da13741cd807110960a2487b86a50d5e11d42d6824d117e235443288a50b260b3417c82092391093615f828900e21abc23a816d10960fc410886b90b2616cc39e87410e4e153c86e84f5049a214432d8896849b08440b6824d10aa0b3417c8fe2849b093428988cb081e232235cc071109622f441582ad035a0134204840f0d36134c45846af9096230c4a188d910ce093445345ad8b5a22fc46a8865114a08a42c981771acd1a9619c833f03a60a841518ae50d4a210c43288a50f8205dc01c86ae8d4b0a1407582a305420ce419f81d300e20a2429582110d7216b445388d910ce0b340bb86a48b5b11d427b85ad0b6d1ae65728071067e0fc426c8847107e1e8c23a84af0d7206847c5840700fe0f8235cc16d00e2212c29583f109b21ae2352c2a105462b940b684d900e2212c144852b07e21a94423883f0f4611d425786af0d73199401d8543106620bc7a5840f00fe0df441846af9f5a2b2a352c6a50f8611dc01c8f6f0d6a3f1455d46a588ea13dc95785ada0ce434a15fc16d00e2212c14483f1126624bc468886104220b3c2d688a1049a22e415082a310762b943de84f702ee00e4564424d859e08440b682f90452447c35c87270d4a1abc86e824d038e0afa2d6c07112660a2414f82a7117220ec17c84f71e390aee0d9807100c647bc29590f709ba161414f82a9054e0434572913b202601fc38281bb11720aec41d87bd0072380a0ddc10d01ea211c41587a30b2603c494240f58992070407a81bb118616b445f4705821a1e343be87710ece03c40e0470389b2148c3c6877d0f221e5c3c3877f0f021dd43bd835d0a2208a472947018ed639643cb46e78efa1dec3bf824f859a093a35dc6bb10c10bd6458890511960bd444d46bb90ca218c42c885f0c4212748aa46ad89b2103422a808f0a851a8e3ce92648ccf136429289450f2e2424333886889a3093c160c7d701aa2312127c2f9049e08a435186ad0581133e26784d1042d1ace454889b10a2424c3ea469b9166244c466889d05eb188410bc2f9262106ce031831f050647bc2df81b32276043410b840b0822106420a85530aaa4cfc027825d14ae04a40a58139019e01dc2e781d505ea27f44c3869b12661e5448b89070fd6252c2b4816d07e712dc1f9469b809e43dc1f8861f0d3611fc14b86b310821e1214bc83b106620c43e6829710451a6e47585690d351ace01e88410ded1a6e47188df0fb6215c14bc4b720b5085e031831f050606cc89d810d202616fc8f790f707e2170c425821708aa0a5c45f89430f220a442c9847502da1a6c82081f5225a244c10a8865096e210c35988f1081e2414269905b127204b43f446b388ea0d7401e84fb23711a6e2df894309b2150c444840911e21a6c42181870d6313ec6fd469b880e24144a184dd035a06ac93e811d0436448c22191c510ca229449180690aea2e7214bc4550b7e0a0c29584d9052e230c3ca869b0a86223420384090cde23d419288470d4f086c0d543258422061c14683248d371e5482081f5225a0854423866f081e23d4934804f09f200f458b466f90ce1e5426c890700f21494333c0690a262da42dacbc1089e2eca22ac4d9081a15dc2a142978b7e0a0c26e84d9052e13dc27a84550b2616d493781ad0356086c08e821510ae448c2a18899080e237c29291c50a2623ca2dac4d90812103c2a181f5225a085441180790a4a1dc441880690a262f0222ac82b239622ba14bc5bf10960a0c29583f109b2199c3be816d21a61c94393863b0cde150c2038409116222bc22a82970536225441581ad03560474891445588ea16dc2da856d088222dc251834d0e1a115473a466f88ea07d4840912d042a214c415829b224e16dc2b68259112a05dc6c8844f1afd199e23a82910b2631546fd8e390b6a079439e872721a6153c3bb81fd03e9085e42580632276043429588b9126624bc1488217107606b40d5821b023a012402181fd042a218489188eb0f1a220445084f502da434c18082d51e35085e148892f0a560fc426c84f7041e153c10b854311021024206818711d61e34192c03d1e2d085e391874d0e5a018c18f81f5225a085c430878d064a234432dc2f921f90c9603185c30ba204ac49a87e50a221c3a0d9c1b300c60c7c14191ef0a5608ec0d5825d05264344047832487a318f43738727014a0f441d290dc8ca3099c883463785361df43c8859309ee083c52d8dfb1eda39aa2d6c4f71bf6367c0cc92ba86fb493424e8ffa864b01fc2df90f700c6404c0ae82bb064a129c415432583821944572804f024a) (ReplayFast.packedGroup 6 0x18c26c84d10826148432d913b021a03ac3528843107620c4419882f0f9a188425b843b02d21af2352c22124a9196e87b80b3016202bc0d481d50659134603190f7063e03d43058239015a026c89d810d09ba169c03885c309a2013c08e865b0355199e05482110406222232dc04f00e243dc26c81fd0436448c2e0852300ea1c0c2b6816d0d360fcc30e851b1cb212b40d780650e9a218432ac857096e1dca28dc7cf25862da2056c4d903ee07e49258215015a148c19644d189ba03d42d3807100c6170c04d913b021a04a406781ad06510fce49a8869057623da194c0710f9a21242e082df058315b406a423981ea182c031831f21ee137420584110832105413e809b202644ec2d685e904ba295c19485a7021a08dc11c8129029604e42e782c110761dc44188833105e1f34424847302da10ec1f942c180c61064205831f01ea182c13e809b0b5a44ec2f48a5704ba137487b90130652169c11b810d0252052c09c85cf090a104403b82cb082a13641cb85c30a360ba416043298832102c18f860b04fa026c2ce92eb06510b062f490f709ba169c08685c1025215b406782c10dce195446484d111311956106816d007a20d435492cb267627fc58e8af31f1a3d648e945e989ba4be228dc0f50c16018c18f827d0b5a1064205809b2276404c20884d90bd23cdc29384410b9e17442f8813904ba196c28d45e981ea182c031831f04fa16b42ad45b789ba136442b88e10fb6424c47b45ad8832102c04d8411082a13641cb90f709ba45a410f855704460afc0d3832d0b26215c47088e30b5a21ca2c9c03d106a1aa4965933b15de388458b8b2715be2c740e583ab1329152e27d86a9164e071c579432d9076208c41982bb105d0ca620c8415009a104426e84d904ba06a42ad85090be2149c17482ef0b0a038c2208147106e21243e680d9105109f610c81f683770c7c19f827d03ee06ce04d913a81eb018c18f90f723de06cc19c80710b6603d42058411082a43442a98cb90b6a026c03c81a7057e404c2c98933120223ac41d88610caa13ec0348a6e81eb018c18f91ef0b6606ec0d98071067e43dc26c832d01ea01fc89d81f52026150c20485b50882013c423865b04b6051a07ac1b300e20cb44a1832906720cfc03191ef0a5603d443381d303a2142423dc05f225103d60d98071065a250c1948063063e47bc2d9852b06fa241c07a840f21a623d42da842d24dd0df6034851322510cb680981b306520cb439586530b6e17a403f86a500c647bc14983df073a1c9c0b6807110960c7c2d981bb06720cfc29590f707e211ec333805f00f23b440df89130a9612dc1be4667873a05b426c92d703a217e433384a90e1a12dc42e891300d23b42352c339067e24bc768805f00d20744430447b88ea120c23d892f0f7a247c768844500be019c03480dd03a21f3a2f4c32d0e4a18ec031831f23de16cc0dd81b300e20cfc87b84d9227607d48098543081216d4220804f0cb6096c2f4814708ea20ea32dc11f021a0a7c07345e984b6051c414926f25ba20da2dbc32d0e560ca40b681b300e2212c031831f23de16cc0dd8339067e0fc426e84d901ea16dc42c890103a6074423a85210f3a173c1cd8903095e1c4c7ca849b088a23fa2dbc72b0ca61c84372852b07e21364203840f0a863d2c03f85b70b6a18dc41d45b786720cfc10680a5014e017c01e81d110ad03d6391874d0e56194c39086e50652018c18f91ef0b6606ec0d98071067214ac87b83f109ba13642e181bf041216dc203840f0a863d2c03f80a5014e017c0328037035a17a429185cf073619540ae80f48cab23ac01e883a81eb0a140d680f50c6f20cc970882e8bd3018c26e84d90bf22da496185e5825a04ac2ee45b7837e136448285250bf2242428882dd0e1e17a43ee849f025a240a196c32900c60c7c8f785b3037606cc19c833f0a560cb449790d321ba13d428488eb03a617e420788610a2e2402196c32900c60c7c8f785b3037606cc19c833f0a5611d419685b70bca074c0e885091ea6437448245e590ca2164869840f09ea215a2dbc3390a560fc410485b721a6437484684f50a1217e4484840f11ed16de1f884d9120a101c2078543122623c47a5835d00fe195442185b5855a129e02681ac865b0ca40d980711096018c18f91ef0b6606ec19c833f0a560fc426c85c3073a0cb42da81bf041201a425380790a4a1d4c2fc863d0a2e029486e8b8f170601fc0f281f5111116d61ce8339067e152c86e850f0a12074c2fc88688a970ce419f84d910ca24e494581d2894f0e7426c81bf00d201e429285f90a2e43745c78b71128a070c25485e8865b0e740b690f707e2137426c8485095e12741cd90f10e1a1b8c19681bf00f214942538b68865b0cb428481d30bf20ebe432850f10d10cb624e83f121ba21940e8805f075e0eb41c584411226248c204834d11e10ca60d980711096018c18f91ef0b6606ec19c833f0a560fc426c85c30f1a1e443ca84750b6a1dd40e981d10a123d4c29087850b9e1e3c257849d06521cac87187290a960cb43bb84f51e964104632807f06f90ca6038879508ea212c1f88713202e0ca43b382a3055a18dc3b845b580e21e543c883390a560fc426c81bf041616d43cb85f90a1214942a68407081e1c842a187870f021b947a5807f25c116d628882dd211a)) (q (ReplayFast.packedGroup 6 0x8e40a285d109ba03d42d3934d00e2018c18f82f304ba07f426c85cf21e243dc305839f07de0e6c0fc913b021a402c2268221095e156402485c1194e06b408e848d1142486444f841f1d3512be3c3816d0d3512360fc8c27095e08a445c877d115e21bc24688b6895f1dfc46888711192233c246c08506ba1a3223ec3ef122622fc46a88a50452309a226c071063e0bcc12e934d21ee0fc426c8227082e104c05c80bb0a4a196c0a791010b8223b42f380cf0ada18849a187d3083e27d4516439f89ba03d42d3807100c60c7c0a282f304ba07f42e7934d0ba208e430590f707e2170c03f80b302ba15641cf814f226e017c336844d080e103c039809b009a085438288ed02da0294327863d0cbe1aac0b88e670d6a123490c934b08fa090c35487b4891b2c6c58c8549162d1136059807f03fa01c487b83f100f2492c10d8a4d070a026c382888302da029c17a864b0c7a3dc437f86ab0382179c35a9027095e12742468451089a27ec26a46ab908620ac41688290c42447a336c3b71dc201e21cfc4dd01ea169c0a280710ab24d3407391150b86137407a85a700e2018c18f814505e6097405980cf0ba24d34373814902ba01fc0fe83f1024e037401b80a70c9a1b842e085c309ba03d42d38145269a1744373816d09b2173c87882390c160fc40b781d50cda013c1de81930d760bd4034914513822d6c5cc8b8f17062dc45d1839f00ba43fc84e466d83aa05b426c90f121ee0fc4204840f0d361aec17a8b6900d2451438143958f0a1e041ca878a8bcf24044758395123d17961ba81991bc105160318145096f137426c85e4864b13641ce8521009e0c9447888af11ee21cc28781871bee2b840d18d38864b13641ce8521106a0c941bd8791111222fc01e818712b10dee27c850f06cf3a7c1ba8b26864b25143cb88c5111e13e401e818715bd051626e80f50b4e01c411c860b0b1a018c18f90f70b8605141b3832506f6492c0ea805f00ee105c20680af0d5644ec2e0816901d615b472c8935128a242448c88f70c4210ec25b437b8b86018c07a860b047213742d38145064a0d9c03d837b081210342f38517233e19a626887848a2f064c0278655075e1b543048784875f145c1d7465597062dc40cc8a708bcf064c027807b0ed61f3c3ee86690fb50dee2e1806301ea182c11c84dd0b4e0514192807b06ce43dc26c839706f6105c38385e70ed61f3c3ef87ed16d201a416e89c1078e1bca2f3c4d9072e1c1c03d84d10e1613641cb87070b86424c26c83970e0e01ec2e186e30ee913468cf806b0ee90dee2e1806301ea182c11c84dd0b4e0514192807b06ce064c03890f708360fcc28d85c105be12b42b685e70ea21d4c36887271cb2195401b80b12276404c7fb85b7088646dc1bd890509a221621bdd093259e0dea32ac5c300c6137407a85a700e2182c11c8145064a43dc1b3807b07e6146c2e0856d1cb203540b881290b6e404c41a8443235e0d348db40d58ada0b7c06780d489a301ac2888f9d11bd0c961b3819300e243dc1f88407081e104c02785c10ada0c948868075057e146c1f9861d095a06bc3a987550e9a18f4336844b00ca3e9c05480cf0252399a225c8610caa2172192c31f24960754355805f1cb21c044a2891911ee2314447853106490d9e0c98071063e43dc26c8509099a1484291840f0826492c027809b0b821aac89d810d0ada04a4067863f128a1e5c47b88c506ce223a0a2c4dd01ea169c03882390c16018c18f84d90b8613440a284cd0a42148c20784132496296404d804f065244ec35e810c828b136426885d521e2137407a85a700e208e4305858d00c60c7c87b85c30896101c2078413015a026c89d810d14ae03ac0fe814500ea086c02783290d7b033c0944145a1ee0fc40ea851b057e05a41f9861d095a0514430885d10ae12de25b86bc828b2da4032814513810fce0ea83f31231051603281450cd619b431e8755014a1c3c1e385111225112e26e839b00e243dc1f88e1900f6196c37b8785120a240448487dd120643a43108511233e12bc5b48bb30896413a37bc07100f6196c26c90f121ee1bdc38e83ef00fe025439187cf0fda082428b806905ba49fa391d19f0e46219443482110a1e0b7c93f47238412145c16d8bbd171e2e0c93f81e7111d1c76038807b0cb61364878841b009220cc3e68823107e0e2c8cf89c0809301c40d681ab0092085408681b28cb743dc20b840d0cb60cb489d810d00864bea268c0f50472182c031831f21ee13642e184d1082e1024207932f0a4201dc38386e30ee214f435646e389b214840ea86e30f9e1f7c5b4851700d21c0a371c4d90a4207548cf86e30e1721a448c8b690a2e1c0a371c4d90a420754371807f03f2424c42e8085109d1c1e26c852100ee07543c2890511fa24243ee90e90a22467c5b4870393820f145de46e383aa467c21d82df0dc61bce104851724fd1ab60ea87910eee1e5c3bf876b0eea06d42878ef889a3018c26890f701ea182c26e84d90bba211403f84cd081a101c03b81d50b4e08e41f885c302ba1ab40d68037009a44dc06786af0de61bde3cb876b21261dd2379c43b006e01c41f881ab0b8207f42b680a70c9a1d3478f814112f6179c3f646e390ca1f3c35cd19f20dd1abe37b87848d5b1034203804f11060682268c4dd01ea169c03882390b1a) (q (ReplayFast.packedGroup 6 0x163c29686011d563aec3b083c707a106560248ae5015a102423b84dd0b4606544a4892f0f221f042c7820d0072141c568819b15cd06560248ae5015a102423b84d90a7e0dbc26e85a3041e13dc35d85070f8e065435687b88a0f00e428346bb8f321e34632858f0d5b14b4766447789b214fc4a689430f2a1f0c4238917007214b40b240ad95ca012423b80ad0ad3130c4a184f911e9130e27b84fb11e102b60248ae508ee399c26e85a3165a02b40cac7bd0f8e163c3e140ad95922b7c0ca8af321ee2c5c26e80490b462cb489f83f100c6141c4a189330f2a230c22c8317050602b45bf81e50985141e59680490a0e1e642c7878c8a0f2bcc56f8b2d227e0fc40318507125e22e418b8285050603ac5bf8f8b03ca2202283d0f7162e113c8098b2488ef13742d1884d108e1dc441d87a324de20bc2c7803b165910e614e911a8473399c0b281bb078a2b6458b819b158506ee58e8f3115b505965668c9d15c503d604d8409094d02b614c820d014e3e2c32789330cbe15a408c4049815a03d4024859d0472182c031831f21ee13642e19013025a12dc87882f302ca01fc0ae82810a0e44cc150829f054611dc0dd86ad0f461e9421c81770f5906ee15182a115ca167414f84b705e604ac096860b0f42074c02f806d0292142487781bb088210240a38771108649bc82646ad85460a84572859d05e6163426c854b0376101c20480790a4a053c2fc80cf0ada199473386ad12ce23d2332c4070cca0682356ce670b26259c3ca454b89b2027c209840d18ca149448b883310ba00fc2a5447785460a84572859d053e212c2c690f707e213641e081bb082e104c057814f03a223b406780e70a4a1104196856d221a0aec0b58477007e2c8c47a84f720d50aee3de87b505761e920b2c0ad00c612dc17984d9025a43c411c80f50092182c18f90f722764bac1f785e904ba059410e86fb149a0e1420d4475922e1ee44898833053613dc88d441f908e1dc43d18831107e120c20f427b83f205c43b88843104a1e244194165815a018c25b82f3063e03d489d85e904ba404c024859d09ba059405c80791ea605244d185f882cb02b403184b705e60c7c07a913b0bd2097402492eb025604b4809859d0472182c2c685c3029e0594877844122c9059606784d921e243dc1f781f9109617e42b683bd0d5a05945728227082e49bc9388a1f0336068c23b827b0f7105960d6803702ca11dc3de87c30f721efc23a87b688ef259c499891708ee241a356c0eb0f4e292c35689070e2e1eda356c6ad0f7a1f0c3dc87bf08eb11d426946ad8e2e24cc48b8477927a11dc269469ba59e215a346c1ad044e19a60ae81f885831f3c42880d10f4903564218513104502b616080d501ea01242ce82390c16018c18f90f709b2170c0568409081e0e140dd83970502040457281ab0676086c29290130cd211048b292f10bf21acc38383af11e519a626e865b01c6471232dc4d90a4a0e5c89180e50b021c1c1d7914109a3178c26887ce8c4f312c61b83a3167d179e26c83970e0e1b8c35640ada026035407a80490b3a018c18f90f7015a110422e829f04b60a04080916488bb03a4848804d035a051c3b8882f10521e8c01d8aa0815b03d4024859d09ba02b42c281af8b9e179a056c56d0582035411c80f500921674425860b00c60c7c87b83f109b2170c14f8281020201340d6845d0c4e097412b8227019e03940fc80950b02148c05682bf0a360fcc7339307095a06bc3a6844a8c4f13742f782551f35117606a804900c60c7c14f8281020201340d6856d058203d42ce82390c1643dc92581d521ea14242f680cf099a026c13492470c7e399c3138919111e09ec22e8e208583035407a80490b3a08e43058063063e43dc2e1805f00ea01dc7a9924b080e103c04d81bb25d6404c02681ad04d20b042b68e590cb643d407285810e0225144a58919111e212427b87e08cb7137498c91c4858306b402f8f331f32110498c8147108e212441481458ae2396206ac0f50092167411c860b00c60c7c87b84dd0b86105c209840d0582173c06a8585028a01ec05780b724964bac0d6826920264c642208147108e20bc4148837187a20c20a2c0f50092167416085cf0b86018c11c80d5082613642908417081a0754809814481ab1364209840d0a4243dc20b831f053e38ac14083f303aa040428d91ed02ba02f497880d522450b0611c80f50092167420b8413081a018c87b84dd09b2170c1cd85e70a42177470c807b0a360fcc16f8145264a376497880cf0581051687b84dd0b0a11040749091028a2b9415091ec828b06b40a245e78ba204e20a2c147065901260a285cf0ba2012409c45e38bc6019433445e38ed601a43ee444da4c607140e38b50873f2024525404989b205142e790f109ba03d42d3934d0ba201c411c860b00c60c7c87b85c305e609740fe839f03f20fbc805847d0c42012410e8559095e309c37d844d09aa05b417a84d30716178c440847110f913563be82290efd1236258816d01520bd4325838b093a3c9a226c8a10ef6226c44f8471083f05b42694049a1ee03d43058239028a174426e85a7269a13642e790f1073e11f41f7900b00c644ec18f810d03f201c4179825d03fa0e6c2e1844d044201242ac841b095e107c28483bd141212343bd921910da02148d4441f8b86) (ReplayFast.packedGroup 6 0xaee0568419082a0a1c0268219052e104426c840b072e012487b8063035211742d68e6d0bde01e412e82bb0d760cb418d89a109a219542a28a6514da29a45358a6314c229cc0e383a113291176056821908321054143804d03520a5c26c804909ba25fc20c8415009a104420590f71cda17e4810807905960bcc15d832d01c6134428d829913421d3c2238aa1113d0a1e056829708221064024806308ba156c2d88e6d0bf20bcc2688411083201e420a840b21ee137499f9139034e0cb42d18287041e2eec53a81a316ed16c622e85ad815a086402484dd09b225fa2adc45d015a086426c804909ba25fc22e80ad04320a5c02480630bde156a10cc555043216b22adc4d90816097418d85450ab5117614b80ad082a1064208840b009243dc03184dd067e0ce403882a3055a074c2d1820f00f20cb435d84d116ee2e1c0cd8bba852f02b4208841509b2102c1cb8419009243dc1f8806309ba155c2a990751cda17b42f8807908ba44e42d18287041e48443378333055a07dc0d3809b02c61ab480986bb023e110443a84d10c02051c30d8bc70b620a5a337c049015a018c83a845d0be2155c99f825d034e057c093445d80c60124056840b0832154c83a85f10bda155c22e825906660a7c0fb810d0136058a22ec0ad0832105402681ad009243dc03185ed0cde01c415990130d76110422e466f815a104420c8e6d00f217c42f68415009a155c26c840b072e012403184dd0b8209742d1831706220c6c10785df013604b435684d109ca2f1a15dc2bb0f7109a68028da2815b1be40248063015a03d4134853d081a239420b807121ee13742df85c10b5619bc2f783170502040412e91ed043a02e4110868d06591be6024907500c51a3671081651a76067c6cd426980c6012483a826900c6012405680710b8219bc26e85bf0b560c5c140810101ea43dc9a6918d0bde09740ae91ab03f20fbc073841b11ca0e1457286bb043601d426883b396a6178c8d9426980c6012405680710766170426e85bf0b560c5c140810101ea43dc203840f23da06b483a934d231a17bc073825d0d1a084c37d809b04d209ec06987b50ece1e8c01e88388dc70cec0fb466f89b21bdc34d92028767018c02480ad00e2136433783b30d361b8c291469b89ba136428f9072876719bc203839d00c6012405680f521ee1a6c1d986f900ea06fc385924b11ca026c19e471d89ba136452c821b0bb60bc412e433d98a23ac471a8ea1078e098c19e470b866246b237cc0490d76018a34dc66f081e101c0318049015a03d403890f709ba075415f869b0df20c6c0ca804f065a16fc2d586bb0502146c08080651cce21ac432885d0a5a2ca237cc06321ee012405680f50cde101c207869b03aa0afc37c80650d76146a37cc8e510d62184432885d10ae213c25c8211259e021478c469b83aa1be40ca88e5175a178c34d46f983aa013c1968b6f14de06645c0466f809202b403884dd0cde25522f1cb731722071c5de44d18bc6134442c444d889a2d2237bc4d923ed19be0318049015a19bc03884d90d7601dc0ea85210dc717b42e046bb89ba1364096812b0bbd19be056807100c60c5c140815d09b219bc1cb852500f2018c02480ad01ea07e44728eb11d8a366c92f8bb68cdf018c02480ad01ea43dc37c8063015a01c418b828102020f64332c409009a13642928079035a130c7338665037503d603890f702a2137426c852b0a8214fc1ef83d703b60c6c1e08407081210340fa912d02c601e42928215009e16fc2d581010986399c0dd80f50ccb2b24537925f164d03d673384d90a4a03d441c88f089871024206804f0cca1e8a07ac07909ba136473384f903764cac3c088e110ae01745b4836106f902b602490f700c6137426c85a3015a0a1c10780f50a8214fc1ef83d70636101c204840d03ea44b410a9013009e1ab493784c3128619bc49946ad80f238e46cf8b2d17763acc62a867f1d1103d6024806309ba168c0568287041e43dc26c85c301ea1ab435d88e50636492c371840f072e01e429286f71b3e2eec759925f1d911bde26c852500f21bdc2a48791120a219403491448def369c7008bc11c7a3aa40cd86d48de7245c27b89128dc7018c02484dd0b4602b4143820f01ea1ab42e186bb11ca065418d81f7067e07e40278f39024d1b867528dfb1c72367c5968bbb03321b560e28ed88d7713742d18287041e1ab487b84090d761b4604a81f88d77083c26e85a30d7637ec6ed8de506e61af647d88f10a5f14bc43946bb841e13742d186bb09d235dc6c28d5506e6079c43946bb841e13742d18e6b1c72079c4498881111a2224437887309720a441338735225d1ab66d684f31d1d0a1e18b903a841f083c14389328c0324cc48b88a724d20d4461340f5881a14f447280f5055a1a9207ac41701ea15a42c7cd9b09e63a1207ac4dd0b46163a056c4dd0092168c87b806309b202b420b840d0a7e03d4572853d11ca141c2c7c84d108e20ec937858f1d9914f618d90088a0f38849388d9a81eb3f3c11081ad021a06ac0589156815b137402485a300c613640568fcf021a06b402684090a7e065407a816308ef0ccc16bc3350355083e16b89370b2222e20cac31b0a7902b626e80490b4643dc1f884d90b862b940568409081e14fc1cb8477032a21343b88843107620cc41884b90422)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1e497882150ada4bbc2a184670cb6163409587070e02259c3d287b700d21d9a380c4d90a861c044464707a2821c1c3e58b888e0f1eac38389670bc6219a3e5cb8d17163c1c59e47078f561e9c4b385491285179e020815d02be012426c8a3d068a103c20a84dd04b6448c37b81f522ce150c03c8f8109a2179c83a85830c32118c22145e789b2150c0d788e51f5a2ef20a1c345081e105426c87cb25e2050c290852505da489c0e8414380920d1420a8a3d09b201040ae815f0f964bc40fa85431096040c20783970b86459c0a19021096e41d4268861908ca179c3838131075e06b432a841e8f97033c0208049020603ac26c8a3d068a103c1cb84150ada1bdc0a181d5035a1efc3e787e10f961e543b889ad0f211f864338823135a21923e7c907120a26b441847cb835a07542d880d50f8b01a48a047bf83aa1e943d187b70b621d9a380c1d5122e219c4a189070f2a01a429885e282870524715404180920d14207841507e228f408384dd09b2170c020833503fa0cec19f816300fe145404d874b032a14940a1825704b2033c2b692ef08d211ac1c0858d024e0fdc42585a50c8a04b42e784d10e021eec37d80a521b2432a322c74f00f213641cb841f0f7e19142d887950ece1e3c3c3848309a5191643387a50c8a1dd23dfc9070f6e1e14322c03912cd0fde2bf934d096e03920a1c049068a103c0208a3d066a058c3a58079082a136429285150136065419f833b02860fdc093843f0d7641d42688f2d0bf215ec2dd8287850e034e06987d48b7705c42268822887f166c30c43f780920d1476f8381024a44e49778468828701241a2840f008228f419a81630e9601e420a84d90a4a145404d8195067e0cec1f88143006e3b7c1c0812508d2033c2b5843f0ed217e426886af075e2d6c5df8bb516e22e0c3228b9882870d1420a884b081e010451e833502c61d2c03c84d90a4a145404d8195067e0cec0fe8397020e170c093874f07ee0bd40a1812d096e053c20f85f9019e15b437385b110a2215410b88528b6301a48a28654828701240938345081e01e426e81391e5a1254234846b1456471463b872902850fde020833f024e28f419a81630a2a026c0ca8345082a212c207874b00f21364292810709ba170c098812b083e134479681710caa0b042f183f70b4a17442c2919501590fde26c8a3d068a103c1cb841523de451448588fd0a5a2412020c049068a103c20a83f1147a041c22484dd09b2170c020846d08d60e040d6855901360c6c2d684950a7e16ec40282c50256295c290807700e2074c26883f70b0a02b40a283af16b62f045df8655176a3f445c14145920e1f740a2890887ef1344038884b00ee136429081ad05521d3c20f83f70caa033c19683af0d5e00e43c243f7855201c412d856d0df61eec24185b107ed107e20f88328f771f1472c879a8b770124235856b092a06b408384dd09b2177409c85bb0e9a097439c82b301c2160412d473981ba048a2acc4dd09b244ec51a9030808301241a2840f082a28f408384dd09b23fa42d6809b2276058c51a86bb20ea169447283310bbe01dc9a6849503a211a42ac84d1070203a45ae8b53176e2e6c5398b8500822e922d6c31b03ed041e024810721520c5c89982850b5a28f41a28fe9082e07dc04d45ad8092041c14285a10d760c5c14082a3053e038c1508edf0672167c89990a90b860d143cb8469092212542b584470ada18040e9879d00f616b4205840d0986134422e45ad8e7210642d9853d0b5a093239cc07b09a211744198739083d1e76209927a8f2f0f741b44351828e0d444144789853a3e0c865476da14e09141ba8ea2883b107435a4765a3da06b239bc037007e00ec414877b044206a21a8c1ad04b62a8439a83510eca239c39b88368ecb3fbc9868c990ebb0ddc41747579ace13cc7264755916621bc29988c6809301241a2475389b21d042a04751892e4bca39fc73f09911d3e0b6816b0ecd1d3617984b68e970874109809a8bdf137426c85ef26b11d0626e84d91cda087c4bf473f84a21cf65af826d173d04f6136813c8a2b13640f885148df7252c72c87ea886f07b40f58d2c846307e411889170f7221e42ba80d70df6324c0f58bce8463309c11883510e7a1bec21b824518e91cf61e683c517922fba24dc49b1f811cee112923881a70a1c06987ac8793399c3b883c90f451cde01f86a926be1eb239ace51070e20ba0a1c0e7114e1eb44148851113e1f5498682db02851ca61438171108e20dc3b887cd0aea01945aa46fb997a39bc1218daa8df31be441b892710fa248c27b8c991a6e48546a646f99fde323c6e98c991792066c0f288248dc32b242788b2a8cdf01443d18829105e49bc3b8803b214d180626e8a048b6301c414481710382380c1c3811304e21f0c3cd8f4d0f8916b6472850687ef230c45e88b10c3e134c459424d80e20a243d188331046211c421926f07ee082c241824d067e0ccc295853103ee20922adcd1b161d0cb63e087a50a221f1215dc0710512211c41487cd109249bc83f8968852f03544184287a4f24b043dd40ad80ea21443ea8829114a22a43bd80650a221952031c6e11d99012603184dd009202b420584110832105414b828705760ce40389075197217e403c86bb09a20cb415380e320264712196c04d21ee0cb422ece672675) (ReplayFast.packedGroup 6 0xc7c1a28f53080e0edc8b3913b225a4bc489180eb0a8615b406791ef0f761bec2c6845d89061e221dbc3b7080e1d2c8b3444d84fa026a1fbc40b08220e5a1d9c4c7032d0bd60d682b2852b1ca44144197809a06b40b8866e81a7136464840d180820134069818901c603443b3879b0f5a065c032844d1cce06b43d1419781a2034c3d287cf03aa41d42f684c681a30104069818901c60124026810701a21f3c83a84c70af60a1c2f681d5035a2aa44114189809201c41fb825b269a095c2bf9075066215ac07fc59b087e4a2423340d1868a0fc4038804d0e9e034444c88950faa1dec39b828f00ca27c40cb40d180e2013407f80d10fb601943c040d1868a06fc268840708220b5414a80e307e21d3c1d9848101a200ec03282f5075a2a8c3ef87e904ce09bc2cd89530fdd034616a876b0f221e1c068862108721354098878f094212c48cc40ff85aa0a54071804d03120ecc226803f00761dc43b581a901a207f407f444d85ea29841218a5e83130b5414a88af0fb61e04068820901ff280421c8b4704ce2922069c041009a041c2e180d301fe06b40c444399696319c0e28c8c883f09b4137843887671ebc3be87d7112a03447b143ad9a5a2aec0e28a6285eb2afc57581c514cd0b06136826f23410626026874f108e20ac41787a30ee21f3430f829d0076100c0cb8823031207520cbc2db041201940548a630ca2299a0c4c5091cda1474424883109520b7c3878067223103fe0698041009a137426c8e67267603fc0c484fb0fb61e04033806511c232d442b41898f2a1fac0338065120e32d44334143918613ec45740ff80820134733933b01a6151c0838af31592071407f877d0fae214c0338cb5116103fe020804d1cce2b7c35a81070092112426e913f04da06240c385a50c160eec18f81650b52057458b8719150d034e020804d020e01240a8844901a6050c284819d1cce15a435a933b15be2bcc5648197038a0bd41608f9d01fe1c943e187af0c7609bc89742c195be041c4578857227e061c34d860b058221ca07fc4811f3a03fc395877d0cc609b408c42f595be041c45f8865227e061c34d860b11120b0618f924a81ff12047ce872b0ca6198c6c0811b02320794062826d01fd067602681ad105620bc3d1877124de210c01d862915be2bfc395826d0cc6318a0a1c04d035a07540a1882f0f46208c3b8926f0f9a00ec0328a6e828701347338569164e13b456440d3809a06b48d580d303aa1efc268845d105e4b440d040d3809a06b426c85210dee14942f881d125e2038c3378171088e0a1a020c1070092137426c85c3147a0d1420a840f0082040c1d9884b075a034c0ce81390286148429292d70ba2496c2a185a511ca3b7c20f81651c422a442b08623070d050e020815d02be050c0248103033a038c1d683b309b228f41a2840f072e105426e85c303aa134416085430cb623940d786190b0a1acc23184650462091c2228c2712190b060ce8049068a103c1d681d509a201040ae815f0286040c07180d3082a0ecc4258a3d09ba13642e181f903ea439429f82150d463b7c2dd841f0b0a02b48ca82c0833b0124020810302860eb40698345082a0ecc425874f01d6136451e840f072e041c2e1815f02ba1d3435d812b096e053c067819d03aa17e42b68fa50dce1134872854308ce07d410a838103fa107c3df82f50b621f82226c84b0e9e13641cb861903f21194380900b08fa123c17a84af09a6120c3d787ad099e1ec20cec84b0e9e13641cb85c30a4a4b5c0e8854303fa0cfc10d86df149a107c0dd8561159e06741858d2c84f7039c3a6814e81a70eb41d981430092010408184d9068a103c20a84dd01a6173c2908585025a075426c8a3d072e1344071827b050e11345a78b4d16a20e8442c427b884e1112069c3ad0766050c024804102060d14207841509ba136483a80d30a4a1edc19d85f9025a161c07184272389034e0248a3d09b20d1420a853f20ea0eb41d981430082040c0ea82f103a243cc300812d04361d2c0718edf04f6125422286f901a50eb61a2840f00ee1aec0248345081e01e4334841509b21484284805f028601041f88a3d020e170c2e885cf07591b7e17a84af071622f4451821711a50eb618f81030e9e13641cb815d225a150c30c8465201611f424782f5095e0e2c1d6448f840a08443bb43ad85ea12bc24e84b1091e0eb2334c049068a103c03c807705de0ecc0a18041082a28f426e84d90e16074c109854302921aec25b86191f32118c8e2448f891e1bfc36f43b3808213640248a3d068a103c20a83b300ee01e417786690e16074c1098543087e1aea334c07102be3b821d9c071068a103c20a83b30dee17021d9c1430092010408184d9147a0d14207841503aa1f2c19d87cf0a7e41d42fc86bb0af6134407183b30cd223923f3c85d10ca14b443543b383aa0eca3e7c071222201223e5c071009244443dbc1d5068a103c20a8a3d09b214fc2d6809b11ca196c35d84d08cb707545a08b910bc628345c241438092010426c8a3d068a105426e814300e24d3432d825706620b842ed843f0a86057484047079f5a29c232dc0490286010408183f7a69a01c4024907507ee3d3a2f3c58101c9050e0248041020603ac26c8a3d068a103c1cb841506de057c0ae85e7019e050c01b8edf22b20a9c36181ab0a4a)) (q (ReplayFast.packedGroup 6 0x13c2e0807520a615a405c843710da21cc3bb803d214d02e61308a8680eb013c03a85691c42366a03ac0970fe61dc4412926f065501ae08e838108d1018e445804189b2010403180b9017e0d14209806b00df07540b2852080d7136403a80410092018c05c834508260e5c20b8369017e01bc26e85c30a4a1254096846908ce040c0af90e50aee041c0d780ff00d5041e0208063009201bc03a80b9068a105c1b4849508d2057c2bb80bf08ce4394081812d09b2104c1cb810709ba41d447285a50cb64d349aa80e3050e09a4656925f196d02e60378041068a104c05c812d00f502e6020806d00ea01241a2841706d202e4037810709ba1254234846702be05cc2e782f10b4a01c412e4173809201d40208345082e0da4037849508d2040c05b84190826136483a852101fe38ac0ca407592360102037c0411236018c020804909ba13642e1817300de12dc83a85dd25e60c7c0818577068a105c20984190b660da429091ef087e3864231807b00d716dc0358edf23da0a9c07185850d66110c4798231075e23fa037c4d902e6010416081af00ea01bc26b407580824b9416081af0e9a018c89d80eb00820c7c2bb80491f7a174426c8173020e150c8f7843f0b1a11941a28417049a05940a78525019e17e42b680750176088415d8475067a15a42838b230f4e2bca03ac56d019e018c0248fbd0082041c2e18075017a094c01b847d0622259c1db84f50f690c4646188d9049e229a126c04905820c7c02080630aee13642a1843f227647bc1a2841708ca06bc3a68fbd0ba2041c05c80b700da01d498b81ad0bf20aec2b6854b049a11745918506858313640318041020e13742ef83110aee0d1420b8419058202e405b8a5700e2023a160c04100c60c442bb841911ca104c26c854502ca1494772858e85772adc15d416585e21dba059c4390866217a047c4dd0b4a13642a2836911ca06b4283882b108e49bc42685911d99018e020808f0122041c1a28417083202cc05780b10f2e0a4c0b288e500c601c426385ef02c20972031c4dd0b4a06b4283884d1056211c937859100c505960208345082e023c1498797016202bc059815d02c90aee3d58d2c832b06b426e80e3238a110c1a84165808201241a2831f087e06b408384690ad6125403a81650e720b04159416586721dbc20b8419035a104c26e85c3035e16dc0358fe50d6616140b28569230a20d43b686a882cb211c23f82ba80d7106420984d90a4a105c0d6818902ca06543e6883100d6208a0cac56906ce20d20b2c419035a104c196907f075e47ec2a5803f02ca14c44824189835a02b4196907f007e4cea056c1ad0caa49bc5da407584ba295c3a681388083041c02484dd09b2170c020807502060d141f88189083e01fc3cb846908da1694305831f0ad6037c22681950136101c05682ad226a06b40d58769019e4bbc01b821b00ee06bc357852509a21acc1d7814596e22e641228bbe815b037c02484d90b86013c0938739067e0ce403b81af03a2149c46b80ad09a216dc8ba81450a2e1c8c3b841958b5a065419f804f024d1136205844c883f062402480750206041c26e855922761694235429d8ef641344524189809201d40818041031241d49a6913700e21aec8c680e883130c7c20f80d18b3611b203ac04100ea0344160818905390b06070825b0b0212da14ec075053a0c7c35d429d80ea1aec2b58041009a06b41e4804909b20d1414e841f08ce182c22e841108160b041cb823911c511762b4855a883f0d14944879723de11940b142c180920d14020804d035a0f2408384d90822102c1cb836908ce20e43058adf047209f47be429d80920d1416081ad020e1364417883712da0a74208840b072e20c41b48833069a119c5868b0b0c160f1458942c1835a1ad457f882f24de3ee457c429d835a1e8c415884724de0a741608ade85eb15a4370427b89ce2b5a10bd1bb1801034603a8041020e012426e80d105e61aec18f821704f615ac07f85870bf20d1433685b5056503fe18f80fe842f01d435d831f01a20bcc020810700920d1410b85f9088e033c17a80711e9d0bd6284804d05ea06747338569214e107c45342f58aae0bd412e441f809a067473386b51d96429c56f841f11290ede81487170f5e093c3d642178092136403a812d1f5e03441a286bb063e04ac1798041009a041c2e1856d0bda15ec10b814f03aa033c97783bd0dce0ecc205836908d2119c075858d0c1606b41b481d5009a191419e85930c3e23d21d9c04d083606b426185690cc9085e179804d0e9e170c0a483b300f21044203884b06d206b4159825d03fa12bc10b8e6702e21ad411c85690c1610749668ade876701343a78e6d03a6084c42581fd0436085c73381710ad2107456f8f2f1129085e4158829042e20b219ec7a308ba211a068c4b700eb010426e80d100ee01d41db80e3067a12842c483b3043e147481543b3850e038c1d944a18092137426c84470886161421380712222176219ec3b701a201d40df8077073a017c020804d020e136473682f10a3e3e640e981fd0436084c25083450af63c3c20383690e96150c0d788e50a0e49bc19e44a181c6013414381710f4620ac421882f0ee225b4147840120bd0ede068807500ee01041db85e1269a147c9358f990bce448a1dbd15b00be13642e1818920ea) (q (ReplayFast.packedGroup 6 0x79454342d98ad249ba14ec4dd09b244b441e860f1cda14fa0f4c4f11d29077e5f381e717c9065661081e7181905ce23c8bca80e700d4784406b80e60bc473680ff00be010402484dd09b2170c035821b035a06ac15081d3006e0ccc03885b5055a0a9c2f6851f06de28f40848099076a44b42a1823102e616942e885cf068a0fc41c0847d0656402c247848d095d05ce26c8543089205cc30c88e482e731445fb8c0b18b62f848318c5c80d701cc73680ff00be012426e84d903be0b6403583330e1614242f6851f0b823ccc0b98a3d009e15a40ca830f062a07e418e85df215a01fc79e829d13e6119c8538427070e0e54114904d11a90656027868d066617042b48041012e02fc188855b0ba20c6421b822b070e21bc114886c82e7010404c81f900c623940b9406b85b2077c0398e6d0082492c19281af009e294416c924b00e639b40ef8325008206bc035834482e706540b9406b89b20e5c07f8077249601cc73682f1009e012c03188e506de00dc020809700be012426e85c307e20e04035856b01ba271422381e90dee15ec0e985a5067e425407583290c96199c3bb8c650efa061c21e895686571dec63284d5184d01ae027838107e223941b7804b006e025c035846908ce2714075858d03d20ca43258667116a1dda194c7591ef641f4463891d087a3222192c041012e28f402783450d1a101c192832904c210dc3bb803d10e50ca62ad856900e2463419488190f22241447889491246130441c861b08f20d6c5e5432989f214bc47d432580920d141f8868d147a010404b84d90b9e186421f8faf0b1a0c441f7843706b622243bb8873111a00f414d847f1ed50b660398e6d0082136416c82f7225a018c2a042f78afa026216cc52b03be01cc73680ff00be010402484dd09b2170c17b83330c1e1c2c2a0853f0a1217b428f830f062a28f42e085df0b4a013c9448569068a119c1f88427072a1e4c10682d30ec218f439380a90aa200f447842d3a0fa180c40d85911001077e03982f11cda03fc02f80410ef21dc4421821105a6084c0e985090bda147c0ef88310a56438c894872700fe44b47a59125061e3ccc35542d39086101410880410fe6170c4128081014a192c3ac8f7b05a6173c41f84b51bd50b4e829907d10990aee6038c1b18a109a65448c4f06f230da0efc0731cda210c3b880410fe603fc02f85090bda077c412924b03f20ccc03f80990b82413451e926e83bf210c3b88081209a44a42988833147a131c937407381fe017c02085c3068a01cc20891690816105403b809905de074c284855303f2077c13483330b6a0b0486181af0ef221244188847105e20cc15d861d08fe42ea0d7c09903f21a340d7826109c10aee3f98771104a2124418882d04060204169927e84d301cc07f8345082201dc177840b22d2074c20a83690092137426c8ee10e820c4c30685dd092a119a0efc34501fe10448b481d300e234742e04073868a03fc02f8041009213642e182690e16077c0398a51080e02648968543057601c421f871d11ca013c34685c110921f342b68e588577101c26c854305ea086c2da81aa83bf03fc134870b068a0fc402f80410092170c03b82ef03a607f419f821b04260c94160843f03be0ca404b84dd0b0a0cac19682d90576241c44d84f706790b66425881912861e44452894502ce0c1c14d80a505b2441a15dc4dd0b0a0aec45488a70a1e13dc62742bb867a13dc3ca82bb12950cf66148bf3048a314a196c86d1112223c3bb82bb10ed0cae26e8585087a05cc0d78437147a21b4444888f10ee223443985690952143c929417380ea28f40b94325808203fc134807705de074c109809704360cfc0fe870b068a017c02484d90b86150c2a092e7147a0f6c2f582830b7e11b40ef810902520374194839506220c94405808110ed0ca63f98771104a212441888431052020415dc2d90a1e49fa134c4d91ea6148207fc04109ba13640ea80ff0a3a147c13482bb068a133404c8543107a44b2134c2bb04d203fc981832884d3075407f851f09ba136492d8f3504d21772194c041013207e407f81d50a3e294428e804909ba136417a80710b8216fc0b7859b0afe09a42ec42f580ea013c04b81af062220944218531106509a602481d501fe09a417a87a1066a18642d0843f00820bbc3b78213012e086c0fe851d0b8604bc24b8a51215e01d4027809706d212bc23e843d0a622094188c56901710bd60ea80ff0a3e0b0626e84d920ee1762134c04904d203fc0ea851f14a20aec160804f1be6147402085c3068a133404c81f9049a496419f8129026a033c2ea808f11ca1a3419442c1855a1a9a15dcf7f01fd09a607f8a5104d23dfc026426981fe075428f8a510a3a010402484dd09b2266413480710b8216fc981816f0b3e166c1b481090bb2109c23442698c0206b433783c905e9087e8f6804d06721dba07fc0ff043e49643d0824d808204ca118c43d101e1e1c040887881ff03fc1a2422b90061dfc0408870835f10f421b8878832b10f40b2cc3909e62fda07fc3f103aa1bdc26c852105e20744978821b067e07f402092d702ca025c2e180630ea602fc51e88e501fe1a3476f913902e610f4628822b181505ce44e86f3160e366a083c891151503fe47287f30ee220cc412884d1062210c260907d010e0f443b040bf812e) (ReplayFast.packedGroup 6 0x11c80f82a105462b94863807500d60b040718fc3017a41e4222828718ee05c414a40ad8092011c8638075203e097c03580410892137426c8197066a0cec8998283020a118c2328345048e0ad40f785f9058217640718485092e111414380ad054a01ec4af80b283df0cd426c81ee848f011c02490c7032e0cd48998345020a0cec80f806b0082137426c85db0bf207be2ab806d048e14940268407035a08fc17a4197808e01ac02484dd09b2065c12e830d0bb6177c2fc8345092a07bc1238369080e102c292424794a2105429241ef88d209fc23341978082065c17382f30265065e26e84d926b102b6209840f0822065a03ac04909ba1364978829f25fa376412c85a105da176a023c04700d607bc03a891b00f101d6056807525e20b4a03ac06b008e07bc03a80ad048e010407490790881091e82e84d109b2096c1808447068a091c20583ed113e149492e889b228a46ca123c247173a09245b2430189a20cf2056c075008e07bc0358041015a00dc1808344867b2d542788b44860313641f8840d08160aac26885250cb6070c42787d111121ddc43b84ab20da144c06788f304b621b20e1c4371676079c59e40ad80ea07bc023806b035a02b41a2840d0816089a056d0ed147a136429284c7068a0b6420684d1174213ac056407580ea070c0d642c5842a06a419981f6858735440f28d3a8523072c0e28e3a847b1fdc0408774838701d40238a3d09b201ac0f78345081a013415681c3081614941f88037008217040d58335067608540a785f9058646ac06e82c107de18641ad858d1dca0cf4131886f10e621f44468479052246e203ac047147a01d4112c91b009d01d611e85c1008e246c0f78a3d00d6010426c82c505a6025c11282eb05e6235c293855d05b201d421b833c844b07bc0238a3d00d601048d5822485a707bc023806b09ba136485281f70a4a0cc42fc883c858b011c51e891b03de01ac02084d90676053c8d5822503f2429429282d90bf20d143cb866501ba0b1428b83950b26237c0348856858b20bc41188370ee220c442480690a5108f60f78047147a01ac0208333067e0ce403881f723564304112c4d9012e0fac20583b30a4a0b6403a81c30bf20cf421b88d683df4c0c023419581da1972023c06b0082137426c804703f208fc04c8331107a17e41a2806d88324c52023c06b00820274023806d032a213c3fd887910de1ddc0b38303097e0fe410481590cee3dec31e80a500ca1f440f781c310da0b5414586b7142e28441228a0e83df21bc3fd81090f52089407681c517a906560238041013a06520e1c2eb242101b6023918f008202740368133256a0da406081c3032b06540ef41c3a56a21bc438822910da096c97882eb04b20a9c06d80711dbe209491c831081ff0ed461c406d8082027402382c500da0a2403881ef01fe484408482250386065627881948387010404e8109044a01ac42787fb10f221bc1fa888d0f5212fc30f80ed220a070c5ea422597ca2fa40ef929b17a107be03680710082027402381ef17f2077c2b9888c83df01b403880470082027403581e9109e1fec43c886f07ea223495e82d5097e187c15691050f5107a60ad8245032903fe020809d00d621b444e87ff112a214445381df02ce0c0c25f81ff0c3e37ac33b8f7b0d2e1adc16e81c3115207bc2e88533115501b60238041013a01ac8b08a570442089403680ff032a077c12288a5113a22543c1882883bf077c5fb4195832a316a07fc84f0ff621e4437886d104a22240b38303097e0a2c16a92a91ef60562036cbe902b64af44364047a31e010404e8231008e10e40604047808203fc118809d008e0ad4114813300da096c97882eb242209640a482a71ece02f2023c04101fe08c403580470ff621e44388303058a07a41fa823d05a60a24145916100d908f642782d5060208f403643f580d6213c0fe820b247222220f4c04110f208c48c783cd07964ad41b481e91af50c064278231013a136416e82db05aa223c3e8806d2042096c9789211262e05247b342d380821fec25f81670092170c38f8893238617442ea859b256a223c442888d10e6187424f83f508fe1b02023c04101fe08c48c7806b086e0c042028047101e1fdc0ff82d30fe6061c6f683c71bc610e695a836885a701ac02087f70462170c1108a57051201c415682a710361e7c036861f02d6120c16a86b71f1e1d6431d82d31042470c2e8858d211e2072023c437008203fc118806b010e217439d89130872295c038843d035a01c448b80470086238c08487b909ea03b4690443d9066061c3798df8887310dc118822125e220cc036818702ee34ea202c803010e2332131c43704c638d219ec33d057621b2036c86d113a021c3ff406b80d64ad4036429d84de09c467440ff900222cc043886e80db03fc035806d016e0d12060cc2702b621e2036c0ff00d601b461780c1015e0d12060c29d03f101b607f806b043a010426c84051f62030403681ad081a0da42a1843310e6222441286a909f220d42f2855a886710dc346841f9066021c3f9440580820e9a036c06d043a13647d880c1081a49dc1b4854302ca0edc439887912ae06b441280b9033e20e21dbc36906520d441b3837518020ed60f38c1486cf300c0f38c1686a323c429888e2865b13cc61c432994fa079c53d432595e6)))) (q (q (ReplayFast.packedGroup 6 0x34c1a280d700ea010402484dd092205542089303081e104c40c891306d2119c234858d01d64d140d685b51292013408e81ab0b36448c8e2415583b60aac26c8397081a102c03c881910ca1e44482808100d2070c46040d7808e01ac020804909b2035c0aa8491068a034c0f783f7111107be1a2884f03de21e4981840d10ee1ddc03c85130f8907be1a287fb09b20f041cb840f08260da43bb823108d203ac0d68037009a04746c089c50c9621bc7bd8c8882ab01ac06b884f00ea011c020834501a60aac0aa8417082610642068877111221e41b48513032f065c0f78ea707963a4a0f7c3cd078e3ad20cbc16717e90556155884f02aa42bc207887904620da40b38bf717de0f145f6416782ce305c0e38c4082cf059c0e38c1f078a30620b3d14d18ad05563bb884f00f221dc070c069228a450206bc075042a05540fb40758082136403a80d7068a03e42058541042a3d2c0d540d780ea01041a284d90a7e151407c80d680eb0104024860f0c164a4c1a28075042a41040fa80c326461e5c156810908d901d61a284d900ea150c20a84190b6a4cfa03ac04100920d1430592930c1e103420383db08ce11b408482ad00ea09740709078826f007400f919a81c3011c1728495026d01d60358079008e0cec03a80b3a5de053a03ac04120f1011e0598075008e01040a180e0816701d402380410092183c30580b30092011c305807502ce01ac0cb4147828e49cc2b788a6832f13641a281ab0aaa06b419d82150442150c51e840707b647b403c846d032b04740a740b3867e02ca0b3c041049a059c0c4c5d50269059e1268075008e01040a14155866606aa0a1c4d9068a03e40a181ee81f30f7c07c82f682870c3c9464117854206aa070c075068a49440cb40d79e964cfa059d1f109b206ac156810902aa4a242364075808202cc03a825922c20bac09940758166096c067807525e2011c035804109b20ccc1448071055206240848edf01ae0554070811710a620ac0a187af18fe05e4564411782ce01ac1818195105e208c42387a308fe187c07681170cc607fc19782dd059e21242e8882c83ff082c0ff88430a7220920cac1c11c0603b41c387c30f6a09c413686b081c30aa408487f301c220020aaca3d256a0d1404c841507c10386154879f100e070401f8e0281af02cc1548edf008201d4084804700e20624144825b019e14ac2e180d7098a03843f9881b104220043cf8591097a0c14301880f0ebe28f432f9335100d038615484c1109a231c0ca87c681af02cc023833325e21364070807f03ea035a070c5c3008e14ac059807504b6033c14480710552055407041e981da0702070c0b300920aa402080750212011c03881890512096c295806b09ba170c3fb87f3104220043cf8207060a05ac38f82dd059e0b6c40e88030f92174c070842b08d505560aa815921be0c0c46341558cea19e432f876320fa253446387c701da120c08b40b3816628f4023852b00d6010426c8345256a0fc42079323082a3fa41cb852500f214fc2a1860f21023d2c2fc82830b7a05540d2880b10b222c44838905121220c40b3830305aa14447b241a5875e05147249147160a09141d18e8c82ab1ffc428877b114a227444d808306f9051e2bc927281670d140a3833f066a02cc023852b00d60104024844907e209242aa823b2512170416c84550312089c0ed8155034a07a444a88990ef600f489f41e985aa429c1d48856834b20a416a882282ab23b40aa882b105220bc3f988470ee21de414583032549055616c884b0349051e0aa81470092011c94480b3227206242338041092a04ea0aac1550672295a0d2c1a5051a0a6c46141a591da44342a7872d052a3c740d281e9227e1cd4133826b1bf507a64298177112906966b081a503d10a564fa8a2e8493013c0d38247816211520aac15504ba0d14023860f09b2065c18781ef8a82102c2a241558166051c0aa804700924a24038811f0312119c223856a832f011c03584dd09b2176c2fc85530a7e101c2924155808e0124944815500e211b40c4c4dd21cd051e0598147008204240aac04700921374944910308d9051e03882b28167011c26c80b30c1e0c5406bc54107a61512059c0490166051c6f980d701cd051e0288ff72169035e02480b3203e011c035804109b237cc07184410922109c06b8283050a0ce40758345028e06242a181551e96104c04c418980d6012480f8df3028e011c94480410aa610641e482f726023d2c1188a8714f229ec5468a83151e0dcc2d7415580d6012480f814707e202cc06780472512097c29580410892136429283b305b2150c47685f908aa076c03f80af02aa20bc4119243106238740c44155a21a153c3908f7b03d2065c44e87ff097e05520cbd0a7032e0e1a0f4c6a91afe1a2469b419782ee09143f087a4828f1034203840b0765035e248804700d6012426c85a1132e0d1417985f90aa6052429f868b0a4902ce2238049138a01440239289203e097c22480b31052211c3d188371542035c2ba8c69190e32a47d08ca081674a242b58146815b2274299886c808f0d14056833f066607dc02382a305420ce403a8049203e01ac02084d915ca0aac05985f900da065c292841508160f2411881af14f220a40f48824832f1464207840705e902ce02080ad067e0ccc0fb82ab0092) (ReplayFast.packedGroup 6 0x1e40b283810166119a0b2c15901aa4394031807f008208147a584d90a7e183c1419081008e012426e85bf032e11ac919810902ca056406a84d90a7e01040c48132832f056406a80d3081e01ac031807f09b214fc307845500f201041029081016741e4059804681a7056406a90e500c601fc02082051e96136429f860f05061154840804700d6034c03a804909ba0da4124841b08ce11b499e849102121e740948165a54603742c3415980c601fc0b28075008e01ac0248449147a0d14069840d0816101c03c804f02b207e4412884f10ee22243bb851300d219520acc40708161034027807907820f6c1eb81591046215c3ba886510b220d401e84f908622c9a0acc04f00f22da40cb81591a5a476c6a78d4901122d8a0cbc04f00f220bc3b881a100e602841bb8b8082b32da40ac88df0b621e020acc8350d520dd41b981c514dd018e0b28075008e01ac0318a3d068a034c206840700f2013c0ac83db07ae0f7c105415988161034027815903f22094444887309f202e20acc40708161034027807907b23cf40ac882310ae164c3ba4159809e01e45b4819702b2210c4178771106206841bb80692099056632a8e1d02b1065e0278079052e05642d885130f21056626e84d911c2164c3c2406380c6056406ac16500ea011c0358041068a034c06a840f0826013c04c81af03f2209206ac197013a02649918797047e02c4057831d01aa208c3f3868c81ab13641cb80d51066244c47e8513040f387432a40d581aa20c4482890b0a5a1a3206acb69040e0354289914511e20eac41a42079c3a1c0a0cbc4d9072e07e4427887910ee2224289819706d20e0495a816682b3018c0b28075008e01ac02084d9068a034c20c81a7082202641cb81f902cd018e03189bb00c601d4023806b008243941a280d3081e104c17b933d05b2313c2758c3480c714ac03a8041009213640ac82f7040e439429f8345256a0fc43cb80b1015e119c115933d00c6011c02484dd09b21c242ee422b808e01ac79b84d9072e01042e885d504560ebc5cb882310ae2194434837b106908ae26e84d910b220c447e890510162384481890916d20e7c310842d097e20d424f872b06e21c4a103c04102b24b9417b415980ea05641a241fd861e44aa0acc04700d63cdc26c83970a5601041f8822b21ca14fc2a1860f1e9615dc0fa828300f207f410381ff0fee21743ba886510b2214c25f83d1060619dc0ac41ff83fe2ce2115c4d9072e069c20a841906d201e4105c207045607bc0ffc153038e2cfa0f7c82310ae02e4130883882cf01e4412884f10ee16c43bb416580ea011c035804109ba13640ed81ff047a02740b28543068a034c0d38415083210441b48079072e082a0b2c3450082076c11e809d03fe077c03a804700d6034c0b28411081e104c1b4804f035e208c419884302a6059c2988f0f1681059626c839703de01e405b841708320edc0b241ef83be076c0f7820703ce0aec2718c08847b07fc0ed8075008e01ac020834501a60aac206840700f208f48d581c2847b28f4203840d009e01ac03c80410556011c06984dd09b20f6c1eb820b840e08ac105862704d22382105c20700d6071c1058823150a0664602422b97d62ce45f68a7906ea215a105c20700d6071c92f882316760664383420797ce306460e925f167907fe0ed8075008e01ac02080490892136403f81ff068a034c10283c1147a0f6c206840b080e0f5c0278079047a150497390c916d217ec1038d2d06ca1b2c38d820b044f2bbc576420b809e0f2439a8db505b21ab41378598840f0104035823d009e076c02384dd03ca06d41d6822b079217446da858313fa1612102c4d90a86106411841ff83fe079406b8437008e01ac020834501a637fc0e387f7047a021c206885c83ff035c21b807f03b601d4023806b00820d1406981ff081a101c03c823d0522196a0ffcd2d01ae10dc20f819b1c69038606b81e51bfe37b46f181c7078e217203ac4d900ea125c7d740d7886e0b0a03ac04101ae076c1a282ab008e01ac069807501c210342038079038608f421b85e30522368c0e48d508387076c0ef81ef0386054c42c8627074a0eac6194153838a072c60e40e181c2010406b81db068a0aac023806b01a601d40a9836f256a103c118807903be07bc0e1853110ba319403488fc83df315c626925f0cb5054e070804101ae076c1a282ab008e01ac069807506d207fc0a981970a2607bc0ed8231010e104c4054153808201ac023807501ae0d1406980e103fe076c0a98231086e104c47e85131c7607946ff4153808201ac023807501ae0d1406980e103fe076c1558153082623f42898c09183a079c62b415380ea010406b81db068a0aac407830706d20124023806b01a60384102854707e2106c3c383bd00be02943258f7b02a64bbc47181ad0b6a0aec02684f5226a245c23185be82a711a4075815283ff076c15587f710ba021c29881df09da315a0aac37506e64aea070c04101ae076c1a282ab008e01ac069807502aa07fc10392b1081610641b4823100f2077c070885910ba189c46089570386079c92f8c1881c3059c47e80e10f0d081e0ed82ab103221944828207081a01e40708790840f244c04381df02ce0da41c081ac83ff076c15590af0822103c209891310ca0da411881ef82ce077a0aac04700d6)) (q (ReplayFast.packedGroup 6 0x10456f8aff165e2bcc558822b165104660b981130b1a00ec0ed804109ba16940d6811902ea0b6456f8aff165e2bcc55881dd156e09b411588af1186100445f4175808210f429b855f066a498208cc1ad02e6246c1e441179a360f82039cab900e62b52076c0ed02270d141ee846c81db01c4199803b03b6010426e85a50127185c149834480e72ae43308aa6807f00fc696804125be0af46778113191500fe66d8ad5022631f201dc093007601cc0b987a9035a21cc19e803f068a102c44484f915bd024626087f880e7024c439807f006e01cc17e87a90ff61204048811710dd024618180ed141643ea039c037012601fc263834510e2045c2058407081a21bc44488770eee013c31082111b0205b489a864d0c7a033c78f911f028221b406d87d0807700ec22483c100e6064c1128449078200ec03989eb012621cc0b987a9023202440f487fa823300fc240816b051a01fc02080970eee0584201820d014e193c329865f023209b41398b0915d627e419782cb05720b244384093807611241e0809302ea27ac0398193009e05cc73386b504da07020bac4b5090a024c01d84490782010469684c502e606b41e48ad525be2a9c1a1803301922b6c2498f0515b905ce6f984ce807700ec2628173007612d425b83e309b205d404984b1099e2b6416283c8896f121469683c100823cf46df8de7239e377225ac095096e04ea01dc17310e612d4258886f099e1ea479e8cdf15b203b401d87fb01221dda267c04109ba30c409383451e7a11b419983df216d12d60b98d2d00820e9c2638f3d10e2483c6df43a785fa0e9a0b9c4b502e6131443884c723da130602084c0898f01fc0208345074e102c203840d02c204c40958889009e1ddc16488850fa2181c1568a5905961ae2262c093009a013c15684c3842a06aa25ac17300821374258834507be0f74206846d098646fc16285a5186212d41e484a88987010426e887110e621bc3bb9329095230c401d87a889830ccc19c82c8896f010404a929c89630a146f9859f068a102c1ee84b082e73cf40b982852266167c2578117068a102c258c40d035a0f242584117a26612bc08b8050895f37cc1518345016214320b9c2b51e7a010426e84c3068a11a4236840b080e1034257886f115e22fc458877d237e025431085a5118e04ec4008c310982109c01b8173116d12be25b84ae89873cf4257834507be103425a84b784da356c2798e42896b013443788af0f5e1df4162803b105620e458b44b185b22c5a257c04119fe33cc15e8d1889532bec1368aac8943210c426852d106502b605688aa887b102c21e449f8082185c8a186be89373fcc1424495813a0c5411f43d989b24c841ec8413013512461a688ce81df03bc3d94401880213d483543bfa58e0efc3de40ef91a203bc8ae435d86ba14cc22641ed83da3132024c4d903f2012494c448da1160422241c0411a520af467c445b88b6220223fd133224911d68de818110a911c64728231151511ae0b88a9d15364cb454c4467809a06b416c83c915fd119626c839726420f5c0ad435d926e0d7447d445d90ee21f41a68872889b21e4440835d10e50dde26c85450181018e01a83770d9a018a0dec05d0379111e77490091fc1111656e8b2503362b1a21fc3d9068907b621f81ed03d636e221fcc0503ce306221ec419013510e6512810e885b074c8a881d4883f2a1456d81e515e10bf6048804c84eb103c1c14157805a016c0f282751db6267c34182cf0d0e0bf436d8635239a412425a849d02ae19ec33980cd261d10160668fd687f344ec03543e1a32647cc1f081a31ba90fde30a81f50a890fd615e80c90e8d00ae0e2802a87d70fac00c800f15810fae5b3801314d10f860cc91f283ff2bac53f81e515a9054e0ff8b3d02a62f9a1edca5106d10f460e481c716cd0f3e0558992876b2e4c5ba81c7177d0ece1e083a983b63ba21cfc4491e710e561e38db6871f0af44cf437b893a19ea1b8c2bd0d010d962399332867b209c412800c864f0d1c7a8432386d211a2183c2a9066d0c063d1800c85bb307415e8c2a85b701641c742d580b20794776862a85a700cc1b9903e858713ac66942c19aee13ac6d3402b80560b044e7857913a50b062ba857113a100ae4e589c90ade271a011c02300620b02011c02317a6009c53b4023805a00ac0118aa6858300ac0128a7a856701d402742a589161a52134c1c704d10a6e02e91a281ff0a6c07f8c008537387c0f281eb1bad0a5602a8f0c850711c424d41b780aa06da13cc16d12a509c60648fc881830fbc060426b8816130a134c0590c71096e2588a9480a7003c029424d83261582122c0cb2339051e2178146847b01647e6422b8192469a09bc0cf026d082e21783ce840b008413c41cb860a1c520cbc05d03710566173933081a70c8c19340b380ba3f2a03ac1d504364062035c4690b55018e01391a480930c6c18a8108808f20d42f286a88083011c03580410092112426c807500c6056405980d3072e3cdc1a28419034e105403c836903122da404480831c3a270432a83c71065020e47e880b01061e12044cb6909b20e5c0b281cb039202246a441898fee2174041877482cb13641cb8b69228a270406ac3c711f9034e4dd80b3868a0564031807f00d6010402484d901aa0814872853f2102183c22a80d3081e) (q (ReplayFast.packedGroup 6 0x9b467d40df87fe05b425184dd0b560d346da820f00cf393430d84b90e261d8c4c486051a2208ac711406580ae137401180950b560dac21784290992082c01f8093055a1a9402084d911c222c43c288cb1216100c2ca816d0b92240c1a28499087e0fb443b864104da1192030c0d900ae137401180950b5600fc04982ad0d4a0dac26c806711c222c43c288cb11fe242c2018595060a05b406f812501ba0d1444d87dd081608a414582cd120a39345cf8e571b9a343470b821100360dcc030806501ee40b478e406781b200fc04982ad0d4a015c03387810f321dfc3c5847307f6186c25c80df024a03743bd80cf0ed60b340b484ab2331019e04a803f01260ab402b816d022e231c49588dd01be049406e82f9068a22ac06787ef081608a414582cd00ce12ac4a48a0701dd045e06c805709ba008c04a85ab007e024c1568041022e12ac08c812502361f6421d87e30226189411487d48237036c06e88cf113e08a40894119916e1da43eb411781b212e430d8095007e024c1568117115e22dc3b9812501ba3c7c06781410fad045e06c84b907fe05b402b84dd004602542d5803f01260ab42ca8305024a0d14205811711922354467847306ca03741fe852b02661b444384117855a04940898229022e036c06e889e822f0ab409280cf024e00dc1ff811701be3cd442f906d0fc5045e25c861b07fe22643ea847305a23d6a089c5950ead036602b84dd004602542d5803f01260ab4352878d117224dc48088d102da186c18280d9123e037c09283451142033c06e840b05160b343f2892f095603be108923481b31e3447584031202082c251834d01de218410d80751e6a07443d082f10a1222843f280d9126903be30d816d008201a410482cf174e2df45d485ff04c9025601f8093055a44cc0d54093807e024c15180948127024c02b84dd004616ac6da803e8127015c26e80230b56083c1a2840b05b248347444057804600fc02b8093066602561a288e9024d024e02084dd0c2e024c85a881e812730c4124834480af261401f82ad05ae00fc156812500ae01048df802309ba0a0440f86170526058c37e81e880af00fc15686a5008246fc01184dd09b20244189932714b2207c93082c9226e0b9417383451412148c203829309a208340b9403f807e015c1a28073881a16d202bc765007f00fc02b8073012601c41a28281062a0aaa049c11300ad01ce01f805702c20a040388112807f246c1e4805700fe0144011804109ba1c1404a809702c200fc04985aa807f0f243a78051008201cc89e882b10de22bc46387af0d6a080414c84810806186c18480a70c9e194c32f832f02360b2c06782c9115a2b4c15b91db007d025602b80510046010426e91bf012a42942d583bf00e60774558405780a2008c02084dd12360f2402b81f9237e11fc29d85ab00e6077401d405787a6014448d83c900460dac02084d900ae00ec03885bf022e0464048859d0502150418b845b01de07fc07f92df01da2bba08cc4dd0b5644ec1df4117879201441dd8aad265a2aaa011c023068903b60f28a7909e62a0201dc041150e2b7c01d8afe80af0f24028804108ce0b645438adf00772cbc57983f51561008e076803b0082102c203840d044a013c01181190792045c03b805703aa133417881d1066a3dca08bc0ed081a00ec2058407044a04641e4804f07e2010426e811700be05248a88079033a05c4266870b03a6058c89682c9067e448c09d92910b1211742e08aa1083e0b6444d82b987422c9a0b8c04102e217d20cecb0f09d22b020b8c3c9009e06740e081710d6906762b683c9008220bc3d1884310621dc42408211069a02a441b864f0c4a15ec31d882905b24abc4234171a62605c42738a8715be2bcc20e82da822f03b4206803b0816101c11281190792013c011804100ae07543d082ef0a12133419a9133029e058c164813b0932109c073934d033a0b6408b4057878209ac35a81c107c206ec99d80c9040a0e8c02b8fea8233013c02084dd09b2049c6188fe502460ccc19f833909820b640b1813324261ce40e885870a4a17d41068173164e313c7578e331b3219fc74140ed8076010426e84d901da0ab435283450816101c08c822503d206ac19a833b0436058c16480790a4a04cc338880d0b1608340b9828d11c2226c47f8909120e241423c84a506410a3670e81a510a107a61568127006e101c205812503d220340a581490ffa010426e84d90a4a19c4139c589227108961a284d907aa3e1c7d7420d89b214941d7922a82e701040b941e9880e102c1f880cf055a1a94020925701d24d3479a84cd0d5e13441d7817397862e6459f8b8f17060fd45ad4119868a01043b492f3084e11a41ea849881db0d1420684a6807700ec0ed80ed226612bc08c82a1074e06a208cc0ed050a167c89984af02270d1402883df0816103416c83c902e903b608c822501da4cfc1a28119006e044c076803b03b6010426e84d907e20f7c20383dd081a11a4155804d02c2049430b80cf0b4a17040d58fa50676086c0968fdf0a4a13442fb86af075e2e3c5c181e717790466089803b078205cc08c859b068a10fc79e83df081610340d683c902ea07740f48d2d154e2b5455d8ad715b62b640648ff500ba0b4a0f4c17503b6061c254882f20a60dcc58941dd915e20ac27c88be82eb) (ReplayFast.packedGroup 6 0x14c011810b021a488c2ce90d706d60fa41f7840b01e9014e011804109b2014c08183450816101c206807d00ee04cc06984cd0a4a0b9c04040d38046014c081807d026a04cc1a28407081a38640ac84d1068a101c20680770816034a03ec053068a1034203840b0046040c26e84d901b204ec03e814d02960bbc17982eb041a4a44292858901ee23cc034407d80560d14206840700e201f4079814900f20acc09440f3808201f4338802b00e24a8c26e814f01ba09ca03ec02b00a60d14203840b0046040c26c852500e603cc0a792d703a204741558335043636d42cd91310a82025407f8105008e2bbc03e81e503ce02fa023c4d90a820de41ba8ea1008e414a082c4d90a8220bc35e868c81e7136401583450816101c292840d00e205240e6850d025103be7cf80a881b300ac02983450816008c081807100821364172812f05923ebc94e83130a820aac1f791310b7d014e1a2802300a604740158407081a013c07780f300ea01e406c814e81f7214c42a885904523922034c77b10a201a444d40f780822dc45cc922f16a2090c44b40f381de014c206804f00460474266927d1f7503be029840d009e101c20584d900ee03bc266852505e21ff2077c053080e103403b804f081600ac02081d509a2034c2fb80d986764ce2069c1d501b1014e015908901a6014c9a680db068a102c203840d099a38ac0ea80df89a20366106914081a700ac84480dd068a00ac020840b080e103403b807303aa13448a0820d0af617ca05cc15102ba411459f4073880e102c015804109b213342bd923080a700ac84480230082137426c864901d2052c03985890bee0d142058407081a014c96b8fe680a700ac84480e90296010426e80730b1217dc2b68649019e01c401180eb09b20fc42058407081a149496b897d03a20cd46da82c90b1a014c52581e3007e20bc41b8843106202343108f3f025a12ec3f9405386d6101c20580950b1a10341f884dd085200ac01180eb0082136402981e703ca02fc1eb854109321674046818703ba02e2046c08d107d02fe07f868d00ca2a2c1bc882e80a70dac203840b012a014c03e409590e60cf422e883480a71634206840b07e21374214802b008213641eb8541093216740298ad515d22b7456d848b204d014e09d815109ba10a41b5802301d60f0439a9027011a098404a80cd00a62e040d18b60812b37bc8bb8d34811b20dc3b88843107605b448a407d8082185c03e868d1bf2378c3ae8ae280fb414c21b830b14f501ce89c802a80af051c02b889e80cf3c5409d40658d1a2ca474284cb1d4100ae51e80230782010426e802b02a2057c0ae834508161034032810302020dac40f85a7041e01cc1568023147a00ac1a2840b078205440ae840d00ca101c081836b09ba04042d3815f0082207c107807324fa019c0d584d90436085426885250a822f045dd8bc5172a2d0c1348b7680e70b640278d9f1bf63a247528b2d0332132a032c041009a119c0d682d907922b7c5978af3150e0c9415e802d011900ae51e802300821374015833f06721304099813b068a13f4205840d00e601f4151811f0552043c0a792910b0e01e42fa84cd03a500ae51e802300ca04cc1a284fd08161034033804f00fa04a40a5802a80fb013c16c813b090a0104085810908ce0f24224825f165e2bcc5878efb057a2c9446488cb084e1242015ca3d00ca0d1420681330816019c02782d909fa010426e81292546484c06e85870bea13348a9820d1d8e2ed46cc802b1c65019e51e8023035a06ac8f6833b24fa0652032ca3d0046010403283450816101c2068067021201f40d58093866a0cec164407d8082137426c82d9009e04a403e82e501b604bc06e82c9253a161c1898541017d01f6020807700fa0b8c040d259066a0b2203ec07709b213442928a6f17022dbc5da8199052d019e0208105061a013416481ad05ca0b8c03e82d9079213445374065947a008c02084dd021e0c3437a82c900c2168c19d82e505c60b9c4c29261099a1614203840d00ee13440d5820d0a2e0514414406180820b841644057828e49cc2b88926807f07846964023947a008c01f805701260ab4352809500c2019492d930300ce23ac3c68937120221841ff806901b204c409788150fca4a9c25580d300fe02040a180f281b30ab4352878d120201a430d83ff02da13641cc892d228a12cc24e8711123e3cac09280dd006e033c83687e480cf496c26e85ab055a1a941b58067118e242c47d879910d60fec239806901b20e6c39f40d9826204bc41087ef097603ec501905a80cf496c26e85ab055a1a941b580d90b2a019c09784d10e7a2e1a033c59524b6064c26e839b0992019c39e84d10256050a06cc4b90c361364457877d1162214c23983fb02da01a482d87d7023204bc38883992289019e26485950e7a04f468b8cfb19ae1b546934065a60600fc04982ad24ae05240924061807e024c15686a526060184353807880c3015c26e8023012a16ac01f8093055a1a941b580d900c210bc10584290992019425180ef01be1e043be83fb069a16541828a5500cd03be26488c711f609441a68e4d04da344206fc4dd0b560dac21784290992082c07788ad11920c1406f40ef82da082c1ff84a30c3612e4389876309ba16ac1b5842f0852132417f80df115e16540e58113057a))))) (q (q (q (ReplayFast.packedGroup 6 0x764099839725ae07542fb80db01ba08342c485c5034a0a3444c889f115214a4428409d811a01a41a280230082136429f8543063a1854231809d1fc2104c1cb8499253d027601184d90a7e01042a1831d068a18542cd84dd0aee3d2c0fa8f49225a04a40498a09027604cc24c80db01ba0e5c17d8587081e19c416c80571772314c6ce8e37038a0622046c02306da0e14034810f0546008c1b6804101d202342c6849b207a03d485c8335013a239496d80a517ee310c0838e6481d30a8c011836d068a136410c841908224b6c04c8397224a08c407480e3020220943bb844d10e600f4541410180460db407f81ed01ee3994083832901f70f141ba88e281ef0d9c62140bf804608c404c836d035e0cf47328367017d03a689283450822106401184d90aa6151418c825d22a2075406fc15303dd0236034810f0546097c1a2843900460db402084dd09b2023407a853f0a8609fc8c881b105b2037c8929081225a15dc06a80931412106c0c4813b0266036c06e84290b0e12642fa88ed07620fcc02b85111d8d037e01184d90a86076c1a2823b1fc2097420980af02964b5c099813503ae056415a820d1b322c9c5da8e33036e37da06ac2d900460db41888e65187d0236034810f0546097c21c802306da010424a81f9011a09fc30b88e5014a302c5458bf718be310c60f8c2d0052041c15e818f1cca1a1496d897d1dea024c117817f10a9029601182310d4a10cc3468824811b008c24a81f900821bd424d90b924260cd447280bd04623172034c0eb068a008c020815102ba04040af810306da037c052833b067e024c10c812900d244f407a81f911ca023408d8e0518ba390475581e5089902360fc802306da0d1402084d9081e0e5c046820f12de06b42b281131816378c7038ded072a37c2046c02309b20d14207839706de381462e8e411d563aec0f28059078e0d82034c3450046010426e84d90b1a16ac2d386170b66150c0ed8f49225a2824074840f0a4a17dc106806918b2054c16e885480d313642928023072e28241b6804100d204e4268848517622eac9178b8f078e0d0a034c4d90a4a008c1cb8a0906da0d141f880db01ba04b4046865500d203ec0bb8b691c3a03546c540e99412033c011836d068a0fc489c856d0aca03a406d80dd025a23b40468621022a05b407b886310be1f4c4304115807e1e043bf877d0ef6461415e824e81ef00fc011836d02da03dc01e86a9038a4cea07bc34507e223ac477828311cd03a6011834508360db4020813909320ec42fb851b057e0fcc16f861d0c7e12b483f8f91007e3c7c22581c70a221aa447840a581be008c081836d02be04040ae834507e2010426e84d925b607d407b85ab0b4e17a430b908904ba16cc2a180cf0596052c20a8553082244e41cb91510ada09540ea82bf01d2146c2688167040645fc09f83f30cd63c7c30e863f095a18f42258165014903de0af815d03ea037c96d802302060db40808345008244f407b8113022a303c6058c11180617f4472891d082a0d7208ac15d0202040c06f92db02be07d4020913d01ee044c696802306da432408b80591c0a37245718de31a7604641078013023e25bc12e856504aa052c6f880e9019a113c217900e8227044c08b812f022a44840f280d704de2bdc0cc882a822b224c08a886e825f2cd472092451b59045e011836d068a13644728755086e1054208889310f2220422683970796165474b411380460db41a284d9022623943aa841508220e5c1bb826f188e308c0f3844c82272a2c62e8bf7185a0664137882a81bf040c0af810102ba137408e812101be16ac08b81f501ee044c08dcdb5041d04660208d2d1b9232146058de31a76381c02c80c5003a00bc12182bd1349044e0118345022607ec47241138082044a08bc4dd0b560d14011804109b2086429f81f911ca36d41078113997e38147678c5d1ce239046d680c5003a46f206fc023068a010426e84d9103e185c11b85b30a8642040fa912d042a092420780790a4a053c2fb80de81ef008c02084d902be0fda07ac023008213642a1853f227a40f2079c1270246130490940e78126008c18785ad047d024e020809281c7008c5fb81df17de2fb41e2887881b30eb496f885481a7239434640b9906e20bc1a6883080fb0104933407380461d544298b41038a307a029d2f7187100ae27981de80470d140118a3d00a601cc015807d269a038c038804109b2102c203840d0172149402684d10be617dc2bd833b050e06a41e48a5e804728f40298073005601f49a680e300e2008c02082f10bea15ec1438345081a01340d683c90b7e44c4235407d80fa034c266834481a707541a280b980e6101c93a407d868a13340398a3d00a600ac0388023078201042058407081a01e402684d1041a145c9178b8f170609ac05c81a90216042419a859f23e101ce03e8072810329c458883a3163d01f61a28407081613640a682ef05e614940404073868a101c205804100fa052406980730ce2075404040d380fa052451e805300560d14203840b01ce4d348a984cd0103083451e8053081a01340d683c904d62b84565819b164d01f651e805300fa00ac1a2840d080e01c4011804109ba053c12b80790b7e17042cf84630212110c0af85891dc217da03eca3d00a6008c26c810b025a3ebc0158071147a) (ReplayFast.packedGroup 6 0x1260d68045068a008c26c85430aa615542a28415083244ec1e48231024e03cc052833903a100ee0ed8345004613640ff80690092150c20a841100750126022804115162b8c57b8b3707ea2ad201dc02306d2011401d81ff09b20e5c20f822701da2a9c56b8abb15b229ec064802106e628c2022c34500460114030841508320da40268fe1035a0f24024806500f6014c41787711066021454183731501014e03d834500c210640228415009a008c7f084d908220e5c02981ad07920124032841f0aa60da41f0883911c61e0446f808522d901ee0248065068a018420c8045082a01340d683c900463f841928ade8093014c011834500c210647f080450a720122032c34500c210640228415009a014c0d683c90aa6008c26c8411072e0da43d4882510ee21cc9b081bb10720ae2029c02309b20d140308411072e10647f08045082a01341b481f900ca014c1e4806910f208e44124069886e0ca2029c06500460d1403084191fc213642088397082a0da40fc80c100a60114026822303520a8415384c10eaa02b41149055119901961a2806108321054022804d035a008c1a2806108323f840fc84d908220e5c0228415009a0da41e48a8b16362c8404e83c70f0d0186022834507e2008c26f84d900d2014c030841708260da41cb80db1dd2239403d881300de02dc0d6868d00ca041404783010f9a20c44218833109a0b64240816b0956188425e830900e216fc2c68f5680f7008c034805301b62394774806109b20d142098397082e0da4020806d017a01ec05b8671035a1a3483f808f18ae03760708e3a81b701840348045004607e429e8495021102f61a2806109b201b402280690046104c1cb80bd15ca035634680c39062208c14b8e1d0bc502f61a2806109b201b403480530046104c1cb804109ba08840d681ab01620ce403884c1054e3d2c2fb80b98b0a171432d820d051901be1a2841309b201ba030c06900a601140118fe103f2239403a8060813b008c01c8879104a2b3c58d83c7164100e601180850f7220cc01c8ae303ca2bda03ac1f9004601d402681ad0d1a0f243b88833067a0214545407583f2008c03a81ad0d1a1dc4419833d010a02560ef84e9057501d601184d9068a103c1cb836f07e200dc572902308ee1b0c10d80750356142419c84c10542074423e832b00be0844077854c80c3008c0348fe103f2014c4728045068a010426c8061035a013420780790a4a196c2688671041a368c2748ec480a7010430b831f00a5018603480231fc207e402283450082136403083c90112103c03c852502a608c40af861711ca178c14880a101ae1dda030c045068a2b9403480231fc207e4030815f00a611c2030c1f90046010430b88e515162b8c5668b0315ee2cdc15e81e510e24af4030886c80d301141a280230082136429f854325b20c74843805300d205742d981f508360854572838481131e943ba8039104501a60118041068a136429f8543008a103c2098fe1009a3d241e48069021a097c8c882d908ce035456f8b2f071e2bca034c3450826011420780231fc213642a1804d1e920f2429f831d00824204164912d25b2166c23182d908ce2c945438ac915be2cbc57980cd057a11d2029c045008212340854045868a008c26c806900a60484022840f0822104c02780890a7e150c18e80c28113008c0348345008a104c04c83db0822103c07581f90462022478783b103aa054c42e87f7109e215c43287f101fe0dcc07b4089868a01142098069004602640fc823107b6104404e404580d2014c0908089004613641cb811d068a010c9918045070202540fc8231013b038c04e88e50659027603480410c26185c993827f0276043c2318498812b008c02084d90a7e150c840831d059244b40998079029d010e01184d9072e0d1420d80b10086021c29f8543063a0922043c023011e03fc043891311c620cc27c82630575021e047802306d2023404a882f0fe60dcc04380f6812b07e40118369012a201c1a880871816066c071409586e613e407b80871031023e0fc802306d221e44448873104a13e4046cc49011a3ac41e38ea0811b0f341e58e90811307ec1a2405380d20d14011804109b2023404784150832104404c8397013a014c2318499027604d404981fd05ca4b6c16483130a8a015e011809906d206bc04a80b901fd014e01184d9068a10441cb809d0832026420a83691be6112402084dd00a6154c2aa92ad07ee36d4198870b0bee01e48e0921100ae02940c48083011238741da40a580460da406f4053804613641cb809906d2112402081f90182184c11880e300a6008c26c839706d207e40608755014a21e422e895704de30ea052c02306d207b407b832901f603fa04ec041068204ec09a84c10b99023e04e80a503f201a40118345017a104c11883db081e036c09d808f1e1e0bec0ea8153109e215c3ba8865076e03dc0aa80fe81b707e4011804101264c9c96d88e5020a2a2c0238c38817b027405281f900d2008c26c8397011e04ec09a84c1012604a496d8149017a1e8411885250386059a047c09d014a07e40468df3089201a401180410932118423180c10c262394047823101c6014e6058a8b1886014c62e408f868a008c20b8db5011d029603483450046010426e84d91dd23f84991849f047e039c20980af0662)) (q (ReplayFast.packedGroup 6 0x72401f4043868a003c20c8411007215542a9842d00f206b420a84dd09b2010c3c288310c122382021c025068a003c20c8411007215542a9842d00f206b420a802309b20e5c1b4914510ae208c2188834804b0d140078419082200e42aa8553085a01e401184d9072e06b420a83690049003e0d6800e807b24148948784801f008c26c80390a7e150c18e8345001e16cc20b841308aa0da41cb80af00de4b5c01e820d004b009441788311046020470e8b6906ea2e8a012c02b008a010401f81c100a60f8406482050caa01540248025052a286415e8da8807b0104338807d0265003e0208345004600e426c85430a7e4b64295804509ba00f40888127024630c419f83390512130415482a31e96033c2d3809908920544021803f0382014c007805703a2019420783230e660182032c04109b214942fb820d0ca90186022803d007214ac61881270512130415482a30246033c01184d90a863d2c02181c100a6032404c81510222010429f92d909ba169c224833f067200fc00780572676009407e865923620f841c2801505b218c402e8bae80af0d1402085050c920d047ca400f8192010402f805503a2003c02b803101b1015e064800f008203f432c86570c621a6400c8ad3157609b411a400f804a003c98d4053870e1ad2021c84b068a0fc44218771105620b4414816d04220be4166824b09d23c7201ec02309b200e429f8543063a01141a2803d229611fc896805300861e8c2dc840f0341014e01184d90a8601141a2914b0a7e0c740209081225a0f24044840f072e01e429281530bee020c1068e1d02e5010e01184d9007214fc2a1831d007a44b48408045068a0104021840f00f214942fb820d15122c045598af516620fd4570403d868a008c26c803d00a60e5c20783c90085014e01e802301320d1402983c9081e008c26c80390a7e150c18e8045008200fc0e083870192009402b826d00c20af4599812b059201f4171807709a214841068b8280c301040304057870e01141a28041049a024402b8b33057a01866fe81a31a81015e1c3802b008206640cf83711b41014e01e8041004600e426c85430a7e4b642fd8045037600fc0e086b500ba01241b6845f0892111402b826d00a63ddc597405780ba00ac02092df054a2ba2024c6b5008a070401f804900ae09b413d4057819200ac020805325be1a72029c0c9005601040cd8ad30d3901260158045008200fc0e086b5165e2c5c56f80c90091010e01184d9007214fc015804500820da401f81c10d6a03240218b2f162e2b7c024c2bd1ec1010e0118369008a01042b4804301a246443e088bf01e224ba021c02306d20114020856909f203448c887b5115e03c4475403d868a00e411d807f0046136429f85430a5601141f888430ee2084401e92bb014e192c32986e50e5615342848043081e0da416c863701a220ea021c42d034100f63b88843068a13641e4840f10620df4044842d0a1211ec96b403980560d1401184d9035a00e420a841908220da41cb804310f21ddc4128873013600f441c808c80870d1420c802303f209f40b08098807306b40158045068a008c020803900861a3419e87711066210c0fc80e7228601fc04c8161105a21342d6924b05fe0cfc8998823024e20ac1be82cf0f4620c4147840f04f20f2414e8b02808706b401580230082010c19e91430941010e01c81ad008a0d140118041035e070402385ad01ce450c19f9133024e010c2078369079205d435a81dd04da2aec96f935313c9010e011804703f216b43a58042808f011401181b311c9010e01184d9072e00ac02080790a4a059c2d680e722860cec3f385f7008500e60d6802b068a008c02084d9082e104c1cb808f093e02bc037806d0072239425087e70a7a039c09986710087083410385c480730d1426c81ad0056105c0118413072e023c057806f00da0352015c345004613640ed802b052610f424f809b015e0f644728413016201bc0368039035a030a01cc02b068a076c011809b016210f4149849f01a500ae0ed802309b200e401d8543005500ee1a284150832069c956804c8057056c01c81db008a0d1401180410056103c209804d009e0ab40d58125066a44cc10d81630c2e282411888e503be115c605826d00e500ae01c81db068a008c02084dd09b20e5c015803b0086105c05b8ae523da087c1538333067201c4260806d0c2e17dc47280b88057008c26c839702b600e40ed8045068a44ec472804708360dbc1c080ff0056011406b802100a607946748de3009237b2029c04519f2389c7168049819228c2023c1db0046011489d88e5068a058c19884d9072e010420b80b706d201bc03685f70386083406e404380720d1401d8417008500ee01181db0462025201cc1db008a0d1401184d9035a00ec0248053008e105c2078397007208c40d781df03da115c41888431066004c1c68531181642740ad4039868a011c207841703b600ec0298049035a011401184d902c644ec19988e5024e1a3403a877100f21494411803902a5011e0ed803b00a601240d68045068a008c02384130792049c618833302c60bd2023c02306d2076c01d8053009206b402284d9072e021c07f913b008e0412029c049035a01141a2804109ba105420c84110792049c618833309820a8c0b186170276169405f909700ad) (q (ReplayFast.packedGroup 6 0x2b472340c1812a014e64a84e500a5025627884f3012902b62748d5881530f04120408fa3c64aca021c353008501be010919680c308141f54057802a3392029c4ef1add00f62738d68803b076c00e402d811e004e0078012803b0ad40544013809a00f401684e9002600740108057193e2c3c05d8f5300c100f627480ad00de03342798e1b00ba010473a803521f200f402986f109e201847448e851d0e05bc2f6842f1fb2265a05fca0922f1014e31586351dae014a052c1bf056a029205ec185036a08ca059c44904be02ca05dc149218902ce1e281e713d5022608e90d680cb1214903405f8c6a3fb433e8295030e0612016c02d00be00b40518068805b01d403780390b8601a405d84f3005a13a40208e74805b079402c83c700ca09c40ab8267005a08b4788834306f64112016c02d016602241bd92b6817713cc05d80cd001e39ea05dc1e500b200b431a8687145239f205cc35b0a560f340fc83ef10f502c67ca92130162121418d8423060e10bc7c440b18c923f6c7ca40ad80720276274809c80cb079402c80cd00c902a6281860b13da159a053c4410c910296877901b1e6d00f63158ed704de00f47a3405f8042017a051c18102fa290204fcf2304be3b4c0ed92e70a8a102c1f4409d89e639f204ac4e91d0d024e635801f1ad102466c8808f89ce35b2046c0cd0196331a044c059005a07943234087a3aa40346b840859ae6139c6cd4083a3ce35da040d1d917d501fe8ef8d4480fb31cc03dc42f02de3fba03ccd6f09ca35d203ac4f300bd01ce04f89e680df13a40374071804245ca037c4f31c8d01b62748e8880d313cc2748e1a80cb18cc0bc918a80c713cc030c4e909da3a0a02fc4e91869015e01080191741014e349872f02f23bf2027c02d231605e416a404d89d213cc73f404989e613a473a404789e639da022c48b1f95010e1ab8a30801f003c8194041801e3d1201fc485239900f60bd8fec80773bcc914400d801e003201cc00f06bd00ae1e281e700c500967d58742804745ec026400f80763eb400783450072103c209804f0822009401580450046136401e8335042a058c44485430eee011c1189128807b0d1401c800f081e104c0268e69009d00ee00783450072103c209804d009e0ab401184c3013500e60078045068a008c02084d9072e00ec01c803f007a14240218515085a01e410685f705da19c42f982e7067204e40d5849915ca26440924043807e00f428480230076136401c85430a7e0c740209081225a17dc03c820c807f008c01d84d90072150c29f831d001e091c1a2403d804600ec26c80390a8614fc18e852b072e009401f8213225a10b403f809925ae00f403b812d0086014c024822900ae1e1c3c7838b1c8a13cc8ff4057804600ec26c80390a8614fc18e803f225a0264109842d25ae01dc096852b004a01fc01e800f006e0d141f880a32252192c48989390dca493a024c04109b200ec01f80230072150c109842d0a42137429f831d225a026496b8077025a0d14007841b0702011477080710092207c234842b0c4a01fc2958025114a44a43bd4053804600ec26c80390a8600fc109842d25ae14fc18e8ee1009244b403f852b004a22fc894877c8093003c022834505461d6c5724043804600ec26c80390a8614fc18e803f042610b4290807d225a01fc295802511aa44a43bf403f8076008c26c8397004a00ac022804100f214945cc8b8f16b648bc5d88b8301920174136869c807300ec012800f008a0d14011804109b200e40fc80b101320c6c2d6924b067601e429285f7041a2e3c5cc8b5b17062f0c1158bbc807300ec012800f006e00ac022834507e2008c444803f0eee026c24780a90ca61cac01c804300ee052402380750a9a0494284833f0859011e0158889091e1ddc0118879004a0d141f8804111ca011c99387fb046221c425f8a32808700fc01c802500561ddc1a283f1001e00dc01d8889091e02a4329872b0046010426c81d50a12148486e82f111ca074419a8616807300ec011809b005621dc26c8397004a011403c8525007100fe011802b10f200ec44484d9072e00940078045068a105c05b80b100de01b41b4865b02e61524046403b8076003a01cc84f228a05ca012c00f005601141a280230082136401d8025081e104c026804f055a06ac19a8093042a21c404d854302c6185c11888e5185a317c15e8c1e804b00fc02f800f00560d1401184d9004a21dc96b8043017602c401c404380be43a40ea802300821344338890900860264095812d1196240c2e38e3e808743a40158877008a008c8a5808302a500fe02f800f005601141a28023008213641ce8397007e01bc0ea841b0a424b5c1c082f10136150c06081d1066a024c89981630c2e21c4437823111ca120c1368c0a807f0e74012802309b20e5c02f800f006e0104292803f09a219c470e886910ba1dd4432804300fe02646c0812b025a192c42a88630dfe096a021c02b109e008c26c839d072e0114313914b031100fe26c839d0a4a00940118397001e00ac1a280bb01623874427803983f242140fa402580be003c0228345008214240ea820d0bee19c4173833109a204cc0588162801f0d1401184d9001e10441cb8025008600e41d283ab1ad613a473e4039808600941a2800f0832104401c85550aa610b40d6883110b2) (ReplayFast.packedGroup 6 0x14e1a589aa808f0d2c1a38277117611642298caa80870d2c94186a1068e11440234023811a02ac00983470046058404b81f30011008e046801300a602ac77080230136084c0e983cf00d6103c0d592168047023405580430812101c05d80228087023400980531dc2010c035c34907720f3a021c08d0026014c1a3825d0436010c90b82750175014e0558347230e28240a680430012014c12e857d21a9019e1a584db068e0d240398067000602ac777809702c20a0403580790c1601f41f38ee122bd019e039834b09b60d1c009806701563bbc04b8161050201ac03cc61707be2612033c01306960d240338281061a0c5c825406780260d2c26d834707f201e4033834b0692126203cc34b09b60d1c1fc80130692412c189806a80e70d2c049807300260d2c1a3834900f20252049c093012b07e404a81f5225a02d410a80be812b0d2c26d8347062a1844035409386960d1c1a4809300f3025403e809900f205848254079815607dc7708a0900f1026618786e3059102561a5834903e207cc24c825d029a49248c340938696136c1a380130126001430581f3050201aa049c0ab03b60d1c1a48d5b1a8e35ec665805d04da00c434e82b501261a1c349818b0372064c0df8a090085024e1a3834b1afa1bbc31a809301622822046c0130005021e10e8fe680b301645fe8db8810b0a7c91d40838156057417b402ba3fa35a40098e78800302b402e80cd00560d541ab800081033b546e7407d815600e403e80811fce0204041808502ba3f7c90b93230771020605580811dde0f9c2048022810301e4040407d80fa04748c49071010a3bbc20483e6810b085404040838426020605581f706620c6c0e9809922d63f7a03ec0ab01760034504807d22d63bba03ed24b09b60c5418e83270b5501e619f82150085013e051804e80b7018408e801680af0174348403d9dba00f40708ffc80a702ac0f98161012d011631a869300161d2415e848b0152011201ec0351dba3b5c04a917c8067052490e8f94805f158c02b400780f2034a001c0810006010401e4003801e02448f080530066000c00380ad078e00bc066805b02de10bc781844f0105016e1e382c11e2607946ab40078066000c00280530c16001c2429207010d001e305850300b60f1c1c4835b07263f4c36b84491dae027a001c0ad019a0f1c06880031a8a07948e8400380b60f1c00340018006000406b918080f718d481b869f0c8501e60108019175101c60ae813280af094c5024049809200f202ac48b0b963baa021c0ab22f100fe12180bc803f0104004c0050079001e0218f28800b003c042809100fe0014019805d000e0f14664916322de35e4217807902de018a003d11d24090016048807f000e00cc02a83c507120d6c0028d2f03ce002403883ef03f200fa004c035018a40740044005800e00cc02a83c507120d6c002801f07de07e427380571a6d007e08e805d09d603341e2815d00e2435c98f8d390892431c85584ef080a35040328d3c800b001c0198055078a0e241ad800507de03740fc801f00af079c01fc87b0019007e0669015011500160028449019a00fc8f1400580ba13ac06683c52156007c03e80051fa9007e6a08c7b006a007c0044055871234c40f3805700aa01c608e815d21ae02cc98f4057878a356469881e723a235e42858d71006a038c1c4807b1e06112401f805597d602e4006403f83ce01741e28f3904be036434e8687056a1b6c01f8fdc800b1ba43758edd0db20012019c0150072475a015c00b0d9e113c8c0802986a6403a00ac0391ad5001e0038d511ae6364c0388acd06ea005402e8029048a3352014cacd00520dd46b2805d019a18bc81f868f0db213ac1e083c709de368c5fb8dab07520a6c0de8197014a36ba00ac00700723632003c07f002a001c015805d00e6015c563911d154900ae019805d078a35b466484511f8e45c4773862d002201843648485073a1a3c4f485351f2900261e2808a800f005401580552416036c02e83c500ae0314003800917e203345f4405582ba0154905408b80ba40fc1a792b680ab01741e2802900ae0dd48be80c513b21b241d186d9239a121409a814916da03345b2402b802a2b04698802b1add005601c8d6b1b0e2b14014801506ea02845f7808d199a032c2288e4f1f6e091421784350d960154636865916d60524072811101fa054404540a1879a016406386c6811b00e46b58ac506ea361c04680a1018f03346ae40a182ba2b141ba80150052022a046c449089e3ce46c78d3304be09fc0f387310782111a045c3631de21b2c02a8eff16d610842128435090a486c6364073811a357c0648cce801307ac1ba917d047a1b240df8f2500e62822003c009000e02840668abf16ca022c5f440a1958e2db45f8808b86ea02841e681eb011503160628d5f018e319a071cfb51ad9038612f839e81bf104c9818fe081bb00bc01a8be481b700bc0148a78818b03140668c6e81b3079c7694033805200cc55240d79e024c7201ec03d1afd0356280843f05f60e5a012c48b004a3f2a04ac3b3032100ee00d803a80fb10d403e402d805a004c6c84079812a01e2036d1e900da35da069cd7900362de2068d1e51af1033e6f48dd08187475c6b540719ae60054566401180e2004200bc017026e01bc5a640639f5a018c92040ada3ea)))) (q (q (ReplayFast.packedGroup 5 0x12003c02b0006002400b800d026e2d9c1c4815d263e097c002cf77000e00040028d71077a0e941e8885a804f000c22484511992016c86b40258056009c01b801f00ba02b40668003002218ac0198025008a01046bc8049223a00f466c4025805600cc02e8027015a033401b801100161b74317803b09d600c46d48025009100ee015805d1af235c415e8054806700040314031815a0334013862b0006447401e82c2804700e4011402f806a00b60208048805701a403f4007800e00846524011802200840304013804e0632002c1d50003010400785c3000200ac0404001811e13fc009808d000a02b401680011ade03040b785ed0ac610bc017806d0c16265c2ed813101f20d12017c0cd263a165c374400189ce004c0028035007235846c48d4d019a01740008d9f0c1600bc5b78021001231c40088ac9086a3cec04583750dda1b141ac402f8076019406040218042011c1a24023813a030a010c03900420cc419a81d300660b1c27f9213063e008c2b18e5a80470ccc198800f04b2029a010c149005e010c01182e305921d440218149005e003c0df8023056a0b8c164808d00420e74067821700b2012c24292f28043008401781490012420a010c02f001e0524021802305c60b240468217056a06fc97984850bae174c24b80cf00b2012c1ce807700621064010404b8722273436c8db321d636ea021c02f0006003c02182e3039e3e5401c804b0931010e021804d04a60302026c02f1dc209740188f0f000600cc025c08d1f2500ce007803280874c6408f8ee100c500ce24c8032805f00bc174804302ba021412e8337010d010e007802f0292010c1a280af088201dc1298407066e026a017c00902924c64060804d1e5a30c419f833903a600bc16480d50095013698c814900e2047c17182c914ae00c406f83448097003c24c8f94808f282420989e8808700248174031829201dc10e89e880130024006402382c604ca010c52103a5002604780230042002401880ab06960d247f3849901323f72018c02301060082004c013004600841a380830011008e001834b009a02b40348075019a013a010c021004600c426d8043064e169a021c02105460a8402580b700a20d1c1c14031868e0abc15892f480470d2c1a3846f050a008c023802306960a144d5834b068e11bc0354023a50a0d2c142834708de008c0398e571b0a09b402188ba80470d2c657402186960d1c033846f050a008c0299285195e00c41a38349019601cc72b8d851d5a39dc74b826d004242f4714407388a222ec136875680a70d2c0338285068e11bc023805300d701ac6878cca80d7113c45d826f1a09) (ReplayFast.packedGroup 3 0x478400780910006000400a40038072475c000c02b000201740018005005a02b4066803500523bc2002c0ad019a010490080488007000400f800308920f940248451000a006c008800900de02245ab40058056007c0008449015a000c1f28049006a033402e803309ce018c0228da0800300ac012801f00ba02b406680030082012401a8005001618c431586dd1dea3b5c000844908a2113c6648d771e72097c85e8235032200746bc40018056017400586f1144e288c3a18745201e3bc4858848709120f0c23c8d790e1a00043698ee506fd00160158389004a2b04020804900122d9c0568137001a009c0038cc904da)) (q (ReplayFast.packedGroup 2 0x33400182bd00ae060403d4003800200cc27980031751001e00080ad005600cc001805d000a13cc00382bd1751001e056802b000203340c1807a800b00bc04740038056023c02e8003005e00ac0568001011e0064066807b045205ec84d40038056023c02e802f005602b4047800100320714066805e8003) (q (ReplayFast.packedGroup 1 0x4279800300ba0024019808f015a000401580cd0042004403d8635057a19f4343869f162a32940cc803f0025000e047802f015a00ac000800700ba) (ReplayFast.packedGroup 0 0x400784e909e639fc01180050056)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36043 : (runProg 6 (evenMask 217) (s36043,get4 s36043 0) p36043).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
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
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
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
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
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
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
  have Z1635 := (m.upC 31 0 [29, 63] (by decide))
  have Z1639 := (m.upC 31 0 [23, 15] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1647 := (m.upC 31 1 [30, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1651 := (m.upC 31 1 [29, 63] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1654 := (m.upC 31 1 [27, 63] (by decide))
  have Z1656 := (m.upC 31 1 [23, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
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
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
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
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 63] (by decide))
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2464 := (m.upC 47 0 [45, 15] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [39, 15] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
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
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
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
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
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
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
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
  have Z4484 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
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
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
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
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 62] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [63] 0 0 (by decide))
  have Z5973 := (m.poolC false [3, 17] [15] 0 0 (by decide))
  have Z5977 := (m.poolC false [3, 18] [15] 0 0 (by decide))
  have Z5979 := (m.poolC false [3, 18] [63] 0 0 (by decide))
  have Z5987 := (m.poolC false [3, 24] [63] 0 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [63] 0 0 (by decide))
  have Z6005 := (m.poolC false [3, 51] [15] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 51] [63] 0 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [63] 0 0 (by decide))
  have Z6039 := (m.poolC false [5, 10] [63] 0 0 (by decide))
  have Z6045 := (m.poolC false [5, 17] [15] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 24] [63] 0 0 (by decide))
  have Z6061 := (m.poolC false [5, 33] [15] 0 0 (by decide))
  have Z6065 := (m.poolC false [5, 34] [15] 0 0 (by decide))
  have Z6081 := (m.poolC false [5, 53] [15] 0 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [63] 0 0 (by decide))
  have Z6127 := (m.poolC false [6, 24] [63] 0 0 (by decide))
  have Z6153 := (m.poolC false [6, 54] [15] 0 0 (by decide))
  have Z6155 := (m.poolC false [6, 54] [63] 0 0 (by decide))
  have Z6159 := (m.poolC false [6, 57] [63] 0 0 (by decide))
  have Z6177 := (m.poolC false [9, 17] [15] 0 0 (by decide))
  have Z6269 := (m.poolC false [10, 51] [15] 0 0 (by decide))
  have Z6285 := (m.poolC false [10, 58] [15] 0 0 (by decide))
  have Z6349 := (m.poolC false [17, 18] [15] 0 0 (by decide))
  have Z6357 := (m.poolC false [17, 24] [15] 0 0 (by decide))
  have Z6361 := (m.poolC false [17, 33] [15] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 33] [63] 0 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6373 := (m.poolC false [17, 40] [15] 0 0 (by decide))
  have Z6377 := (m.poolC false [17, 51] [15] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6381 := (m.poolC false [17, 53] [15] 0 0 (by decide))
  have Z6389 := (m.poolC false [17, 57] [15] 0 0 (by decide))
  have Z6393 := (m.poolC false [17, 58] [15] 0 0 (by decide))
  have Z6395 := (m.poolC false [17, 58] [63] 0 0 (by decide))
  have Z6397 := (m.poolC false [17, 60] [15] 0 0 (by decide))
  have Z6405 := (m.poolC false [18, 24] [15] 0 0 (by decide))
  have Z6425 := (m.poolC false [18, 51] [15] 0 0 (by decide))
  have Z6433 := (m.poolC false [18, 54] [15] 0 0 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6451 := (m.poolC false [20, 24] [63] 0 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6453 := (m.poolC false [20, 33] [15] 0 0 (by decide))
  have Z6469 := (m.poolC false [20, 51] [15] 0 0 (by decide))
  have Z6525 := (m.poolC false [24, 58] [15] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 58] [15] 0 0 (by decide))
  have Z6577 := (m.poolC false [34, 51] [15] 0 0 (by decide))
  have Z6629 := (m.poolC false [40, 51] [15] 0 0 (by decide))
  have Z6665 := (m.poolC false [51, 58] [15] 0 0 (by decide))
  have Z6703 := (m.poolC false [57, 58] [63] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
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
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  intro h50 h66 h67 h69 h73 h77 h82 h83 h85 h89 h98 h108 h110 h111 h115 h116
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := posOk (f:=f) (i:=77) ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mpr h77)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u83 := negOk (f:=f) (i:=83) (fun eq => h83 ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u13 := (R u77 Z618 77)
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
  have good : Claims4 f s36043 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4206,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u32 Z1206 32),Z6035,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R u48 Z2047 48),(R (R Z7097 u83 83) u98 98),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z3232,(R Z7625 u83 83),Z3232,Z3232⟩⟩,⟨⟨Z308,Z4398,Z308,Z308⟩,⟨(R (R Z1407 u83 83) u89 89),(R Z6738 u98 98),(R (R Z1407 u83 83) u89 89),(R (R Z1407 u83 83) u89 89)⟩,⟨(R u48 Z2260 48),(R Z7220 u83 83),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3500,(R Z7752 u98 98),Z3500,Z3500⟩⟩,⟨⟨Z544,Z4598,Z544,Z544⟩,⟨(R u32 Z1577 32),(R Z6834 u89 89),(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u113 Z2713 113),(R Z7345 u89 89),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3735⟩,⟨⟨(R u50 Z902 50),Z5131,(R u50 Z902 50),(R u50 Z902 50)⟩,⟨Z1851,(R (R Z6965 u83 83) u116 116),Z1851,Z1851⟩,⟨Z2991,(R Z7534 u82 82),Z2991,Z2991⟩,Z4010⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4250,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u96 Z1244 96),(R (R Z6357 u82 82) u89 89),(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R (R Z2107 u33 33) u57 57),(R Z7115 u85 85),(R (R Z2107 u33 33) u57 57),(R (R Z2107 u33 33) u57 57)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R (R Z7649 u85 85) u98 98),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z354,Z4446,Z354,Z354⟩,⟨(R u96 Z1444 96),Z6761,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u48 Z2352 48),(R Z7254 u98 98),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3561,(R Z7783 u116 116),Z3561,Z3561⟩⟩,⟨⟨Z599,Z4654,Z599,Z599⟩,⟨(R u32 Z1627 32),Z6859,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R Z2781 u114 114),(R Z7384 u116 116),(R Z2781 u114 114),(R Z2781 u114 114)⟩,Z3826⟩,⟨⟨Z1001,Z5237,Z1001,Z1001⟩,⟨Z1930,(R (R Z6995 u98 98) u116 116),Z1930,Z1930⟩,⟨Z3044,(R (R Z7556 u82 82) u116 116),Z3044,Z3044⟩,Z4056⟩⟩,⟨⟨⟨Z165,Z4296,Z165,Z165⟩,⟨Z1314,(R (R Z6425 u83 83) u116 116),Z1314,Z1314⟩,⟨(R (R (R Z2183 u98 98) u108 108) u110 110),Z7140,(R (R (R Z2183 u98 98) u108 108) u110 110),(R (R (R Z2183 u98 98) u108 108) u110 110)⟩,⟨Z3339,(R Z7683 u85 85),Z3339,Z3339⟩⟩,⟨⟨Z404,Z4500,Z404,Z404⟩,⟨(R Z1489 u13 13),(R (R Z6796 u82 82) u98 98),(R Z1489 u13 13),(R Z1489 u13 13)⟩,⟨(R u48 Z2411 48),Z7290,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3619,(R Z7820 u116 116),Z3619,Z3619⟩⟩,⟨⟨(R Z693 u13 13),Z4706,(R Z693 u13 13),(R Z693 u13 13)⟩,⟨(R u96 Z1654 96),Z6897,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R Z2835 u115 115),(R (R Z7500 u82 82) u83 83),(R Z2835 u115 115),(R Z2835 u115 115)⟩,Z3864⟩,⟨⟨Z1096,Z5398,Z1096,Z1096⟩,⟨Z1977,Z7029,Z1977,Z1977⟩,⟨(R (R Z3104 u108 108) u116 116),(R (R Z7580 u83 83) u89 89),(R (R Z3104 u108 108) u116 116),(R (R Z3104 u108 108) u116 116)⟩,Z4106⟩⟩,⟨⟨⟨Z249,Z4346,Z249,Z249⟩,⟨Z1362,(R Z6717 u82 82),Z1362,Z1362⟩,⟨Z2230,(R Z7175 u83 83),Z2230,Z2230⟩,⟨Z3436,(R Z7715 u89 89),Z3436,Z3436⟩⟩,⟨⟨Z504,Z4556,Z504,Z504⟩,⟨(R u96 Z1546 96),(R Z6813 u83 83),(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R (R (R u113 Z2521 113) u114 114) u115 115),(R Z7324 u83 83),(R (R (R u113 Z2521 113) u114 114) u115 115),(R (R (R u113 Z2521 113) u114 114) u115 115)⟩,Z3672⟩,⟨⟨(R u77 Z764 77),Z4847,(R u77 Z764 77),(R u77 Z764 77)⟩,⟨(R (R Z1788 u33 33) u51 51),(R (R Z6946 u82 82) u83 83),(R (R Z1788 u33 33) u51 51),(R (R Z1788 u33 33) u51 51)⟩,⟨(R Z2892 u116 116),(R (R (R Z7516 u82 82) u89 89) u116 116),(R Z2892 u116 116),(R Z2892 u116 116)⟩,Z3884⟩,⟨⟨Z1154,Z5703,Z1154,Z1154⟩,⟨Z2016,Z7064,Z2016,Z2016⟩,⟨Z3158,(R (R Z7599 u83 83) u116 116),Z3158,Z3158⟩,Z4160⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4216,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u32 Z1215 32),(R Z6061 u98 98),(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u112 Z2061 112),(R Z7102 u83 83),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z3236,(R Z7630 u83 83),Z3236,Z3236⟩⟩,⟨⟨Z322,Z4406,Z322,Z322⟩,⟨Z1413,Z6743,Z1413,Z1413⟩,⟨Z2306,(R Z7225 u83 83),Z2306,Z2306⟩,⟨Z3506,(R (R Z7757 u98 98) u116 116),Z3506,Z3506⟩⟩,⟨⟨(R (R Z559 u67 67) u73 73),Z4614,(R (R Z559 u67 67) u73 73),(R (R Z559 u67 67) u73 73)⟩,⟨(R u32 Z1581 32),(R Z6838 u89 89),(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨Z2734,(R Z7349 u89 89),Z2734,Z2734⟩,Z3756⟩,⟨⟨Z944,Z5163,Z944,Z944⟩,⟨Z1871,(R (R Z6972 u85 85) u98 98),Z1871,Z1871⟩,⟨(R Z2997 u114 114),(R (R Z7540 u82 82) u116 116),(R Z2997 u114 114),(R Z2997 u114 114)⟩,Z4020⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4262,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1255,(R (R Z6364 u82 82) u98 98),Z1255,Z1255⟩,⟨(R Z2133 u73 73),(R (R Z7122 u89 89) u116 116),(R Z2133 u73 73),(R Z2133 u73 73)⟩,⟨(R u112 (R u96 Z3310 96) 112),(R Z7658 u85 85),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨Z379,Z4462,Z379,Z379⟩,⟨(R u96 Z1451 96),(R Z6768 u89 89),(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u48 Z2362 48),Z7262,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3572,Z7789,Z3572,Z3572⟩⟩,⟨⟨(R Z617 u108 108),Z4666,(R Z617 u108 108),(R Z617 u108 108)⟩,⟨(R u32 Z1634 32),(R Z6870 u116 116),(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨(R Z2786 u114 114),Z7394,(R Z2786 u114 114),(R Z2786 u114 114)⟩,Z3830⟩,⟨⟨(R (R Z1036 u82 82) u83 83),Z5250,(R (R Z1036 u82 82) u83 83),(R (R Z1036 u82 82) u83 83)⟩,⟨Z1941,(R Z7000 u98 98),Z1941,Z1941⟩,⟨(R Z3050 u115 115),(R Z7560 u82 82),(R Z3050 u115 115),(R Z3050 u115 115)⟩,Z4066⟩⟩,⟨⟨⟨Z187,Z4306,Z187,Z187⟩,⟨Z1327,(R (R Z6452 u85 85) u89 89),Z1327,Z1327⟩,⟨Z2189,(R Z7146 u116 116),Z2189,Z2189⟩,⟨Z3388,(R (R Z7692 u89 89) u98 98),Z3388,Z3388⟩⟩,⟨⟨(R u1 Z420 1),Z4514,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R (R Z1514 u85 85) u89 89),(R (R Z6800 u82 82) u116 116),(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨(R u48 Z2459 48),(R (R Z7310 u82 82) u98 98),(R u48 Z2459 48),(R u48 Z2459 48)⟩,⟨Z3645,(R Z7835 u116 116),Z3645,Z3645⟩⟩,⟨⟨(R u77 Z702 77),Z4718,(R u77 Z702 77),(R u77 Z702 77)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6905 u85 85),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2841,(R (R Z7504 u82 82) u85 85),Z2841,Z2841⟩,Z3872⟩,⟨⟨Z1105,Z5440,Z1105,Z1105⟩,⟨Z1992,(R Z7042 u89 89),Z1992,Z1992⟩,⟨Z3121,(R (R Z7584 u83 83) u89 89),Z3121,Z3121⟩,Z4122⟩⟩,⟨⟨⟨Z263,Z4362,Z263,Z263⟩,⟨Z1372,(R Z6721 u98 98),Z1372,Z1372⟩,⟨(R (R Z2237 u108 108) u111 111),(R (R Z7205 u82 82) u98 98),(R (R Z2237 u108 108) u111 111),(R (R Z2237 u108 108) u111 111)⟩,⟨Z3452,(R (R Z7720 u89 89) u116 116),Z3452,Z3452⟩⟩,⟨⟨(R (R Z510 u66 66) u73 73),Z4564,(R (R Z510 u66 66) u73 73),(R (R Z510 u66 66) u73 73)⟩,⟨(R u96 Z1556 96),(R Z6817 u83 83),(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u50 (R u49 Z2526 49) 50),(R Z7328 u83 83),(R u50 (R u49 Z2526 49) 50),(R u50 (R u49 Z2526 49) 50)⟩,Z3699⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4929,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R (R Z1814 u67 67) u115 115),(R Z6950 u82 82),(R (R Z1814 u67 67) u115 115),(R (R Z1814 u67 67) u115 115)⟩,⟨(R u113 Z2933 113),(R (R Z7522 u82 82) u98 98),(R u113 Z2933 113),(R u113 Z2933 113)⟩,Z3976⟩,⟨⟨Z1163,Z5716,Z1163,Z1163⟩,⟨(R Z2025 u111 111),(R (R Z7084 u82 82) u89 89),(R Z2025 u111 111),(R Z2025 u111 111)⟩,⟨Z3182,(R (R Z7606 u83 83) u116 116),Z3182,Z3182⟩,Z4174⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4226,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u32 Z1221 32),(R Z6127 u89 89),(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u112 Z2070 112),(R Z7106 u83 83),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z3255,(R (R Z7638 u85 85) u89 89),Z3255,Z3255⟩⟩,⟨⟨Z335,Z4416,Z335,Z335⟩,⟨(R u32 Z1420 32),Z6748,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2338,(R Z7231 u85 85),Z2338,Z2338⟩,⟨Z3522,(R Z7770 u116 116),Z3522,Z3522⟩⟩,⟨⟨Z565,Z4630,Z565,Z565⟩,⟨(R u96 Z1601 96),(R Z6843 u98 98),(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨Z2749,(R Z7360 u98 98),Z2749,Z2749⟩,Z3761⟩,⟨⟨(R (R Z962 u17 17) u51 51),Z5194,(R (R Z962 u17 17) u51 51),(R (R Z962 u17 17) u51 51)⟩,⟨(R (R Z1896 u33 33) u53 53),(R Z6978 u85 85),(R (R Z1896 u33 33) u53 53),(R (R Z1896 u33 33) u53 53)⟩,⟨Z3006,(R (R Z7546 u82 82) u116 116),Z3006,Z3006⟩,Z4034⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4278,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R (R Z1278 u17 17) u57 57),(R (R Z6378 u82 82) u116 116),(R (R Z1278 u17 17) u57 57),(R (R Z1278 u17 17) u57 57)⟩,⟨Z2141,(R Z7128 u98 98),Z2141,Z2141⟩,⟨Z3323,(R Z7671 u85 85),Z3323,Z3323⟩⟩,⟨⟨Z386,Z4478,Z386,Z386⟩,⟨(R u96 Z1458 96),(R Z6773 u116 116),(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u48 Z2403 48),Z7275,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3595,(R Z7804 u116 116),Z3595,Z3595⟩⟩,⟨⟨(R u77 Z660 77),Z4680,(R u77 Z660 77),(R u77 Z660 77)⟩,⟨(R u96 Z1643 96),Z6877,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2797,(R (R (R Z7491 u82 82) u83 83) u98 98),Z2797,Z2797⟩,Z3854⟩,⟨⟨(R (R Z1040 u83 83) u116 116),Z5290,(R (R Z1040 u83 83) u116 116),(R (R Z1040 u83 83) u116 116)⟩,⟨Z1953,Z7011,Z1953,Z1953⟩,⟨Z3066,(R Z7564 u82 82),Z3066,Z3066⟩,Z4078⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z4318,(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,⟨Z1333,(R (R Z6546 u98 98) u116 116),Z1333,Z1333⟩,⟨Z2204,(R Z7159 u116 116),Z2204,Z2204⟩,⟨Z3395,(R (R Z7699 u89 89) u116 116),Z3395,Z3395⟩⟩,⟨⟨Z471,Z4530,Z471,Z471⟩,⟨(R u32 Z1522 32),(R Z6804 u82 82),(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u48 Z2467 48),(R (R Z7314 u82 82) u116 116),(R u48 Z2467 48),(R u48 Z2467 48)⟩,Z3654⟩,⟨⟨Z724,Z4734,Z724,Z724⟩,⟨Z1725,Z6912,Z1725,Z1725⟩,⟨Z2866,(R (R Z7508 u82 82) u85 85),Z2866,Z2866⟩,Z3876⟩,⟨⟨(R (R Z1142 u82 82) u85 85),Z5492,(R (R Z1142 u82 82) u85 85),(R (R Z1142 u82 82) u85 85)⟩,⟨Z2001,(R Z7054 u82 82),Z2001,Z2001⟩,⟨Z3135,(R (R Z7589 u83 83) u98 98),Z3135,Z3135⟩,Z4134⟩⟩,⟨⟨⟨Z289,Z4378,Z289,Z289⟩,⟨Z1376,Z6726,Z1376,Z1376⟩,⟨(R u48 Z2243 48),(R (R Z7209 u82 82) u116 116),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3460,(R Z7728 u89 89),Z3460,Z3460⟩⟩,⟨⟨Z522,Z4574,Z522,Z522⟩,⟨(R u96 Z1560 96),(R Z6821 u85 85),(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u50 (R u49 Z2531 49) 50),(R (R Z7332 u85 85) u89 89),(R u50 (R u49 Z2531 49) 50),(R u50 (R u49 Z2531 49) 50)⟩,Z3706⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4971,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1820,(R Z6954 u82 82),Z1820,Z1820⟩,⟨Z2959,(R (R Z7526 u82 82) u98 98),Z2959,Z2959⟩,Z3986⟩,⟨⟨Z1184,Z5955,Z1184,Z1184⟩,⟨Z2030,(R Z7088 u82 82),Z2030,Z2030⟩,⟨Z3193,(R Z7614 u83 83),Z3193,Z3193⟩,Z4188⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z4238,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u96 Z1236 96),(R Z6177 u82 82),(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u112 Z2076 112),(R Z7110 u85 85),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R Z3262 u111 111),(R (R Z7645 u85 85) u98 98),(R Z3262 u111 111),(R Z3262 u111 111)⟩⟩,⟨⟨(R (R Z348 u67 67) u69 69),Z4430,(R (R Z348 u67 67) u69 69),(R (R Z348 u67 67) u69 69)⟩,⟨(R u32 Z1430 32),(R Z6754 u98 98),(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R (R Z2342 u110 110) u111 111),(R (R Z7242 u89 89) u116 116),(R (R Z2342 u110 110) u111 111),(R (R Z2342 u110 110) u111 111)⟩,⟨Z3555,(R Z7776 u116 116),Z3555,Z3555⟩⟩,⟨⟨Z590,Z4642,Z590,Z590⟩,⟨(R u96 Z1605 96),Z6851,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨Z2774,Z7369,Z2774,Z2774⟩,Z3821⟩,⟨⟨Z992,Z5202,Z992,Z992⟩,⟨(R Z1922 u69 69),(R Z6987 u89 89),(R Z1922 u69 69),(R Z1922 u69 69)⟩,⟨(R (R Z3025 u51 51) u57 57),(R (R Z7552 u82 82) u116 116),(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩,Z4046⟩⟩,⟨⟨⟨Z158,Z4288,Z158,Z158⟩,⟨Z1309,(R Z6393 u82 82),Z1309,Z1309⟩,⟨Z2156,(R Z7133 u98 98),Z2156,Z2156⟩,⟨Z3328,(R (R Z7676 u85 85) u116 116),Z3328,Z3328⟩⟩,⟨⟨Z395,Z4490,Z395,Z395⟩,⟨Z1475,Z6777,Z1475,Z1475⟩,⟨(R u48 Z2407 48),Z7284,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3615,Z7810,Z3615,Z3615⟩⟩,⟨⟨(R u77 (R (R Z669 u69 69) u73 73) 77),Z4694,(R u77 (R (R Z669 u69 69) u73 73) 77),(R u77 (R (R Z669 u69 69) u73 73) 77)⟩,⟨(R u96 Z1648 96),(R Z6887 u82 82),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨Z2822,(R (R Z7496 u82 82) u83 83),Z2822,Z2822⟩,Z3860⟩,⟨⟨(R (R Z1065 u17 17) u53 53),Z5361,(R (R Z1065 u17 17) u53 53),(R (R Z1065 u17 17) u53 53)⟩,⟨(R (R Z1971 u98 98) u110 110),(R Z7024 u116 116),(R (R Z1971 u98 98) u110 110),(R (R Z1971 u98 98) u110 110)⟩,⟨Z3082,(R (R Z7570 u83 83) u85 85),Z3082,Z3082⟩,Z4090⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4334,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R (R Z1355 u82 82) u89 89),(R Z6629 u116 116),(R (R Z1355 u82 82) u89 89),(R (R Z1355 u82 82) u89 89)⟩,⟨Z2209,Z7166,Z2209,Z2209⟩,⟨Z3427,(R Z7707 u89 89),Z3427,Z3427⟩⟩,⟨⟨Z478,Z4542,Z478,Z478⟩,⟨(R u32 Z1532 32),(R Z6809 u83 83),(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u113 Z2517 113),(R Z7319 u82 82),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3665⟩,⟨⟨(R Z748 u13 13),Z4743,(R Z748 u13 13),(R Z748 u13 13)⟩,⟨(R Z1734 u33 33),Z6925,(R Z1734 u33 33),(R Z1734 u33 33)⟩,⟨(R Z2887 u116 116),(R (R (R Z7512 u82 82) u89 89) u98 98),(R Z2887 u116 116),(R Z2887 u116 116)⟩,Z3880⟩,⟨⟨(R (R Z1146 u82 82) u85 85),Z5666,(R (R Z1146 u82 82) u85 85),(R (R Z1146 u82 82) u85 85)⟩,⟨Z2007,Z7059,Z2007,Z2007⟩,⟨Z3152,(R (R Z7594 u83 83) u98 98),Z3152,Z3152⟩,Z4146⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z4390,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,⟨Z1383,(R Z6734 u82 82),Z1383,Z1383⟩,⟨(R u48 Z2253 48),(R Z7213 u82 82),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3465,(R Z7740 u98 98),Z3465,Z3465⟩⟩,⟨⟨Z529,Z4584,Z529,Z529⟩,⟨(R u32 Z1573 32),(R (R Z6829 u89 89) u98 98),(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2647,(R Z7339 u85 85),Z2647,Z2647⟩,Z3715⟩,⟨⟨(R u50 Z896 50),Z5072,(R u50 Z896 50),(R u50 Z896 50)⟩,⟨Z1834,(R Z6958 u82 82),Z1834,Z1834⟩,⟨Z2965,(R (R Z7530 u82 82) u98 98),Z2965,Z2965⟩,Z3996⟩,⟨⟨(R (R Z1197 u83 83) u85 85),(R Z5987 u89 89),(R (R Z1197 u83 83) u85 85),(R (R Z1197 u83 83) u85 85)⟩,⟨(R u48 Z2039 48),(R Z7092 u82 82),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R Z3210 u110 110),(R (R Z7619 u83 83) u116 116),(R Z3210 u110 110),(R Z3210 u110 110)⟩,Z4196⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4210,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u32 Z1209 32),Z6039,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u48 Z2048 48),(R Z7098 u83 83),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z3233,(R Z7627 u83 83),Z3233,Z3233⟩⟩,⟨⟨Z309,Z4400,Z309,Z309⟩,⟨(R (R Z1408 u83 83) u89 89),Z6739,(R (R Z1408 u83 83) u89 89),(R (R Z1408 u83 83) u89 89)⟩,⟨(R u48 Z2261 48),(R (R Z7221 u83 83) u116 116),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3501,(R (R Z7754 u98 98) u116 116),Z3501,Z3501⟩⟩,⟨⟨Z545,Z4602,Z545,Z545⟩,⟨(R u32 Z1578 32),(R Z6835 u89 89),(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u113 Z2718 113),(R Z7346 u89 89),(R u113 Z2718 113),(R u113 Z2718 113)⟩,Z3737⟩,⟨⟨(R u50 Z903 50),Z5136,(R u50 Z903 50),(R u50 Z903 50)⟩,⟨(R (R (R Z1865 u98 98) u108 108) u116 116),(R Z6966 u83 83),(R (R (R Z1865 u98 98) u108 108) u116 116),(R (R (R Z1865 u98 98) u108 108) u116 116)⟩,⟨(R Z2993 u114 114),(R Z7536 u82 82),(R Z2993 u114 114),(R Z2993 u114 114)⟩,Z4012⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4254,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u96 Z1245 96),(R (R Z6361 u82 82) u98 98),(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R (R Z2108 u33 33) u57 57),(R Z7116 u85 85),(R (R Z2108 u33 33) u57 57),(R (R Z2108 u33 33) u57 57)⟩,⟨(R u112 (R u96 Z3300 96) 112),(R (R Z7650 u85 85) u98 98),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨Z375,Z4450,Z375,Z375⟩,⟨(R u96 Z1445 96),Z6762,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u48 Z2359 48),(R Z7255 u98 98),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3563,(R Z7784 u116 116),Z3563,Z3563⟩⟩,⟨⟨(R Z613 u108 108),Z4658,(R Z613 u108 108),(R Z613 u108 108)⟩,⟨(R u32 Z1629 32),Z6860,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R Z2782 u114 114),(R Z7386 u116 116),(R Z2782 u114 114),(R Z2782 u114 114)⟩,Z3827⟩,⟨⟨Z1005,Z5239,Z1005,Z1005⟩,⟨Z1931,(R Z6996 u98 98),Z1931,Z1931⟩,⟨(R Z3046 u115 115),(R Z7557 u82 82),(R Z3046 u115 115),(R Z3046 u115 115)⟩,Z4058⟩⟩,⟨⟨⟨Z184,Z4298,Z184,Z184⟩,⟨Z1315,(R Z6433 u83 83),Z1315,Z1315⟩,⟨(R (R (R Z2184 u98 98) u108 108) u110 110),Z7141,(R (R (R Z2184 u98 98) u108 108) u110 110),(R (R (R Z2184 u98 98) u108 108) u110 110)⟩,⟨Z3351,(R (R Z7688 u89 89) u98 98),Z3351,Z3351⟩⟩,⟨⟨Z405,Z4502,Z405,Z405⟩,⟨(R Z1490 u13 13),(R Z6797 u82 82),(R Z1490 u13 13),(R Z1490 u13 13)⟩,⟨(R u48 Z2456 48),(R (R Z7307 u82 82) u83 83),(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3620,(R Z7821 u116 116),Z3620,Z3620⟩⟩,⟨⟨(R Z694 u13 13),Z4710,(R Z694 u13 13),(R Z694 u13 13)⟩,⟨(R u96 Z1656 96),Z6899,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R Z2836 u115 115),(R (R (R Z7501 u82 82) u85 85) u89 89),(R Z2836 u115 115),(R Z2836 u115 115)⟩,Z3866⟩,⟨⟨Z1100,Z5402,Z1100,Z1100⟩,⟨Z1978,Z7030,Z1978,Z1978⟩,⟨Z3105,(R (R Z7581 u83 83) u89 89),Z3105,Z3105⟩,Z4110⟩⟩,⟨⟨⟨Z250,Z4350,Z250,Z250⟩,⟨Z1368,(R Z6718 u83 83),Z1368,Z1368⟩,⟨Z2231,Z7186,Z2231,Z2231⟩,⟨Z3437,(R Z7716 u89 89),Z3437,Z3437⟩⟩,⟨⟨(R (R Z506 u66 66) u73 73),Z4558,(R (R Z506 u66 66) u73 73),(R (R Z506 u66 66) u73 73)⟩,⟨(R u96 Z1547 96),(R Z6814 u83 83),(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u50 (R u49 Z2523 49) 50),(R Z7325 u83 83),(R u50 (R u49 Z2523 49) 50),(R u50 (R u49 Z2523 49) 50)⟩,Z3675⟩,⟨⟨(R Z775 u111 111),Z4861,(R Z775 u111 111),(R Z775 u111 111)⟩,⟨(R (R Z1789 u33 33) u51 51),(R (R Z6947 u82 82) u85 85),(R (R Z1789 u33 33) u51 51),(R (R Z1789 u33 33) u51 51)⟩,⟨(R u113 Z2924 113),(R (R Z7517 u82 82) u89 89),(R u113 Z2924 113),(R u113 Z2924 113)⟩,Z3885⟩,⟨⟨Z1155,Z5707,Z1155,Z1155⟩,⟨Z2019,Z7066,Z2019,Z2019⟩,⟨Z3179,(R Z7601 u83 83),Z3179,Z3179⟩,Z4162⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z4218,(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨(R u32 Z1216 32),Z6065,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u112 Z2064 112),(R Z7103 u83 83),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z3248,(R (R Z7634 u85 85) u89 89),Z3248,Z3248⟩⟩,⟨⟨Z323,Z4408,Z323,Z323⟩,⟨(R u32 Z1414 32),Z6744,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2312,(R Z7226 u83 83),Z2312,Z2312⟩,⟨Z3515,(R Z7759 u98 98),Z3515,Z3515⟩⟩,⟨⟨(R (R Z560 u67 67) u73 73),Z4618,(R (R Z560 u67 67) u73 73),(R (R Z560 u67 67) u73 73)⟩,⟨(R u32 Z1582 32),(R Z6839 u98 98),(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u50 Z2746 50),(R Z7350 u89 89),(R u50 Z2746 50),(R u50 Z2746 50)⟩,Z3758⟩,⟨⟨(R Z957 u17 17),Z5170,(R Z957 u17 17),(R Z957 u17 17)⟩,⟨Z1873,(R Z6973 u85 85),Z1873,Z1873⟩,⟨(R Z2998 u114 114),(R Z7541 u82 82),(R Z2998 u114 114),(R Z2998 u114 114)⟩,Z4022⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4266,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1260,(R Z6365 u82 82),Z1260,Z1260⟩,⟨(R Z2134 u73 73),(R Z7123 u89 89),(R Z2134 u73 73),(R Z2134 u73 73)⟩,⟨Z3319,(R Z7662 u85 85),Z3319,Z3319⟩⟩,⟨⟨Z380,Z4466,Z380,Z380⟩,⟨(R u96 Z1452 96),(R Z6769 u98 98),(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u48 Z2363 48),Z7265,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3575,Z7792,Z3575,Z3575⟩⟩,⟨⟨(R u77 Z647 77),Z4670,(R u77 Z647 77),(R u77 Z647 77)⟩,⟨(R u32 Z1635 32),(R Z6871 u116 116),(R u32 Z1635 32),(R u32 Z1635 32)⟩,⟨Z2787,Z7395,Z2787,Z2787⟩,Z3831⟩,⟨⟨(R (R (R Z1037 u82 82) u83 83) u116 116),Z5256,(R (R (R Z1037 u82 82) u83 83) u116 116),(R (R (R Z1037 u82 82) u83 83) u116 116)⟩,⟨Z1943,Z7004,Z1943,Z1943⟩,⟨(R Z3051 u115 115),(R Z7561 u82 82),(R Z3051 u115 115),(R Z3051 u115 115)⟩,Z4068⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),Z4308,(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,⟨Z1328,(R (R Z6453 u85 85) u98 98),Z1328,Z1328⟩,⟨Z2191,Z7147,Z2191,Z2191⟩,⟨Z3392,(R (R Z7693 u89 89) u98 98),Z3392,Z3392⟩⟩,⟨⟨(R u1 Z421 1),Z4518,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1519,(R Z6801 u82 82),Z1519,Z1519⟩,⟨(R u48 Z2460 48),(R Z7311 u82 82),(R u48 Z2460 48),(R u48 Z2460 48)⟩,⟨Z3647,(R Z7837 u116 116),Z3647,Z3647⟩⟩,⟨⟨(R u77 Z703 77),Z4722,(R u77 Z703 77),(R u77 Z703 77)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6906 u89 89),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2861,(R (R Z7505 u82 82) u85 85),Z2861,Z2861⟩,Z3873⟩,⟨⟨Z1114,Z5441,Z1114,Z1114⟩,⟨Z1993,Z7044,Z1993,Z1993⟩,⟨(R (R Z3130 u53 53) u57 57),(R (R Z7585 u83 83) u89 89),(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩,Z4124⟩⟩,⟨⟨⟨Z267,Z4366,Z267,Z267⟩,⟨Z1373,Z6722,Z1373,Z1373⟩,⟨(R (R Z2238 u108 108) u111 111),(R Z7206 u82 82),(R (R Z2238 u108 108) u111 111),(R (R Z2238 u108 108) u111 111)⟩,⟨Z3455,(R (R Z7721 u89 89) u116 116),Z3455,Z3455⟩⟩,⟨⟨Z512,Z4566,Z512,Z512⟩,⟨(R u96 Z1557 96),(R (R Z6818 u85 85) u89 89),(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u50 (R u49 Z2528 49) 50),(R Z7329 u83 83),(R u50 (R u49 Z2528 49) 50),(R u50 (R u49 Z2528 49) 50)⟩,Z3701⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4940,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R (R Z1815 u67 67) u115 115),(R Z6951 u82 82),(R (R Z1815 u67 67) u115 115),(R (R Z1815 u67 67) u115 115)⟩,⟨(R u113 Z2936 113),(R (R Z7523 u82 82) u98 98),(R u113 Z2936 113),(R u113 Z2936 113)⟩,Z3978⟩,⟨⟨Z1164,Z5757,Z1164,Z1164⟩,⟨(R Z2027 u111 111),(R (R Z7085 u82 82) u98 98),(R Z2027 u111 111),(R Z2027 u111 111)⟩,⟨Z3184,(R Z7607 u83 83),Z3184,Z3184⟩,Z4178⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4228,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u96 Z1229 96),Z6153,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u112 Z2071 112),(R (R Z7107 u85 85) u89 89),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R Z3258 u111 111),(R (R Z7639 u85 85) u89 89),(R Z3258 u111 111),(R Z3258 u111 111)⟩⟩,⟨⟨Z336,Z4418,Z336,Z336⟩,⟨(R u32 Z1424 32),(R Z6750 u82 82),(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R u77 Z2339 77),(R Z7235 u85 85),(R u77 Z2339 77),(R u77 Z2339 77)⟩,⟨Z3524,Z7771,Z3524,Z3524⟩⟩,⟨⟨Z567,Z4634,Z567,Z567⟩,⟨(R u96 Z1602 96),(R Z6844 u98 98),(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨Z2750,Z7363,Z2750,Z2750⟩,Z3762⟩,⟨⟨Z989,Z5196,Z989,Z989⟩,⟨(R (R Z1897 u33 33) u53 53),(R Z6979 u85 85),(R (R Z1897 u33 33) u53 53),(R (R Z1897 u33 33) u53 53)⟩,⟨Z3009,(R Z7548 u82 82),Z3009,Z3009⟩,Z4036⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4282,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R (R Z1279 u17 17) u57 57),(R (R Z6380 u82 82) u116 116),(R (R Z1279 u17 17) u57 57),(R (R Z1279 u17 17) u57 57)⟩,⟨Z2144,(R Z7129 u98 98),Z2144,Z2144⟩,⟨Z3325,(R (R Z7673 u85 85) u116 116),Z3325,Z3325⟩⟩,⟨⟨Z389,Z4482,Z389,Z389⟩,⟨Z1463,Z6774,Z1463,Z1463⟩,⟨(R u48 Z2404 48),Z7276,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3596,(R Z7806 u116 116),Z3596,Z3596⟩⟩,⟨⟨(R u77 (R (R Z665 u69 69) u73 73) 77),Z4682,(R u77 (R (R Z665 u69 69) u73 73) 77),(R u77 (R (R Z665 u69 69) u73 73) 77)⟩,⟨(R u96 Z1644 96),Z6878,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2807,(R (R Z7493 u82 82) u83 83),Z2807,Z2807⟩,Z3855⟩,⟨⟨(R (R Z1041 u82 82) u116 116),Z5296,(R (R Z1041 u82 82) u116 116),(R (R Z1041 u82 82) u116 116)⟩,⟨Z1954,Z7017,Z1954,Z1954⟩,⟨Z3075,(R (R (R Z7567 u83 83) u85 85) u89 89),Z3075,Z3075⟩,Z4080⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4322,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1349,(R (R Z6548 u98 98) u116 116),Z1349,Z1349⟩,⟨Z2205,(R Z7160 u116 116),Z2205,Z2205⟩,⟨Z3397,(R Z7700 u89 89),Z3397,Z3397⟩⟩,⟨⟨Z472,Z4534,Z472,Z472⟩,⟨(R u32 Z1523 32),(R Z6805 u82 82),(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u48 Z2469 48),(R Z7315 u82 82),(R u48 Z2469 48),(R u48 Z2469 48)⟩,Z3656⟩,⟨⟨(R Z745 u13 13),Z4736,(R Z745 u13 13),(R Z745 u13 13)⟩,⟨(R u50 Z1726 50),Z6913,(R u50 Z1726 50),(R u50 Z1726 50)⟩,⟨Z2869,(R (R Z7509 u82 82) u85 85),Z2869,Z2869⟩,Z3877⟩,⟨⟨(R (R Z1143 u82 82) u85 85),Z5506,(R (R Z1143 u82 82) u85 85),(R (R Z1143 u82 82) u85 85)⟩,⟨Z2002,(R Z7055 u83 83),Z2002,Z2002⟩,⟨Z3141,(R (R Z7590 u83 83) u98 98),Z3141,Z3141⟩,Z4136⟩⟩,⟨⟨⟨Z293,Z4382,Z293,Z293⟩,⟨Z1377,Z6727,Z1377,Z1377⟩,⟨(R u48 Z2247 48),(R Z7210 u82 82),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3462,(R Z7730 u89 89),Z3462,Z3462⟩⟩,⟨⟨Z524,Z4576,Z524,Z524⟩,⟨(R u96 Z1561 96),(R (R Z6823 u85 85) u116 116),(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u50 (R u49 Z2532 49) 50),(R Z7334 u85 85),(R u50 (R u49 Z2532 49) 50),(R u50 (R u49 Z2532 49) 50)⟩,Z3708⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5061,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1821,(R Z6955 u82 82),Z1821,Z1821⟩,⟨(R u50 Z2961 50),(R (R Z7527 u82 82) u98 98),(R u50 Z2961 50),(R u50 Z2961 50)⟩,Z3988⟩,⟨⟨Z1194,(R Z5973 u82 82),Z1194,Z1194⟩,⟨(R u48 Z2032 48),(R (R Z7089 u82 82) u116 116),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R Z3205 u110 110),(R Z7615 u83 83),(R Z3205 u110 110),(R Z3205 u110 110)⟩,Z4190⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z4242,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u96 Z1238 96),(R Z6269 u116 116),(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2079,(R (R Z7112 u85 85) u116 116),Z2079,Z2079⟩,⟨(R u48 (R u32 Z3274 32) 48),(R (R (R Z7646 u85 85) u98 98) u116 116),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨(R (R Z349 u67 67) u69 69),Z4434,(R (R Z349 u67 67) u69 69),(R (R Z349 u67 67) u69 69)⟩,⟨(R u32 Z1431 32),Z6755,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u48 Z2349 48),(R Z7243 u89 89),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3557,Z7777,Z3557,Z3557⟩⟩,⟨⟨Z591,Z4644,Z591,Z591⟩,⟨(R u96 Z1606 96),Z6852,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨Z2775,Z7375,Z2775,Z2775⟩,Z3823⟩,⟨⟨Z993,Z5222,Z993,Z993⟩,⟨(R Z1923 u69 69),(R Z6988 u89 89),(R Z1923 u69 69),(R Z1923 u69 69)⟩,⟨Z3031,(R (R Z7553 u82 82) u116 116),Z3031,Z3031⟩,Z4050⟩⟩,⟨⟨⟨Z159,Z4290,Z159,Z159⟩,⟨Z1310,(R Z6395 u82 82),Z1310,Z1310⟩,⟨Z2159,(R Z7135 u98 98),Z2159,Z2159⟩,⟨Z3333,(R Z7678 u85 85),Z3333,Z3333⟩⟩,⟨⟨Z398,Z4492,Z398,Z398⟩,⟨Z1477,(R (R Z6793 u82 82) u83 83),Z1477,Z1477⟩,⟨(R u48 Z2408 48),Z7285,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3616,Z7813,Z3616,Z3616⟩⟩,⟨⟨(R u77 (R (R Z670 u69 69) u73 73) 77),Z4696,(R u77 (R (R Z670 u69 69) u73 73) 77),(R u77 (R (R Z670 u69 69) u73 73) 77)⟩,⟨(R u96 Z1649 96),(R Z6888 u83 83),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2823,(R (R Z7497 u82 82) u83 83),Z2823,Z2823⟩,Z3861⟩,⟨⟨(R (R Z1067 u17 17) u53 53),Z5379,(R (R Z1067 u17 17) u53 53),(R (R Z1067 u17 17) u53 53)⟩,⟨(R (R Z1972 u98 98) u110 110),(R Z7025 u116 116),(R (R Z1972 u98 98) u110 110),(R (R Z1972 u98 98) u110 110)⟩,⟨(R (R Z3099 u108 108) u116 116),(R (R Z7571 u83 83) u85 85),(R (R Z3099 u108 108) u116 116),(R (R Z3099 u108 108) u116 116)⟩,Z4094⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4336,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R (R Z1357 u82 82) u89 89),(R Z6665 u116 116),(R (R Z1357 u82 82) u89 89),(R (R Z1357 u82 82) u89 89)⟩,⟨Z2212,Z7167,Z2212,Z2212⟩,⟨Z3432,(R Z7708 u89 89),Z3432,Z3432⟩⟩,⟨⟨Z497,Z4546,Z497,Z497⟩,⟨(R u32 Z1533 32),(R Z6810 u83 83),(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u113 Z2518 113),(R (R Z7321 u83 83) u89 89),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3668⟩,⟨⟨Z749,Z4768,Z749,Z749⟩,⟨Z1765,Z6927,Z1765,Z1765⟩,⟨(R Z2888 u116 116),(R (R Z7513 u82 82) u89 89),(R Z2888 u116 116),(R Z2888 u116 116)⟩,Z3881⟩,⟨⟨Z1148,Z5670,Z1148,Z1148⟩,⟨Z2009,Z7060,Z2009,Z2009⟩,⟨Z3153,(R (R Z7595 u83 83) u98 98),Z3153,Z3153⟩,Z4150⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z4392,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,⟨Z1385,(R Z6735 u83 83),Z1385,Z1385⟩,⟨(R u48 Z2254 48),(R Z7214 u82 82),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3467,(R Z7741 u98 98),Z3467,Z3467⟩⟩,⟨⟨Z531,Z4586,Z531,Z531⟩,⟨(R u32 Z1574 32),(R Z6830 u89 89),(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨Z2648,(R Z7341 u85 85),Z2648,Z2648⟩,Z3716⟩,⟨⟨(R u50 Z898 50),Z5091,(R u50 Z898 50),(R u50 Z898 50)⟩,⟨Z1840,(R (R Z6960 u83 83) u89 89),Z1840,Z1840⟩,⟨Z2984,(R Z7531 u82 82),Z2984,Z2984⟩,Z3998⟩,⟨⟨(R (R Z1200 u83 83) u85 85),Z5995,(R (R Z1200 u83 83) u85 85),(R (R Z1200 u83 83) u85 85)⟩,⟨(R u48 Z2041 48),(R Z7093 u82 82),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z3211,(R (R Z7621 u83 83) u116 116),Z3211,Z3211⟩,Z4198⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4212,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u32 Z1210 32),(R Z6045 u82 82),(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u48 Z2050 48),(R Z7099 u83 83),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z3234,(R Z7628 u83 83),Z3234,Z3234⟩⟩,⟨⟨Z310,Z4402,Z310,Z310⟩,⟨(R (R Z1410 u83 83) u89 89),Z6740,(R (R Z1410 u83 83) u89 89),(R (R Z1410 u83 83) u89 89)⟩,⟨Z2295,(R Z7223 u83 83),Z2295,Z2295⟩,⟨Z3503,(R (R Z7755 u98 98) u116 116),Z3503,Z3503⟩⟩,⟨⟨Z548,Z4606,Z548,Z548⟩,⟨(R u32 Z1579 32),(R Z6836 u89 89),(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u113 Z2719 113),(R (R Z7347 u89 89) u116 116),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3739⟩,⟨⟨(R Z904 u17 17),Z5146,(R Z904 u17 17),(R Z904 u17 17)⟩,⟨(R (R (R Z1868 u98 98) u108 108) u116 116),(R Z6967 u83 83),(R (R (R Z1868 u98 98) u108 108) u116 116),(R (R (R Z1868 u98 98) u108 108) u116 116)⟩,⟨(R Z2994 u114 114),(R Z7537 u82 82),(R Z2994 u114 114),(R Z2994 u114 114)⟩,Z4014⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4258,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u96 Z1247 96),(R (R Z6362 u82 82) u98 98),(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R (R Z2109 u33 33) u57 57),(R Z7119 u89 89),(R (R Z2109 u33 33) u57 57),(R (R Z2109 u33 33) u57 57)⟩,⟨(R u112 (R u96 Z3306 96) 112),(R Z7655 u85 85),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨Z377,Z4454,Z377,Z377⟩,⟨(R u96 Z1446 96),(R Z6765 u82 82),(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u48 Z2360 48),(R Z7256 u98 98),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3564,(R Z7785 u116 116),Z3564,Z3564⟩⟩,⟨⟨(R Z614 u108 108),Z4660,(R Z614 u108 108),(R Z614 u108 108)⟩,⟨(R u32 Z1630 32),(R Z6863 u116 116),(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨(R Z2783 u114 114),Z7392,(R Z2783 u114 114),(R Z2783 u114 114)⟩,Z3828⟩,⟨⟨Z1011,Z5241,Z1011,Z1011⟩,⟨Z1934,(R Z6997 u98 98),Z1934,Z1934⟩,⟨(R Z3047 u115 115),(R Z7558 u82 82),(R Z3047 u115 115),(R Z3047 u115 115)⟩,Z4062⟩⟩,⟨⟨⟨Z185,Z4300,Z185,Z185⟩,⟨Z1316,(R (R Z6450 u85 85) u89 89),Z1316,Z1316⟩,⟨(R (R Z2185 u108 108) u110 110),Z7142,(R (R Z2185 u108 108) u110 110),(R (R Z2185 u108 108) u110 110)⟩,⟨Z3384,(R (R Z7689 u89 89) u98 98),Z3384,Z3384⟩⟩,⟨⟨(R u1 Z414 1),Z4506,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u77 Z1502 77),(R Z6798 u82 82),(R u77 Z1502 77),(R u77 Z1502 77)⟩,⟨(R u48 Z2457 48),(R (R Z7308 u82 82) u85 85),(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3641,(R Z7833 u116 116),Z3641,Z3641⟩⟩,⟨⟨(R Z695 u13 13),Z4714,(R Z695 u13 13),(R Z695 u13 13)⟩,⟨(R u96 Z1658 96),(R Z6903 u82 82),(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R Z2839 u115 115),(R (R (R Z7502 u82 82) u85 85) u98 98),(R Z2839 u115 115),(R Z2839 u115 115)⟩,Z3868⟩,⟨⟨Z1101,Z5416,Z1101,Z1101⟩,⟨Z1989,Z7032,Z1989,Z1989⟩,⟨Z3109,(R (R (R Z7582 u83 83) u89 89) u116 116),Z3109,Z3109⟩,Z4114⟩⟩,⟨⟨⟨Z261,Z4354,Z261,Z261⟩,⟨Z1369,(R Z6719 u85 85),Z1369,Z1369⟩,⟨Z2235,(R (R Z7202 u82 82) u83 83),Z2235,Z2235⟩,⟨Z3439,(R (R Z7718 u89 89) u116 116),Z3439,Z3439⟩⟩,⟨⟨(R (R Z507 u66 66) u73 73),Z4560,(R (R Z507 u66 66) u73 73),(R (R Z507 u66 66) u73 73)⟩,⟨(R u96 Z1548 96),(R Z6815 u83 83),(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u50 (R u49 Z2524 49) 50),(R (R Z7326 u83 83) u116 116),(R u50 (R u49 Z2524 49) 50),(R u50 (R u49 Z2524 49) 50)⟩,Z3680⟩,⟨⟨Z777,Z4921,Z777,Z777⟩,⟨(R (R Z1791 u33 33) u51 51),(R (R Z6948 u82 82) u89 89),(R (R Z1791 u33 33) u51 51),(R (R Z1791 u33 33) u51 51)⟩,⟨(R u113 Z2927 113),(R (R Z7518 u82 82) u89 89),(R u113 Z2927 113),(R u113 Z2927 113)⟩,Z3886⟩,⟨⟨Z1160,Z5709,Z1160,Z1160⟩,⟨Z2022,(R (R Z7082 u82 82) u83 83),Z2022,Z2022⟩,⟨Z3180,(R Z7603 u83 83),Z3180,Z3180⟩,Z4166⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u73 73),Z4220,(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u73 73),(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u73 73)⟩,⟨(R u32 Z1218 32),Z6081,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u112 Z2065 112),(R Z7104 u83 83),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z3250,(R (R Z7635 u85 85) u89 89),Z3250,Z3250⟩⟩,⟨⟨Z326,Z4410,Z326,Z326⟩,⟨(R u32 Z1418 32),Z6745,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R Z2318 u13 13),(R (R Z7227 u85 85) u89 89),(R Z2318 u13 13),(R Z2318 u13 13)⟩,⟨Z3519,(R Z7760 u98 98),Z3519,Z3519⟩⟩,⟨⟨(R (R Z562 u67 67) u73 73),Z4622,(R (R Z562 u67 67) u73 73),(R (R Z562 u67 67) u73 73)⟩,⟨(R u96 Z1599 96),(R Z6840 u98 98),(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u50 Z2747 50),(R Z7351 u89 89),(R u50 Z2747 50),(R u50 Z2747 50)⟩,Z3759⟩,⟨⟨(R (R Z959 u17 17) u51 51),Z5176,(R (R Z959 u17 17) u51 51),(R (R Z959 u17 17) u51 51)⟩,⟨Z1875,(R Z6974 u85 85),Z1875,Z1875⟩,⟨Z2999,(R Z7542 u82 82),Z2999,Z2999⟩,Z4026⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4270,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1266,(R Z6373 u82 82),Z1266,Z1266⟩,⟨(R Z2135 u73 73),(R Z7124 u89 89),(R Z2135 u73 73),(R Z2135 u73 73)⟩,⟨Z3320,(R Z7663 u85 85),Z3320,Z3320⟩⟩,⟨⟨Z382,Z4470,Z382,Z382⟩,⟨(R u96 Z1456 96),Z6770,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u48 Z2364 48),Z7268,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3589,Z7796,Z3589,Z3589⟩⟩,⟨⟨(R u77 Z648 77),Z4674,(R u77 Z648 77),(R u77 Z648 77)⟩,⟨(R u32 Z1639 32),(R Z6872 u116 116),(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨Z2795,(R (R (R Z7489 u82 82) u83 83) u85 85),Z2795,Z2795⟩,Z3832⟩,⟨⟨(R (R (R Z1038 u82 82) u83 83) u116 116),Z5271,(R (R (R Z1038 u82 82) u83 83) u116 116),(R (R (R Z1038 u82 82) u83 83) u116 116)⟩,⟨Z1948,Z7005,Z1948,Z1948⟩,⟨Z3052,(R Z7562 u82 82),Z3052,Z3052⟩,Z4070⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z4310,(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,⟨Z1329,(R (R Z6469 u85 85) u116 116),Z1329,Z1329⟩,⟨Z2193,Z7148,Z2193,Z2193⟩,⟨Z3393,(R (R Z7695 u89 89) u98 98),Z3393,Z3393⟩⟩,⟨⟨(R u1 Z426 1),Z4522,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u32 Z1520 32),(R Z6802 u82 82),(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u48 Z2464 48),(R Z7312 u82 82),(R u48 Z2464 48),(R u48 Z2464 48)⟩,⟨Z3649,(R Z7838 u116 116),Z3649,Z3649⟩⟩,⟨⟨(R u77 Z705 77),Z4726,(R u77 Z705 77),(R u77 Z705 77)⟩,⟨Z1723,(R Z6907 u98 98),Z1723,Z1723⟩,⟨Z2864,(R (R (R Z7506 u82 82) u85 85) u116 116),Z2864,Z2864⟩,Z3874⟩,⟨⟨Z1137,Z5464,Z1137,Z1137⟩,⟨Z1996,Z7049,Z1996,Z1996⟩,⟨(R (R Z3131 u53 53) u57 57),(R (R Z7586 u83 83) u89 89),(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩,Z4126⟩⟩,⟨⟨⟨Z287,Z4370,Z287,Z287⟩,⟨Z1374,Z6723,Z1374,Z1374⟩,⟨(R (R Z2240 u108 108) u111 111),(R Z7207 u82 82),(R (R Z2240 u108 108) u111 111),(R (R Z2240 u108 108) u111 111)⟩,⟨Z3456,(R Z7724 u89 89),Z3456,Z3456⟩⟩,⟨⟨Z518,Z4568,Z518,Z518⟩,⟨(R u96 Z1558 96),(R (R Z6819 u85 85) u98 98),(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u50 (R u49 Z2529 49) 50),(R Z7330 u83 83),(R u50 (R u49 Z2529 49) 50),(R u50 (R u49 Z2529 49) 50)⟩,Z3703⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4945,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R (R Z1817 u67 67) u115 115),(R Z6952 u82 82),(R (R Z1817 u67 67) u115 115),(R (R Z1817 u67 67) u115 115)⟩,⟨Z2946,(R (R Z7524 u82 82) u98 98),Z2946,Z2946⟩,Z3982⟩,⟨⟨Z1167,Z5759,Z1167,Z1167⟩,⟨(R Z2028 u111 111),(R Z7086 u82 82),(R Z2028 u111 111),(R Z2028 u111 111)⟩,⟨Z3189,(R Z7608 u83 83),Z3189,Z3189⟩,Z4182⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4230,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u96 Z1232 96),Z6155,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u112 Z2073 112),(R (R Z7108 u85 85) u98 98),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R Z3260 u111 111),(R (R Z7640 u85 85) u89 89),(R Z3260 u111 111),(R Z3260 u111 111)⟩⟩,⟨⟨Z346,Z4422,Z346,Z346⟩,⟨(R u32 Z1425 32),(R Z6751 u83 83),(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u77 Z2340 77),(R (R Z7238 u89 89) u98 98),(R u77 Z2340 77),(R u77 Z2340 77)⟩,⟨Z3525,Z7773,Z3525,Z3525⟩⟩,⟨⟨Z586,Z4636,Z586,Z586⟩,⟨(R u96 Z1603 96),(R Z6847 u98 98),(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u50 Z2753 50),(R Z7364 u116 116),(R u50 Z2753 50),(R u50 Z2753 50)⟩,Z3763⟩,⟨⟨Z990,Z5198,Z990,Z990⟩,⟨Z1899,(R Z6980 u85 85),Z1899,Z1899⟩,⟨Z3018,(R Z7549 u82 82),Z3018,Z3018⟩,Z4038⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4284,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R (R Z1280 u17 17) u57 57),(R Z6381 u82 82),(R (R Z1280 u17 17) u57 57),(R (R Z1280 u17 17) u57 57)⟩,⟨Z2145,(R (R Z7131 u98 98) u116 116),Z2145,Z2145⟩,⟨Z3326,(R (R Z7674 u85 85) u116 116),Z3326,Z3326⟩⟩,⟨⟨Z391,Z4484,Z391,Z391⟩,⟨Z1466,Z6775,Z1466,Z1466⟩,⟨(R u48 Z2405 48),(R Z7280 u116 116),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3613,Z7808,Z3613,Z3613⟩⟩,⟨⟨(R u77 (R (R Z666 u69 69) u73 73) 77),Z4686,(R u77 (R (R Z666 u69 69) u73 73) 77),(R u77 (R (R Z666 u69 69) u73 73) 77)⟩,⟨(R u96 Z1645 96),Z6879,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R (R Z2810 u51 51) u53 53),(R (R Z7494 u82 82) u83 83),(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩,Z3858⟩,⟨⟨Z1044,Z5312,Z1044,Z1044⟩,⟨Z1960,(R Z7022 u116 116),Z1960,Z1960⟩,⟨Z3077,(R (R (R Z7568 u83 83) u85 85) u98 98),Z3077,Z3077⟩,Z4082⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4326,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1352,(R Z6561 u98 98),Z1352,Z1352⟩,⟨Z2206,(R Z7161 u116 116),Z2206,Z2206⟩,⟨Z3399,(R Z7701 u89 89),Z3399,Z3399⟩⟩,⟨⟨Z473,Z4538,Z473,Z473⟩,⟨(R u32 Z1530 32),(R (R Z6807 u83 83) u89 89),(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u48 Z2471 48),(R Z7316 u82 82),(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3660⟩,⟨⟨(R Z746 u13 13),Z4737,(R Z746 u13 13),(R Z746 u13 13)⟩,⟨(R u50 Z1728 50),Z6914,(R u50 Z1728 50),(R u50 Z1728 50)⟩,⟨Z2876,(R (R Z7510 u82 82) u85 85),Z2876,Z2876⟩,Z3878⟩,⟨⟨(R (R Z1144 u82 82) u85 85),Z5530,(R (R Z1144 u82 82) u85 85),(R (R Z1144 u82 82) u85 85)⟩,⟨Z2004,(R Z7056 u85 85),Z2004,Z2004⟩,⟨Z3147,(R (R (R Z7591 u83 83) u98 98) u116 116),Z3147,Z3147⟩,Z4138⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),Z4384,(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,⟨Z1378,Z6729,Z1378,Z1378⟩,⟨(R u48 Z2248 48),(R Z7211 u82 82),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3463,(R (R Z7735 u98 98) u116 116),Z3463,Z3463⟩⟩,⟨⟨Z525,Z4578,Z525,Z525⟩,⟨Z1570,(R Z6824 u85 85),Z1570,Z1570⟩,⟨Z2645,(R Z7336 u85 85),Z2645,Z2645⟩,Z3710⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5066,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1822,(R Z6956 u82 82),Z1822,Z1822⟩,⟨Z2962,(R (R Z7528 u82 82) u98 98),Z2962,Z2962⟩,Z3990⟩,⟨⟨(R (R Z1195 u83 83) u85 85),(R Z5977 u83 83),(R (R Z1195 u83 83) u85 85),(R (R Z1195 u83 83) u85 85)⟩,⟨(R u48 Z2035 48),(R Z7090 u82 82),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R Z3207 u110 110),(R Z7616 u83 83),(R Z3207 u110 110),(R Z3207 u110 110)⟩,Z4192⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4246,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u96 Z1241 96),Z6285,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2083,(R Z7113 u85 85),Z2083,Z2083⟩,⟨(R u48 (R u32 Z3280 32) 48),(R (R Z7647 u85 85) u98 98),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨(R (R Z352 u67 67) u69 69),Z4438,(R (R Z352 u67 67) u69 69),(R (R Z352 u67 67) u69 69)⟩,⟨(R u32 Z1432 32),(R Z6758 u116 116),(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u48 Z2350 48),(R Z7245 u89 89),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3559,Z7778,Z3559,Z3559⟩⟩,⟨⟨Z593,Z4646,Z593,Z593⟩,⟨(R u96 Z1607 96),(R Z6857 u116 116),(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨Z2776,(R Z7377 u116 116),Z2776,Z2776⟩,Z3824⟩,⟨⟨Z996,Z5233,Z996,Z996⟩,⟨Z1924,(R Z6989 u89 89),Z1924,Z1924⟩,⟨Z3032,(R (R Z7554 u82 82) u116 116),Z3032,Z3032⟩,Z4052⟩⟩,⟨⟨⟨Z160,Z4292,Z160,Z160⟩,⟨Z1311,(R Z6397 u82 82),Z1311,Z1311⟩,⟨Z2162,Z7138,Z2162,Z2162⟩,⟨Z3335,(R Z7680 u85 85),Z3335,Z3335⟩⟩,⟨⟨Z400,Z4494,Z400,Z400⟩,⟨Z1484,(R (R Z6794 u82 82) u85 85),Z1484,Z1484⟩,⟨(R u48 Z2409 48),Z7287,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3617,Z7815,Z3617,Z3617⟩⟩,⟨⟨Z671,Z4698,Z671,Z671⟩,⟨(R u96 Z1651 96),(R Z6889 u85 85),(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨Z2833,(R (R Z7498 u82 82) u83 83),Z2833,Z2833⟩,Z3862⟩,⟨⟨(R (R Z1068 u17 17) u53 53),Z5383,(R (R Z1068 u17 17) u53 53),(R (R Z1068 u17 17) u53 53)⟩,⟨(R (R Z1975 u98 98) u110 110),Z7027,(R (R Z1975 u98 98) u110 110),(R (R Z1975 u98 98) u110 110)⟩,⟨(R Z3100 u116 116),(R (R (R Z7578 u83 83) u89 89) u98 98),(R Z3100 u116 116),(R Z3100 u116 116)⟩,Z4098⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4338,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R (R Z1358 u82 82) u89 89),Z6703,(R (R Z1358 u82 82) u89 89),(R (R Z1358 u82 82) u89 89)⟩,⟨Z2214,Z7168,Z2214,Z2214⟩,⟨Z3433,(R Z7710 u89 89),Z3433,Z3433⟩⟩,⟨⟨Z498,Z4550,Z498,Z498⟩,⟨(R u32 Z1534 32),(R Z6811 u83 83),(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u113 Z2519 113),(R (R Z7322 u83 83) u98 98),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3670⟩,⟨⟨(R u77 Z761 77),Z4782,(R u77 Z761 77),(R u77 Z761 77)⟩,⟨Z1770,Z6928,Z1770,Z1770⟩,⟨Z2890,(R (R Z7514 u82 82) u89 89),Z2890,Z2890⟩,Z3882⟩,⟨⟨Z1149,Z5685,Z1149,Z1149⟩,⟨Z2010,Z7061,Z2010,Z2010⟩,⟨Z3156,(R Z7597 u83 83),Z3156,Z3156⟩,Z4154⟩⟩,⟨⟨⟨(R Z299 u66 66),Z4394,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨Z1396,(R Z6736 u85 85),Z1396,Z1396⟩,⟨(R u48 Z2255 48),(R (R Z7216 u83 83) u89 89),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3495,(R (R Z7742 u98 98) u116 116),Z3495,Z3495⟩⟩,⟨⟨Z534,Z4590,Z534,Z534⟩,⟨(R u32 Z1575 32),(R Z6832 u89 89),(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u113 Z2708 113),(R (R Z7343 u89 89) u98 98),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3719⟩,⟨⟨(R u50 Z899 50),Z5100,(R u50 Z899 50),(R u50 Z899 50)⟩,⟨Z1843,(R (R Z6961 u83 83) u98 98),Z1843,Z1843⟩,⟨Z2985,(R Z7532 u82 82),Z2985,Z2985⟩,Z4002⟩,⟨⟨Z1201,(R Z6005 u116 116),Z1201,Z1201⟩,⟨(R u48 Z2044 48),(R (R Z7095 u83 83) u85 85),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z3222,(R (R Z7622 u83 83) u116 116),Z3222,Z3222⟩,Z4200⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4214,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u32 Z1212 32),(R Z6059 u89 89),(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R u112 Z2058 112),(R (R Z7101 u83 83) u116 116),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z3235,(R Z7629 u83 83),Z3235,Z3235⟩⟩,⟨⟨Z320,Z4404,Z320,Z320⟩,⟨(R (R Z1412 u83 83) u89 89),(R Z6742 u116 116),(R (R Z1412 u83 83) u89 89),(R (R Z1412 u83 83) u89 89)⟩,⟨Z2300,(R Z7224 u83 83),Z2300,Z2300⟩,⟨Z3505,(R (R Z7756 u98 98) u116 116),Z3505,Z3505⟩⟩,⟨⟨Z557,Z4610,Z557,Z557⟩,⟨(R u32 Z1580 32),(R Z6837 u89 89),(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u113 Z2724 113),(R Z7348 u89 89),(R u113 Z2724 113),(R u113 Z2724 113)⟩,Z3741⟩,⟨⟨Z941,Z5158,Z941,Z941⟩,⟨(R (R (R Z1870 u98 98) u108 108) u116 116),(R Z6969 u83 83),(R (R (R Z1870 u98 98) u108 108) u116 116),(R (R (R Z1870 u98 98) u108 108) u116 116)⟩,⟨(R Z2996 u114 114),(R Z7539 u82 82),(R Z2996 u114 114),(R Z2996 u114 114)⟩,Z4018⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4260,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1250,(R (R Z6363 u82 82) u98 98),Z1250,Z1250⟩,⟨Z2110,(R Z7120 u89 89),Z2110,Z2110⟩,⟨(R u112 (R u96 Z3309 96) 112),(R Z7656 u85 85),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨Z378,Z4458,Z378,Z378⟩,⟨(R u96 Z1450 96),(R Z6766 u83 83),(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u48 Z2361 48),Z7258,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3566,Z7787,Z3566,Z3566⟩⟩,⟨⟨(R Z616 u108 108),Z4662,(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R u32 Z1633 32),(R Z6869 u116 116),(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R Z2785 u114 114),Z7393,(R Z2785 u114 114),(R Z2785 u114 114)⟩,Z3829⟩,⟨⟨Z1014,Z5248,Z1014,Z1014⟩,⟨Z1937,(R Z6999 u98 98),Z1937,Z1937⟩,⟨(R Z3049 u115 115),(R Z7559 u82 82),(R Z3049 u115 115),(R Z3049 u115 115)⟩,Z4064⟩⟩,⟨⟨⟨Z186,Z4302,Z186,Z186⟩,⟨Z1317,(R (R Z6451 u85 85) u89 89),Z1317,Z1317⟩,⟨(R (R (R Z2188 u98 98) u108 108) u110 110),Z7143,(R (R (R Z2188 u98 98) u108 108) u110 110),(R (R (R Z2188 u98 98) u108 108) u110 110)⟩,⟨Z3385,(R (R (R Z7691 u89 89) u98 98) u116 116),Z3385,Z3385⟩⟩,⟨⟨(R u1 Z415 1),Z4510,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u77 Z1508 77),(R Z6799 u82 82),(R u77 Z1508 77),(R u77 Z1508 77)⟩,⟨(R u48 Z2458 48),(R (R Z7309 u82 82) u89 89),(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3644,(R Z7834 u116 116),Z3644,Z3644⟩⟩,⟨⟨Z697,Z4716,Z697,Z697⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6904 u83 83),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2840,(R (R Z7503 u82 82) u85 85),Z2840,Z2840⟩,Z3869⟩,⟨⟨Z1102,Z5436,Z1102,Z1102⟩,⟨Z1990,Z7034,Z1990,Z1990⟩,⟨Z3115,(R (R Z7583 u83 83) u89 89),Z3115,Z3115⟩,Z4118⟩⟩,⟨⟨⟨Z262,Z4358,Z262,Z262⟩,⟨Z1371,(R Z6720 u89 89),Z1371,Z1371⟩,⟨(R (R Z2236 u108 108) u111 111),(R (R Z7204 u82 82) u89 89),(R (R Z2236 u108 108) u111 111),(R (R Z2236 u108 108) u111 111)⟩,⟨Z3451,(R (R Z7719 u89 89) u116 116),Z3451,Z3451⟩⟩,⟨⟨(R (R Z509 u66 66) u73 73),Z4562,(R (R Z509 u66 66) u73 73),(R (R Z509 u66 66) u73 73)⟩,⟨(R u96 Z1549 96),(R Z6816 u83 83),(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u50 (R u49 Z2525 49) 50),(R Z7327 u83 83),(R u50 (R u49 Z2525 49) 50),(R u50 (R u49 Z2525 49) 50)⟩,Z3684⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4923,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R Z1812 u115 115),(R (R Z6949 u82 82) u98 98),(R Z1812 u115 115),(R Z1812 u115 115)⟩,⟨(R u113 Z2930 113),(R (R Z7520 u82 82) u89 89),(R u113 Z2930 113),(R u113 Z2930 113)⟩,Z3974⟩,⟨⟨Z1161,Z5713,Z1161,Z1161⟩,⟨(R Z2024 u111 111),(R (R Z7083 u82 82) u85 85),(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨Z3181,(R Z7604 u83 83),Z3181,Z3181⟩,Z4170⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4222,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u32 Z1219 32),(R Z6115 u82 82),(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u112 Z2067 112),(R Z7105 u83 83),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z3252,(R (R Z7636 u85 85) u89 89),Z3252,Z3252⟩⟩,⟨⟨Z334,Z4414,Z334,Z334⟩,⟨(R u32 Z1419 32),Z6746,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R Z2319 u13 13),(R (R Z7228 u85 85) u98 98),(R Z2319 u13 13),(R Z2319 u13 13)⟩,⟨Z3521,(R Z7764 u98 98),Z3521,Z3521⟩⟩,⟨⟨(R (R Z564 u67 67) u73 73),Z4626,(R (R Z564 u67 67) u73 73),(R (R Z564 u67 67) u73 73)⟩,⟨(R u96 Z1600 96),(R (R Z6842 u98 98) u116 116),(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨Z2748,(R Z7353 u98 98),Z2748,Z2748⟩,Z3760⟩,⟨⟨(R (R Z960 u17 17) u51 51),Z5192,(R (R Z960 u17 17) u51 51),(R (R Z960 u17 17) u51 51)⟩,⟨(R (R Z1894 u33 33) u53 53),(R Z6977 u85 85),(R (R Z1894 u33 33) u53 53),(R (R Z1894 u33 33) u53 53)⟩,⟨Z3005,(R Z7544 u82 82),Z3005,Z3005⟩,Z4030⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4274,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R (R Z1276 u17 17) u57 57),(R (R Z6377 u82 82) u116 116),(R (R Z1276 u17 17) u57 57),(R (R Z1276 u17 17) u57 57)⟩,⟨Z2136,(R Z7125 u89 89),Z2136,Z2136⟩,⟨Z3321,(R Z7670 u85 85),Z3321,Z3321⟩⟩,⟨⟨Z383,Z4474,Z383,Z383⟩,⟨(R u96 Z1457 96),Z6771,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u48 Z2402 48),Z7274,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3591,(R Z7803 u116 116),Z3591,Z3591⟩⟩,⟨⟨(R u77 Z654 77),Z4678,(R u77 Z654 77),(R u77 Z654 77)⟩,⟨(R u32 Z1642 32),(R Z6873 u116 116),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨Z2796,(R (R (R Z7490 u82 82) u83 83) u89 89),Z2796,Z2796⟩,Z3852⟩,⟨⟨(R (R (R Z1039 u82 82) u83 83) u116 116),Z5275,(R (R (R Z1039 u82 82) u83 83) u116 116),(R (R (R Z1039 u82 82) u83 83) u116 116)⟩,⟨Z1950,(R Z7010 u116 116),Z1950,Z1950⟩,⟨Z3054,(R Z7563 u82 82),Z3054,Z3054⟩,Z4074⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z4314,(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,⟨Z1330,(R Z6525 u89 89),Z1330,Z1330⟩,⟨Z2203,(R Z7158 u116 116),Z2203,Z2203⟩,⟨Z3394,(R Z7697 u89 89),Z3394,Z3394⟩⟩,⟨⟨Z459,Z4526,Z459,Z459⟩,⟨(R u32 Z1521 32),(R Z6803 u82 82),(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u48 Z2466 48),(R Z7313 u82 82),(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3651,Z7851,Z3651,Z3651⟩⟩,⟨⟨(R Z723 u110 110),Z4730,(R Z723 u110 110),(R Z723 u110 110)⟩,⟨(R u50 Z1724 50),Z6909,(R u50 Z1724 50),(R u50 Z1724 50)⟩,⟨Z2865,(R (R Z7507 u82 82) u85 85),Z2865,Z2865⟩,Z3875⟩,⟨⟨Z1141,Z5491,Z1141,Z1141⟩,⟨Z1998,Z7050,Z1998,Z1998⟩,⟨Z3134,(R (R Z7588 u83 83) u98 98),Z3134,Z3134⟩,Z4130⟩⟩,⟨⟨⟨Z288,Z4374,Z288,Z288⟩,⟨Z1375,(R Z6725 u116 116),Z1375,Z1375⟩,⟨(R Z2241 u111 111),(R Z7208 u82 82),(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨Z3458,(R Z7727 u89 89),Z3458,Z3458⟩⟩,⟨⟨Z519,Z4570,Z519,Z519⟩,⟨(R u96 Z1559 96),(R Z6820 u85 85),(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u50 (R u49 Z2530 49) 50),(R Z7331 u83 83),(R u50 (R u49 Z2530 49) 50),(R u50 (R u49 Z2530 49) 50)⟩,Z3704⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4946,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1818,(R (R Z6953 u82 82) u116 116),Z1818,Z1818⟩,⟨Z2958,(R (R (R Z7525 u82 82) u98 98) u116 116),Z2958,Z2958⟩,Z3984⟩,⟨⟨Z1172,Z5800,Z1172,Z1172⟩,⟨(R Z2029 u111 111),(R Z7087 u82 82),(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨Z3191,(R (R Z7612 u83 83) u116 116),Z3191,Z3191⟩,Z4186⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z4234,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u96 Z1235 96),Z6159,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u112 Z2074 112),(R Z7109 u85 85),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R Z3261 u111 111),(R (R Z7641 u85 85) u89 89),(R Z3261 u111 111),(R Z3261 u111 111)⟩⟩,⟨⟨(R (R Z347 u67 67) u69 69),Z4426,(R (R Z347 u67 67) u69 69),(R (R Z347 u67 67) u69 69)⟩,⟨(R u32 Z1426 32),(R Z6753 u89 89),(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u77 Z2341 77),(R Z7241 u89 89),(R u77 Z2341 77),(R u77 Z2341 77)⟩,⟨Z3540,Z7774,Z3540,Z3540⟩⟩,⟨⟨Z588,Z4638,Z588,Z588⟩,⟨(R u96 Z1604 96),(R Z6850 u116 116),(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨Z2754,Z7368,Z2754,Z2754⟩,Z3764⟩,⟨⟨Z991,Z5200,Z991,Z991⟩,⟨(R Z1920 u69 69),(R Z6981 u85 85),(R Z1920 u69 69),(R Z1920 u69 69)⟩,⟨(R (R Z3023 u51 51) u57 57),(R Z7550 u82 82),(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩,Z4042⟩⟩,⟨⟨⟨Z141,Z4286,Z141,Z141⟩,⟨Z1307,(R Z6389 u82 82),Z1307,Z1307⟩,⟨Z2146,(R Z7132 u98 98),Z2146,Z2146⟩,⟨Z3327,(R (R Z7675 u85 85) u116 116),Z3327,Z3327⟩⟩,⟨⟨Z392,Z4486,Z392,Z392⟩,⟨Z1471,Z6776,Z1471,Z1471⟩,⟨(R u48 Z2406 48),Z7283,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3614,Z7809,Z3614,Z3614⟩⟩,⟨⟨(R u77 (R Z667 u73 73) 77),Z4690,(R u77 (R Z667 u73 73) 77),(R u77 (R Z667 u73 73) 77)⟩,⟨(R u96 Z1647 96),Z6880,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨Z2821,(R (R (R Z7495 u82 82) u83 83) u116 116),Z2821,Z2821⟩,Z3859⟩,⟨⟨(R Z1063 u17 17),Z5357,(R Z1063 u17 17),(R Z1063 u17 17)⟩,⟨Z1966,(R Z7023 u116 116),Z1966,Z1966⟩,⟨Z3078,(R (R Z7569 u83 83) u85 85),Z3078,Z3078⟩,Z4086⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4330,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R (R Z1354 u82 82) u89 89),(R Z6577 u116 116),(R (R Z1354 u82 82) u89 89),(R (R Z1354 u82 82) u89 89)⟩,⟨Z2207,Z7163,Z2207,Z2207⟩,⟨Z3424,(R Z7703 u89 89),Z3424,Z3424⟩⟩,⟨⟨Z475,Z4540,Z475,Z475⟩,⟨(R u32 Z1531 32),(R (R Z6808 u83 83) u98 98),(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u112 (R (R (R Z2487 u108 108) u110 110) u111 111) 112),(R Z7318 u82 82),(R u112 (R (R (R Z2487 u108 108) u110 110) u111 111) 112),(R u112 (R (R (R Z2487 u108 108) u110 110) u111 111) 112)⟩,Z3663⟩,⟨⟨(R Z747 u13 13),Z4740,(R Z747 u13 13),(R Z747 u13 13)⟩,⟨(R u50 Z1732 50),(R Z6918 u82 82),(R u50 Z1732 50),(R u50 Z1732 50)⟩,⟨Z2882,(R (R Z7511 u82 82) u85 85),Z2882,Z2882⟩,Z3879⟩,⟨⟨(R Z1145 u85 85),Z5571,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨Z2006,(R Z7057 u89 89),Z2006,Z2006⟩,⟨Z3151,(R (R Z7593 u83 83) u98 98),Z3151,Z3151⟩,Z4142⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z4386,(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,⟨Z1380,Z6732,Z1380,Z1380⟩,⟨(R u48 Z2249 48),(R Z7212 u82 82),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3464,(R Z7739 u98 98),Z3464,Z3464⟩⟩,⟨⟨Z528,Z4582,Z528,Z528⟩,⟨Z1572,(R Z6825 u85 85),Z1572,Z1572⟩,⟨Z2646,(R (R Z7337 u85 85) u116 116),Z2646,Z2646⟩,Z3712⟩,⟨⟨Z894,Z5071,Z894,Z894⟩,⟨Z1828,(R Z6957 u82 82),Z1828,Z1828⟩,⟨(R u50 Z2964 50),(R (R Z7529 u82 82) u98 98),(R u50 Z2964 50),(R u50 Z2964 50)⟩,Z3994⟩,⟨⟨(R (R Z1196 u83 83) u85 85),(R Z5979 u83 83),(R (R Z1196 u83 83) u85 85),(R (R Z1196 u83 83) u85 85)⟩,⟨(R u48 Z2038 48),(R Z7091 u82 82),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R Z3208 u110 110),(R (R Z7618 u83 83) u116 116),(R Z3208 u110 110),(R Z3208 u110 110)⟩,Z4194⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z4248,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u96 Z1242 96),(R (R Z6349 u82 82) u83 83),(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2084,(R Z7114 u85 85),Z2084,Z2084⟩,⟨(R u48 (R u32 Z3283 32) 48),(R (R Z7648 u85 85) u98 98),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z353,Z4442,Z353,Z353⟩,⟨(R u96 Z1440 96),Z6760,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u48 Z2351 48),(R (R Z7251 u98 98) u116 116),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3560,(R Z7782 u116 116),Z3560,Z3560⟩⟩,⟨⟨Z594,Z4650,Z594,Z594⟩,⟨(R u96 Z1608 96),Z6858,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨Z2780,Z7381,Z2780,Z2780⟩,Z3825⟩,⟨⟨Z999,Z5236,Z999,Z999⟩,⟨Z1929,(R Z6990 u89 89),Z1929,Z1929⟩,⟨Z3035,(R (R Z7555 u82 82) u116 116),Z3035,Z3035⟩,Z4054⟩⟩,⟨⟨⟨Z161,Z4294,Z161,Z161⟩,⟨Z1312,(R (R Z6405 u83 83) u89 89),Z1312,Z1312⟩,⟨Z2172,(R Z7139 u116 116),Z2172,Z2172⟩,⟨Z3337,(R Z7681 u85 85),Z3337,Z3337⟩⟩,⟨⟨Z403,Z4498,Z403,Z403⟩,⟨Z1488,(R (R Z6795 u82 82) u89 89),Z1488,Z1488⟩,⟨(R u48 Z2410 48),Z7288,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3618,(R Z7819 u116 116),Z3618,Z3618⟩⟩,⟨⟨(R Z692 u13 13),Z4702,(R Z692 u13 13),(R Z692 u13 13)⟩,⟨(R u96 Z1652 96),Z6896,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R Z2834 u115 115),(R (R Z7499 u82 82) u83 83),(R Z2834 u115 115),(R Z2834 u115 115)⟩,Z3863⟩,⟨⟨Z1095,Z5385,Z1095,Z1095⟩,⟨(R (R Z1976 u98 98) u110 110),Z7028,(R (R Z1976 u98 98) u110 110),(R (R Z1976 u98 98) u110 110)⟩,⟨(R (R Z3103 u108 108) u116 116),(R (R Z7579 u83 83) u89 89),(R (R Z3103 u108 108) u116 116),(R (R Z3103 u108 108) u116 116)⟩,Z4102⟩⟩,⟨⟨⟨Z247,Z4342,Z247,Z247⟩,⟨Z1360,Z6714,Z1360,Z1360⟩,⟨Z2229,Z7169,Z2229,Z2229⟩,⟨Z3434,(R Z7713 u89 89),Z3434,Z3434⟩⟩,⟨⟨Z501,Z4554,Z501,Z501⟩,⟨(R u32 Z1535 32),(R (R Z6812 u83 83) u116 116),(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u113 Z2520 113),(R Z7323 u83 83),(R u113 Z2520 113),(R u113 Z2520 113)⟩,Z3671⟩,⟨⟨(R u77 Z762 77),Z4804,(R u77 Z762 77),(R u77 Z762 77)⟩,⟨(R (R Z1786 u33 33) u51 51),Z6930,(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨(R Z2891 u116 116),(R (R Z7515 u82 82) u89 89),(R Z2891 u116 116),(R Z2891 u116 116)⟩,Z3883⟩,⟨⟨Z1151,Z5691,Z1151,Z1151⟩,⟨Z2013,(R Z7062 u116 116),Z2013,Z2013⟩,⟨Z3157,(R Z7598 u83 83),Z3157,Z3157⟩,Z4158⟩⟩,⟨⟨⟨Z300,Z4396,Z300,Z300⟩,⟨Z1405,(R Z6737 u89 89),Z1405,Z1405⟩,⟨(R u48 Z2259 48),(R (R Z7217 u83 83) u98 98),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3498,(R (R Z7748 u98 98) u116 116),Z3498,Z3498⟩⟩,⟨⟨Z538,Z4594,Z538,Z538⟩,⟨(R u32 Z1576 32),(R (R Z6833 u89 89) u116 116),(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u113 Z2712 113),(R Z7344 u89 89),(R u113 Z2712 113),(R u113 Z2712 113)⟩,Z3733⟩,⟨⟨(R u50 Z901 50),Z5113,(R u50 Z901 50),(R u50 Z901 50)⟩,⟨Z1844,(R Z6963 u83 83),Z1844,Z1844⟩,⟨Z2988,(R (R Z7533 u82 82) u116 116),Z2988,Z2988⟩,Z4006⟩,⟨⟨(R u32 Z1203 32),(R Z6007 u116 116),(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R u48 Z2045 48),(R (R Z7096 u83 83) u89 89),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z3223,(R Z7623 u83 83),Z3223,Z3223⟩,Z4202⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36043 ok36043)
