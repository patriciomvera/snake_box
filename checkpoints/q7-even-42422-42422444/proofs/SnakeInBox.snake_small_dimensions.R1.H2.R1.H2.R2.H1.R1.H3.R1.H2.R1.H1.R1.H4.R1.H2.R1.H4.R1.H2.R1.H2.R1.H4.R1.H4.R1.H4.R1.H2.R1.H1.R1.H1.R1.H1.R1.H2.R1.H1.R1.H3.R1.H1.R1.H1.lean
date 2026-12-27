import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1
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
private def s12786 : Store4 := (node (node (node (node (node (lf 141841429446666) (lf 12685107357) (lf 9150697582724241866934) (lf 134151425392676)) (node (lf 113811198713999) (lf 14027448523) (lf 3309861) (lf 113811198713999)) (node (lf 87421577519247) (lf 16711885001) (lf 810734797835231262) (lf 87421577519247)) (node (lf 12684992653) (lf 1908967) (lf 115458116829196) (lf 12684992653))) (node (node (lf 13355835527) (lf 9371806279240076607646) (lf 13946297033705294348346) (lf 1998964)) (node (lf 936845489248256136) (lf 16174948557) (lf 3342667) (lf 936845489248256136)) (node (lf 99517413531813) (lf 138003407855771) (lf 963877534721294388) (lf 99517413531813)) (node (lf 11879702697) (lf 9150634525732254580904) (lf 115458251046926) (lf 11879702697))) (node (node (lf 7379382255801213173892) (lf 1468220762355195970) (lf 17114783935) (lf 127556637229126)) (node (lf 118208171532423) (lf 120960776315090) (lf 3211625) (lf 118208171532423)) (node (lf 1035927981531652230) (lf 14832738461) (lf 7822320290746845429784) (lf 1035927981531652230)) (node (lf 65424633159703) (lf 139654084542638) (lf 111060741341206) (lf 65424633159703))) (node (node (lf 918820095555379332) (lf 50033081278475) (lf 3211529) (lf 918820095555379332)) (node (lf 17044376608779) (lf 122609976631495) (lf 684626310546522128) (lf 17044376608779)) (node (lf 128104984289417) (lf 1810649) (lf 134149546344456) (lf 128104984289417)) (node (lf 12416622745) (lf 1675407239156768820) (lf 108861986488346) (lf 12416622745)))) (node (node (node (lf 1597575) (lf 12684992669) (lf 13872496543862660726840) (lf 108862791794726)) (node (lf 927828394321764486) (lf 113813078204559) (lf 3260711) (lf 927828394321764486)) (node (lf 855771350710796430) (lf 67626072694859) (lf 1134993975837745182) (lf 855771350710796430)) (node (lf 11879702671) (lf 2023655) (lf 127552744914956) (lf 11879702671))) (node (node (lf 1122313) (lf 1564849) (lf 140204578660539) (lf 127556637229126)) (node (lf 14161240211) (lf 16174948497) (lf 3277139) (lf 14161240211)) (node (lf 1026915284316102788) (lf 9224362949183415074970) (lf 1144021519816441908) (lf 1026915284316102788)) (node (lf 11879686289) (lf 876619) (lf 115458251046926) (lf 11879686289))) (node (node (lf 5033271307) (lf 8486466154191170060422) (lf 3195139) (lf 127557442535506)) (node (lf 7896026202252887867526) (lf 1761367) (lf 3482023) (lf 7896026202252887867526)) (node (lf 22542605918217) (lf 17114587355) (lf 76974940848136) (lf 22542605918217)) (node (lf 135802505322647) (lf 16174948529) (lf 137449020801046) (lf 135802505322647))) (node (node (lf 43431850270731) (lf 981897982156300482) (lf 3211535) (lf 43431850270731)) (node (lf 102815008776339) (lf 8191327264458147414166) (lf 810727101253836816) (lf 102815008776339)) (node (lf 8560118009301034107016) (lf 194620672196642) (lf 135249057988616) (lf 8560118009301034107016)) (node (lf 1531963) (lf 9298276040563618513076) (lf 115459056353306) (lf 1531963)))) (node (node (node (lf 11074084997) (lf 12819325087) (lf 136905775325369) (lf 115459861659686)) (node (lf 1187857) (lf 14966972559) (lf 3440961) (lf 1187857)) (node (lf 999903581552427150) (lf 121510733439179) (lf 819750793317302307) (lf 999903581552427150)) (node (lf 11745419407) (lf 16577781927) (lf 84671925010446) (lf 11745419407))) (node (node (lf 1188972293469110281) (lf 581699) (lf 1144052310303523002) (lf 115462277578826)) (node (lf 151738242203676) (lf 1522266157846519874) (lf 3473761) (lf 151738242203676)) (node (lf 30239724216359) (lf 14832853205) (lf 1135007169977434147) (lf 30239724216359)) (node (lf 7852171301) (lf 1639371844128178220) (lf 9076743918260092289038) (lf 7852171301))) (node (node (lf 9887797121270329483274) (lf 12101532535098593320968) (lf 3260675) (lf 135255500439656)) (node (lf 1677910025) (lf 65426781003799) (lf 3211639) (lf 1677910025)) (node (lf 97318121824421) (lf 14967038111) (lf 84671522357256) (lf 97318121824421)) (node (lf 1107986675685179542) (lf 16443662547) (lf 135249997512726) (lf 1107986675685179542))) (node (node (lf 25840603750411) (lf 1679437) (lf 3211543) (lf 25840603750411)) (node (lf 981886983818403986) (lf 5973385289) (lf 1134986279256350736) (lf 981886983818403986)) (node (lf 1523886) (lf 1990887) (lf 78074720927756) (lf 1523886)) (node (lf 16845873339) (lf 9298276040562678857908) (lf 91270471270436) (lf 16845873339)))) (node (node (node (lf 11208302727) (lf 17114325175) (lf 1121530463204868280) (lf 1622086)) (node (lf 79724190736521) (lf 14027448521) (lf 3293511) (lf 79724190736521)) (node (lf 29140078370853) (lf 138003676356811) (lf 1135002771930857507) (lf 29140078370853)) (node (lf 1433743) (lf 136904835899593) (lf 91268994875406) (lf 1433743))) (node (node (lf 92918464454791) (lf 1663171) (lf 139104999932092) (lf 135254024044626)) (node (lf 1252047977422454807) (lf 8929188018558074372242) (lf 3228003) (lf 1252047977422454807)) (node (lf 819750800968704134) (lf 14832804045) (lf 7822320286348798918672) (lf 819750800968704134)) (node (lf 134153036538020) (lf 17114456239) (lf 90170020102166) (lf 134153036538020))) (node (node (lf 112711552868493) (lf 128107668906121) (lf 3350935) (lf 112711552868493)) (node (lf 118759605084310) (lf 119311441748119) (lf 3187075) (lf 118759605084310)) (node (lf 97318121824393) (lf 1585318752055656528) (lf 108860778528776) (lf 97318121824393)) (node (lf 12416639145) (lf 2007157) (lf 90170288537626) (lf 12416639145))) (node (node (lf 9961448981879765196810) (lf 120960239378572) (lf 3277083) (lf 9961448981879765196810)) (node (lf 121506572230797) (lf 16711885015) (lf 878300893584719896) (lf 121506572230797)) (node (lf 11879686309) (lf 16443580645) (lf 84671790792716) (lf 11879686309)) (node (lf 16845856923) (lf 1684415537855774774) (lf 135250937036836) (lf 16845856923))))) (node (node (node (node (lf 1106053) (lf 16980091067) (lf 9372058511608756486326) (lf 135250937036836)) (node (lf 96217938911367) (lf 114912858300559) (lf 3326245) (lf 96217938911367)) (node (lf 105014032031887) (lf 14564270233) (lf 878300893987373086) (lf 105014032031887)) (node (lf 846773498580074636) (lf 16577798375) (lf 127552744914956) (lf 846773498580074636))) (node (node (lf 11208417415) (lf 1441185969646010416) (lf 13946306040904549089338) (lf 2015350)) (node (lf 936845489248239752) (lf 14027432081) (lf 3162451) (lf 936845489248239752)) (node (lf 125905692598437) (lf 138003407790235) (lf 981891933230809140) (lf 125905692598437)) (node (lf 11879702673) (lf 9150666052579047833768) (lf 127552879132686) (lf 11879702673))) (node (node (lf 7379454317793297612932) (lf 1468220762757849154) (lf 140204310257855) (lf 115462277578826)) (node (lf 118209782210711) (lf 134154915848402) (lf 3178861) (lf 118209782210711)) (node (lf 1384489) (lf 1826911) (lf 7822347312344609701912) (lf 1384489)) (node (lf 101717107859607) (lf 139653413453998) (lf 115458787917846) (lf 101717107859607))) (node (node (lf 918828891648401540) (lf 99740291179273090748661770) (lf 3293449) (lf 918828891648401540)) (node (lf 10404224882845128286218) (lf 135804116164807) (lf 711647908310794256) (lf 10404224882845128286218)) (node (lf 128105521160329) (lf 1810641) (lf 135249057988616) (lf 128105521160329)) (node (lf 16711622837) (lf 1675405039931916340) (lf 111061009776666) (lf 16711622837)))) (node (node (node (lf 1597587) (lf 16980091053) (lf 136905775554793) (lf 111061815083046)) (node (lf 927837190414786694) (lf 14966972619) (lf 3309863) (lf 927837190414786694)) (node (lf 999886538786652302) (lf 50033349713947) (lf 981891932425502760) (lf 999886538786652302)) (node (lf 1450159) (lf 1892551) (lf 82472901722126) (lf 1450159))) (node (node (lf 22541666230281) (lf 1548473) (lf 1144052860663513306) (lf 134153707094086)) (node (lf 115459056910483) (lf 1728595) (lf 3293523) (lf 115459056910483)) (node (lf 1026919682362613892) (lf 9224371956382669815962) (lf 963877534855512118) (lf 1026919682362613892)) (node (lf 16174686381) (lf 8255266891) (lf 127552879132686) (lf 16174686381))) (node (node (lf 1812062219) (lf 8486466157489704943750) (lf 3219847) (lf 135254024044626)) (node (lf 7896026205551489900678) (lf 48934106587159) (lf 3178869) (lf 7896026205551489900678)) (node (lf 57727112241189) (lf 14967070879) (lf 78074452492296) (lf 57727112241189)) (node (lf 855785096552431766) (lf 132506722107568) (lf 115458787917846) (lf 855785096552431766))) (node (node (lf 25840603766799) (lf 113263389532354) (lf 3244303) (lf 25840603766799)) (node (lf 120409073901723) (lf 9076798002144061571222) (lf 900799095143424016) (lf 120409073901723)) (node (lf 12550791341) (lf 1892581) (lf 137448081276936) (lf 12550791341)) (node (lf 67624059232283) (lf 9298276040563618382004) (lf 135250265948186) (lf 67624059232283)))) (node (node (node (lf 11074117765) (lf 17114325179) (lf 1121531563521933496) (lf 134151559610406)) (node (lf 9346855575561) (lf 8191291231262545068174) (lf 3522881) (lf 9346855575561)) (node (lf 303139) (lf 138003542139083) (lf 927837185984806947) (lf 303139)) (node (lf 1433767) (lf 15503777959) (lf 90169483231246) (lf 1433767))) (node (node (lf 1188989885655154697) (lf 614467) (lf 8389615733) (lf 135253487173706)) (node (lf 1237015) (lf 120410953392339) (lf 3539297) (lf 1237015)) (node (lf 1324083581899038754) (lf 14832853197) (lf 1117002666804314147) (lf 1324083581899038754)) (node (lf 134702591025317) (lf 1639378441197944876) (lf 84672461881366) (lf 134702591025317))) (node (node (lf 9887797121271134789642) (lf 128107668906183) (lf 3293443) (lf 137454523727976)) (node (lf 101715094462601) (lf 65426780905495) (lf 3252619) (lf 101715094462601)) (node (lf 101716168335525) (lf 17114587343) (lf 90169080578056) (lf 101716168335525)) (node (lf 1107989974220062870) (lf 16846348531) (lf 137449020801046) (lf 1107989974220062870))) (node (node (lf 43432789794827) (lf 114912724082829) (lf 3277079) (lf 43432789794827)) (node (lf 981886983952621714) (lf 8120901717) (lf 711652308504789016) (lf 981886983952621714)) (node (lf 1417261) (lf 1892547) (lf 78074720927756) (lf 1417261)) (node (lf 12819325083) (lf 2023543) (lf 1343524) (lf 12819325083)))) (node (node (node (lf 13355786375) (lf 12819226783) (lf 2056315) (lf 1654858)) (node (lf 114908697043081) (lf 16174948559) (lf 3342663) (lf 114908697043081)) (node (lf 1315075283132653602) (lf 122610245001371) (lf 819754091852234787) (lf 1315075283132653602)) (node (lf 12819226791) (lf 136905372803241) (lf 1163278) (lf 12819226791))) (node (node (lf 110510650499205) (lf 1728707) (lf 139104597278908) (lf 134155988795496)) (node (lf 1252047979033067543) (lf 8929206032956583854226) (lf 3260771) (lf 1252047979033067543)) (node (lf 1035927981531660455) (lf 16980353237) (lf 7600770210677578252312) (lf 1035927981531660455)) (node (lf 1499191) (lf 139654084739278) (lf 91269531746326) (lf 1499191))) (node (node (lf 95118293049477) (lf 1044953874766045382) (lf 3449251) (lf 95118293049477)) (node (lf 972878684850667656) (lf 135804250415303) (lf 3219847) (lf 972878684850667656)) (node (lf 101716168335497) (lf 1827037) (lf 111059801817096) (lf 101716168335497)) (node (lf 12416639129) (lf 68727597867093) (lf 91269800181786) (lf 12416639129))) (node (node (lf 9961593097067841052682) (lf 1695823) (lf 3178789) (lf 9961593097067841052682)) (node (lf 120958896808090) (lf 14564384921) (lf 1116976278524944408) (lf 120958896808090)) (node (lf 11879686285) (lf 15638241445) (lf 84671790792716) (lf 11879686285)) (node (lf 1126004373065261210) (lf 140204310192311) (lf 137449960325156) (lf 1126004373065261210))))) (node (node (node (node (lf 1204357) (lf 12685058221) (lf 2039929) (lf 137449960325156)) (node (lf 113811198828687) (lf 122609439695047) (lf 3211559) (lf 113811198828687)) (node (lf 105014031999119) (lf 16711884953) (lf 927828389891694622) (lf 105014031999119)) (node (lf 1433647) (lf 15638257863) (lf 134149814779916) (lf 1433647))) (node (node (lf 13355901063) (lf 1564861) (lf 140204578857179) (lf 2048122)) (node (lf 10403111059) (lf 16174948553) (lf 3195219) (lf 10403111059)) (node (lf 810742502202318980) (lf 9224371956933029675210) (lf 1116999922052169780) (lf 810742502202318980)) (node (lf 16174686383) (lf 9150666052578913616040) (lf 134149948997646) (lf 16174686383))) (node (node (lf 1006739467) (lf 8486466157489772093634) (lf 1148555360443547838) (lf 135253487173706)) (node (lf 7895918115861830975622) (lf 134155184283858) (lf 3244397) (lf 7895918115861830975622)) (node (lf 26940786663461) (lf 6376087631) (lf 7822230220953321111580) (lf 26940786663461)) (node (lf 135802102669479) (lf 1974385) (lf 127553416003606) (lf 135802102669479))) (node (node (lf 918828892453707908) (lf 99740291233317385788735498) (lf 3178765) (lf 918828892453707908)) (node (lf 10404368998033204142090) (lf 135804116066455) (lf 756683904920084496) (lf 10404368998033204142090)) (node (lf 8560118009301034123428) (lf 1777873) (lf 115457848393736) (lf 8560118009301034123428)) (node (lf 16711622825) (lf 1675407238955171892) (lf 127553684439066) (lf 16711622825)))) (node (node (node (lf 106662426886276) (lf 12819325111) (lf 136905775456473) (lf 127554489745446)) (node (lf 927837191354318991) (lf 13893197967) (lf 3326247) (lf 927837191354318991)) (node (lf 999903581552459926) (lf 67626072694811) (lf 981891932693938220) (lf 999903581552459926)) (node (lf 11879702695) (lf 1892519) (lf 82472901722126) (lf 11879702695))) (node (node (lf 40134926016521) (lf 1515697) (lf 1144052860663316666) (lf 135253218738246)) (node (lf 151738242007064) (lf 1522263958689046594) (lf 3342675) (lf 151738242007064)) (node (lf 1026919682631049348) (lf 6241869909) (lf 981891933365026870) (lf 1026919682631049348)) (node (lf 16174686353) (lf 8389484589) (lf 135249460641806) (lf 16174686353))) (node (node (lf 5033287691) (lf 1646665) (lf 3227907) (lf 137453047332946)) (node (lf 7896026205551422750854) (lf 65426781003847) (lf 3277173) (lf 7896026205551422750854)) (node (lf 57727112241161) (lf 14967038159) (lf 78074452492296) (lf 57727112241161)) (node (lf 1107989974287311014) (lf 16577896691) (lf 127553416003606) (lf 1107989974287311014))) (node (node (lf 43432789811215) (lf 119860459299010) (lf 3260687) (lf 43432789811215)) (node (lf 837756402579759250) (lf 9076770979996205891734) (lf 927820693310300176) (lf 837756402579759250)) (node (lf 1425580) (lf 1990885) (lf 9076743914961557405704) (lf 1425580)) (node (lf 67624193450011) (lf 9150688575524852891828) (lf 137449289236506) (lf 67624193450011)))) (node (node (node (lf 9597689991) (lf 12819292335) (lf 1121531563521802424) (lf 135251071254566)) (node (lf 26939175854089) (lf 5436465225) (lf 3211591) (lf 26939175854089)) (node (lf 319523) (lf 121510733373595) (lf 981891932828155950) (lf 319523)) (node (lf 12819226767) (lf 1908841) (lf 90169483231246) (lf 12819226767))) (node (node (lf 1188989886728896521) (lf 680003) (lf 139105000128700) (lf 127557442535506)) (node (lf 30238650343447) (lf 120410953375891) (lf 3162467) (lf 30238650343447)) (node (lf 1324087979945549858) (lf 16980353243) (lf 1117009268907638868) (lf 1324087979945549858)) (node (lf 134153036562613) (lf 16174932143) (lf 9076491721079005593622) (lf 134153036562613))) (node (node (lf 95117487743109) (lf 119310502125705) (lf 3318163) (lf 137455463252086)) (node (lf 119307280507017) (lf 119311441748167) (lf 3277175) (lf 119307280507017)) (node (lf 92919941079177) (lf 14966972575) (lf 91268592222216) (lf 92919941079177)) (node (lf 1515577) (lf 16577880275) (lf 9076743922658138800150) (lf 1515577))) (node (node (lf 43433863536651) (lf 121509793849485) (lf 3326231) (lf 43433863536651)) (node (lf 1946378253) (lf 14564384981) (lf 783709901133471768) (lf 1946378253)) (node (lf 4094009381) (lf 1990851) (lf 7453124193896525578252) (lf 4094009381)) (node (lf 16845889723) (lf 66528440148023) (lf 108862657576996) (lf 16845889723)))) (node (node (node (lf 10134610055) (lf 17114325167) (lf 69827377979483) (lf 1720402)) (node (lf 792713258540826760) (lf 14027448465) (lf 3457353) (lf 792713258540826760)) (node (lf 1315079681179164706) (lf 138003407855819) (lf 878301994975412276) (lf 1315079681179164706)) (node (lf 11745419407) (lf 136904835670185) (lf 108861181181966) (lf 11745419407))) (node (node (lf 110511187370117) (lf 1630279) (lf 2089087) (lf 137454523727976)) (node (lf 1252047979033116695) (lf 8929206034056095482002) (lf 3309923) (lf 1252047979033116695)) (node (lf 1035923583082487942) (lf 14832803997) (lf 7822131139562495524888) (lf 1035923583082487942)) (node (lf 31339772698647) (lf 139654084739246) (lf 1228822) (lf 31339772698647))) (node (node (lf 112711552966797) (lf 1044949476249747592) (lf 3547567) (lf 112711552966797)) (node (lf 118759605084296) (lf 119311441649815) (lf 3244411) (lf 118759605084296)) (node (lf 97318121808009) (lf 1827033) (lf 115457848393736) (lf 97318121808009)) (node (lf 16711622839) (lf 68727597867061) (lf 91269800181786) (lf 16711622839))) (node (node (lf 9961593105864873598986) (lf 43435743043599) (lf 3195173) (lf 9961593105864873598986)) (node (lf 120958896808076) (lf 14564368585) (lf 1134990677302861848) (lf 120958896808076)) (node (lf 12684992677) (lf 16443547813) (lf 1146892) (lf 12684992677)) (node (lf 12685107381) (lf 9372063017957968363734) (lf 111061680865316) (lf 12685107381))))) (node (node (node (node (lf 1204359) (lf 16980091061) (lf 66528440393833) (lf 1359910)) (node (lf 783713206245908614) (lf 13893198023) (lf 3227943) (lf 783713206245908614)) (node (lf 122606218043535) (lf 1794139) (lf 1116979577059827742) (lf 122606218043535)) (node (lf 11879702695) (lf 15638257831) (lf 135249326424076) (lf 11879702695))) (node (node (lf 13356032135) (lf 1564857) (lf 140204578857147) (lf 115462009143366)) (node (lf 14161207443) (lf 14027399313) (lf 3227987) (lf 14161207443)) (node (lf 1026919682631073957) (lf 9224371956933029675162) (lf 1135014320561684532) (lf 1026919682631073957)) (node (lf 11879686313) (lf 1007723) (lf 135249460641806) (lf 11879686313))) (node (node (lf 1812045835) (lf 8486430125394151096454) (lf 3162371) (lf 137452510462026)) (node (lf 7896026205551489900690) (lf 134155184308437) (lf 3285391) (lf 7896026205551489900690)) (node (lf 31338833174565) (lf 14967070935) (lf 7822230222052832739358) (lf 31338833174565)) (node (lf 105015642742935) (lf 16175145169) (lf 134150485868566) (lf 105015642742935))) (node (node (lf 17043571204107) (lf 120410416455883) (lf 3244301) (lf 17043571204107)) (node (lf 10404369013426501148682) (lf 9076798002144061571270) (lf 783705503086960656) (lf 10404369013426501148682)) (node (lf 8560118009301034123400) (lf 122060556402896) (lf 134149546344456) (lf 8560118009301034123400)) (node (lf 16711622809) (lf 9298276040563618513108) (lf 134150754304026) (lf 16711622809)))) (node (node (node (lf 9463472261) (lf 12819325103) (lf 136905775456441) (lf 134151559610406)) (node (lf 927837191354310790) (lf 13893165199) (lf 3350935) (lf 927837191354310790)) (node (lf 999903581552459918) (lf 67626072629275) (lf 810743593928343587) (lf 999903581552459918)) (node (lf 12819226791) (lf 16577781959) (lf 9076473702282449567758) (lf 12819226791))) (node (node (lf 40134926082057) (lf 104466222612656) (lf 1135045111048782010) (lf 137452242026566)) (node (lf 151738242203672) (lf 1522266157712302146) (lf 3318163) (lf 151738242203672)) (node (lf 1368103) (lf 6241820701) (lf 1116992771199516707) (lf 1368103)) (node (lf 1482805) (lf 1639378441600843820) (lf 137448483930126) (lf 1482805))) (node (node (lf 5033385995) (lf 57729259986953) (lf 3252619) (lf 134155988795496)) (node (lf 1253401) (lf 47834326425623) (lf 3309941) (lf 1253401)) (node (lf 57727112224777) (lf 17114587351) (lf 82472499068936) (lf 57727112224777)) (node (lf 1107989974287310998) (lf 16846332147) (lf 134150485868566) (lf 1107989974287310998))) (node (node (lf 43433863553039) (lf 119860593516738) (lf 3178773) (lf 43433863553039)) (node (lf 981871590655615122) (lf 9076798001593970114710) (lf 1116971880478433296) (lf 981871590655615122)) (node (lf 1523884) (lf 1876163) (lf 5682236762817187397644) (lf 1523884)) (node (lf 12685107355) (lf 9298262528114529304756) (lf 9076743924857162055706) (lf 12685107355)))) (node (node (node (lf 10134560903) (lf 12819292319) (lf 1121531562716496056) (lf 137450094542886)) (node (lf 44531361898505) (lf 14027448525) (lf 3260743) (lf 44531361898505)) (node (lf 1351717) (lf 122610245066955) (lf 1116988373152940067) (lf 1351717)) (node (lf 1564847) (lf 1621361843598065704) (lf 91268994875406) (lf 1564847))) (node (node (lf 1188989886728962057) (lf 1630403) (lf 1139548161054572732) (lf 134154512400466)) (node (lf 47830836387863) (lf 8043744303020015894674) (lf 3195235) (lf 47830836387863)) (node (lf 1324087980348203042) (lf 14832853149) (lf 7822104113566684741648) (lf 1324087980348203042)) (node (lf 134152768102564) (lf 17114652879) (lf 90170020102166) (lf 134152768102564))) (node (node (lf 95118293082253) (lf 128107132035209) (lf 3326211) (lf 9224471024023693590598)) (node (lf 119309428007049) (lf 135804250415315) (lf 3424633) (lf 119309428007049)) (node (lf 128104447402149) (lf 17114587295) (lf 1114120) (lf 128104447402149)) (node (lf 12416639157) (lf 16846315731) (lf 90170288537626) (lf 12416639157))) (node (node (lf 43433863667727) (lf 120960239378634) (lf 3244315) (lf 43433863667727)) (node (lf 103914386186381) (lf 14564384969) (lf 810731499300347928) (lf 103914386186381)) (node (lf 3020201997) (lf 133056343867586) (lf 82472767504396) (lf 3020201997)) (node (lf 138001528610971) (lf 1684412239320891446) (lf 127554355527716) (lf 138001528610971)))) (node (node (node (lf 11208351879) (lf 17114325151) (lf 13946306041455445885018) (lf 1900648)) (node (lf 936845489248256140) (lf 14027432137) (lf 3244363) (lf 936845489248256140)) (node (lf 1315079681447600162) (lf 120410684874907) (lf 954870335466537012) (lf 1315079681447600162)) (node (lf 11879702701) (lf 9150666052579048063144) (lf 111060204470286) (lf 11879702701))) (node (node (lf 6198790635083801870468) (lf 1468216364308684866) (lf 17114816759) (lf 111063962566726)) (node (lf 118208171532435) (lf 7852433491) (lf 3342691) (lf 118208171532435)) (node (lf 1035927981128999046) (lf 16980353229) (lf 7822230218754297856024) (lf 1035927981128999046)) (node (lf 34638307581975) (lf 131956832059566) (lf 108861718052886) (lf 34638307581975))) (node (node (lf 774704907479523460) (lf 1044953874296258696) (lf 3178761) (lf 774704907479523460)) (node (lf 1269787) (lf 135804250415255) (lf 3277179) (lf 1269787)) (node (lf 101716168319113) (lf 1827025) (lf 127552476479496) (lf 101716168319113)) (node (lf 12416622761) (lf 68727329169461) (lf 1261594) (lf 12416622761))) (node (node (lf 96216999387271) (lf 114912858300615) (lf 3227941) (lf 96216999387271)) (node (lf 17044242358287) (lf 16711885013) (lf 783713199668355102) (lf 17044242358287)) (node (lf 11611185293) (lf 134155989721252) (lf 108861046964236) (lf 11611185293)) (node (lf 12685107373) (lf 9372063017957968363702) (lf 115459727441956) (lf 12685107373))))))
set_option maxRecDepth 524288 in
private def p12786 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x57c09443e38dea0f8a3a8c17f00261b940ef812c8e1b009c386474b802205543a5419d803e0e340ce81408e9f0454303474d866609e23a5c129040a04aa3a4c157070e04a43a3c003027d1d16013824a8407080c0b7474383261cda3a0c1fd02dd1cfe1b5813e8e7b080402f46d387261b4a39dc0d1006d1ce608985f28e4f064400f838d0e4e1a5a35bc3870d6d1cde0b881ff02d91cd60c381ab02d91cce0c9816c8e6307bc076820902dd02ee06880ba8e5f0e341e1472d85ee1a6a395c1930d511ca60f8816e8e370e4c013871a8e4f04f4392c16d0e3308340ec87188e47064c38dc13d03b205c4106871b02e1030e10b80c30e430d44088471f83260e3438f870b042204440b68023028204f40e187188e3f0d541ab83c28e3b06040b7471b82da1c660d381ff045d1c5e1c6813c8e2b04e4389c20d02e11c460bc816c8e1f03fc04984e28e1b0e4c123470b832605c223ac0bd01fa11d424d468f802e1a3a384c2f50e0f0d341b34705871210fc1fe40eb84220d2c075810c8d3f06a434f4265846609921fac65b097209041fa81348d63026400786b10e07018410480fa8e03028c0d1816c87f70e0435b4219869e08641fd8444860b082c21c4127860a0362065c37b024d031e063800701951bfe18e826c8dfb0f4c33d46fb82da083c0b741b986660ce415d41b7837208ac0db46f9808a114a37bc3e5055e1bd625584ce8083026402046f383f205ba242c11509091bc60a681328d63003c35846ef830a05b2376c23108a91bae23d811e8dd3006400646e7863e09b2372c17f002604a2371c0190022055402146df80221b7a35ec3d706ed0ece35e83b28dc3052c09946df82aa04a236ec1b10239134e26980fc89b7136c33b46db8096114a36cc30904850146022805088fb11f432d81348daf055436ac01902791b4e0138140821f086c08746d185fa0bd412246cf87ae0c8405482ba8d9b12ac12146cb85a20ab2364c38106ed1b1e19080a90d751b1613d83c28d870e2c12346c1828604ca26ac2a10795122626a8488893b0e1c24e46b585a21ad235fc2cd048112760ab813c836706cc24e43f1859203f20e9c4310856080c21d41d183a6089c0e842b1830a1962128c25107e20ac235ec4c307491aee1eb82bc8d730afc15646b7879e0de41bb46b5838202f2342c149023519ce01080250b1919ae0e0865889b70c1c12144d9829211aa1f1c40707c5123e247835889a719ac15644cd82021232265c1b302a61272263c2a3014106361c6818d02a204f2262c27d0cb91306164827b049512be0ce813c88cf082c21d40518126127c2338050891f12ac156411b8226046a120c23104810476089811c84c708cc1314001891e000223ac48f08e9118e2578462897b131c2664479898e11e2258c4d30989119e269846688c3136c260445789b611821b4c4d909950d6625e8368856312c41ac400188ae0002156c2350559090e11a82b0826b045409a4133822a04ca07ec2310485016e02d80fc8927044c342445d802619ca135c23904d50ae611d82b8856f08ec15b4249846e0922123c237048d0aee11d82ba857b08ec15e4269847209a2136c23904d9088e111835908ba124a359c38b051e008412546b18132018a336c231059a19b2357c1e902e605ba356c191003e023a336c3090cd909be11c826f01d6023a355c191003e0502354c1f902e11a9e11d83768d4b0b4c121444d80961132351c31f04dd1a86118824307ee125c26ac4c709a9047e089811e89bf131c26f423f846208fa34fc055030504de1188115026d033600e80a50202033232ec2310cb9121624281348d3b0074080808e897f12fc1b44671874e11ae08a8670889b03fc03e8001089a11aa07ec20901f9097e15481ad0141097612e836504bd1a6e14f833306cd027e153809e8d270f4c349448d803a021a071c001091a038a34cc01d0d1d1a5e0c881708d2b0f341bc869387060dda268c3cd06ed13261c583ba8923124411144b589b6134224ec37d02550e9625a836887470e941b583a287e3132424e43eb87e20db41f5469180260032347c0a500191a361e883768d17064c0a0468987120eea343c38b0495117e26c845e826f121409b46858362047a125c23704951a0e11d82e88d03080426bc20d045d12ce1e983fc88bb1174259445b88b6135a238c4db08e111de26984768cff0cfc21d46698cd211c233ec38d06ed042610881088cf70e241bb467989a611aa33bc23904dd19d621f83890805091611b824489bb134c26e467382fe017a261c4d9098519c62428132896f12dc1b44499891211ce2638472892b12bc24c448d889a11da22cc4590919112e2258231092a090a234c4db08d119be24c84af0915114622880008cdb090c158866b892a19a626d84a4888f111c000448388b2120a157c235055d014e02380528cc30004330811e88df13642374667802e0032255c4af095512ee1b482af097612a626384a8890b0da424284db096d02c607a80b08ccb12ec1b4447b89b211ea232c4d908c91136269844c889f026400a808a84cb113c132449f889a0002227c44f093d11561b484bd08a7115422980008cc70074006466188f61364223405381ea014a32fc0150019197612184950896112622480008973136c24a444f889e12e41b4465b89b6121232cc115026d) (ReplayFast.packedGroup 6 0x17e04c805e8d5702cc055454b861a0e9c21c41c98392152a33fc49b095a169a27ac6a903f213d216fc2df07e912be1b581910d5612bc39286968ccf0cd40cc85f781d6023a23fc5f7029a17c21d8c1210b350eb623f83b086b70abc21c86f709460eb43754357829e143c333427786ae1b8c1ad835f04ee1ac21abc35706aa0434108808502e10d5e003809906ad10be33f842e8dc7001c3714703859e03f2139c28d04d609cc1bc836b03321444380c3cb077d1bfe0cc816c882f0b3c20b80ca8dc70264227808904360432369c2f5058114661ad836105d103ee02f8063068203ea275c2e909d60d3433b427f8a320d9c13f826a8d7719dc135834706660c9a263c2850a3112c602f84c700c908161028740884310cc210447f896211fa158c65b056205b2344c36d06d61a2226bc00706d61d0c0c985110282135c0b8451984e6146233ac27304d60a7433a42b5856a0b5c13682750d491ae610080fa8d4b19dc1f38706869710fc215410b8696042a06cc1db01b114fe29f80b70a8d1a8e30082c68b4b06c42d246a1828604ea280c1930a011a3e0b987328d1310fc1ff44e3850e19dc271826a8a2f10fc28b4687822612fc24181490d0a161423546758e06018a16ec02504a60b74124466789020472300c331067209b22f3c04f0001171e140827304d5171624a84ab0b4f03f426dc27b09b5162e00786668267052434281330b0b05cc37741b9863a1bfc0dc86768a9713fc28d875d07e90b16172802504910b0e1628361058514ce28484be8a630c241d584388a2f0db428b826c8a5f0ee4201451b83021ca228cc27506cd145e13a81d28a270bec122451182f6062c0b6448f846a123a262c04d098902760aa809c8a1f044c229450984621382283c00f0d1d063e0c787148a0b028c38045018e361b4a0c3c1870e2101060078040873f08c4352438387060e7a257c01f095d0676393819c89ff0f4c33a43f587a61c121c9c1930e5d087e1c9874482af087c0ab412783ce049a19ec2130eb1016e19e805a872f0fd41cb432b860e0b2415e432986560d6c19443e5857e10e2058c0b108de111a1b4c36907c90fbe21f83ee89fb0a3433b439f86f2102c1cf44d3859a134a176c3a705d913ee1d4845489ef0f3c21844f5877210c2278c2cd0d7113be0cf818289db0afc30044eb868e0ba2274c47701c9139e1a8810c814706a405144e580960002271c6870dca1b0a270c115000112ee124829904951276089849303620d641d683e487df0f4c21843e784da0a5c33b419584721a8a0c4c195031208ba0f1c3e703c60fba0dcc29707ae06e41eb86bb0e120aea225c00f0cbd10e611a84ba886b06643544417889612921cec39d04b5104e21f8688880f0e340c983be876b09340a183a087670de436443578332021a19ac19902e10bbe1c483d506ed0bb621983b285cf077c0eb813e84bb010c01f82f7054e0d9a103c37506de0f9c1f6820703be08ba0f0c2ef06ba0bb20e3c23b046e0bdc173415786ae0442091c30d055d0486146826a806b117c01a40db8046071c0a040cb859e0ab2035c74f032601aa04ec019002202740f081db0e7e04aa04fc17f02dd027601f809f0dc501ae035817080df0cd421c406b8e9e064c065874f0e7201bc116815302da05fc0918003003e008c0138019013a01ac2e285830b46036c0f081db02560dac09d40db8abe024c06884e080d71d3c39c815302ae08b404e87390e9e132c0a980cb037607740ed81c504ba1c7c03585490242152a035c06b0b3a169c2d2824f080e14ca035c06b01b609ec2bb857f0b0e161416984070d41048e39c874f00de054c38b412184ba155c06dc09309c213ac01784e480df05b43a7873902fa05e4117820d02ae1d3c1c6873902fa05e411782130196127406d406b80d6141403784e280d701ac273807709d901ae035806f0a25036e3a7873902fa05e4117820d0282008c0bf81550d560274090812303ea08440f98213076a036c2098435082e13d427784e907ba13c4284853109fe13f2274c50109ee13a427f851a89df13bc283852f09f613fe03580b50b1513d62b085850b4a171c38785e6882f146428884ff0a1e13d428b80b507ba171a209c74f028200241bb80cb07a2105c20982c0882f032c1f5843908270d8c3ad43b58e9e1ce40be80cb076a048c0908413028200241bb870b082e0f3420c470b8e7205e4065849d86ca1d6a209c3710722105c209836105fe10e41f743b58e9e055e1c6813a81971d3c39c837b02ae0e1c385839f093a1d1c065816d02d705e41da40cb830e05ac065474782de05c40be8179031e08ba385c7390e9e1cd406583b50e1512761c3815706f6078c0ee874702550ed60be838702ae0dec0b5849d0276000c106812b03ae08ba065c15706f605b40b787490196063c0eb8756834305fc0d0429b85360ed23aec1dd045d13461be84d0876b0ed438883ca834306840b64203867e080a33dc3cd0cf51d6e1e583bc8eb30d2421484448e2708741098170887708543894305877210b421883cf0875080e182820308711d46109844487770eec1e181a5834a0f2a396c26b0cee091c12586e5868e1cb2037c06f00da13fa0d0c19702de004c0bf86e50ea20684096475783fa08ba3aac1f9077210b20d0c1fd03411d4e0fc80f08343068411746f58022)) (q (ReplayFast.packedGroup 6 0x19da14dc29b0779062e0c5822e875b05fc399418f8716063a1d2c2390cf5069e11c86b6831f00840d341558e96055436f8179031d0e56035848e80fb01ac03e437f89561c3a0c7c18f045d0d8616682ac84c30e9c21040e18cb611ec13040ad81c202b21aec66905590b061e682c086770eb408d42e788b2120c13042c188160b9c1f4833b05810d6602580ff06b21142073c04b01fe039c228435988e602f2134c36306be0a7c193826885cf102c1f64289830a11aa0cfc74b0dae055436f813f0256067c10a82e7045d03a619f8278817f02fc0744115822a13d2089c06b074902fe003828f03321acc05f808e81d303a4089427781a202ba133c18500f10006035800084c70c8c136426182961b8210fc58502350846023857483a7072418c831304fd039e23c80e681d3001c19a8199051e03a404741c98cee131c13641a785121cb2040c677010209aa089c007051e0cd43598199011e0844273408184ce1c34372821e80f7044c0848081022601ec30d80c706160df41d4806b07ca1882089c0810c36044c30e80a90bbe013c1d4806b0dd9044e167807b06fa020403586210c360ea415f848e821316f4053861c81c70afc157407b80f617ca058c36d021101ee040807b0c3602c4063c5bd014a177a03dc1a7075201ec1ec837f072a02cc089823104c218740e980a90afa177c02781b108a6198424081730dba05b40c281c90b3612bc06386070292155a058c113016101ee0d383a9022608c431083790c3e098c30e80a90bbe013c2f3844901c612842348607095e01ec2cd426387520986089807d859e01f20d3c0810c3504f60fa817080fb08c41ac849509561c0c121826108a901ee027836b000e001413e80ff04c601ec03e8271012206140b681710e6e050409e81a7030607643408060839308c413e844c8213042c08481570861039639e80fa81c708c40e440b1809e02c2063c08104ed02c611884fa8103020405880a9018e15f402385de818f02c411880810afa02a42ef80f5014e16f403580c70b3611541d387070c4902c6058861c818f03fc22880e308f207a40728171060e031a15ac0ff0ded07762c080a70aed074e089861d0152177c30f804706f2111c310847b076104361aa810c82ef09ec1f841678b720df42e740b1816217cc1bd8081016215f4035816704620db42f985bd06fa029431085df057e011c2a584490002189425c84ad0b4e13c415782c90c460c1c1fa84ff087e077420c836103a502c60b3808102ee08c41bc86210afa16f405280b10bbd05de0b380810afa16f430f80a50bbe011c08b806b0462114c236416782ce0dec2f9816706f208c431086e302ed02c615f80b082ef133c240870482cf05dc118806b0dc60d6405982ab02ce0e9c31282b50155059e118806b0dc60d6416780b30556020411e83a70bf6059c383835d0be2164c2eb80ff092e02f435a81bb09d617e20bbc23100d61b8c1ac848708ee0b3c26986e30902020408b81770236047c0a581b1085d134e03583a70c7a1c1c1ae85a30e161792243c0810af911de30f808106fa17cc371846d8e12059c30340b1808e044c0d880b0885f059c30743b182ee124a15ac37d06da0c8c37981f904da05f4217427383ba072a0b3c36b000e059a137c33503320a3413741a383560f2a065c2bf0195059e0c9874302da04f40d38182818f19dc0c2827b089902061b6836b018e02a4053816702fe027c040816d09a607a435c818508ba024426b85df0b7a166c303804b01fe01e4236867908f2121c07386590cd60c1c0dd86230cee0ad42974167818e09cc054806b014e08c42f985df0b7a18840d883b10a2e012c07f827b093e198433b847702e60c1c0b781e901cd02060bf816d09a602a404f86b908ba068c37d837b000a12bc04c80810cee0c740fd822b040a059c09246f785a602f21d8c59b07621bfa36dc48b0cb10ec6003859b07620a340cc80590115031e063861c8ceb0c8c33b45178096145a23ec47d0239145e3308585089913d6025845484e713d4139859a89eb0df42f984f500d60de430f85df09ae0d6c384860689eb031c054861c86bb0c8c33b836d021f0c8c27a40c7821e05fc0b686f7014a027c26986b908ba068c00286750df60df41bd806b047a001c0cc85df0962188415f854b0c4a146c11780d302be049402181d704b60d7417b80c689a7001413a826d066e01921adc2310db5043e2f9810f0dee01ac05286210bbe0afc0d8835b0a960c1c31286770a2e09ec26986228e0f0dac301c28d066a066433b84290785043e37b8707014a176403582310a2209cc2cd804b0e2a181438582c9059a043c3014715874e1152383c3790dee01ac052823104e6166c30f85df09ae012c30381c988a61c22087c1c909fd031e08780c68def16f438382ab046205fc37186f70c4a1c461d3870f80d60d62383c7070b791c260a5848109161b8608d85850dc11c1e38385f30dc6122c155823102260d641d384d70e111c2e358867e8e1302ac30386250dc2061435447078dc6133c24082310e0e188415f849d0be51c1e1bc861e8e0b0afc24e46f78de602aa375c1d708011a2638981fa89d713fc34482f909d5135e1b5800709ae064c0a081d902791b8e16784950956136c3814667800e0a343338676892f11cc2388497094a169a358c23109c9) (q (ReplayFast.packedGroup 6 0x11cc03a845080e708c406c849b01fa01dc03984e681b3116428480710cb1033e07f835c817f03fc02580d1044900de22f8036815f012c28740ab85f60102052c45b08110246022845080f7029c333400580f6001c30c800504661792002c005021202fc2cd812f0c3a02a42ef80ff009612740ae8679090211b430385130c3e0de43108493076205cc2be809102dd001609780bf0b36001431083790c3e08d403d8619000e138c236861b0c0e01342894005817e166c00285df00960aac11a812f00f618641b5800708ce02ac0d884d3055a0b2425d8249014a0b7412a861f06ae155a052c12f03620f6408b81b70556119c16180050bbe07dc03d861901c6048c183830b0c4a186c0e9828504da15f41b380f506821512002c1f707b20aac11a812f022e02fc03d861906d6001c06f80a5018e0b0c23381b70362001415682c905a2092431180af0602049c1cc84190a7e089c08840af85920db41b583fd0802055c29f830301b1001609781b1017e166c06f80c700f618640038005094612b4237847b000202bc13b86dd009a011406785570286186c2be804304aa07220fbc2ab08ce08d405f859b00f61864123861b000e0dac12582c9055a12a40268450825f17d403d8619000e17942f9812f0bce177c054861d06fa188423380c701660ea42628439072a189418382c905a2188c1f784ff07ea07dc13945f985ce125a05fc07b017e18622fac46d0c0d179e2f385f18c3603961d4804f0ac102460b6809101c9179e03d82670c311796271861a84cf001c27140918122099a1b1c6b906c60282072c00501c9091e1b58007048e0dac003824b0cee1b9413545d786120dfa2cac6770d5a03ac34b4585845a08ac0c18541841e05ba29cc31106cd118616d8244872f093c0a68461072d133e11884ce89d3012c27442c186f20b02041c32101050f261c483c8836b075c0da453382fa1612066c0a50199065e010819687230dbc1c840d5802e035202dc00500b5147e05285328933002c24c4129802204a20cfc011033d0bbe14782ee898f02a428f42a385fa0a8a06dc38d01b509fe240827e88ff08c4263434f88020d3c1ff42d7846a0b5a1a8c40307fe14642e7835105f20d9a236c38d000e1c8c1c240ad894611bc2528471095208d40688451057e02b405c434d869a0d3c1e1437f86fe090a233c2bf0c3910b631581b10be90e0e199834706cd0af61ea82bc867f06640b6805901150bbe01086c2843706ac1c1416582de10b419f8466828308ec17740838476016c0fc86a9001a03cc041821b0e4100be0a08164805b11fc2a9402b805600bc29c402b805a00ac2a042a98b2a05242a641ad855206b423645cf86be0d9417445b986f6073a272c23509c9164e118870e85b3070424240d5814e0b6406a80c8872301ec006435d85a20d7435a433986720d9a14cc3ab04fa0a62112c44908e202e20e2c39102a6071409d41cf87ae08ec36441b5839e08940da44ed88f20524276458582f21c4c1174535846a112216bc4d3055909861d3845309be098215cc3d505760ae418882d706cd0f2621f841307760f2426a42a7808600fc153825a81e30efc10e84c881830304079405b8d9e0c8437981f900b603c2292c3230ea5147e1b6831f057a0db418f844d0575083e0fd820f02d9087610e844487bf0bdc1b34355847608e41a48324818b00240058355069a03121eec1f5045d0f6e1ed851f07ba14d21edc3df07b61492151c339053e0d9a02cc2a300b115de0fe820f045d041633a86a906461d52042c105020202140b8873703f5053e0a7860c8aeb187c12786188ac308cc22a44ed89da17fa2a5c1b10c75151e0ff80f08a67007408080c4819b0074066449980f60dda0adc659093202f20acc15902b608ba298c1b10ac10a66184826481bb0a64152841280b3016405140cd8202033406281db01b91396272870289d303fc274849c8a5f06c42a3451789021a12289c15d0e1113ee1d3811489eb011c0ae445f88be111a278c04b09c113ae32c866f0481135e11a84d689cf057436d44e589720f4a26bc24309a70004256434b85a60d2a267c23f0002126a035c06b0df1066e035819a898f01ac29944c580d614c21acc06b06b112fe03584e4896f01ac330435b80d60d6a250c06b0d6110c6035843087cb01ac1f242ed80d60bb222ac06b08a9127e03584c4887301ac21c426580d60992224c06b0891111e0358446893b01ac24f445180d6114224bc06b097d114e035866487a701ac25b434b80d61972073c06b01cd05a61e9834a80a301ac028402f805e14da0aec06b08a505060a0801902d104461aa8110825305e40ae8128833708d422940db8336036a0cbc0bf0019062e0cb818a861f0c3c185830d0c8d0c3e326830f0c851136300844c891f0e241df41a983520ca2243c02509c511e630882bf0c2506a6193833304d5015e0d48057030511de1e183c108db0e041e5410d810e04340454139803e04e21b8c37104da0aec15e8339089b0bd435242b386620acc369410f821e19d20aac01902a909a614c8268886308c4229419f8032067a04ec22d013910be11d86bc870b0e343454041802a010216ec38505b90b161c782c484ff133c24e41c984fe0c6c0e444218606144a129c2530d3509fe0e4831504fd102e11c800c87e3064c38b43e98516) (ReplayFast.packedGroup 6 0xa3427e833503320f2c07583c0825f0edc05f842a802f005c097421d83820872134c04b04cf048c38442618716178212fc3970391095e091822884a71b342c940f583e203d2123c0050df909161d4804d00f109060268298834b12a40d242358246122a070c15701c2044a01bc037048d024601b8090846700dc1ab4231806e0982114c0370e21088e01b84f480d700dc035421d806e0d6208ac0370229080e01b84be83db00dc25b41eb806e0bb20eac03704fd072601b8448835300dc22341a5806e11420c7c037092d059e01b8452822700dc089415d806e1c3a0abc03707a5000601b800080a300dc028414f806e1a1a0a4c03707560b342eb4135809210c2091c03702b903a60e080e88217052c07440f1829203a2073c4b507ee0e0420280e681d300dc24240e78972196c12083b50269038e12b83c7074503661bc83d10d4d034611d80d881870df40d040bf84da0f9c07440bb8982135a05cc297067102be06180ad82ae0ff204bc34707bd025601b846a81030f5415d844d057901e601b845480eb0f5415c8317057501a611481fa80cf09ac1368281019d00de0338069006d01c61a086b880db004c205402b815200aa034c235017d019e119861a806f08c430c403387c61b2a018c3a90ac100b60ab835080570c7c1b8401b890e00ac05f82ab046a02b41338277050e0e2c0c7840b0a0209ac33b81a90d76006c138830706be0d0c1a4821d078613240c283c5034a042c0188033005a174c27d85ba806716bc2cc82a90ce100b6025802c806317b42ee85510bb20e9c26c402d8aae135c0858185046a0b2c01681e902de1c740b9818b03aa00c42f686170c0a02bc28b4031806603fc01840338bba17640a483a7067500c611a81eb03da000429a84e9095a11a40918079065e025404b8222805b039c2ef402b817e08d4143838b031e19dc1358307062a00ac13c829f048a0b2412184a90afa02442cd402b871602b405f82870cee138c18d826b060e006c04082350056174c1d38511005a094c12282c906fd00b62dd826909aa053a015c26707160a1c0e486d10842171c05680bf0cee138c18d826b003602040c7827300560eec05d815705b6091412683010b8e0eec2208677060e09ac1558235047200b41578033006211e2019c5c70776110433b830704d608d411c80e3006e159c019856b09a20e9c2fc8552806f08d406880e30066053439d803708c6019c24586f080cf01c403a853a8067193c018c2030a221cc41e683eb0dd608ba016c4a5095a12a422b8031005a0344270803300d2019c29d402d8a22034439d80a100da00b42688478805709cc05f838b050e072436884210cee09ac18d830709c6006c04082ab046a02b40c7825302ce091407882c905f2097c12184a9005600c62b583a708a500ae018814300560e841bd837909d900c625284a908ae11c406884510062019c05c4273850e19dc13584e30036020405f8235015a0e2c0c785af0b3215341d3851104e6059c08585ad05520b62139c5ab09aa05340a7c289077d00b60168285029d09a62dd854f029a173210ec0bf055602b4143838b048a09a433b874d04d5059e143838b06360724129846082170dec0d040bb815a0a1c1c580f1054202ea078c0ad050e0e2c1df84c904e60872067c3170a7102fe30e828704d602b41338287071602fc122829f0cee0c5c12982a3057202ee05d83ba817f02b4143838b05c60b8416a867707060a8407840bb843a11141df822909a901b629e854300da14da056c38b050e138c33b83130632009413381b904d60b5c1b38421060e19d40c7810b0036009c11c82dd015a0b24122824d04a60eec2128377017602fc11a82d1019e16342e685b30b7612b402580e303361c240b340bf8b9617a42d480ff00961594308864901a2053427980368177192c2e88569046a03442f585ad0096194430a814d006d02b614384e304d619dc1898319004a099c0dc82d706ce0b741c58421060e19d40c7810b003602b405d80bf0b1e0ab42da40bf8cea15a42d68235017e17aa05dc56d0bde16c405d85d485bb0e2c1e4843f05b6103425940ad815a138c01282670372172c056828709c619dc1838675046a090c25680cf804a009c2d9867309e216ea056c3f307160a1c27186770632009413381b904d60b5c0138239015a0fec1dd843d067a05c40c282dd0c0d02ee07f80cf017d02b61c5828709c619dc1898319004a099c0dc826b05ae0d9c21083070cea063c085801b004e02b40e080bb0bd216a42b280ff06b2033e06884f28177070412184a508e202ec2b385510a9a0afc06740ad8c2617742aa8611015a090a16ec1c10cd612241fc42d787160d94150829f08260bac12242ad8096135a142c149005909de00184e284e70a1c1a4867682a305440a9822e84ab048427e828d06661a740478107064d092e027804d0add09261b583bd077e0d4c22242478756125a112c04d04fa133a105c00506de004437441f784761a520e9c2cd057e0b5a0d1c0a90371056e166867e82b30f2413541338902122c099412f801e102a047c01d011d049e11b86828223082c27740eb891e0cf2046c2f705d1016627e8121051a0cd40cc80eb02da016404640f582b21b5206cc37d0d1902f639a83ca80ef05b439b81ab0346171c0c14073846201cc0ad80bd08ea)))) (q (q (ReplayFast.packedGroup 6 0x11fa02dc5830ae215242c385790096097a023c179008d00c601880c3000d011e30f86230392155a01cc15f036500ce18e83d7025e10ba00bc129002205b40b786f50aee04b2003c05b00361884003801302fe016c023805d02da00e40c5815f024a06bc0d08005002e0afc1bd86190c3e16f410e8033082e18940ac862280bb05fc0b681990a22171c0c2809f0342001400980a10962018c038805d06f6187c2ab81790299011e003805b034205fc04f80470072187400284c70372083a01cc1a1000a01b404f817f00260814100812500721172023c05b000e05fc0b681990a22171c04f81a100260284258806300e2131c30e400780b6006c0038620806b155c01a861e800f1864003857d057e016c03580cd0bbe011c0e981a50c460c1c05f816880d705943128093045201ac2cd4093812609ba003c0070c3a18642dc805b0afa05940bc815d063e1b9c08883e70c0209e2003c0070c6a190402d81610b12194c053822900d616aa0b2c5df03ba1892003c0070c3903361318675064607e40b286a880a7011c066805282c30f5c18e8267025f04bc33b40a780b200440534111892a088c2ef80a9063e06540bb82b681230c5c1f440078c32016c11c8161002215f4053859b00d6024411484730c4a001c0d181b90722177c08482770221029e11c80a703dd058602c857d0aae00d601a859a80b7186c310803100b605fc30e82bf098a18941d483e50de60c2c2ef407f82aa186202dc61b02aa186402d8031046205fc009823b0336146c0d0816102da03ec03f8005034e166a0cdc031034200140cd405b82aa1864018805b0152066a118c36d0341066e0bf81a102da0db40cc86250336166a018c61b006215f2110c2570c5d087621983a706d2044a10dc2b3043a0b1a108c6d90c350756135847705420f0205cc19501721b9a0bcc3a70c49032e0c5817880af032c02b85e281e7088407980ed088608c2047c08f043612320bcc17902d9056613d8158826704cc2d14105820a07542b940b9851602e20f7c0590cce197a0bcc17102f207cc117409d802a091a00cc09d003107b60ce801883d707bc38e419b8756066a0eac0470b21006600c85f2839f0f2c20341a78752066a082c04b008a15ea03bc1b702b9006600c859b048a01dc0e781a707a2041430d41cf80ee069c30d81a30dce09c431286210d1e07aa0d3c24f00ee1cac30d86250c3a0e9c1298023039e16f20cdc27d04210416263826880ef177c2cd8077049e186c1ad810480ef066c127855706b6120403b838d03261ccc3a1817102e607ec08d843b0d4101de250849b047a069c11f827b032601dc203419b8336093c0f6804b06b618840d882330c3e0e1c13382290c49066e310861d0096066c15f81d483db012c347853103d909a611c867c800f001c0dc426787ae12640dc42658d1205c200cc01904a7064c399838507e21c640b8424f8a02186207ac38d032603d40b8423f8aea08fa125c3f9096a055a030c33300c1091e04c800f007d08c619b8324843b0bfc1fe40a78476029c331421b853a1412108c04d093e0cac132416587720592104c17b02d902c602280b082cb13dc0b2406989de060c0348170840708c435781ea83eb0a0c28241dd844608a20e7c15d09560b3c26d84e483930e5c0ab40bb817609920dbc04f033506a60228266832f0c2431240f583ea064c07a415580420552018c049006105863488005034105360a6809482ab020c00d861a819b11940d44035808a00d2051c20b02a9015e024824a80ab082402b403d822e030201dc2370d320b94162851f007a0c0c0664021871608dc0cb828f05de066401083bf011605b4152803b00aa028a02dc0a900b5056e2be844b0aad04f62bf844b0ab104ce2c1844b0abd037e16682528183030409980e501bd04ce21a85de8243058410d40c181be020e122859a80b708ec19086c700b607e404180c10019044637e8622820b0ea42c940ff831604f411740eb82f608ba06fc0010c35032e027804b0421024e00a8058806b024c127814d006a06a2000c0df0002098c13a83230cea146c0fc83050d510176131852500ba1bca02cc059003a032a06fc0df000300042ef40df8d521bcc088810481970a3419f81208167164c2558495059a169a000c0010be502c6284815a8003000406580b10166073c0ee40b3816202cc06f86ab021102c600080b304e608e406f81b90b42012c21881c904d204cc23886350aba005c2e1827f01fe1a4c34a80b1058618dc0db84670a5d02ce00080b301970a0407540b384e60004059821d03ba08e42cd862304061a5425680cb0c410876167821d0b3502ce05981dd8b3609a430f40b38b3612841ad815b0b7a02cc0998556816708e400b8623000a1a4a000c24700020a1c14481dd0166199a144c1b90b010a1e000824704e60a042c182e702b60a242c342818702180a000c04704ce187c1398001050e1872000c273008e099c30f80470002056c0cd848105010a26090828d07910a16250815a848f166c123857d00d61c2430f42478afa012c1398285048d0a1e1eb81b907021262123c61d063a06e433b8247021209ec1a58622850b012c03584810a12056c140c2390c461a541d88620839f00140e7427f8c72170c13bc1c10569091e11c824684e7006c30c41a5834a0aba075c5c70a22) (ReplayFast.packedGroup 6 0x1401984af010e1864013806d020a0062043c033005e12bc2ef84a10b3501d610d80748097012c00c40018002038203bc00100ed0216000824a80fb000406f4079800202ea039c00101e101c6000811480cb000403e406180020f9202fc00102cd016e00083ae8087000420f40418002108a007c00f0b1500561558014807f0004059402f8002063a016c44b001f0dbc0d0800900e2181a004c00f005e00fc19a851100b6027c069805f00120b7c016403f833202642278085091900b604e804106ea08dc1b9843f01ba0e741ff4009813201c4004800b013a010401f81c7019200b403c81cc807f002408380c5011100be04182390c3500b6004800b01a60764064401780020252007c5bd0002003c00b802f010e0184116823b00120dd411b823906e600b4200834f0b9e1464149812701ae09740a18163012a0614380402d8002003c00b802f010e01842f9800906ea0dbc0dd81d703b607640218065005a096417e82f707da0234085854a805b005c007800903b60764021824d037600b411d823706e600fc16482e909d606141a6403f8012005c0ed800f03b2010c01f809b046e096c0178061010e019412681d7037600b404685f3047608e416085a500e60b3c112863080cb0dd41b980ae805b003c00b802f010e018400f85f3045600241ba8373005a06ec0eb81db03b200fc021809b0142019405680968143000411b82590216190204bc00f00c200b40ed800903b200fc04d804303ae021c115823b046e096c03282c1085a02362908503016e13e2032c23704b608ec10c8519012e08ec11b86d3058210dc21685270a4614a41ed841d0cad00b6043823b06ea08dc1b9802d00c9021e004823703ca079c208840f054d01961168227047600241ba823706e610041a7851905d20bec17a825d040e077c216851d0a0602d427c406184760dd411b837300be0284200834f05d20234055405f83ca079c04e402f847601c411b81e103a2017c017805f0476170c11b85bf00c200f42db405f8ba208dc02f862d000208e403e863280bf08ec31c4017802e188c11d8017003e01c40e8823703c200bc02f85bf00c308e42e081490b91017e11d85c2805f08ec11b81c10a560b4c1688626802f17cc017801700e20024005800f007a019404c80870206072c030805f0a2208ba032c017016200f4017801704760dd411b8373001e00b40538065041208ba030c0bf01f2018205fc23b06ea08e41b980be80cb08ec005837504720dcc07b80ed01de07fc0328333017f0c941aa83470805029e11d8375046e0dcc016803d005e005c005823903e603ca017c01f002e08e411d832906e6177c1ba830f0a2a02c40b8873702da14b40fd817b0262084c28583ff005e0e6c1de4017802e007c05381eb0315005e00781890302005c0b740a7830a029c0c0818a814f177c05f816f0a8207f405340bf8472012c027859e814f08d42f985df047208ec19480bf0d82029a05fc23b04720c3a02fc0f70a8e017a058c1710e6e05b410680ea814f148c28581190a19028e0008136813f027c050c1db03b2027204fc20d001e1a0411781ff00bd01e60048215042e021a038c36f06e6067c0f640538002055a008c2bf002101460008112808b00040ae40298002053a011c147037a11f200fc0070181006600080788027008c0c680db045e070c1c680db02a204fa000c07102f20334028801f000207b40bc80450456061c00c8029002605fc04f84b106c603ea028c001003e05e4038801903261ccc035817102e610a4136827100a615ec028859080a7014c2be401f800207b40bc8071008a054c1138019005212bc0c8801f03421aa409c81c30b2a07d408640018002181a045c1930e860994035400180e2001c000817880e30ea430d406b83da1ccc0c9817102d60e3414d839280c7054c26581c5027606d4095405d875a07b2018c1870e66064c018817106be0a2c0b581ce806307b41c68733032605c40b580310e2614cc0e2844480330e9c00c8624808f038c0674019803203d42ab4045830e0112018c29b0061006600c8607006f001c0004019803200da022c05b0e8d0066022804700320ea42ad405b83e20f7200cc20b0146068400c4047833a00de0228007006d011606081ed006f0ea430540358c3a0e243118035006e00ac01cc03d0c4900de1c580370072186430d80150b360a142ef40398756059c0ae84a90db20b340db8260806f00e401a8007008a186c01b82e70be5011620d8039006a001c1c5838907020dcc2f9814b0c32011402381790a0e03a42de4045806a00e400380150be6166c0d4857c80730e0430f402b800e17ca00ac199066a00ac02c828d09fa095400a85f6806b0e343034033800e181a018c16d078206ac0ea402b80b20a3427e81990c06005421483c1035a022a00bc20100bd00460d8821c800f001c0618031003618640188239000e004434a8017005615f4018861d0c4602c42cd4017800e0df4018823900221a5401940118c32001c1be8045006a004400b8039025205f407f40358062001c1be83a5008a0f3c0878033006a016a022c00706fa00c41d28033008e004400b803902fa032c02e403380b213f41468335033204a419e81d4805700c4003837d014e00ac2bf859d008a00cc110402b8062001c068802b014e058402ec179020a)) (q (ReplayFast.packedGroup 5 0x10f4013400b859a125425586bf01fa0d8412182f1052a0d141968250800b00142cd82450015001600785bd0006001c00b85df03321cdc37f823b000a1a7c266401781ca002a007c0230006001c028847b001e00640158155002e046c0a5862903ee10b200bc003004600ac0b981190dde005a011c00300a211ec02f84bd001e00641f9802b007a0554011811d023e052c0a2802d037e18bc31481f70c5605d4219821d09220f8417980a4805b014423d802b023e05cc00182b100a5003e005801907aa01dc022802b001e08ec2cd813500c10066017800b00320124026802b0062003c2d68587005a158a018c0190056002c024804d04760b4c00181c10002014c04280a300e612e421e818500f60e7c1c086c4805f002c00c8049009a00ac0018155047618b42ce81c100e601d2015c02b0005002e00180070be6000c017800b05ce187a005c05f09be186c1c080d90016013c1838141000600dc31286210866080c0218271087a00c4033400b80a6196c25c861b001e01fc0018041014606ec2ab86230cd616f406a800b01720c7c019400b800601fc02080a30376186c01784830702036402a814300a612e401b800701aa002c35185850066105402340418006186c048805109860e0406c8037030a05b40b881730ea20ef41e286250082188202ac003043e005a020c43300b500ce30d807f0cee05dc020401d800600dc00386ff066a0664049828d00b207fc227806880270054001400f8052000e00c860700260e34129805d033a1d0c399806b03da064c007800300ae032c354817100c6089c0e2816b04921d441af80bc801b0074080833503321bfc02581f3011e133434e851100aa1a7c148822f00660e44006806f064a0dd419881e2800b0014331407b800a04ca03bc005034d01d6002813c80c300140ad404f800a0202025c0050e6100b6002802c8083001415b400d800a0032019c00501dd00c6002831106da0dac1b28074804f137402040138c0e07b400980cd0061004e0f68027032605c4035808b084e09a2004c0070011003e00981ec8017003c002c07f008a002c00282cf006617cc2368607007a012c312403388da00ca025c4ab0b8a0842002c04b000e00142f9404b88da187402281550c1202a42ed812306b6013c2cb807b0c150016002861c802b000430f400582aa186408b81ed0c0e002c00281410c46000402981c105a6039c30f400b8212055423680c7002a001c2f9804b007a1864063800b0c36189418680610002188430f869500db00fc311404b8c32031c002800b009e0c2c26b8061059a188433d8622802b01b400a804b0b2d01b603b860a804f) (q (ReplayFast.packedGroup 3 0x1e00885df001e00540028001000600ac01e803b0c320404003869500961bfc00681210012060a00ac003002a00aa007c003005600f4312861b061200042cd800f009a18641c7802500f100460158621000600f400886248017008430c40018002001430e40018006001c00585f3004200a4000400b8016188c001801f002e186400d81970c35005e01f800f8006007c2cd86250482186a005c00b003601b430c400b8006007c0aa861900fa19142d682410ca90006002861d000e0074311800f0c7e17f402280010015003e311800700fe003c01c85f2801f001416683090cda09ec1218035066a06641e184a703d2) (ReplayFast.packedGroup 1 0xc000800500e2166a002c001003a17c2000c0050c3a000400883cd0056001c11c83b30025001e30d80830016001c2de80650c35)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok12786 : (runProg 5 (evenMask 217) (s12786,get4 s12786 0) p12786).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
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
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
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
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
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
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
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
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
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
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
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
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3981 := (m.poolC true [7, 14] [16] 0 0 (by decide))
  have Z3985 := (m.poolC true [7, 19] [16] 0 0 (by decide))
  have Z3993 := (m.poolC true [7, 22] [16] 0 0 (by decide))
  have Z3997 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4017 := (m.poolC true [7, 38] [16] 0 0 (by decide))
  have Z4037 := (m.poolC true [7, 59] [16] 0 0 (by decide))
  have Z4041 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4069 := (m.poolC true [11, 25] [16] 0 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4109 := (m.poolC true [11, 59] [16] 0 0 (by decide))
  have Z4113 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4197 := (m.poolC true [14, 22] [16] 0 0 (by decide))
  have Z4201 := (m.poolC true [14, 25] [16] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4221 := (m.poolC true [14, 38] [16] 0 0 (by decide))
  have Z4241 := (m.poolC true [14, 59] [16] 0 0 (by decide))
  have Z4245 := (m.poolC true [14, 61] [16] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4369 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4373 := (m.poolC true [22, 26] [16] 0 0 (by decide))
  have Z4389 := (m.poolC true [22, 38] [16] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4409 := (m.poolC true [22, 59] [16] 0 0 (by decide))
  have Z4413 := (m.poolC true [22, 61] [16] 0 0 (by decide))
  have Z4421 := (m.poolC true [25, 26] [16] 0 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4501 := (m.poolC true [26, 59] [16] 0 0 (by decide))
  have Z4505 := (m.poolC true [26, 61] [16] 0 0 (by decide))
  have Z4577 := (m.poolC true [35, 59] [16] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z6493 := (m.poolC false [24, 33] [15] 0 0 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6495 := (m.poolC false [24, 33] [63] 0 0 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  intro h2 h3 h9 h25 h34 h50 h51 h57 h69 h74 h85 h89 h98 h117 h118 h119
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u25 := negOk (f:=f) (i:=25) (fun eq => h25 ((cell (p:=z) (x:=24) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u1 := Z1
  have u65 := Z2
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u16 := (R (R (R (R Z6493 u25 25) u34 34) u89 89) u98 98)
  have u80 := (R (R (R (R Z6494 u25 25) u34 34) u89 89) u98 98)
  have u64 := (R (R (R (R Z6495 u25 25) u34 34) u89 89) u98 98)
  have u128 := (R (R (R (R Z6496 u25 25) u34 34) u89 89) u98 98)
  have u10 := (R (R (R (R (R Z7238 u25 25) u34 34) u74 74) u89 89) u98 98)
  have u54 := (R (R (R (R (R Z7692 u25 25) u34 34) u89 89) u98 98) u118 118)
  have u81 := (R u113 (R u85 (R u65 Z875 65) 85) 113)
  have good : Claims4 f s12786 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9),(R u96 Z1548 96),Z3049,(R (R Z7528 u34 34) u98 98)⟩,⟨Z336,(R u119 Z2006 119),Z3495,Z336⟩,⟨Z761,(R u112 Z2285 112),Z4201,Z761⟩,⟨(R u85 Z1129 85),(R u119 (R u113 Z2602 113) 119),(R (R Z6985 u25 25) u89 89),(R u85 Z1129 85)⟩⟩,⟨⟨(R u65 Z127 65),Z1624,(R Z3130 u57 57),(R (R (R (R Z7694 u25 25) u34 34) u89 89) u98 98)⟩,⟨(R Z404 u80 80),(R u112 Z2070 112),Z3670,(R Z404 u80 80)⟩,⟨Z920,Z2340,Z4448,Z920⟩,⟨(R u96 Z1232 96),Z2678,(R (R Z7121 u25 25) u89 89),(R u96 Z1232 96)⟩⟩,⟨⟨Z189,(R (R Z1789 u3 3) u51 51),(R u119 Z3255 119),(R (R Z7735 u34 34) u98 98)⟩,⟨Z556,(R (R Z2184 u74 74) u98 98),Z3794,Z556⟩,⟨(R Z988 u81 81),(R u112 Z2389 112),Z5014,(R Z988 u81 81)⟩,⟨Z1380,(R u119 (R Z2837 u117 117) 119),(R (R Z7345 u25 25) u89 89),Z1380⟩⟩,⟨⟨(R Z295 u69 69),Z1886,Z3352,(R Z295 u69 69)⟩,⟨Z620,Z2226,Z3973,Z620⟩,⟨Z1034,(R u112 Z2477 112),(R (R Z6836 u25 25) u89 89),Z1034⟩,⟨(R u96 Z1451 96),(R (R Z2968 u50 50) u57 57),(R (R Z7435 u25 25) u89 89),(R u96 Z1451 96)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u96 Z1559 96),(R Z3077 u64 64),(R (R Z7579 u25 25) u89 89)⟩,⟨(R Z348 u69 69),Z2016,Z3503,(R Z348 u69 69)⟩,⟨(R Z771 u80 80),Z2312,Z4245,(R Z771 u80 80)⟩,⟨(R u85 Z1177 85),(R u119 (R u113 Z2612 113) 119),(R (R Z6995 u34 34) u98 98),(R u85 Z1177 85)⟩⟩,⟨⟨Z141,(R u96 Z1645 96),Z3147,(R (R Z7699 u25 25) u89 89)⟩,⟨(R u65 Z450 65),(R u112 Z2076 112),Z3703,(R u65 Z450 65)⟩,⟨(R Z932 u81 81),Z2346,Z4468,(R Z932 u81 81)⟩,⟨(R u96 Z1241 96),(R u54 (R u49 Z2687 49) 54),(R (R Z7130 u34 34) u98 98),(R u96 Z1241 96)⟩⟩,⟨⟨(R u1 Z201 1),Z1815,Z3319,(R (R Z7748 u34 34) u98 98)⟩,⟨Z562,Z2189,Z3830,Z562⟩,⟨Z992,(R u112 Z2430 112),(R (R Z6720 u25 25) u89 89),Z992⟩,⟨Z1405,(R u119 Z2876 119),(R (R Z7352 u25 25) u89 89),Z1405⟩⟩,⟨⟨Z304,(R Z1919 u69 69),Z3384,Z304⟩,⟨Z656,Z2237,Z3997,Z656⟩,⟨Z1041,(R (R (R (R u49 Z2505 49) u50 50) u51 51) u57 57),(R (R Z6846 u34 34) u98 98),Z1041⟩,⟨Z1466,Z2994,(R (R Z7446 u34 34) u98 98),Z1466⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u96 Z1601 96),Z3088,(R (R Z7590 u34 34) u98 98)⟩,⟨Z353,(R u119 Z2023 119),Z3616,Z353⟩,⟨(R Z775 u80 80),Z2326,Z4373,(R Z775 u80 80)⟩,⟨(R u85 Z1186 85),(R u113 Z2616 113),(R (R Z7072 u34 34) u98 98),(R u85 Z1186 85)⟩⟩,⟨⟨(R (R Z162 u2 2) u3 3),(R u49 (R u1 Z1675 1) 49),(R Z3157 u117 117),(R (R Z7705 u25 25) u89 89)⟩,⟨(R u10 (R (R Z484 u2 2) u9 9) 10),(R (R Z2109 u9 9) u57 57),Z3761,(R u10 (R (R Z484 u2 2) u9 9) 10)⟩,⟨Z941,(R u112 Z2375 112),Z4505,Z941⟩,⟨(R u10 Z1327 10),(R u54 (R Z2757 u50 50) 54),Z7156,(R u10 Z1327 10)⟩⟩,⟨⟨(R Z270 u2 2),(R Z1844 u34 34),Z3323,(R (R Z7757 u34 34) u98 98)⟩,⟨(R u10 Z567 10),Z2205,Z3852,(R u10 Z567 10)⟩,⟨Z1016,(R u112 Z2434 112),(R (R Z6783 u34 34) u98 98),Z1016⟩,⟨(R Z1410 u89 89),(R u113 Z2927 113),(R (R Z7360 u34 34) u98 98),(R Z1410 u89 89)⟩⟩,⟨⟨Z314,Z1924,Z3424,Z314⟩,⟨(R Z669 u69 69),(R u48 Z2253 48),Z4041,(R Z669 u69 69)⟩,⟨(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),(R u113 Z2512 113),(R (R Z6890 u25 25) u89 89),(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117)⟩,⟨(R u85 Z1501 85),Z2998,(R (R Z7490 u25 25) u89 89),(R u85 Z1501 85)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u96 Z1605 96),(R Z3104 u128 128),(R (R (R (R Z7688 u25 25) u34 34) u89 89) u98 98)⟩,⟨Z380,(R u112 Z2061 112),Z3649,Z380⟩,⟨Z894,Z2335,Z4413,Z894⟩,⟨(R u119 (R u85 Z1190 85) 119),Z2668,(R (R Z7097 u34 34) u98 98),(R u119 (R u85 Z1190 85) 119)⟩⟩,⟨⟨Z173,(R u113 (R u65 Z1704 65) 113),(R (R Z3208 u118 118) u128 128),(R (R Z7716 u25 25) u89 89)⟩,⟨(R (R Z534 u3 3) u9 9),Z2133,Z3769,(R (R Z534 u3 3) u9 9)⟩,⟨(R Z983 u81 81),(R u112 Z2385 112),Z4861,(R Z983 u81 81)⟩,⟨(R (R Z1358 u74 74) u89 89),(R u119 Z2833 119),(R (R Z7310 u34 34) u98 98),(R (R Z1358 u74 74) u89 89)⟩⟩,⟨⟨Z289,Z1864,Z3328,Z289⟩,⟨(R (R Z614 u74 74) u80 80),Z2219,Z3866,(R (R Z614 u74 74) u80 80)⟩,⟨Z1021,(R (R u48 (R Z2471 u16 16) 48) u64 64),(R (R Z6830 u25 25) u89 89),Z1021⟩,⟨(R u96 Z1444 96),Z2946,(R (R Z7401 u34 34) u98 98),(R u96 Z1444 96)⟩⟩,⟨⟨(R Z321 u3 3),(R (R Z1976 u98 98) u118 118),Z3446,(R Z321 u3 3)⟩,⟨Z706,(R u112 Z2274 112),Z4072,Z706⟩,⟨(R u85 Z1122 85),(R u113 Z2550 113),(R (R Z6935 u25 25) u89 89),(R u85 Z1122 85)⟩,⟨(R u85 Z1512 85),(R (R Z3025 u51 51) u57 57),(R (R Z7520 u25 25) u89 89),(R u85 Z1512 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u96 Z1549 96),Z3051,(R (R Z7529 u34 34) u98 98)⟩,⟨Z343,Z2007,Z3496,Z343⟩,⟨Z764,(R u112 Z2286 112),Z4204,Z764⟩,⟨(R Z1147 u118 118),(R u113 Z2603 113),(R (R Z6986 u25 25) u89 89),(R Z1147 u118 118)⟩⟩,⟨⟨(R u65 Z128 65),(R (R u32 (R Z1642 u16 16) 32) u64 64),(R Z3131 u57 57),(R (R (R (R Z7695 u25 25) u34 34) u89 89) u98 98)⟩,⟨(R Z405 u80 80),(R u112 Z2071 112),Z3697,(R Z405 u80 80)⟩,⟨Z922,Z2341,Z4452,Z922⟩,⟨(R u96 Z1235 96),Z2679,(R (R Z7122 u25 25) u89 89),(R u96 Z1235 96)⟩⟩,⟨⟨Z191,(R (R Z1791 u3 3) u51 51),Z3256,(R (R Z7741 u34 34) u98 98)⟩,⟨Z557,(R (R Z2186 u74 74) u98 98),Z3810,Z557⟩,⟨Z989,Z2401,Z5029,Z989⟩,⟨Z1394,(R u119 (R Z2839 u117 117) 119),(R (R Z7346 u25 25) u89 89),Z1394⟩⟩,⟨⟨(R Z296 u69 69),Z1894,Z3357,(R Z296 u69 69)⟩,⟨(R Z639 u9 9),Z2229,Z3981,(R Z639 u9 9)⟩,⟨Z1035,(R u112 Z2478 112),(R (R Z6837 u25 25) u89 89),Z1035⟩,⟨(R u96 Z1452 96),(R (R Z2970 u50 50) u57 57),(R (R Z7436 u25 25) u89 89),(R u96 Z1452 96)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u96 Z1560 96),Z3080,(R (R Z7580 u25 25) u89 89)⟩,⟨(R Z349 u69 69),(R u119 Z2017 119),Z3505,(R Z349 u69 69)⟩,⟨(R Z772 u80 80),Z2313,Z4296,(R Z772 u80 80)⟩,⟨(R u119 (R u85 Z1178 85) 119),(R u119 (R u113 Z2613 113) 119),(R (R Z7057 u25 25) u89 89),(R u119 (R u85 Z1178 85) 119)⟩⟩,⟨⟨Z158,(R u96 Z1648 96),(R Z3152 u117 117),(R (R Z7702 u25 25) u89 89)⟩,⟨(R (R Z455 u74 74) u89 89),Z2083,Z3704,(R (R Z455 u74 74) u89 89)⟩,⟨(R Z933 u81 81),Z2347,Z4492,(R Z933 u81 81)⟩,⟨(R u96 Z1242 96),(R u49 Z2698 49),(R (R Z7131 u34 34) u98 98),(R u96 Z1242 96)⟩⟩,⟨⟨(R u1 Z205 1),Z1817,Z3320,(R (R Z7752 u34 34) u98 98)⟩,⟨Z563,Z2193,Z3842,Z563⟩,⟨Z993,(R u112 Z2431 112),(R (R Z6737 u25 25) u89 89),Z993⟩,⟨(R Z1407 u89 89),(R (R Z2892 u118 118) u128 128),(R (R Z7355 u34 34) u98 98),(R Z1407 u89 89)⟩⟩,⟨⟨Z308,(R (R Z1920 u69 69) u117 117),Z3385,Z308⟩,⟨Z660,Z2238,Z4009,Z660⟩,⟨(R u85 Z1070 85),(R u113 Z2506 113),(R (R Z6847 u34 34) u98 98),(R u85 Z1070 85)⟩,⟨Z1476,Z2995,(R (R Z7451 u34 34) u98 98),Z1476⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u96 Z1602 96),(R Z3100 u128 128),(R (R Z7594 u34 34) u98 98)⟩,⟨Z354,Z2025,Z3619,Z354⟩,⟨(R u49 (R u1 Z840 1) 49),Z2329,Z4389,(R u49 (R u1 Z840 1) 49)⟩,⟨(R u119 (R u85 Z1187 85) 119),(R u113 Z2617 113),(R (R Z7084 u25 25) u89 89),(R u119 (R u85 Z1187 85) 119)⟩⟩,⟨⟨(R (R Z163 u2 2) u3 3),(R u49 (R u1 Z1678 1) 49),(R u54 Z3163 54),(R (R Z7710 u25 25) u89 89)⟩,⟨Z512,Z2110,Z3764,Z512⟩,⟨(R (R Z959 u3 3) u51 51),(R u112 Z2376 112),Z4577,(R (R Z959 u3 3) u51 51)⟩,⟨Z1348,(R u54 (R Z2759 u50 50) 54),(R (R Z7297 u34 34) u98 98),Z1348⟩⟩,⟨⟨(R Z272 u2 2),Z1852,Z3325,(R (R Z7758 u34 34) u98 98)⟩,⟨Z599,Z2209,Z3854,Z599⟩,⟨Z1017,(R u112 Z2435 112),(R (R Z6796 u34 34) u98 98),Z1017⟩,⟨(R Z1412 u89 89),(R u113 Z2930 113),(R (R Z7361 u34 34) u98 98),(R Z1412 u89 89)⟩⟩,⟨⟨Z315,Z1954,Z3427,Z315⟩,⟨(R Z670 u69 69),(R u48 Z2254 48),Z4055,(R Z670 u69 69)⟩,⟨Z1095,(R u113 Z2513 113),(R (R Z6891 u34 34) u98 98),Z1095⟩,⟨(R u85 Z1506 85),Z2999,(R (R (R (R Z7512 u25 25) u34 34) u89 89) u98 98),(R u85 Z1506 85)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u96 Z1606 96),Z3105,(R (R (R (R Z7689 u25 25) u34 34) u89 89) u98 98)⟩,⟨Z392,(R u112 Z2064 112),Z3651,Z392⟩,⟨(R (R Z906 u2 2) u50 50),Z2336,Z4421,(R (R Z906 u2 2) u50 50)⟩,⟨(R u119 Z1192 119),Z2672,(R (R (R (R Z7118 u25 25) u34 34) u89 89) u98 98),(R u119 Z1192 119)⟩⟩,⟨⟨Z180,(R u113 (R u65 Z1705 65) 113),(R (R Z3210 u118 118) u128 128),(R (R Z7720 u25 25) u89 89)⟩,⟨(R (R Z536 u3 3) u9 9),Z2134,Z3771,(R (R Z536 u3 3) u9 9)⟩,⟨(R Z984 u81 81),(R u112 Z2386 112),Z4929,(R Z984 u81 81)⟩,⟨Z1360,(R u119 (R Z2834 u117 117) 119),(R (R Z7322 u34 34) u98 98),Z1360⟩⟩,⟨⟨Z290,(R Z1865 u98 98),Z3333,Z290⟩,⟨(R Z616 u80 80),Z2223,Z3868,(R Z616 u80 80)⟩,⟨Z1023,(R u112 Z2472 112),(R (R Z6831 u25 25) u89 89),Z1023⟩,⟨(R u96 Z1445 96),Z2958,(R (R Z7412 u25 25) u89 89),(R u96 Z1445 96)⟩⟩,⟨⟨(R Z322 u3 3),Z1977,Z3488,(R Z322 u3 3)⟩,⟨(R (R Z720 u74 74) u80 80),(R u112 Z2275 112),Z4109,(R (R Z720 u74 74) u80 80)⟩,⟨(R u85 Z1124 85),(R u113 Z2552 113),(R (R Z6936 u34 34) u98 98),(R u85 Z1124 85)⟩,⟨(R Z1515 u89 89),Z3044,(R (R Z7521 u25 25) u89 89),(R Z1515 u89 89)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u96 Z1556 96),Z3052,(R (R Z7530 u34 34) u98 98)⟩,⟨Z346,Z2014,Z3500,Z346⟩,⟨Z767,(R u112 Z2287 112),Z4221,Z767⟩,⟨Z1148,(R u113 Z2604 113),(R (R Z6989 u25 25) u89 89),Z1148⟩⟩,⟨⟨(R u65 Z129 65),(R u96 Z1643 96),Z3143,(R (R (R (R Z7696 u25 25) u34 34) u89 89) u98 98)⟩,⟨(R u65 Z443 65),(R u112 Z2073 112),Z3699,(R u65 Z443 65)⟩,⟨(R Z930 u81 81),Z2342,Z4460,(R Z930 u81 81)⟩,⟨(R u96 Z1236 96),Z2680,(R (R Z7125 u25 25) u89 89),(R u96 Z1236 96)⟩⟩,⟨⟨(R u1 Z195 1),Z1812,(R Z3260 u128 128),(R (R Z7746 u34 34) u98 98)⟩,⟨Z560,(R (R Z2187 u74 74) u98 98),Z3813,Z560⟩,⟨Z990,(R u48 Z2403 48),Z5120,Z990⟩,⟨Z1395,Z2840,(R (R Z7347 u25 25) u89 89),Z1395⟩⟩,⟨⟨(R Z298 u69 69),Z1897,Z3372,(R Z298 u69 69)⟩,⟨(R Z640 u9 9),Z2235,Z3985,(R Z640 u9 9)⟩,⟨Z1037,(R u112 Z2481 112),(R (R Z6841 u34 34) u98 98),Z1037⟩,⟨(R u96 Z1457 96),(R (R Z2971 u50 50) u57 57),(R (R Z7438 u25 25) u89 89),(R u96 Z1457 96)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),(R u96 Z1599 96),Z3086,(R (R Z7582 u25 25) u89 89)⟩,⟨(R Z350 u69 69),(R u119 Z2019 119),Z3506,(R Z350 u69 69)⟩,⟨(R Z773 u80 80),Z2314,Z4352,(R Z773 u80 80)⟩,⟨(R u119 Z1181 119),(R u119 (R u113 Z2614 113) 119),(R (R Z7058 u34 34) u98 98),(R u119 Z1181 119)⟩⟩,⟨⟨Z160,(R u96 Z1652 96),(R Z3155 u117 117),(R (R Z7703 u25 25) u89 89)⟩,⟨(R u10 (R (R Z481 u2 2) u9 9) 10),(R (R Z2107 u9 9) u57 57),Z3706,(R u10 (R (R Z481 u2 2) u9 9) 10)⟩,⟨(R Z934 u81 81),(R u48 Z2349 48),Z4496,(R Z934 u81 81)⟩,⟨(R u96 Z1247 96),(R u54 Z2743 54),(R (R Z7135 u34 34) u98 98),(R u96 Z1247 96)⟩⟩,⟨⟨(R u1 Z207 1),Z1818,Z3321,(R (R Z7753 u34 34) u98 98)⟩,⟨Z564,Z2203,Z3847,Z564⟩,⟨Z999,(R u112 Z2432 112),(R (R Z6738 u34 34) u98 98),Z999⟩,⟨(R Z1408 u89 89),(R u113 Z2921 113),(R (R Z7356 u34 34) u98 98),(R Z1408 u89 89)⟩⟩,⟨⟨Z309,(R (R Z1922 u69 69) u117 117),Z3386,Z309⟩,⟨(R Z665 u69 69),Z2239,Z4017,(R Z665 u69 69)⟩,⟨(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),(R u113 Z2508 113),Z6867,(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117)⟩,⟨Z1482,Z2996,(R (R Z7452 u34 34) u98 98),Z1482⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u96 Z1603 96),(R Z3101 u128 128),(R (R Z7595 u34 34) u98 98)⟩,⟨Z359,(R u48 Z2035 48),Z3644,Z359⟩,⟨(R u49 (R u1 Z846 1) 49),Z2330,Z4404,(R u49 (R u1 Z846 1) 49)⟩,⟨(R u85 Z1188 85),Z2628,(R (R Z7085 u34 34) u98 98),(R u85 Z1188 85)⟩⟩,⟨⟨(R (R Z164 u2 2) u3 3),(R u49 (R u1 Z1679 1) 49),(R (R Z3206 u118 118) u128 128),(R (R Z7712 u25 25) u89 89)⟩,⟨Z518,Z2122,Z3765,Z518⟩,⟨(R (R Z960 u3 3) u51 51),(R u112 Z2377 112),Z4664,(R (R Z960 u3 3) u51 51)⟩,⟨(R (R Z1356 u74 74) u89 89),(R u119 Z2823 119),Z7305,(R (R Z1356 u74 74) u89 89)⟩⟩,⟨⟨Z285,Z1853,Z3326,(R (R Z7768 u34 34) u98 98)⟩,⟨Z600,Z2217,Z3855,Z600⟩,⟨Z1018,(R u112 Z2436 112),(R (R Z6808 u34 34) u98 98),Z1018⟩,⟨Z1413,(R u113 Z2933 113),Z7381,Z1413⟩⟩,⟨⟨Z316,Z1959,Z3430,Z316⟩,⟨(R u10 Z676 10),(R u112 Z2269 112),Z4065,(R u10 Z676 10)⟩,⟨(R u54 Z1113 54),(R u113 Z2518 113),Z6893,(R u54 Z1113 54)⟩,⟨(R u85 Z1507 85),Z3009,(R (R Z7513 u25 25) u89 89),(R u85 Z1507 85)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u96 Z1607 96),Z3108,(R (R (R (R Z7690 u25 25) u34 34) u89 89) u98 98)⟩,⟨(R Z400 u80 80),(R u112 Z2065 112),Z3656,(R Z400 u80 80)⟩,⟨(R (R Z907 u2 2) u50 50),Z2338,Z4424,(R (R Z907 u2 2) u50 50)⟩,⟨(R u119 Z1193 119),Z2674,(R (R Z7119 u25 25) u89 89),(R u119 Z1193 119)⟩⟩,⟨⟨Z182,Z1765,Z3211,(R (R Z7722 u25 25) u89 89)⟩,⟨(R (R Z538 u3 3) u9 9),Z2135,Z3773,(R (R Z538 u3 3) u9 9)⟩,⟨(R Z985 u81 81),(R u112 Z2387 112),Z4930,(R Z985 u81 81)⟩,⟨Z1368,(R u119 (R Z2835 u117 117) 119),(R (R (R (R Z7343 u25 25) u34 34) u89 89) u98 98),Z1368⟩⟩,⟨⟨Z293,(R Z1867 u98 98),Z3339,Z293⟩,⟨(R (R Z617 u74 74) u80 80),Z2224,Z3869,(R (R Z617 u74 74) u80 80)⟩,⟨Z1027,(R u112 Z2473 112),(R (R Z6832 u25 25) u89 89),Z1027⟩,⟨(R u96 Z1446 96),Z2959,(R (R Z7413 u34 34) u98 98),(R u96 Z1446 96)⟩⟩,⟨⟨(R Z326 u3 3),Z1990,Z3489,(R Z326 u3 3)⟩,⟨(R (R Z723 u74 74) u80 80),(R u112 Z2279 112),Z4113,(R (R Z723 u74 74) u80 80)⟩,⟨(R u85 Z1126 85),(R u113 Z2557 113),(R (R (R (R Z6982 u25 25) u34 34) u89 89) u98 98),(R u85 Z1126 85)⟩,⟨(R u96 Z1546 96),Z3046,(R (R Z7523 u34 34) u98 98),(R u96 Z1546 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u96 Z1558 96),Z3054,(R (R (R (R Z7578 u25 25) u34 34) u89 89) u98 98)⟩,⟨(R Z347 u69 69),(R u119 Z2015 119),Z3501,(R Z347 u69 69)⟩,⟨Z768,Z2295,Z4241,Z768⟩,⟨(R u85 Z1175 85),(R u113 Z2605 113),(R (R Z6990 u25 25) u89 89),(R u85 Z1175 85)⟩⟩,⟨⟨(R u65 Z130 65),(R u96 Z1644 96),Z3144,(R (R Z7698 u25 25) u89 89)⟩,⟨(R u65 Z447 65),(R u112 Z2074 112),Z3701,(R u65 Z447 65)⟩,⟨(R Z931 u81 81),Z2344,Z4464,(R Z931 u81 81)⟩,⟨(R u96 Z1238 96),(R u54 (R u49 Z2686 49) 54),(R (R Z7126 u25 25) u89 89),(R u96 Z1238 96)⟩⟩,⟨⟨(R u1 Z199 1),Z1814,Z3317,(R (R Z7747 u34 34) u98 98)⟩,⟨Z561,(R (R Z2188 u74 74) u98 98),Z3823,Z561⟩,⟨Z991,(R u112 Z2428 112),Z5240,Z991⟩,⟨Z1403,(R u119 Z2872 119),(R (R Z7350 u25 25) u89 89),Z1403⟩⟩,⟨⟨Z302,Z1899,Z3375,Z302⟩,⟨(R Z644 u9 9),Z2236,Z3993,(R Z644 u9 9)⟩,⟨Z1040,(R (R u112 (R Z2487 u80 80) 112) u128 128),(R (R Z6845 u34 34) u98 98),Z1040⟩,⟨(R u96 Z1458 96),Z2993,(R (R Z7441 u25 25) u89 89),(R u96 Z1458 96)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u96 Z1600 96),Z3087,(R (R Z7585 u25 25) u89 89)⟩,⟨(R Z352 u69 69),(R u119 Z2022 119),Z3613,(R Z352 u69 69)⟩,⟨(R Z774 u80 80),Z2315,Z4369,(R Z774 u80 80)⟩,⟨(R u85 Z1185 85),(R u113 Z2615 113),Z7066,(R u85 Z1185 85)⟩⟩,⟨⟨Z161,(R (R u96 (R Z1658 u80 80) 96) u128 128),(R Z3156 u117 117),(R (R Z7704 u25 25) u89 89)⟩,⟨(R u10 (R (R Z483 u2 2) u9 9) 10),(R (R Z2108 u9 9) u57 57),Z3756,(R u10 (R (R Z483 u2 2) u9 9) 10)⟩,⟨Z936,(R u48 Z2361 48),Z4501,Z936⟩,⟨Z1307,(R u54 (R Z2756 u50 50) 54),(R (R Z7136 u34 34) u98 98),Z1307⟩⟩,⟨⟨(R u1 Z212 1),Z1828,Z3322,(R (R Z7756 u34 34) u98 98)⟩,⟨Z565,Z2204,Z3848,Z565⟩,⟨Z1005,(R u112 Z2433 112),(R (R Z6769 u34 34) u98 98),Z1005⟩,⟨(R Z1409 u89 89),(R u113 Z2924 113),(R (R Z7359 u34 34) u98 98),(R Z1409 u89 89)⟩⟩,⟨⟨Z310,(R (R Z1923 u69 69) u117 117),Z3412,Z310⟩,⟨(R Z666 u69 69),Z2241,Z4037,(R Z666 u69 69)⟩,⟨(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),(R u113 Z2509 113),Z6886,(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117)⟩,⟨(R u85 Z1500 85),Z2997,Z7472,(R u85 Z1500 85)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R u96 Z1604 96),(R Z3103 u128 128),(R (R Z7596 u34 34) u98 98)⟩,⟨Z360,(R u112 Z2058 112),Z3647,Z360⟩,⟨Z883,Z2332,Z4409,Z883⟩,⟨(R u119 (R u85 Z1189 85) 119),(R (R Z2652 u50 50) u51 51),(R (R Z7096 u25 25) u89 89),(R u119 (R u85 Z1189 85) 119)⟩⟩,⟨⟨(R (R Z165 u2 2) u3 3),(R u113 (R u65 Z1701 65) 113),(R Z3207 u128 128),(R (R Z7715 u25 25) u89 89)⟩,⟨Z519,Z2131,Z3767,Z519⟩,⟨(R (R Z962 u3 3) u51 51),(R u112 Z2378 112),Z4744,(R (R Z962 u3 3) u51 51)⟩,⟨(R (R Z1357 u74 74) u89 89),(R u119 Z2830 119),(R (R Z7309 u25 25) u89 89),(R (R Z1357 u74 74) u89 89)⟩⟩,⟨⟨Z287,Z1863,Z3327,Z7795⟩,⟨Z611,Z2218,Z3860,Z611⟩,⟨Z1019,(R u112 Z2437 112),(R (R (R (R Z6829 u25 25) u34 34) u89 89) u98 98),Z1019⟩,⟨(R u96 Z1440 96),(R u113 Z2936 113),(R (R Z7400 u25 25) u89 89),(R u96 Z1440 96)⟩⟩,⟨⟨Z320,(R (R Z1971 u98 98) u118 118),Z3445,Z320⟩,⟨Z705,(R u112 Z2273 112),Z4069,Z705⟩,⟨(R u54 Z1114 54),(R (R u113 (R Z2521 u81 81) 113) u117 117),(R (R Z6921 u25 25) u89 89),(R u54 Z1114 54)⟩,⟨Z1508,(R (R Z3023 u51 51) u57 57),(R (R Z7516 u25 25) u89 89),Z1508⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u96 Z1608 96),(R Z3126 u57 57),(R (R (R (R Z7691 u25 25) u34 34) u89 89) u98 98)⟩,⟨(R Z403 u80 80),(R u112 Z2067 112),Z3665,(R Z403 u80 80)⟩,⟨(R (R Z908 u2 2) u50 50),Z2339,Z4444,(R (R Z908 u2 2) u50 50)⟩,⟨(R u96 Z1229 96),Z2676,(R (R Z7120 u25 25) u89 89),(R u96 Z1229 96)⟩⟩,⟨⟨Z188,(R (R Z1788 u3 3) u51 51),(R u119 Z3248 119),(R (R Z7733 u34 34) u98 98)⟩,⟨Z551,(R u10 Z2146 10),Z3774,Z551⟩,⟨(R Z986 u81 81),(R u112 Z2388 112),Z4984,(R Z986 u81 81)⟩,⟨Z1377,(R u119 (R Z2836 u117 117) 119),(R (R Z7344 u25 25) u89 89),Z1377⟩⟩,⟨⟨(R Z294 u69 69),(R Z1868 u98 98),Z3351,(R Z294 u69 69)⟩,⟨Z618,Z2225,Z3870,Z618⟩,⟨Z1029,(R u112 Z2474 112),(R (R Z6833 u25 25) u89 89),Z1029⟩,⟨(R u96 Z1450 96),Z2965,(R (R (R (R Z7434 u25 25) u34 34) u89 89) u98 98),(R u96 Z1450 96)⟩⟩,⟨⟨Z332,Z2004,Z3491,Z332⟩,⟨Z735,(R u112 Z2280 112),Z4197,Z735⟩,⟨(R u85 Z1127 85),(R (R Z2574 u98 98) u118 118),(R (R Z6983 u25 25) u89 89),(R u85 Z1127 85)⟩,⟨(R u96 Z1547 96),Z3047,(R (R Z7524 u34 34) u98 98),(R u96 Z1547 96)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p12786 ok12786)
