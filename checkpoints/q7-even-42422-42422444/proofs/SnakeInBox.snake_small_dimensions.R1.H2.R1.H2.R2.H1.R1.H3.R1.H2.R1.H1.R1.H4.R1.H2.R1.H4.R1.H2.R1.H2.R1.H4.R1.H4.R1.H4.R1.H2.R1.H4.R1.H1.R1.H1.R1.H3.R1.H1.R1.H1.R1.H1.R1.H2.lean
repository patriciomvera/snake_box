import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1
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
private def s20435 : Store4 := (node (node (node (node (node (node (lf 1335443) (lf 90169349013516) (lf 1335443) (lf 1335443)) (node (lf 135252682399910) (lf 945846088949710884) (lf 135252682399910) (lf 135252682399910)) (lf 136355549610152) (lf 774708756306296856)) (node (node (lf 97316511015049) (lf 9076870019049658892302) (lf 97316511015049) (lf 97316511015049)) (node (lf 17114325175) (lf 135253218738246) (lf 17114325175) (lf 17114325175)) (lf 1144050661371592886) (lf 963864889196724268)) (node (node (lf 105014032031887) (lf 90163309215766) (lf 105014032031887) (lf 105014032031887)) (lf 1695823) (lf 3391755) (lf 1144030864524427348)) (node (node (lf 131403519221903) (lf 747682203894595610) (lf 131403519221903) (lf 131403519221903)) (lf 135254360342726) (lf 3195219) (lf 8781289765007005958152))) (node (node (node (lf 109961364504713) (lf 9224263826554996965388) (lf 109961364504713) (lf 109961364504713)) (node (lf 16711622837) (lf 135251071254566) (lf 16711622837) (lf 16711622837)) (lf 140203907735787) (lf 1144021517937393688)) (node (node (lf 47830836387863) (lf 909817289648668692) (lf 47830836387863) (lf 47830836387863)) (node (lf 1663171) (lf 16778215532) (lf 1663171) (lf 1663171)) (lf 1702428837122097210) (lf 1144009973803499566)) (node (node (lf 99517413531813) (lf 1098969576328445974) (lf 99517413531813) (lf 99517413531813)) (lf 13893165199) (lf 3424537) (lf 6420178589958019465240)) (node (node (lf 3288670225) (lf 134150754304026) (lf 3288670225) (lf 3288670225)) (lf 14698569931) (lf 3285391) (lf 1107960283042856968))) (node (node (node (lf 42334217707533) (lf 7453223274187839537166) (lf 42334217707533) (lf 42334217707533)) (node (lf 8389107771) (lf 945847188461338662) (lf 8389107771) (lf 8389107771)) (lf 16846348531) (lf 810737553727979550)) (node (node (lf 1269787) (lf 14093533204) (lf 1269787) (lf 1269787)) (node (lf 113263121064130) (lf 111057922768946) (lf 113263121064130) (lf 113263121064130)) (lf 16980590780) (lf 954863187500105782)) (node (node (lf 26940786663433) (lf 115454224252950) (lf 26940786663433) (lf 26940786663433)) (lf 133604958691475) (lf 3326247) (lf 8043618185729653817398)) (node (node (lf 168229171806259) (lf 7305658340891777351716) (lf 168229171806259) (lf 168229171806259)) (lf 8389369885) (lf 3539321) (lf 9076545756577952743432))) (node (node (node (lf 5301854223) (lf 135249460641806) (lf 5301854223) (lf 5301854223)) (node (lf 1564735) (lf 16375513138) (lf 1564735) (lf 1564735)) (lf 1117027414004367540) (lf 783718705078321192)) (node (node (lf 981886983818403986) (lf 111057922768916) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 6107553867) (lf 1107994367904022598) (lf 6107553867) (lf 6107553867)) (lf 17114718399) (lf 963880282359513160)) (node (node (lf 11879653513) (lf 1071972167417741334) (lf 11879653513) (lf 11879653513)) (lf 134154714497220) (lf 3506497) (lf 14093533217)) (node (node (lf 1499191) (lf 945846087204618276) (lf 1499191) (lf 1499191)) (lf 1990819) (lf 756694357259911184) (lf 7453376393276635529224)))) (node (node (node (node (lf 22541666230281) (lf 9076545758776975998988) (lf 22541666230281) (lf 22541666230281)) (node (lf 3825655833) (lf 1098968476817391652) (lf 3825655833) (lf 3825655833)) (lf 137454927306954) (lf 837759151089598488)) (node (node (lf 96766755176584) (lf 107756703105044) (lf 96766755176584) (lf 96766755176584)) (node (lf 516145) (lf 130855440597066) (lf 516145) (lf 516145)) (lf 113643749955258445950812216) (lf 810743601377476654)) (node (node (lf 104464276209806) (lf 945846087204503574) (lf 104464276209806) (lf 104464276209806)) (lf 61028197556295) (lf 3490065) (lf 1135024764781297750)) (node (node (lf 131404458745999) (lf 747682207786909722) (lf 131404458745999) (lf 131404458745999)) (lf 8120901717) (lf 3391829) (lf 9126969352))) (node (node (node (lf 122893) (lf 78068681179150) (lf 122893) (lf 122893)) (node (lf 1531963) (lf 1071947978161668134) (lf 1531963) (lf 1531963)) (lf 1144046262788374734) (lf 819744752848519196)) (node (node (lf 1252047977422454807) (lf 11140382740) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 1459212463857270853) (lf 137455329034356) (lf 1459212463857270853) (lf 1459212463857270853)) (lf 139105067032763) (lf 927840490224205876)) (node (node (lf 1368103) (lf 13153894422) (lf 1368103) (lf 1368103)) (lf 5436465229) (lf 3359007) (lf 6715425574329711493144)) (node (node (lf 11879702697) (lf 1107970178647736346) (lf 11879702697) (lf 11879702697)) (lf 14698504347) (lf 3482023) (lf 90169080578056))) (node (node (node (lf 112711552868493) (lf 7305658328797149446158) (lf 112711552868493) (lf 112711552868493)) (node (lf 4094009373) (lf 1098969576329019430) (lf 4094009373) (lf 4094009373)) (lf 68727597867093) (lf 900809546275553310)) (node (node (lf 50031738724379) (lf 16509747220) (lf 50031738724379) (lf 50031738724379)) (node (lf 40136939708425) (lf 134148204101682) (lf 40136939708425) (lf 40136939708425)) (lf 14093889002893577470014) (lf 1116992774085738550)) (node (node (lf 10920724719606218145800) (lf 135247849472022) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 8929188018558074372242) (lf 3195187) (lf 9395511308)) (node (node (lf 29140480991253) (lf 9076545771971115532324) (lf 29140480991253) (lf 29140480991253)) (lf 1794207) (lf 3342715) (lf 111059801817096))) (node (node (node (lf 113810124972175) (lf 909805195020877838) (lf 113810124972175) (lf 113810124972175)) (node (lf 8523341883) (lf 111063828348996) (lf 8523341883) (lf 8523341883)) (lf 69827109511223) (lf 900812295390167080)) (node (node (lf 85837127663781805736280084) (lf 1099009158747635732) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 129207314800843) (lf 9076870052035007725642) (lf 129207314800843) (lf 129207314800843)) (lf 1056889) (lf 1080976071694614604)) (node (node (lf 59926403915789) (lf 134148204101654) (lf 59926403915789) (lf 59926403915789)) (lf 16376307908) (lf 3162439) (lf 107756703334433)) (node (node (lf 65424633258023) (lf 9076680879959936892964) (lf 65424633258023) (lf 65424633258023)) (lf 892965) (lf 819744752043212816) (lf 1098953083654602760)))) (node (node (node (node (lf 1188972293469110281) (lf 108861046964236) (lf 1188972293469110281) (lf 1188972293469110281)) (node (lf 3825541145) (lf 9224480012531250675748) (lf 3825541145) (lf 3825541145)) (lf 68726792233005) (lf 927831143637172248)) (node (node (lf 46731190542357) (lf 134148203397140) (lf 46731190542357) (lf 46731190542357)) (node (lf 1564857) (lf 14093746258) (lf 1564857) (lf 1564857)) (lf 16712130745) (lf 918829992434565166)) (node (node (lf 270353) (lf 1107975676205760534) (lf 270353) (lf 270353)) (lf 12322920481182758551566) (lf 3326229) (lf 1144034163059310682)) (node (node (lf 1071961176664227982) (lf 9224119719063502241818) (lf 1071961176664227982) (lf 1071961176664227982)) (lf 1794139) (lf 3375457) (lf 747672307484508168))) (node (node (node (lf 614415) (lf 78068681195534) (lf 614415) (lf 614415)) (node (lf 104466222637210) (lf 9002893904764476096550) (lf 104466222637210) (lf 104466222637210)) (lf 1144045712696787118) (lf 927831143905607708)) (node (node (lf 13745439023113) (lf 945847186716147732) (lf 13745439023113) (lf 13745439023113)) (node (lf 116561924366530) (lf 1098986069003108402) (lf 116561924366530) (lf 116561924366530)) (lf 9298289549712696230074) (lf 1080962877555081268)) (node (node (lf 161631833489447) (lf 884758) (lf 161631833489447) (lf 161631833489447)) (lf 5436416017) (lf 3490079) (lf 6863008536317934354460)) (node (node (lf 11879686289) (lf 9224263834251578359834) (lf 11879686289) (lf 11879686289)) (lf 138003407790235) (lf 3252619) (lf 91268592222216))) (node (node (node (lf 112161729937549) (lf 9529868302) (lf 112161729937549) (lf 112161729937549)) (node (lf 12685107357) (lf 9076897053841562697766) (lf 12685107357) (lf 12685107357)) (lf 68727329169461) (lf 954852741804097566)) (node (node (lf 6107389979) (lf 111055640870932) (lf 6107389979) (lf 6107389979)) (node (lf 12101460473106039078920) (lf 1108019656671526962) (lf 12101460473106039078920) (lf 12101460473106039078920)) (lf 17114816759) (lf 927843788759089210)) (node (node (lf 11342766245) (lf 1098986069003108374) (lf 11342766245) (lf 11342766245)) (lf 64327135158341) (lf 3391797) (lf 10335035418)) (node (node (lf 93091568025198314593222676) (lf 111061680865316) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (lf 2089167) (lf 3383707) (lf 134149546344456))) (node (node (node (lf 113260302041231) (lf 9076680867865308987406) (lf 113260302041231) (lf 113260302041231)) (node (lf 8523341871) (lf 134153572876356) (lf 8523341871) (lf 8523341871)) (lf 1684412239320891446) (lf 1080956280485314600)) (node (node (lf 12617752730) (lf 10334978070) (lf 12617752730) (lf 12617752730)) (lf 1053962173398212802) (lf 3350935) (lf 963883580894396494)) (node (node (lf 103365905588388) (lf 1126035154961088534) (lf 103365905588388) (lf 103365905588388)) (lf 47834326425623) (lf 3342663) (lf 5682236760618164142088)) (node (node (lf 93696104730989123407855654) (lf 9002902910864219226148) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 16712081609) (lf 927831143100301328) (lf 639588116256112652)))) (node (node (node (node (lf 110511187435657) (lf 130851279847436) (lf 110511187435657) (lf 110511187435657)) (node (lf 12416639129) (lf 111061815083046) (lf 12416639129) (lf 12416639129)) (lf 69826572574767) (lf 1080953530968047640)) (node (node (lf 1243039678521868309) (lf 1071941381091704852) (lf 1243039678521868309) (lf 1243039678521868309)) (node (lf 1515697) (lf 137453047332946) (lf 1515697) (lf 1515697)) (lf 69827377979483) (lf 981880387217866798)) (node (node (lf 29140078370853) (lf 891803990382395414) (lf 29140078370853) (lf 29140078370853)) (lf 16040714443) (lf 3293463) (lf 5829855753602429288464)) (node (node (lf 7583703087) (lf 111061009776666) (lf 7583703087) (lf 7583703087)) (lf 50033349713947) (lf 3514795) (lf 891787497707847688))) (node (node (node (lf 1946296333) (lf 84671925010446) (lf 1946296333) (lf 1946296333)) (node (lf 1548349) (lf 9076689888258703278118) (lf 1548349) (lf 1548349)) (lf 16175186096) (lf 1134996726765027356)) (node (node (lf 12349284488) (lf 409620) (lf 12349284488) (lf 12349284488)) (node (lf 179225630408775) (lf 1071965570347876402) (lf 179225630408775) (lf 179225630408775)) (lf 114852675792889672658288700) (lf 900819991971561526)) (node (node (lf 100066833784994) (lf 16778215446) (lf 100066833784994) (lf 100066833784994)) (lf 185823237144659) (lf 3211559) (lf 6863008537417445982238)) (node (node (lf 16174686353) (lf 945840591391571994) (lf 16174686353) (lf 16174686353)) (lf 8389369947) (lf 3408249) (lf 7748380183268449107976))) (node (node (node (lf 25840603766799) (lf 115458251046926) (lf 25840603766799) (lf 25840603766799)) (node (lf 16980091061) (lf 13556596786) (lf 16980091061) (lf 16980091061)) (lf 136905641074869) (lf 1080953531370700830)) (node (node (lf 120409073901723) (lf 1071964470836232212) (lf 120409073901723) (lf 120409073901723)) (node (lf 110514207752328) (lf 7748542346939895201862) (lf 110514207752328) (lf 110514207752328)) (lf 17114816703) (lf 1116994973108994106)) (node (node (lf 11879653541) (lf 945866977925742614) (lf 11879653541) (lf 11879653541)) (lf 64327672045589) (lf 3375425) (lf 409633)) (node (node (lf 1098981675520925860) (lf 134151425392676) (lf 1098981675520925860) (lf 1098981675520925860)) (lf 1056861) (lf 3539327) (lf 1107960283043086344))) (node (node (node (lf 82209907429036952849072140) (lf 9076707889463073259534) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 12819325087) (lf 115462009143366) (lf 12819325087) (lf 12819325087)) (lf 136905775308983) (lf 819749701120606252)) (node (node (lf 17044242358287) (lf 84669643309078) (lf 17044242358287) (lf 17044242358287)) (lf 13758972100) (lf 3178761) (lf 1144027565989544014)) (node (node (lf 1433647) (lf 7748371185964799000602) (lf 1433647) (lf 1433647)) (lf 14430134471) (lf 3408207) (lf 639585917232857096)) (node (node (lf 104465954168998) (lf 909817291930681380) (lf 104465954168998) (lf 104465954168998)) (lf 16644964552) (lf 1144003925214478352) (lf 9395421196))))) (node (node (node (node (node (lf 1597587) (lf 738667311950757900) (lf 1597587) (lf 1597587)) (node (lf 1515577) (lf 9002956954059747770404) (lf 1515577) (lf 1515577)) (lf 16846282987) (lf 783715955561054232)) (node (node (lf 97316510998665) (lf 91262015422484) (lf 97316510998665) (lf 97316510998665)) (node (lf 12819226783) (lf 137452242026566) (lf 12819226783) (lf 12819226783)) (lf 1144050111280234678) (lf 1080958479508570156)) (node (node (lf 10671579279) (lf 882795691481792534) (lf 10671579279) (lf 10671579279)) (lf 44535523139655) (lf 3408145) (lf 981902377450422358)) (node (node (lf 105015105872015) (lf 7305658335394219212826) (lf 105015105872015) (lf 105015105872015)) (lf 5973401685) (lf 3227987) (lf 9002650693891923230728))) (node (node (node (lf 109962438246537) (lf 9076707888363561631756) (lf 109962438246537) (lf 109962438246537)) (node (lf 12416524441) (lf 137450094542886) (lf 12416524441) (lf 12416524441)) (lf 132507192090799) (lf 756694358065217564)) (node (node (lf 47832447000599) (lf 945846087204503572) (lf 47832447000599) (lf 47832447000599)) (node (lf 1728707) (lf 135255903092846) (lf 1728707) (lf 1728707)) (lf 1702429936633724986) (lf 819754099167117364)) (node (node (lf 94569275629730) (lf 1107976775717404694) (lf 94569275629730) (lf 94569275629730)) (lf 131405532684431) (lf 3375389) (lf 6641539518842936737816)) (node (node (lf 7583703081) (lf 135250265948186) (lf 7583703081) (lf 7583703081)) (lf 16846119123) (lf 3375473) (lf 6125012661583527231496))) (node (node (node (lf 42334217805837) (lf 8781388847497343172622) (lf 42334217805837) (lf 42334217805837)) (node (lf 4094074925) (lf 9002956955159259398182) (lf 4094074925) (lf 4094074925)) (lf 16577880275) (lf 819744752982736926)) (node (node (lf 2080612379) (lf 884756) (lf 2080612379) (lf 2080612379)) (node (lf 117661167575234) (lf 1071967769371164722) (lf 117661167575234) (lf 117661167575234)) (lf 16980541628) (lf 963870386754863158)) (node (node (lf 31338833174537) (lf 7248166934) (lf 31338833174537) (lf 31338833174537)) (lf 133605361344659) (lf 3424553) (lf 9297996782744185028662)) (node (node (lf 1482805) (lf 7453232293481722200100) (lf 1482805) (lf 1482805)) (lf 1794263) (lf 3187075) (lf 9127215112))) (node (node (node (lf 5301985295) (lf 137448483930126) (lf 5301985295) (lf 5301985295)) (node (lf 4228341815) (lf 16509747250) (lf 4228341815) (lf 4228341815)) (lf 1135041812513849524) (lf 810740302842593320)) (node (node (lf 981886983952621714) (lf 115455969345556) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 1486237360290627659) (lf 1126008766681940038) (lf 1486237360290627659) (lf 1486237360290627659)) (lf 1148555360443678910) (lf 1135017068199903304)) (node (node (lf 12416524425) (lf 1098993765584617494) (lf 12416524425) (lf 12416524425)) (lf 14295908548) (lf 3522881) (lf 884769)) (node (node (lf 31339772796967) (lf 1125990074983792676) (lf 31339772796967) (lf 31339772796967)) (lf 133056612024482) (lf 774708755769425936) (lf 891787500258377736)))) (node (node (node (node (lf 40133852274697) (lf 9224119711366920847372) (lf 40133852274697) (lf 40133852274697)) (node (lf 3825639465) (lf 1107975676206350372) (lf 3825639465) (lf 3825639465)) (lf 68727060930637) (lf 878304192119652376)) (node (node (lf 14161240211) (lf 115454224023572) (lf 14161240211) (lf 14161240211)) (node (lf 1056831) (lf 134153975529546) (lf 1056831) (lf 1056831)) (lf 13872528070710259286072) (lf 819750800632234030)) (node (node (lf 270367) (lf 90167201529878) (lf 270367) (lf 270367)) (lf 43435743043599) (lf 3178773) (lf 1144031964036055126)) (node (node (lf 855780697969049742) (lf 8781397861293667696666) (lf 855780697969049742) (lf 855780697969049742)) (lf 5973385241) (lf 3424599) (lf 74770146295816))) (node (node (node (lf 221197) (lf 1071934784021889038) (lf 221197) (lf 221197)) (node (lf 67623924949019) (lf 1098969576328544294) (lf 67623924949019) (lf 67623924949019)) (lf 1144046262788374702) (lf 837759151358033948)) (node (node (lf 1252047979033067543) (lf 882796790993436692) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 117111747322053) (lf 137455463252086) (lf 117111747322053) (lf 117111747322053)) (lf 140204578660539) (lf 954862087988478004)) (node (node (lf 30239724216359) (lf 13288128534) (lf 30239724216359) (lf 30239724216359)) (lf 5436465225) (lf 3408159) (lf 7822230218754297856024)) (node (node (lf 11879702673) (lf 7748515301152875118618) (lf 11879702673) (lf 11879702673)) (lf 138003407855819) (lf 3506545) (lf 738665109035188232))) (node (node (node (lf 112711552966797) (lf 7453232281387094294542) (lf 112711552966797) (lf 112711552966797)) (node (lf 8389107741) (lf 1107976775717978150) (lf 8389107741) (lf 8389107741)) (lf 68727597867061) (lf 900827138461597726)) (node (node (lf 3959676955) (lf 16778215444) (lf 3959676955) (lf 3959676955)) (node (lf 44535120453641) (lf 137447141638194) (lf 44535120453641) (lf 44535120453641)) (lf 14093889002893577404478) (lf 1135007172595253302)) (node (node (lf 10920724719606218129416) (lf 891820483057057814) (lf 10920724719606218129416) (lf 10920724719606218129416)) (lf 8929206032956583854226) (lf 3277107) (lf 90168610816020)) (node (node (lf 64324987412517) (lf 11006263332) (lf 64324987412517) (lf 64324987412517)) (lf 1761487) (lf 3391869) (lf 115457848393736))) (node (node (node (lf 113811198713999) (lf 1071934784022134798) (lf 113811198713999) (lf 113811198713999)) (node (lf 4228309023) (lf 115461874925636) (lf 4228309023) (lf 4228309023)) (lf 66528440148023) (lf 927833893154439208)) (node (node (lf 85837127663781805736280076) (lf 1108016358136594452) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 981897982156300482) (lf 1099009158747635820) (lf 981897982156300482) (lf 981897982156300482)) (lf 1056881) (lf 1135019267223158860)) (node (node (lf 97318390243469) (lf 135247849947158) (lf 97318390243469) (lf 97318390243469)) (lf 1761367) (lf 3211591) (lf 107760797122610)) (node (node (lf 65424633258007) (lf 7453376408669798318116) (lf 65424633258007) (lf 65424633258007)) (lf 958533) (lf 837759150552727568) (lf 6051171644292049518604)))) (node (node (node (node (lf 1188989885655154697) (lf 111060070252556) (lf 1188989885655154697) (lf 1188989885655154697)) (node (lf 8120639513) (lf 11140481062) (lf 8120639513) (lf 8120639513)) (lf 13429788193594314162220) (lf 954852741401444376)) (node (node (lf 46732801155093) (lf 135247849242644) (lf 46732801155093) (lf 46732801155093)) (node (lf 1564849) (lf 130855977467986) (lf 1564849) (lf 1564849)) (lf 16712114361) (lf 927837191689322542)) (node (node (lf 1351843) (lf 11140382742) (lf 1351843) (lf 1351843)) (lf 13893198023) (lf 3162391) (lf 1135039058432458864)) (node (node (lf 1450033) (lf 10335174682) (lf 1450033) (lf 1450033)) (lf 67626206978123) (lf 3408225) (lf 9126985736))) (node (node (node (lf 614427) (lf 1071934784021905422) (lf 614427) (lf 614427)) (node (lf 137451705696443) (lf 9076680881059448520742) (lf 137451705696443) (lf 137451705696443)) (lf 1974385) (lf 954852741669879836)) (node (node (lf 84628054252200188107210772) (lf 91266713174036) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 1630279) (lf 1107993268392067122) (lf 1630279) (lf 1630279)) (lf 9372076526007534436538) (lf 1135006073083625524)) (node (node (lf 161631833538599) (lf 15972810774) (lf 161631833538599) (lf 161631833538599)) (lf 7583965201) (lf 3522847) (lf 7896026204447548293148)) (node (node (lf 16174686381) (lf 909811794372542490) (lf 16174686381) (lf 16174686381)) (lf 1126020317460381850) (lf 3277175) (lf 747672308289945608))) (node (node (node (lf 112161730035853) (lf 107761669537806) (lf 112161730035853) (lf 112161730035853)) (node (lf 16980091067) (lf 9224480013630762303526) (lf 16980091067) (lf 16980091067)) (lf 7852433461) (lf 954870333990141982)) (node (node (lf 87421711769747) (lf 130849266090004) (lf 87421711769747) (lf 87421711769747)) (node (lf 13490512069) (lf 1126035154961088562) (lf 13490512069) (lf 13490512069)) (lf 140204578889919) (lf 963872585778118714)) (node (node (lf 11879653543) (lf 108858899480598) (lf 11879653543) (lf 11879653543)) (lf 46734814781461) (lf 3359031) (lf 11006148641)) (node (node (lf 134702591025317) (lf 115459727441956) (lf 134702591025317) (lf 134702591025317)) (lf 1695903) (lf 3441023) (lf 135249057988616))) (node (node (node (lf 113261375783055) (lf 7748524301755060109326) (lf 113261375783055) (lf 113261375783055)) (node (lf 8523341855) (lf 135253084520516) (lf 8523341855) (lf 8523341855)) (lf 1684415537855774774) (lf 1116985077504344104)) (node (node (lf 103364630364300) (lf 84665750994966) (lf 103364630364300) (lf 103364630364300)) (lf 1679437) (lf 3449251) (lf 981897979403911246)) (node (node (lf 96768634421388) (lf 90170288537626) (lf 96768634421388) (lf 96768634421388)) (lf 65426781003799) (lf 3375433) (lf 6051171642093026263048)) (node (node (lf 93696104730989123407757334) (lf 9076689887159191650340) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 16712081577) (lf 963859940119330832) (lf 738667307118788620)))) (node (node (node (node (lf 110512261177481) (lf 134149814779916) (lf 110512261177481) (lf 110512261177481)) (node (lf 16711622839) (lf 115459861659686) (lf 16711622839) (lf 16711622839)) (lf 62129856700463) (lf 1116982327987077144)) (node (node (lf 1243039680132481045) (lf 11006148628) (lf 1243039680132481045) (lf 1243039680132481045)) (node (lf 104466222612656) (lf 15972810860) (lf 104466222612656) (lf 104466222612656)) (lf 69827377979451) (lf 1080959579020197934)) (node (node (lf 3557105701) (lf 945847186716147734) (lf 3557105701) (lf 3557105701)) (lf 13893197967) (lf 3326231) (lf 6420151563962208682000)) (node (node (lf 3288703017) (lf 115459056353306) (lf 3288703017) (lf 3288703017)) (lf 67626072694811) (lf 3539297) (lf 74774038626312))) (node (node (node (lf 3020136461) (lf 6125057700878335901710) (lf 3020136461) (lf 3020136461)) (node (lf 4094124085) (lf 7748542329347709157414) (lf 4094124085) (lf 4094124085)) (lf 16577896691) (lf 756694358199435294)) (node (node (lf 1253512) (lf 13153894420) (lf 1253512) (lf 1253512)) (node (lf 179226167279687) (lf 1098987168514752562) (lf 179226167279687) (lf 179226167279687)) (lf 139105067245757) (lf 918834390481076278)) (node (node (lf 100067236438178) (lf 107756703334422) (lf 100067236438178) (lf 100067236438178)) (lf 185823505580115) (lf 3227943) (lf 6862999537914772619308)) (node (node (lf 32439284441139) (lf 9002956948562189631514) (lf 32439284441139) (lf 32439284441139)) (lf 6241869853) (lf 3424633) (lf 747672312182259720))) (node (node (node (lf 43432789811215) (lf 9530343438) (lf 43432789811215) (lf 43432789811215)) (node (lf 12684992669) (lf 14093533234) (lf 12684992669) (lf 12684992669)) (lf 139104664330421) (lf 1116982328389730334)) (node (node (lf 837756402579759250) (lf 909835981346619412) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 1663051) (lf 9224281872839343685702) (lf 1663051) (lf 1663051)) (lf 17114783983) (lf 1135009371618508858)) (node (node (lf 101716168319113) (lf 1098989367538040854) (lf 101716168319113) (lf 101716168319113)) (lf 64327135043605) (lf 3408193) (lf 13153894433)) (node (node (lf 134153036562613) (lf 135250937036836) (lf 134153036562613) (lf 134153036562613)) (lf 12987084339227268874272) (lf 734170311808974864) (lf 7305793433487435923464))) (node (node (node (lf 82209907429036952849072136) (lf 9076743918260092289038) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 17114325179) (lf 13288439878) (lf 17114325179) (lf 17114325179)) (lf 1144050661371822294) (lf 900814494413422636)) (node (node (lf 10551816850933027127318) (lf 1107970178647539734) (lf 10551816850933027127318) (lf 10551816850933027127318)) (lf 112713499443340) (lf 3211529) (lf 963886879429279828)) (node (node (lf 61026184060967) (lf 9002749782979330211866) (lf 61026184060967) (lf 61026184060967)) (lf 16577650899) (lf 3457359) (lf 7305550239107557474312)) (node (node (lf 1107989974287311014) (lf 8781559996377811468324) (lf 1107989974287311014) (lf 1107989974287311014)) (lf 16644964520) (lf 734172511369134104) (lf 76973061881868))))) (node (node (node (node (node (lf 13020446866) (lf 91268860657676) (lf 13020446866) (lf 13020446866)) (node (lf 3825655861) (lf 9224317882944665042980) (lf 3825655861) (lf 3825655861)) (lf 16040943819) (lf 810737553325326360)) (node (node (lf 96766755192972) (lf 180244) (lf 96766755192972) (lf 96766755192972)) (node (lf 17114325167) (lf 115462277578826) (lf 17114325167) (lf 17114325167)) (lf 2039929) (lf 1135001675037114412)) (node (node (lf 12819095707) (lf 891802890870751254) (lf 12819095707) (lf 12819095707)) (lf 61028331806795) (lf 3440913) (lf 1080981569252753494)) (node (node (lf 131404458746023) (lf 7453232287984164061210) (lf 131404458746023) (lf 131404458746023)) (lf 5973401625) (lf 3293523) (lf 9224011622776840503304))) (node (node (node (lf 109962438312073) (lf 747675606019375118) (lf 109962438312073) (lf 109962438312073)) (node (lf 16711622825) (lf 891803990382493734) (lf 16711622825) (lf 16711622825)) (lf 140203907735727) (lf 774708756574732316)) (node (node (lf 47832447049751) (lf 90167201529876) (lf 47832447049751) (lf 47832447049751)) (node (lf 1613893) (lf 137454926381166) (lf 1613893) (lf 1613893)) (lf 140204713140443) (lf 837768497676632116)) (node (node (lf 98967322140834) (lf 1125991174495322134) (lf 98967322140834) (lf 98967322140834)) (lf 16040714383) (lf 3391773) (lf 7600770210677578252312)) (node (node (lf 7583703057) (lf 137449289236506) (lf 7583703057) (lf 7583703057)) (lf 14698569883) (lf 3441009) (lf 84671522357256))) (node (node (node (lf 95118293082253) (lf 91268994875406) (lf 95118293082253) (lf 95118293082253)) (node (lf 4094074909) (lf 9076743931454231822374) (lf 4094074909) (lf 4094074909)) (lf 16846315731) (lf 837759151492251678)) (node (node (lf 32437673631771) (lf 15972810772) (lf 32437673631771) (lf 32437673631771)) (node (lf 117661570228418) (lf 115455969345586) (lf 117661570228418) (lf 117661570228418)) (lf 2089087) (lf 981884785264377910)) (node (node (lf 26940786647049) (lf 130849266090006) (lf 26940786647049) (lf 26940786647049)) (lf 8929206034056162730178) (lf 3522857) (lf 9371783759039157452854)) (node (node (lf 33538661834773) (lf 7748380198661611896868) (lf 33538661834773) (lf 33538661834773)) (lf 1794255) (lf 3219847) (lf 107761266884616))) (node (node (node (lf 43433863667727) (lf 882783596854001678) (lf 43433863667727) (lf 43433863667727)) (node (lf 4228341807) (lf 16778215474) (lf 4228341807) (lf 4228341807)) (lf 2023543) (lf 819747502097350696)) (node (node (lf 1286173) (lf 1071972167417741332) (lf 1286173) (lf 1286173)) (node (lf 129206509478091) (lf 9076870049835984470086) (lf 129206509478091) (lf 129206509478091)) (lf 1056895) (lf 1144024267454660680)) (node (node (lf 6789194545579406164104) (lf 1108000964973576214) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 16376307922) (lf 3547567) (lf 16375513121)) (node (node (lf 31339772698647) (lf 7748515306650433257508) (lf 31339772698647) (lf 31339772698647)) (lf 958573) (lf 783715955024183312) (lf 9224263824355973709832)))) (node (node (node (node (lf 40134926016521) (lf 9395650572) (lf 40134926016521) (lf 40134926016521)) (node (lf 3825639449) (lf 9003083054849314373668) (lf 3825639449) (lf 3825639449)) (lf 68727060930605) (lf 900809545872900120)) (node (node (lf 14094123155) (lf 7247937556) (lf 14094123155) (lf 14094123155)) (node (lf 96718788214909369626001440) (lf 135253487173706) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (lf 13872528070710125068344) (lf 837765199141748782)) (node (node (lf 270365) (lf 1071946878649925654) (lf 270365) (lf 270365)) (lf 61028197556239) (lf 3195157) (lf 1080983768276009050)) (node (node (lf 1071961176731410598) (lf 9002758790178584969242) (lf 1071961176731410598) (lf 1071961176731410598)) (lf 5973286937) (lf 3391835) (lf 1098953083653881864))) (node (node (node (lf 614413) (lf 693632409685639182) (lf 614413) (lf 614413)) (node (lf 138001394393243) (lf 1125991174495420454) (lf 138001394393243) (lf 138001394393243)) (lf 1080995317913600174) (lf 900809546141335580)) (node (node (lf 1252047979033116695) (lf 891803990382395412) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 112163609419970) (lf 909834881834975282) (lf 112163609419970) (lf 112163609419970)) (lf 9372081034555501134042) (lf 963869287243235380)) (node (node (lf 1324087980348211239) (lf 13556596758) (lf 1324087980348211239) (lf 1324087980348211239)) (lf 7583965263) (lf 3440927) (lf 7896017195049270280216)) (node (node (lf 16174686383) (lf 7453376403172240179226) (lf 16174686383) (lf 16174686383)) (lf 120410684874907) (lf 3539313) (lf 738665112927502344))) (node (node (node (lf 94568470151309) (lf 8781397854696597929998) (lf 94568470151309) (lf 94568470151309)) (node (lf 12685107381) (lf 9003083055948826001446) (lf 12685107381) (lf 12685107381)) (lf 66528305913909) (lf 918823944785068062)) (node (node (lf 6107160603) (lf 107756703334420) (lf 6107160603) (lf 6107160603)) (node (lf 48933166964745) (lf 1099009158747635762) (lf 48933166964745) (lf 48933166964745)) (lf 14093889002893308969022) (lf 1144014371850010678)) (node (node (lf 101716168335525) (lf 945863679390810134) (lf 101716168335525) (lf 101716168335525)) (lf 8929206034056095482002) (lf 3309875) (lf 270356)) (node (node (lf 64324987412501) (lf 107763145932836) (lf 64324987412501) (lf 64324987412501)) (lf 2089175) (lf 3416479) (lf 9127690248))) (node (node (node (lf 113811198828687) (lf 882783599538503694) (lf 113811198828687) (lf 113811198828687)) (node (lf 8523341879) (lf 13154222148) (lf 8523341879) (lf 8523341879)) (lf 69826975031351) (lf 963862690173468712)) (node (node (lf 85837127663781805736230924) (lf 1108019656671526932) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1053955576194228418) (lf 1108019656671527020) (lf 1053955576194228418) (lf 1053955576194228418)) (lf 3219847) (lf 1144026466477916236)) (node (node (lf 103915460010125) (lf 1108016358136594454) (lf 103915460010125) (lf 103915460010125)) (lf 48934106587159) (lf 3260743) (lf 76974940848136)) (node (node (lf 34638307581975) (lf 7748524313849688014884) (lf 34638307581975) (lf 34638307581975)) (lf 958501) (lf 900809545336029200) (lf 6124958620587021942796)))) (node (node (node (node (lf 1188989886728896521) (lf 115458116829196) (lf 1188989886728896521) (lf 1188989886728896521)) (node (lf 12416639157) (lf 107763280150566) (lf 12416639157) (lf 12416639157)) (lf 1957999) (lf 963859940656201752)) (node (node (lf 46732801187861) (lf 747682203089190932) (lf 46732801187861) (lf 46732801187861)) (node (lf 1548473) (lf 134154512400466) (lf 1548473) (lf 1548473)) (lf 136905708437688) (lf 954858789453594670)) (node (node (lf 1368227) (lf 91262820859926) (lf 1368227) (lf 1368227)) (lf 131405532717255) (lf 3211543) (lf 1144046257687216240)) (node (node (lf 3288719401) (lf 107762474844186) (lf 3288719401) (lf 3288719401)) (lf 51133398212635) (lf 3440993) (lf 74770146312200))) (node (node (node (lf 1197998184555724812) (lf 1107963581577740302) (lf 1197998184555724812) (lf 1197998184555724812)) (node (lf 137451571470490) (lf 7748524314949199642662) (lf 137451571470490) (lf 137451571470490)) (lf 13577380161132323012656) (lf 963859940924637212)) (node (node (lf 84628054252200188107210760) (lf 1098969576328445972) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 47834058006599) (lf 909835981346619442) (lf 47834058006599) (lf 47834058006599)) (lf 2072701) (lf 1144013272338382900)) (node (node (lf 100617059377319) (lf 16375513110) (lf 100617059377319) (lf 100617059377319)) (lf 1728595) (lf 3178789) (lf 6715425577628246376478)) (node (node (lf 11879653521) (lf 9002920919765170602010) (lf 11879653521) (lf 11879653521)) (lf 6241869909) (lf 3309943) (lf 7231871349203642138632))) (node (node (node (lf 1171471) (lf 108861181181966) (lf 1171471) (lf 1171471)) (node (lf 12685058221) (lf 13153894450) (lf 12685058221) (lf 12685058221)) (lf 139104933028053) (lf 963859941058854942)) (node (node (lf 102815008792731) (lf 134148203626516) (lf 102815008792731) (lf 102815008792731)) (node (lf 13490512009) (lf 891820485607211076) (lf 13490512009) (lf 13490512009)) (lf 17114816751) (lf 981886984287633466)) (node (node (lf 12416524455) (lf 1071965570347876374) (lf 12416524455) (lf 12416524455)) (lf 64327135158293) (lf 3424567) (lf 11006910500)) (node (node (lf 134702859460773) (lf 11006738468) (lf 134702859460773) (lf 134702859460773)) (lf 2089119) (lf 3473791) (lf 137448081276936))) (node (node (node (lf 113261375897743) (lf 9224263827654508593166) (lf 113261375897743) (lf 113261375897743)) (node (lf 12819325111) (lf 137452107808836) (lf 12819325111) (lf 12819325111)) (lf 140204444672215) (lf 1144006675268616232)) (node (node (lf 12617752716) (lf 891797393312530454) (lf 12617752716) (lf 12617752716)) (lf 59928551710733) (lf 3482023) (lf 1080977171206242382)) (node (node (lf 103365905588364) (lf 7231862351899992031258) (lf 103365905588364) (lf 103365905588364)) (lf 65426780905495) (lf 3408201) (lf 6124958618387998687240)) (node (node (lf 135802102669479) (lf 9224263839749136498724) (lf 135802102669479) (lf 135802102669479)) (lf 16174882985) (lf 981874338628845584) (lf 747674506507747340)))) (node (node (node (node (lf 110512261243017) (lf 135249326424076) (lf 110512261243017) (lf 110512261243017)) (node (lf 12416622761) (lf 11140956198) (lf 12416622761) (lf 12416622761)) (lf 69826438094895) (lf 1134996726496591896)) (node (node (lf 1243039680132513813) (lf 882795691481792532) (lf 1243039680132513813) (lf 1243039680132513813)) (node (lf 1614019) (lf 16375513196) (lf 1614019) (lf 1614019)) (lf 69827243499579) (lf 1116988376039227438)) (node (node (lf 3557138469) (lf 91266713174038) (lf 3557138469) (lf 3557138469)) (lf 131405532717199) (lf 3375385) (lf 7600743184681767469072)) (node (node (lf 3288702993) (lf 10335649818) (lf 3288702993) (lf 3288702993)) (lf 67626072629275) (lf 3244397) (lf 1071931485487022088))) (node (node (node (lf 24740957921293) (lf 90169483231246) (lf 24740957921293) (lf 24740957921293)) (node (lf 4094124077) (lf 8781559997477323096102) (lf 4094124077) (lf 4094124077)) (lf 16846332147) (lf 774708756708950046)) (node (node (lf 1507481) (lf 13288128532) (lf 1507481) (lf 1507481)) (node (lf 179226167328839) (lf 1107994367903711282) (lf 179226167328839) (lf 179226167328839)) (lf 16980590836) (lf 927841589735833654)) (node (node (lf 1384489) (lf 108856349179926) (lf 1384489) (lf 1384489)) (lf 185823505596499) (lf 3260711) (lf 9371909854331165917228)) (node (node (lf 168228903354419) (lf 9224470999834437779482) (lf 168228903354419) (lf 168228903354419)) (lf 6241820749) (lf 3449251) (lf 8781397851398063046664))) (node (node (node (lf 43433863553039) (lf 130851414065166) (lf 43433863553039) (lf 43433863553039)) (node (lf 16980091053) (lf 884786) (lf 16980091053) (lf 16980091053)) (lf 1135043461982863572) (lf 1134996726899245086)) (node (node (lf 981871590655615122) (lf 108858899480596) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 50033081294923) (lf 9224317901636362715206) (lf 50033081294923) (lf 50033081294923)) (lf 140204310388927) (lf 1144016570873266234)) (node (node (lf 12416524453) (lf 1107996566926999574) (lf 12416524453) (lf 12416524453)) (lf 102762974726248130400518164) (lf 3440961) (lf 13288128545)) (node (node (lf 134152768102564) (lf 137449960325156) (lf 134152768102564) (lf 134152768102564)) (lf 1990891) (lf 734172510832263184) (lf 7748515291257270468616))) (node (node (node (lf 82209907429036952849055752) (lf 1071934784022609934) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 12819292335) (lf 130855172161606) (lf 12819292335) (lf 12819292335)) (lf 1144050661371822262) (lf 918828892922937388)) (node (node (lf 10551816850933027127310) (lf 747687700647411734) (lf 10551816850933027127310) (lf 10551816850933027127310)) (lf 13758972044) (lf 3260681) (lf 981901277938794580)) (node (node (lf 61026049777679) (lf 9224110711864247484442) (lf 61026049777679) (lf 61026049777679)) (lf 135804116164807) (lf 3539279) (lf 7453124191697502322696)) (node (node (lf 135252682408119) (lf 9002920925262728740900) (lf 135252682408119) (lf 135252682408119)) (lf 16107765928) (lf 734173610880778264) (lf 84671790792716))))) (node (node (node (node (node (lf 1122313) (lf 747674511205515276) (lf 1122313) (lf 1122313)) (node (lf 3825655849) (lf 1071946878650515492) (lf 3825655849) (lf 3825655849)) (lf 16846250187) (lf 819744752580083736)) (node (node (lf 96766755192968) (lf 3355623444) (lf 96766755192968) (lf 96766755192968)) (node (lf 9371806279240076607646) (lf 13556875338) (lf 9371806279240076607646) (lf 9371806279240076607646)) (lf 13872528070710259515448) (lf 1144008874291871788)) (node (node (lf 12819095695) (lf 909817289648668694) (lf 12819095695) (lf 12819095695)) (lf 61028331806791) (lf 3457297) (lf 1117010366271782998)) (node (node (lf 131403384938639) (lf 7748380193164053757978) (lf 131403384938639) (lf 131403384938639)) (lf 5973385289) (lf 3342675) (lf 738665108095533064))) (node (node (node (lf 900812294652559497) (lf 9529622542) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 16711622809) (lf 909818389160411174) (lf 16711622809) (lf 16711622809)) (lf 140203773255855) (lf 810737553593761820)) (node (node (lf 1252030385236410391) (lf 1098968476816801812) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 5704851525) (lf 135256305746036) (lf 5704851525) (lf 5704851525)) (lf 140204713140411) (lf 900818892459933748)) (node (node (lf 98967590576290) (lf 409622) (lf 98967590576290) (lf 98967590576290)) (lf 1071970524325265550) (lf 3490077) (lf 7600842268271616311320)) (node (node (lf 11879702701) (lf 891797393312727066) (lf 11879702701) (lf 11879702701)) (lf 16846119115) (lf 3457393) (lf 6125057697579801018376))) (node (node (node (lf 112710479126669) (lf 747675606824828942) (lf 112710479126669) (lf 112710479126669)) (node (lf 8389107765) (lf 9224317884044176670758) (lf 8389107765) (lf 8389107765)) (lf 2007157) (lf 878304192522305566)) (node (node (lf 50029859676187) (lf 16375513108) (lf 50029859676187) (lf 50029859676187)) (node (lf 1646665) (lf 1108000964973576242) (lf 1646665) (lf 1646665)) (lf 69827243729007) (lf 1080963977066709046)) (node (node (lf 10920724719606218145828) (lf 134148203626518) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 8043744303020015894674) (lf 3162419) (lf 9127075848)) (node (node (lf 64325524299827) (lf 747687705345048612) (lf 64325524299827) (lf 64325524299827)) (lf 2089179) (lf 3244411) (lf 108860778528776))) (node (node (node (lf 96217938927759) (lf 891790796242960398) (lf 96217938927759) (lf 96217938927759)) (node (lf 4228341791) (lf 108864805060676) (lf 4228341791) (lf 4228341791)) (lf 69827109511255) (lf 837761900606865448)) (node (node (lf 51129237020685) (lf 134148204101652) (lf 51129237020685) (lf 51129237020685)) (node (lf 129207314784459) (lf 1098989367538319434) (lf 129207314784459) (lf 129207314784459)) (lf 1056893) (lf 963882481382768716)) (node (node (lf 1417261) (lf 130849266565142) (lf 1417261) (lf 1417261)) (lf 134154714497220) (lf 3178821) (lf 16509747233)) (node (node (lf 30239992635415) (lf 9002893903664964468772) (lf 30239992635415) (lf 30239992635415)) (lf 892997) (lf 810737552788455440) (lf 945830695786921992)))) (node (node (node (node (lf 40134926082057) (lf 107761535320076) (lf 40134926082057) (lf 40134926082057)) (node (lf 8120639541) (lf 9076870031144286797860) (lf 8120639541) (lf 8120639541)) (lf 62129722466349) (lf 918823944382414872)) (node (node (lf 29139004497941) (lf 130849265860628) (lf 29139004497941) (lf 29139004497941)) (node (lf 1564861) (lf 137452510462026) (lf 1564861) (lf 1564861)) (lf 16712130805) (lf 900815593925050414)) (node (node (lf 270361) (lf 1098968476816801814) (lf 270361) (lf 270361)) (lf 61028197523471) (lf 3293461) (lf 1135026963804553306)) (node (node (lf 1071953480082833550) (lf 9076545766473557393434) (lf 1071953480082833550) (lf 1071953480082833550)) (lf 8120901657) (lf 3318163) (lf 738665108095549448))) (node (node (node (lf 221199) (lf 9529638926) (lf 221199) (lf 221199)) (node (lf 138001528610971) (lf 7748515307749944885286) (lf 138001528610971) (lf 138001528610971)) (lf 1144046262788145326) (lf 918823944650850332)) (node (node (lf 1253401) (lf 909818389160312852) (lf 1253401) (lf 1253401)) (node (lf 116561655931074) (lf 107759387836466) (lf 116561655931074) (lf 116561655931074)) (lf 9372081034555501134010) (lf 981883685752750132)) (node (node (lf 161631296618535) (lf 14093533206) (lf 161631296618535) (lf 161631296618535)) (lf 5436465169) (lf 3473695) (lf 7896026202248525037592)) (node (node (lf 11879686313) (lf 7748524308352129875994) (lf 11879686313) (lf 11879686313)) (lf 138003407855771) (lf 3211639) (lf 9002749773083725561864))) (node (node (node (lf 112160656195725) (lf 9076545759876487626766) (lf 112160656195725) (lf 112160656195725)) (node (lf 12685107373) (lf 9224443984833743274022) (lf 12685107373) (lf 12685107373)) (lf 8389566517) (lf 927831144039825438)) (node (node (lf 50031738740763) (lf 108856349179924) (lf 50031738740763) (lf 50031738740763)) (node (lf 12101460469257547055112) (lf 1108016358136594482) (lf 12101460469257547055112) (lf 12101460469257547055112)) (lf 140204578889967) (lf 900822190994817082)) (node (node (lf 92919941079177) (lf 107759387836438) (lf 92919941079177) (lf 92919941079177)) (lf 1744981) (lf 3326259) (lf 270358)) (node (node (lf 64324987297813) (lf 108862657576996) (lf 64324987297813) (lf 64324987297813)) (lf 1761439) (lf 3359103) (lf 130851011411976))) (node (node (node (lf 95668115996815) (lf 8781532962685419290638) (lf 95668115996815) (lf 95668115996815)) (node (lf 4228243487) (lf 130855037943876) (lf 4228243487) (lf 4228243487)) (lf 1684415537923154006) (lf 981877088682983464)) (node (node (lf 103914386186381) (lf 747682203089190934) (lf 103914386186381) (lf 103914386186381)) (node (lf 1053962173263995074) (lf 1126034055449444460) (lf 1053962173263995074) (lf 1053962173263995074)) (lf 3285391) (lf 954876381639639118)) (node (node (lf 846773498580074636) (lf 1108019656671526934) (lf 846773498580074636) (lf 846773498580074636)) (lf 65426781003847) (lf 3293511) (lf 639585915353808904)) (node (node (lf 65424633159703) (lf 891802893421166628) (lf 65424633159703) (lf 65424633159703)) (lf 565285) (lf 918823943845543952) (lf 78074720927756)))) (node (node (node (node (lf 1188989886728962057) (lf 9396125708) (lf 1188989886728962057) (lf 1188989886728962057)) (node (lf 12416639145) (lf 108862791794726) (lf 12416639145) (lf 12416639145)) (lf 69826572574799) (lf 981874339165716504)) (node (node (lf 1243022086335823893) (lf 10334978068) (lf 1243022086335823893) (lf 1243022086335823893)) (node (lf 1548465) (lf 135254024044626) (lf 1548465) (lf 1548465)) (lf 2056315) (lf 963865988708352046)) (node (node (lf 1351717) (lf 882796790993436694) (lf 1351717) (lf 1351717)) (lf 113813078204559) (lf 3277079) (lf 1144050655733727352)) (node (node (lf 3288719377) (lf 108861986488346) (lf 3288719377) (lf 3288719377)) (lf 67626072694859) (lf 3473761) (lf 882780298318888968))) (node (node (node (lf 1155085) (lf 6125012664882062114830) (lf 1155085) (lf 1155085)) (node (lf 137451705688218) (lf 891803992932794406) (lf 137451705688218) (lf 137451705688218)) (lf 13577380161132188794928) (lf 981874339434151964)) (node (node (lf 84628054252200188107194376) (lf 1107976775717404692) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 1468220762757857351) (lf 945864778902454322) (lf 1468220762757857351) (lf 1468220762757857351)) (lf 68727732084845) (lf 837769597188259894)) (node (node (lf 95668787273890) (lf 16509747222) (lf 95668787273890) (lf 95668787273890)) (lf 50033618231379) (lf 3162407) (lf 7896017198347805163550)) (node (node (lf 16174686377) (lf 9224281848650087874586) (lf 16174686377) (lf 16174686377)) (lf 6241869901) (lf 3342711) (lf 7305658325498614562824))) (node (node (node (lf 2080514063) (lf 111060204470286) (lf 2080514063) (lf 2080514063)) (node (lf 12685058205) (lf 13288128562) (lf 12685058205) (lf 12685058205)) (lf 139104933028021) (lf 981874339568369694)) (node (node (lf 120407194837147) (lf 107759387836436) (lf 120407194837147) (lf 120407194837147)) (node (lf 13490495625) (lf 909834884116725828) (lf 13490495625) (lf 13490495625)) (lf 140204578824383) (lf 1080966176089964602)) (node (node (lf 11342766217) (lf 1107994367903711254) (lf 11342766217) (lf 11342766217)) (lf 64327403610133) (lf 3350935) (lf 11140382753)) (node (node (lf 103366442524836) (lf 130852890460196) (lf 103366442524836) (lf 103366442524836)) (lf 1144034166482518174) (lf 3506559) (lf 1098953083654127624))) (node (node (node (lf 1187857) (lf 909805197302775822) (lf 1187857) (lf 1187857)) (node (lf 12819325103) (lf 111063962566726) (lf 12819325103) (lf 12819325103)) (lf 140204444672183) (lf 783720904101576748)) (node (node (lf 1302559) (lf 909811792090447894) (lf 1302559) (lf 1302559)) (lf 112713566560397) (lf 3547567) (lf 1135020366734786638)) (node (node (lf 103365704188044) (lf 7453223280784909303834) (lf 103365704188044) (lf 103365704188044)) (lf 12618104419557713788950) (lf 3244363) (lf 78074452492296)) (node (node (lf 135802505322663) (lf 7748542328248197529636) (lf 135802505322663) (lf 135802505322663)) (lf 16711753897) (lf 1080953530431176720) (lf 9395404812)))) (node (node (node (node (lf 92369178460297) (lf 137448349712396) (lf 92369178460297) (lf 92369178460297)) (node (lf 12416622745) (lf 134151559610406) (lf 12416622745) (lf 12416622745)) (lf 1648386740299874350) (lf 1144003925751349272)) (node (node (lf 30238650343447) (lf 891802890870751252) (lf 30238650343447) (lf 30238650343447)) (node (lf 1630403) (lf 16509747308) (lf 1630403) (lf 1630403)) (lf 13946306041455445753914) (lf 1135002774548742190)) (node (node (lf 1315079681447624741) (lf 1071947978161569814) (lf 1315079681447624741) (lf 1315079681447624741)) (lf 16040714439) (lf 3408153) (lf 6715317487938654404632)) (node (node (lf 7583703085) (lf 130852219371546) (lf 7583703085) (lf 7583703085)) (lf 12765696388745191309338) (lf 3244399) (lf 1098953083653898248))) (node (node (node (lf 42333143965709) (lf 7231862345302922264590) (lf 42333143965709) (lf 42333143965709)) (node (lf 4094124061) (lf 9224281855247157641254) (lf 4094124061) (lf 4094124061)) (lf 16443662547) (lf 783715955963707422)) (node (node (lf 12349284488) (lf 13556596756) (lf 12349284488) (lf 12349284488)) (node (lf 118211393167559) (lf 945866977925742642) (lf 118211393167559) (lf 118211393167559)) (lf 139105000128700) (lf 927848737836482614)) (node (node (lf 22542605918217) (lf 111055640870934) (lf 22542605918217) (lf 22542605918217)) (lf 118211795902611) (lf 3309863) (lf 7896026217641687826484)) (node (node (lf 168229171789875) (lf 91270471270436) (lf 168229171789875) (lf 168229171789875)) (lf 6241755165) (lf 3473785) (lf 9002758780282980319240))) (node (node (node (lf 3154370575) (lf 134149948997646) (lf 3154370575) (lf 3154370575)) (node (lf 16980091037) (lf 15972810802) (lf 16980091037) (lf 16980091037)) (lf 1135043461982863540) (lf 1144003926154002462)) (node (node (lf 981886983952629915) (lf 1098987168514752532) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 5302231115) (lf 1098987168515063878) (lf 5302231115) (lf 5302231115)) (lf 17114783935) (lf 954873083104755784)) (node (node (lf 11342749833) (lf 115455969345558) (lf 11342749833) (lf 11342749833)) (lf 134704470319301) (lf 3473729) (lf 13556596769)) (node (node (lf 134153036538020) (lf 891802890870865956) (lf 134153036538020) (lf 134153036538020)) (lf 1925283) (lf 734173610343907344) (lf 882780301003620360))) (node (node (node (lf 79724190736521) (lf 9003083042754686468110) (lf 79724190736521) (lf 79724190736521)) (node (lf 12819292319) (lf 134153707094086) (lf 12819292319) (lf 12819292319)) (lf 1117028513516011702) (lf 927836092177694764)) (node (node (lf 10551816850933027094542) (lf 11006148630) (lf 10551816850933027094542) (lf 10551816850933027094542)) (lf 13758922892) (lf 3293449) (lf 1135023665269669972)) (node (node (lf 97318524477583) (lf 91269800181786) (lf 97318524477583) (lf 97318524477583)) (lf 16577650887) (lf 3162451) (lf 7748272096877392019464)) (node (node (lf 135252279746726) (lf 9224281854147646013476) (lf 135252279746726) (lf 135252279746726)) (lf 16644636840) (lf 756694357796782104) (lf 6125057699778824273932))))))
set_option maxRecDepth 524288 in
private def p20435 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x822d3c213071e122c21a85a70b7d2fa61b581e10a812f9e07b817900e9128e26384a297cb0eb41774be385ee0bb25f0c36b057511be263846e977704f45dd4bdf8d42105c34d4bdd869e0ac22eac5a70ba92f6e12d817497b306b421c4bd7888a0ebc045834a97ab08640fd4bd380ea01c45e8c1ab01112ec6242847083fb05445d88139024a085413e81fc979f04040c18074979b09e41184bcb88060f8a5e4c3af01162e4a5e3c1eb038120c60f78830978b06bc0ba4b4f85462d3a432c86503120a6a5e1c1e903792f061a888b4977f087c05e4bbd836610e25ddc1c302492ee62d0853c976f21941648778976b0dcc0f780ac97670dbc15d4bb182a204da4ffc9ff09952ebe21681b900e505760ae81d383a604925d6c36b06712eae1638ba986d60b0a5d3c309162d2e9616b82ae974712cc2568ba184a6130a5cfc21b09292e761a2836b04032dc415741ff84020a440ff490f87ca243a5cdc1e90f292e661fe83f9044a12525cbc00107c52e561af82b0972711141a64b9188062dca0a9c153026d2e3e1aa8338971b0b4c1604b8b83de04ca5c4c55b01592e1e298828c8b2315ec2c84b8585a60b0a5c1c3e913812e0619c8b7f858e2df61a782ae96b701fc0114b23855a0ac4163834f140b0aec2e5cb0f0671135e09d8137020208be10b81fc845b08b411744b1887a100c25984b109ae12ec14d45b9837a024c19c422f845e0a6a25cc5b90b9612e2392c36f06e62412390c187026d173612e84c28b8b0d540e68b548b63100c14f85b08b7b093c0ba45b182262d0a2d4c1bd0a2a02aa2cec30b0579166e239833d098a0e44259459984da2812283c3bb0a0d165e39087248b1f04345914557821e2d6a09ac21702691236274848c891713a4245448789d2121a075c10d01d503a608680e881db043407644c989ca1322265c4e509951226274848880f3044403c443789d610da05bc10f016d02ce08780b2816b043c05a44b989ce12e2298c5990a61153e2ab854e8a37155c28d45118aae144228cc58f0a31143e2c7850e89ff163c27f457b8b5215ea2c5c5bd0b1515562de8554806b173401a458d8b9a16322cac5b10b3913ee2e284fa87b7166c1ed45918b2e0f6a2b0c59507b514062c883da851b158414640358a0200d25a5c29d000903ee08580fa81fb042c07e407b822201ea07fc10b01fd174608885d0963308745a542ad853a0ab2176c2a105d90d261518348868f0a8c1a3434585460d12161c29f05850b0614f82c086970a8c1a5434d85460d32178c2a105e104de08a813685d70a8417542ef85420bba09cc115027104ee08a813a8247044c09141278226049a2b2c29d1631150e2de85428ab315641464563851a15942b14b7b86460b125bcc07f00a12dde03f807083230dbc1cb8b12831f063c149819096eb10fc1f14b73853a2d0a5b8c2c705752dbe22283e296db2bdc2a44b6b87360cea5b4c1e106d62d9258bc375057916ce1cd833c8b4316842d945c7962e04ca2cfc5b10b3d107e26385b10b3e107a251c4a30b8e0cf22b5c5c50ad516162c7858506792d9e263841e96cb2c6c0994b638372021a5b0c25f098110d6275843496bf06c40ba4b5d843202f25adc385014202ca467c1cb039e233a2a0c541026114262d585990a1117460d2833300f1149e2cc85268abb10ec1f14533853e0f8a27bc4f70a6514862de85208aa71574146407d821e02dc03e85058a4216f428245258ba2154a283c10d018e149407544f589ea141a2d1c5a30a5317442944b5988e62d5e2a485af8b8a16ba0a7c14f02492d5619c8b5395fe06f25a8c15f024b044c0924b1985ae0ab22d3c4f50b4d151627b85448b9717342e545c38466038a29bc0150a6e13e62e184f88a83150458c82ba969f022c0024b4d872e0cea5a5c1af02420592162c29f05892d2612b80f08b270a342c9855c968f09445a2c27505352bc614c829115e11c8602e805b0e412d0e21e83e296830aac16c456b8ad60aea393c2ab05f51c9639280590e4d2cfe1b9872e855f0a7415749ff93fe0a3259ec113022a0592158c29d05612cee0f5872e916f0a7c00245bb83ce22da29cc44108f504d609a81f88a2b14e428a4593891613ce27985ba8a4b0f6c29285cd0b2516262e68588940b0814236828d099a27fe2ac85cf8ba2173a2adc5c50a291546502839913fd07460e8828d0aa217342ad4b398456295259bc4d308f92cd622083e296670a3c1498170966329741f28a60965f09d41184b2d91860f944634b2b867a2c36586851496530f944fc4b27853a0f8a588c37116220aea591c24b16452c96247847e899b13942664b2389ce0f0414680ed0ab62c862e685248abf13ac21a828d0b4e16a42af45c78b06145e2d885c689df145c277853d02612c7e29e8b1d8b42145a58bcb17057115be2c7856e89e313c42a04b1b8a820af458cc4f10ae12c5e2b7858f0a7d2c5658782bc96270af4588c33d161f15ac586c5c50b0115de2d88576961707a40e04b0985420bdc15845678ace15fa285c5c30a152c1e0df8aff06752c162c78584960704f40984b01867a070457fc5850b1e153257ec17d026514e62e2854889db06f42a484ed0a7204c229ac5c30a692bee0e581be8a9716842a54af980fe01ca2b3c5c30acd2bde2e2856a95eb171429c4af386120af2578c1150315) (ReplayFast.packedGroup 6 0x14645828bb5019a0cf205dc0bb1995337e001800117f931b61f78a0b87ce282a581c3cf06260b1257ec1e915f9144601487f883fb2c0c09240bb99ee07f467d835301760dcc2888338817702ec525c3e7153d14460f38cde83fb33dc0fe80bb07ce14441a98a4b03d60dcc19c858118f6156c3dd8a09816202aa288c1fd07ce22ca0fec1fd017734042888c6d07ce0c5405d83ef07d61eb46748a088a2333ec67b83e707d631ec54e87cd01621442676c43b19d931b66368d0187ce02340608ca686cf14540de40bb99f60d4c67b83e7054a02c4288836703ba02ec0e481cd141131b66368cca8177001c05880ba99970f9c683451199f60d4c152843b091e33b466581c306d6026c28883389947328c0de4c6d99f633dc682815118da0f9c0018001081215741f58a9c98db31b405883e71a0131b61f38d0903ce2a1c1f380311542216c1cb8b7b18660dac6364d0987ce2872682c3e71a0a341e1f789d49a0b110467d835319ee0f9c1528151143a0fac0f38a9d18f633b43e681c31a0702c40de8ca30135340663d87cc99ff08ac5504cfd844602fa67dc3e7118533e61f38cb899ef0f9c4984cf587ce247251fc399147d33ce0e68c6099d3000c0008ce902ed33c62a78bc2999307ac6644cef83ce07ac5224ced86c63352674cce90ab933ae460808b112d33a61ee8ce5091e0afc673c3d108f533962478c4f19c70ffc670c1b70871337e2c0858715ea153c0988bbb1785337620382f099b700c44224cd98876335266bc22b0381176626680ff09ee176259ac40716693356247846099a704c45dd81bc99a30b1c00b4ccd891e11ea63dc15f05aa333463d4ccf891e049c5fd845e999b316c1ff415182a204da665c47b183f0f441624ab58646061c55a4137824a048c6098139026e307c0d3817504fa05b218ac4050629332647d81e7131d331e11589dc96df101c5b74cc5839a27c2661c24d03b533060e681bc936732cc4d94cbf8162026a65ec03314b132ee0198a8a997300cc5434cb7852a02f265ac3cf00e1316662c8022996700cc4ce431f86fe0c7c1624cb187620bba657c2c7191132b613e818a995708ac5414ca983d611ca60cc31718312e265c481c082af055c39048a38116228a47cc95f011623e2653ca91011626721aec4f306b932966418b0f10cd328e2858546994306d40424c9f86aa219a64ec3ab05e1326e1ba81eb180532661d882f0992f08540eb4c958392230a649c24901d5324657f833c97132e242a44c8f80fe007a5f9c5710b0e2fca646c0af0135322e16482b896031604580855b019602b25acc1eb16b117262a785c8991301fc2df8c570045321e05e801e990b0dc415e4b1586e22c544334c8386e20aea640c033107131fe0d981b900a131f6043804c98f70b540124c79849a076263bc36b08fd31d657f833898e70a1423e4c7185f2014a5ffc31306f20b1239fc2c9057508be09d822f026d1cde5ff80508e6b0944078472d87960bc2394c73f0e6a028439447238e461cdc04f872c8e47029405187228e570da41a440bb81761caa637c4c508f931b658680aa862b0c5460ccc1905e131ae1e3842897e70af45f9833c98d30eac61a82f098cf0b541614c6586e2318e115839b16013186115839b160d317e1e182f0970f06b40c54599821e2e1a2c9c4e50b31081e087859283e7081c0f9448b8332122a61dc113187531762018b3486bb0e3c1ae4c2f880630ba55cc38f15712fde2038bf698031104600413584fa04d2025c25b0095316e11380bc98b3008462bc22301793156187817d16c9167e149829903f116261ba82ba8a4b167c29d451f843e076a245c41b086907ce1388385014611b409580b503e6149428e435d8426122a05bc0b706ba162428f437d88860df41a64c53863a30c2239c4c708e531460af8122989f123c1fc4c4d891e0fea2e5c5cb0579164e109838f0b25312e2ea84ca897312e42464c49888e1232623c5610b160dda5c3c09f04122e1c07f4c4585ee306c5f14c4382ae04e45ae802498830094043404b809603d261fc1b1011130f607c80a6987705cc33e4c3987ba0d3261bc2f705d52e8e2038ba2986b0f2c5c94c3386a60cea618c40505e130be2678428985b0dc40f385c498570dc40f38b0098530b1c09e83fe984f123c22f40e981d203ec291c5290a45309613980fc9847123c1ff4c21827a04e260fc21d042a04e20bbc2d5058105ce0b9829702ed2b0e0d2833308691416109838f016a141403d4ab9842612220b6c16b02da0a6a55ac2c5079a10ba433c37106710c364338ab9061a0c3c55a4ab995860c2c55c48698896251a433c86b10ce0c244344c1d85da306e1e282ee98330f0c1624c17824e08740914c15830e04ea609c12304aa0492608c3970679005e0588016981f0f141e5834c981b055c09b4c0b837210e2604c3d307aa10c2603c1af049e0a6a288c5110b0d30161b88b12980702b415e851b8a3615c2600c4cf08f52de603f8b79009e2ffe12d80f0973f10a4035842a88f311e45cf4bfd88062d0a5fdc25d09812fe611380be97ef0eac1774237850a10a211ac053009e06c4043415582aa07d409c41df846a0a3c11b41dd83be0a540ee4bf5854200125f9c39106020bc25f8c31101fa13dc2be45d58baa10d25f7c2f70ac92fb618b82f097d709cc26545bf80fe)) (q (ReplayFast.packedGroup 6 0x7244644c6d822631b26b1c3ef14e5357e36182b50d7135761ef8d5d0de6358c6af84309ac70f8400084d5079a2aac1a68397152d357e0bc8d5d14c634b46af836b16ca35860f389369abf0f84000834d0de22a5c1b889369abb04541e183c90de2193c0ff8937014a1af26adc1a903153566089891107d225aa6abc3e100022f6a1bcc3e100020de469f82c49aab002c00486a707ee198a6a9c095012617ea5a9c3e10226077410f8b529aa3000436a80c70c89353e36e841d0d1930ee00081130aa234ac07042f582d20bd461d4c9587de29520d9cc9514b906c612e8113036605c2027c113049e2b5c02781b102e134ae0008d2a9a9b0ca416e83109a9732b434c49bd937a2752689cd13153135264cc83971335351e000824d1a5526f61f389cc9377044c12b49b5936a26ec1cb89bc9a8b007459e403f807a00fc33e4ad7822605ca46ac2330c1122d61f78ad6834b045444888b503ce235203dc1a500f5350e14b829903b5350610f80b8971b0f141624b1f81ba09441194a3d83ce1f5e0998b1f015916e62a485810b711eae1b785490a9a2bdc5828a3c8f1b2e341e58b848f17097c07847878f161eac3d781cd0f0d1e2e3c687d7039e1e2a3c6c1cb03921e3269fc3c5069933e621f8cf386be2f6a500c3e71401328e1f78a6a993b0fbc4ca46bf8d7a1afc0024c3f859232925edccf906912f0658d812e8aa7139413685529703012461f4b7d82062f4a5a2c30119092cae14e8b8895b7153c5f94ad9880e3272527c4450689291e2f4812b0bc9290e1a78ca4947f079c2e44a3d97022eca29bc537026128ee06e8230884311f421083f89463146c15d49b1836a0222424c84b109a0c2442449af85220a3c0eb49ad855a0d8a2c6c58d135a2b6c56c458d8b1a2b741ce89ae8b1b0e641cb89b0873f16341cf460b822a07e2304c6090c160012329c1b102dd192e32986510009191e324864b000919163228647000903ce02380f293ef011c17e47598232154212bc25703ad1d5e0d78bda89df0dcc19c414f96fa219a086c86719062dfc3ad409783c21d6408680970e9e1d340e48753029e04943ab813d09de029a4f9c76307ce1d6a04bc75903c2025a086c75903c2070c04bc74d021e0434651809692fb095c07a497984de03f24bbc21516891ca61aa8cf28e471c8c39445518aa225f44bc839712ed15462a8839d073627da392c72506e227ca4c3ca4f13160e7451e4985930a291c4c3839d14752616518839b072e2612518ca3f132128be59580ac9157290c5178a3106aa22aa521ca43178222c2521c35b06a6290a69ec23b0417082c2ac4d3b887e0d2a69cc27d035a0a6a69bc43f06be0d225a9cd3708b91bae0f08b528dd31bac61d840d0dd134de12c81d69a6b09fc0fd4d3387d22872698c3d105e134be22f847f04ae325a696c115143a045408983e9137d34ae0ef823304f20372694c24d03ad341e1e684b299f30f0c1a54ce984420ffa66ac6a70d520ad43564ccb81b60f240704cb985ee0ab2640ca6f02fa2852637c69b0cee103434f4c6982fa297a631c3e70f99318618b8c989833332c0fb811317e92ed601488008b3309ac2cc4b89822a15725b7c2a116dd26ce65c89b296d7101c6344b3580623202245c32d091507460a1814103a12c0e1c880e296030ea417845c9824e341c091451785422cd224fc2ff05d5032e0658cf8819b00cc53b40cb83ee349c1f380cb019a2872065c49f05420fac1f785c901962dac5da84070a2e2d0a065ca810196285a2e4caa714fe17245da449f85420f9c1f78b0113aa044c59a8aa10736127a28bc3df18322c0c28b4b0185420fac1f781f713b203460898004819b0dc40f38b0101a203345c44c27854204542038b42976b032c1b981eb18c6288a065c37319d215345e380cb01a22caa5b5c1ff14422dac0198a8c96d7079c14f8b6b1556101c5a18c191606218407c864296d7079c631802f06d6349443040cb81962ed22e4c02f080e306442f449f893e0d3c11585c88a2f0c540c7811313ae26fc41e80f902fa18fa25ac3cb0905127e247843b04560e6c5b58c610b06161c0e185170a9e309c0e084b503c231bc24f45c98876335468b81c3096a12860df85c90941349e08a8bf49a4b0c5c1624a6187da2982153c2a71765348e2b685710a96344627881fd978607f45854b0f961e0aea658c407196132662038c9896af0f9c53d4b0186e22c0419e447188c611740e18485037a2d5c2384c7586de31d419c85810b0e2bd42a781fd178533de0868cf683fb070c0dd81fc99ef043c04c4c7586de31d458541f799ee342c67d8d1103ee0fbc69083e702a22872690c3e713a907de1a988670b0e153c2c08af50ab62bdc1b881e7057604cc09880ab037a02b458a82c7059205e4031813d015e070c0e480f70602009409280750ee505360928127029a05b20c1c1f7030604ea688c3e71a2229ea053c10b021e029a68fc47d079a11fa68ec39706123012669c1e719a5346e202855c89470dbc2514c278876309a68cc3eb07ce2a7268bc43b091e117268ac3e712a5344e1cc8a8e95b70e6c56d4d11866a2ee2564c3e707d62b225dcc0bb1a152e2e0f7837317162ee42394d0f836a021a686cb0d0671342e1f38a5c9a030f9c4a140bb81763402683c1c3027a13b2674c37319d1341610b81fa99d3) (ReplayFast.packedGroup 6 0x1bea28ec115096a1eca1bfc491001a124c08a8113044a088410d8227003e0dfc3d983930d4612d63e0879086ff089c112801f092200341f0800107be086c14a829106fe01c41ca83cf07aa040c1e483f1058a08c4178834d09661e4c21986bd0d721b0c2c686c4886704543e081ef0fb10dfe07d821b15e2291c10d80fb15e209c41138225003e0034249811304420dfc351868b00ba1e0c3b981cb0ef10dfe0898787096909c635e812b0d25051e39d8606801b03ec112821b044e051c13886070c22176c006860d07e218641ca8af10e760dfa1cac11507be0a64148807300e206341ea842886ff04541ef8af1085a0e5420d805d109909c60a3856101f6124c08a83df0436089c0048d670bd217c424883f10bee09c41e683cf0a3a10a42fc85df15e2105c04f83950256247a138c0090bd20f84000811502260b142f980a31ada11b42fc83c707aa0d340388c3b15e204ac1ca426386fe0b120a3c299000e021c2b080fb000204541ef82250436089c10182950522051c21982710c0e1844196855100ea17f40c6810b082a10a413184d511a9098e0d182630476157a2a8c3d50c8d09c614c8007010e051c219851d01f6068c044856109260f84000811507be044c112821b04060a54148810f0a0e0f5408183c900ce08c4178834d096612fc2d182710aa21bcc38186990e22106c2c94551930a04fc2a84271806e1b3434586cb0eb209c4047858e8a0f10cc28e80fb034613ac02a803709260f84000811507be089410d8203052a0a641488075031a105421484d5078e12fc11982f1069a038c2d1861d0d7a1b0c32186c50eb20cb41c285068c3b043c27580010b32193c322832d04c6157a2d1c23b048e1b6a2a9c5d70a6230920a3c299000e021c02a856101f6124c08a8113044a086c1138203052a0a442d186070c321ac430f84e504da191c03a85fd031a042c20a84c302e2187430082470232066c2a985590a86173c2948147099a07bc07f464787c2000408a83df079e040c1e4806704620bc41a686170e7612cc4c245a389220a6400380870ac203ec24982250436043c00785a307e218cc32380a3013e1b841e786488c8f1ac4372826d09ca0b041f08001022a191c03a868f079e0f2409586e1069a30ea323c0550002044c10182950532019c32384c302e203fc371867b0a52091c0cd85588d63045414c829107aa01d4316c4250319168e1f08001022a044c363851d058a1c140518d6d08da1c541e3834d187604fc0f489008ac3001c07d82210436089c14c86051aaa003c2f386a7010e15841f886b08ac31aa430286a3022a0f7c14c82910866068c196851d0d5a028c2b08689085a04ac20d891e8ac3015408a818d00ce1054320843504d6168c07f451d822a0f7c14c8291079a0f3c214818d00e912d62f386a9022a1a24039812b00ba1dd21cac603001217921c9c7b30f7e072c3d340fb844a12d4335849109260e4c11385ff021e0884331821b0cca0f7c08982030f3e0fc433884eb065a241c336862d070a35b405a846d0a3a148433a85290ac20f1c1ea82f10cde18ec3ca839504d603ea483c6710cd617fc332811507be044c1e683cf0cea10a431d8417013e251448f81e91ad91e7e08980250f0d12d611082250cc6124c10d822709691e564ad8907039624fa3c7c78f0f2a072c3cf43938442089433182270bfe086c332849307c2000408a8113096a12441c982c50cda18b46b6846d0cea0f1c1a68c3b1ae307a4334c93d06de25021c9c49309220894113821b0442198c25a866b0bfe199408a83df05320a441e783cd078618ec33a866f013e09ac1c9866907e219c4214841712da2514280c1e9123d0e4e272863b0cd6001c0878115058e0e34005832b07fa17845b1805500ea03fc0c6852f0a5214c420a857b0a02175c5f58393062112d61f083d1096a17fc332811307a20f4c1e586750bf619b46b7c46d1adb252448881cb12dd35ae00586688f8307ac0f387c090070034306416785e6044c0b381190082104402888028d5f1b1435781bb0da935a611587d49acf002400785ec9ac30f342564d5d818a23ca6a0c661023219da2c6c2b50b1934160f381e9112518ce332800f0d7118b633280a30cd9183e33f82b50d0117ee2fd86c3013e19522fdc0a10146190a1dec62d0c6a0ad4318423f8126023c31940e98002181c302860f0c2618542fe86090bf60ef46a9826b014a08fc06280e88e1f1b2c359861d0e1e197436d8639077609ac04f823f018a023c0744c6d80d62bc23acc1130cca18dc3ac86c498772464491836f12351cee2ff812b0c0518de33c80450c51188e31286270c4618dc08c8c3a849308fc12482450e752dde08a8d04963f13ac0d1855889131134107848890c300040ef8277163d14de08a8d2d16ee31b45398b851502350429b886106163574551818f02fa1a4a29bcc6d14e6359c29b82d70fa514de6a08d67058e35a408989db1a5a04fc53181031ac201c403b85369a8334b45bb8c6d14e62e145408a631ace0b1c0008301078a0f4c15c856d0a9600cc4d180e3045235840e04b77879600b4018881d10c20f3c5bb8d409ad300cc4d14d6794c6044c4ed8d2d119235040168031103a21845ad813d1ac213b60e484ec9a831f4c08989db14c623240e48d2d022a07fc49b81e701621a8c6a086069acb))) (q (q (ReplayFast.packedGroup 6 0x2a4015802d06d61d443af808b075a0d1a04bc10f0e9e163c085858b0eba02a42ad8581163a15b404b810c829f320c163814e8b1f162c3ae83710e9d162e04b875b05a6025c3ad82af0e9e2ea41a7810f02163434054450d827e13b204bc10f0222025c3a3874d06a6163c286850b09f615fc2c9858b0eb9164e3a3810f0222004c1638bad0585025e3a683530b1e142c2bf8bad0b261d743a683530b1e142c2bf85990ece025c1f5876508762c922ccc36f0671164e3a6858f0a1615fc3a6835306720dac633458f86a633da2c6c4f90a25162e16480128ac31d941f287628aa3100c6178431035a32b21edc7550ea60f6a2a2c7ad07ca1eba2a1c77f0ede1de406587708a4f11141518bca8a3b0e6c1ce8a84851b2a441f28a948437086c16241a7834e05c2121c19b04860a3228ac209014602ca284c24d12ed0d0621c83fa867f319c1e58176857f123c21d8ce7057e339209bc137153a0d0419f8a9103ee29b4498850906d60dc45c28a7a8a1324c428481e714b9142619f8a91069e0ce42c0855b126202ac057858115ea0cfc54881f714da24c4098813d118602c43e682d700490cfe09b8a9d12620d3c19f8341943a05441f689d4867f0fac53688c314ba073419a8ca703ce330468185490f9a156c57a802b0262205c09e82d7066a329c644802510b602bc61e4137926204dc5488ca706be0cfc1a08a6d0a3a28742938a7b0a122974461808b0a2a0c042a2853f0a9a150a2a2c56f0056322c15c8817195e1f3228ac1e70a2a14f42a589b315b2335c550451583ce04cc0bc807501ee0f546668a9f06ea02b428a85428a4f0b1419085088a3b04dc548835f14da0fbc28e413792620d3c4618a5d0a4e29ec43385810b0e2bd42a78543026e28722a1c1e719a606f40e489d4826f07dc536813709921f32293c1f70f1a29b2284c02f10b5141e20382ab074e0bba09bc335011a030409b81c90a3904de284813d0a0e04dc4ea45099186329c4988509197e143428584fb0afe005c4338339058e2ea453d4509994e07dc536893111860d3c15782c7002e13e42b485088a3b05444ea4509994e07dc536893119061e3453d44eb837a340c2a4834f09f613aa283c8c314ba072465381f714da24c4058813d027207840de85490f1a156c53d8371015513ae66882ae89930b5c6214493851e0a5c0c5448d824e048c0e1813d197e2dfc00b448b962e2db45e3448983520594148818a88eb02f401244378b16174a21ac301193110ce58b83750ada16846544019803202fa1dfc4e5047612744ff438d80ca10742ec424b8782092c075433184d603fa0a4cd050292220a03ec13f03d213b2005c331071a002c106808f00f901ee561850900f5083e107848c8727099c07e438988ce13221bfc45509290da61c48488866711b426442fb88ea1252138c4eb04d2105c24d89fe80f70ccc03d4249939e29ec0b48810844f110c1bd834c844b05f4431421b878630da0f9c4051889051e0f78375015503ee5ac8bc6801b0894110821b044e00041f0849301f600341e283d307a20f2c1a681470492181c31983f103e509261f08483049217ec2fe80a50c290926089824904e20024302861f1ade1852138c1130bf217cc6b785e68493001c089829918da021c1908249027e04ac48886a108da1a5a124c115022630ec47e89151242072c35641f3800e0f84241811507be044c14c86070d9a1b0c36385fb001217a46368087173e1a2c1908419187604fc48641478926086c00683d107c20f2c2418001078a0d3411383d301f60f7c11282210492007c01282d718da0fc41b0842b028e181c36286cd0d861a2c36386c10bf6106419b8960828f0f84241811303e604ac0a386890d421a5c2fd8d6e84930454089824902960e4c39187908493044c30386a30bf61e3a0b7cd671006176a0a4c1eb0b7503b652681cb145103a61ef84db08510036006849302260894110821b044e12440a480e907e200940a587870d4503a60a4822704360dfc248800d01f6124c112822101d203b40a5c43317361e82076c29906fe089c10d8221044a124c07d800d0922052407480870112080c14a86070d461af436380ed00ce141a074cb9907c200041ef811304060a5414c829105ae052c20a842d08522bc41e683c707aa135402a807f069a0bc425f823302de0d8417d80e301e2188c074870f049217ec27382d504e21a8c36286bb0f2a0b7435e42d58346066c34142718c3a166432c414b822a044c0c6814704e203b4095869b03460cb416a814b0a86169421b84c302e231ba16ac12b0d12044c0b88d4081db044c35186c70d16068c24585ab0b5a149c2a2814b023219e40b78049006e18dc35d8245011e0efc0764149801a03ec249811502260894110821b044e080c14c829105aa1a8c35e8393004a0fc436381a3065a05242a185a5086a122c20a818d0d150b56248800d01f6124c1128227052a0a64148851d004a0b5c16a83f10aa20e041b48d568abf1a4c37a84190df115462a883e1000204541ef855f031a10a41e384d505e20d34119836101c6261445586fc8abf15441f0800107be10b42af83c70e5607ce08a81f28abf01d41f08001022a0f7c178834d06c222ac37786950c960194424455187c2000408a83df079e0f541e48429069a06340f9c3611156184c380869503e6) (ReplayFast.packedGroup 6 0x129e384848507c2129c35643fb822a07fc36186d30caa00040dd86ad1376036c31a80c504790ee608a81ff0d861b4c32a80010e06038c0df80cf047b23bc0f488fa840f195405a86d304ce042c05982910532080c00687070772185410386ad043a19b425c84ab047a0904340870903620fea25cc115032a068c34b862d0e0912ae1c784e90226158c2e08c4903b9081e1dc8615001a1c1c27482990522195405a86d304ce02cc08a823b095607fc10b8465099e19b40c68697032a081a255c1c3077218540068707016a1b4c05983e10d8617ec23f81bb037e129438484a788be21a21dcc00d0e0e02d436980b307c2045410c821f0d8611fc35681bb037e1294384845f0896251c123ca2b03de2b420dfc6d30caa000408a870301c6033c4d488f303de260205ac0b5016609ec2558703094e1c241dc8115092e06fc2af87070c921b0c2cf81f90a12080c10c86ad0c2a091c1c784b88c9334b41f081e103ce07bc23f8a628abf003430584498bf60da662d8614837f34b405a80b3094e1c240df86c303ce07bc2688a62837f04540ff859f08ee1424383844b0d5902d632a80b304f612ac38181bf094e1c2400083e1069a08a4089892f124e23fc47880dd06d2111c05a436987c20454089893506d21b0c0ff84771a5d0da649a89271a5a0f840f081e9164a24da0dfc0c1018e08c41288634816b072c57d86ad0a9a1864582800d0672112438340b387c2000408a83df0226157c05a836901661c2c0ff86c303d207ac2348707001a19243568221095e12b41148619072211641a4891b192206fa324c11503fe1b0c0f58113029307a40a4464787d22472059c55f022a07fc05944678d42119c34e43378dba119c36c40b386d202d469681e90166157c1f083df08d612a40068337092a0dfc22c84af095a1a8c5c686490c8e2f2405e87350bce181c314808f110919261b7837312550cde1f0800106921b04323836f06e60cdc4958b8d0d89191e49783750bce14563238a788293052447e445b88b607240e588de88b7331444f43698abe02d41b4851508b518de4e585f787d2297228ac36f06ea000408a81ff128211ac254800d092a34dc680893a88b70da405a80b30abe04540ff845b08d612a432385e7124d11ae233846b0d9912a638b846d0d91116e08a81ff127a116c2f386cd08ce316c364445b822a24f40f78a2486d302cc05a855f0e1604540ff86c308d21c1c0068369013e044c48083e912850e2608a8831108d0da605e861486670abc17c40b58abe02d453142138a6e2572104c1e71a5902d605a80b30abe045408981ff0d8624dc2f38bbf0d4635944ed40b58166157c49b81150226027c05281e70c2a27245df81490d5902ce2af81150226125c32a865f03fe190c136846d0666174c29080b304260da42fe85fb070a082428a80b51246244409f81c90c76190410e8d2886d3157c32f82130caa04540ff864308da2efc32089370caa04540ff864308da044c0f389c9029307240a442138caa04540ff864308da298a059c6550cbe157c08a81ff0c8611b4059865107c200041ef84af0c8a084c2fd85fd177e19040dd8a6284270004322811503fe190c08989490376190422d81dc8167197c32a855f07c2000408a834f0692084c0598657066e07fc32a81150c8611b45638a4503ce2592109c65f0caa157c1f083df095e19741b4800d0706190c2368213088e114430c864084270d3c1f08113042634a42314383822a17da1b4c65d069e19541f0845d0cb61124233821395a2045452881ff12de079c32140b380020f841a783490caa0e0c32f855f022a125c254864504d218dc32d84670712174c279852106d2190432485fd03fe17ec55c821312ca0d540594649869e2d4a31bc65f0caa157c08a863708da07fc3214637822608843208001095219141f0834f069219542af86370c8606ec4a48ac70bf60dc42fe8abd0c8f319c5fc46378abe187608a81fe8abf14e400683e10906157c147860a8abf14e430e855e8c4704fc426461d891e130a2afc539001a0f8424183df095e104613a860a881f103c208871282cf059c348441b8abe2f7c20e841b0e29059e33086890cee17940b3869e8c33044c63c40c99aa2032406286568bf30f7c60d83268bef09d40fd447183d611c22f3c0f706d617ec05286068bb70dcc0f786c28b2f165c38e871900ca1c6a21bc95712ba0c2c41a437788da0ddc21b40278aca0b5c6288b5102be01245df80268bb333d448b45bb822a0a7c05d80048b5b0ea461b45ab86ea07bc62a45a59a2e336412c84c08b43280c0e689e086b70d6c448895106a6258a1adc5a111160d6c4a645a186aa0d44444443788da10da110c25904410e36344826f0719024604780910d55166668288868b2704540ff86e50dbe1a9c35c860d0dc2024c051846d1125163e0be882e886f09b42664377886e0dda110c22108ae07622c5cc630f89141e65c8507161115861e283c900e906de2478c4f07fe06dc0b2449f8742127a27ec35f1a750e2e1f287d0868f0fa43e640b7871602da086c9f3021a2e9404b83470ec104363a380970ec204341a3c35f0ac104461d28226821b1d3c087810b055e0b1c086874916121d7c0888a310151044604b876106d60dd43b384430692022c0198750821b025c3b0810f0222042c00984fd163a)) (q (ReplayFast.packedGroup 6 0x1182284c2af08aa0ffa17ac3cb00150a2e089883d10ae216c17a87ee810705e400583df010605c61e583cd0861020e0cf8d2d0af202cc0bc803f0816002c1e5859902e204ac09f804f0f9e020c31e80650cfd020e25585df1032046418680830a11067e205800b07be0a2c0cf817907960f0c1e680750e5a338420d82dd00622a222bdc3e910b515e6059811313ad154e0b4885a85bb17341f4887c833f102c16e863f007e19dc145800b092e0f2c1e686930d4209cc670869b0836067c1968c4a8973281c4fc830913dd0b7614581150352063413b85988517002c1e58593082a102c00583df092e10c421481a907e60f0c2cc85ef071e0e7c13b8231053601542b180c102c60a2c4d8804705b90ede3f581c90fe10e7e08a82771ab50e3e00583df079617bc2f885e686530a2c16ec64d0dda154c5f5428b85ba0a2c07e852f0a6215ec2eb84cb0df2353438842dd8c9e195c1db8d4d05ba0e7c2bc428b82160a2c139826b0df21c5c38886cd065212e410c838f0c3d17f61e583cd0851179e205800b00020f0c2f345f184ee10c22f7c4d904a616622f6c6a9083a1a222f3ca3b0b31130e26188e48bc3190435186ab0c0a027c1ad45df82d22a6a2e6c1131079170660584aa8b2f165c2ccc00b07c20f7c1e18d068b2f2e8426c430d8d121aa4032864084bb07a40f5891e809f190c35e80650d1500fe56b803f0092011400583e107be0f0c1e6804f096506c618681bf0d2505c633580650c7501ee1e58074807f044c26c81b104ba00fc0d383df085a0f44215403f80160f2c26c825d0362102c08a811300e2063c25585930836210c426886b007e05c42e68299035e31340fd888103d217a4363807b0cc9164e1e6800a8ac70c9403844d980160f841ef83c31ac1130e44c88d911a6032c44744ab8956193c2f880590d25113603781150226129c261844d1085130e25585970c9e027c35e445b81661a4a226c6230f01112e08a844a847f22e4048c23f0122189a205c3cf00150ef622d8abb119e277a0c0c6bd0d16107436640d787be06045d740b382fa34b2048c23f01221812049c461012500f608a8d348017035c05983e1000204541ef811307a60f241ea84c3058a0bc41a684ad04f2094c11880d50536040c0c981f9090611342358495044211542ee8c5b047e14141f881b903620abc2c9804d05f20ef426c840b007a002a282c11507be10a40c7841b1189113608a83df089a10a40c7841b043911360dc81b1009a113417e803c889b14dc411421d8a6e2ba20b7c16f0bc235ac2ff41a5822623a456681c91419024e1f0847f043a024c30d86050c26181c226823f0349024e28286c90d461b04226809311d9141608a81130146248c2cc8d6d0122189a10ec7070d861bec356844d1aa6069206bc21d052a02cc28280d7179a130a282c3d50165130e1f083df07920f54259423f9aa608fc309421d843a003414a8299052202cc1f0811507be0f241ea84b30462040c0c58c09068112be00683fe843b02cc1e98113052a0a640b880b3043a158c2e08053042e003414883e1022a0f7c1e483d505e212cc25782f90462130c081846103160aac60484390a09177608a86ad0d46176e05a82468b830a640b180888a0b0f7c21682c307c211fc235841b0a09158e10b80b307a6044c14a829902e201341ef856305fa16461d382f08ac7044c14a829902e201341f0800d08fe02cc01e83d508d62072257c29505220f841ef84af095a0364118440b8816184201fc113166500f601e803f0cf9035e1f083df01ae035425944a9822a09fc5ea446b88d612a4383450582262b3c5078ae511d6072466a446b88d61c2c23486c289ab09fc5bb440b8226185430684d50c010106307867a80130024282403f807a00fc312403d808200f420540418bba0104317440f852e03c2205c03f0bdd010e207840a807f00fc02185e2877b044c31283bd0491157e08a81ad0319102e341840b0d09136608985f30bc617c42f684d5856a092203dc13f00f512e66a683b70b2112ae255863f00ba177a255c06500b61792253c1150226247c486813f0f39129633280a50c75112e0d5818a877304f427642479876091c51c83711489091e1b98375146902d60f481ef0cd102ce12380b5016604541ef83b9183e0f4426883c709b21354698844900ea129432186bd0d160194424844b094e176c1ba8872894f14dc43c44a5822a1294052864f061a079c0f58cef06e228e2252c115187635c46ac444b87a21af432184d909aa1124345807500ca163c4194449822a06340c781ab00e10ee600083a317250da62f385fb0bf9091e059811509a207fa103c63f0142180a0dfc3691a5902d632a80b307c2081c0df84d30c161b0c23f824701690da66348850816b249c0df82070166134c30586c3016a1b4c32a81bb0d5a0da406289bb0c690da60df82070166134c30580b50da61b0c0dd86ad000223c44dd80da837f04540ff86c3037e1c1c1b483b907f734b40f48936877306fc383892706d304540ff8448848f027c1b441bf822a07fc36180b50da6195405980010772091c252870301c606fc0678cc8848f121408a81ff0d861b4c1f0870907f61ab422f81bb0896091a1fdc655022a07fc361809f177e18521dcc207016a1b4c32a80b300020ee425283fb094e26ec06d8d5d0c69) (q (ReplayFast.packedGroup 6 0x347a02fc05f0fae018c601405f80be15c403082bc80bf13c402f813284370bdc10d831305d5086e62282e9043508e61b78a04846300ac400422986362f8a107c2290915081650589e8840332a42da85af03e314640f6c5b9015507962038b7283a308ac25b839d094106e641b8033109506c61e783d3058906ae0f08d02833f338c1fc419d9902214a0cdc3c7025d06161208270829b0c9c0d84145999208f209dc2a11a3504e613980fe825f10ec666410d80062e5a07ec3230581025e04b876081d704343ae40e7827e0742061c48f0876117412c8cd88037006c68740a9853605b40ac8122806b0f3c24140138b020dc42ad801301ee02b405480b1006a16042ad8371002603dc05480b115ee07dc64182c702a222ec44d82af00af0fa409b40359152079c45c401386e2160457b8b7101ce004c0c2803500ae04bc0738cb9006e004c0c280350252160457b8371000e07dc02a8089118a2bcc47083e9033d015e0038bd3025d00d62c083710afe142c2ad84fb016202ac05481e10ad60b1c1578035069e026465f8139027a004403b8057007201c40a883b6806b00dc2c0855b06e202c405581e1015215fc28584fb055e0ab465c834f05e632fc0e18035011204e409d813d0022015c2bd814c806b02c42bf850b013232fc12285810ab60dc405582050152030c135810b03c2160c2ca84fb15ee0acc0758af3057a018407e80350a5e14a429883d9078213d42ac8145002201dc2e8819d00e2104c43b41458ab2070c09e8b1f048605140928413097103ae27d80eb00ee015c038815110d6065e0e48842830b160457b8b44829b30540c2814d107904be413803100520a6445f40e78b022bdc5a280130b022bdc1b8855b09f6039c05880ab015204bc0cb80611909065e0fb8151107e064e1f4886c825f0784038807701d7308400840e783ee064c1f488d68113061c03a401386e2160457b8b710026160457b837115ea156c00381f7066a01e415d80e703ce07940f781ed057a07c4180808d119a2edc3b58ab30ed20304058807500e202a40bc81ab025e03f409e81410a520ffc1fe8559092208e44328bd880f307dc50a40138b022bdc0098c84806b15fc28585810ab602c404c8cbf015602a4122826b01fa148c075401386e216042ad84fb060200d4016803305be00c41818089115202c405580a904d603f4295852f0a522c8427a8197058e005c00981a100f1065e058857f0a160abc156834f013232fc67b8205048a092c07583d90ab2065c0388844832f02c42bf850b0b0616542c084fb000e01dc5c08011091a066c0a28b1f0826271a044c58115ee0aec16380e7055e079c0f281ed069e22e42bf850b0b022bd42ad84fb0162026465f8cf70152091407e852b0a522c8407583d90ab205040978197002100d601a830106e215fc28585810ab62bdc04482bb058e0b2c157834f01ce07b40f881b90162026405480c317e107c657a855b00c2018c054800f025d06e62c0837115ee0aec07381e7058e001c14540e795ea156c055800f026102261b888a90b02156c27d80b1015602a4030808906220b2c1978012811309ac2bf850b0b022bdc2be84f701fa030c04c834f040100d6180858115ee0dc42bf850b0b5e156c0038af3061e0c1c64182c7059a0abc1a78089006a039c0588099197e02ac05482050392073c13580c3144e03f429684f30aaa083c0f8846f145a0fa464c898881cf22bc1188824806b160457a813f025e05e40bd8075104e15fc28585810ab613ec058809901520044061803900f200d428140898b022bdc64182c7055e0d3c1b88af30afe142c2ad808901ce06e40588099015602a40f680c301fa00d429541b98372228465c87f28373001c0dc828a853332e43fb428b90522344118c07500e232e45e840e78b022bdc64182c7055e0d3c16683710056039c44d88b90373161c2a7858115ea334a073c5810afe142c2ad84fb0162026465f80ab015200e407381c303da004407e813d09ee04941ed4089855e0d3c2bf850b0b0213ec0448825037220ec0588099197e00e45dd801081130ab42bf850b0b0213ec003807500e206ac5c08089197222bc24689c2833f064c0dc807500e205fc0448cb9033d06e60dc8cb90fda05443f541b990820544425419f82a222820c9c1511139035e01889d0807f18f433f805b0bc5002e01f82f501ae0154205800b07be166404181710b81020e08a8298807f0bd406b80550106067c01f840b001604541ef8497079a17f40c786610c7e1a4c34d841b0d420b5419685d517d5035e00583cb0816002c06b8193079a16640dc807504ee11220dcc115031e0be20c9c0d70106102c00583df07860f342cc85ef0e5a2f6421c863f00ea1a4c3508293032606e413982310bca030419780fd0a5e13d403c803705fa0a2a06bc40b001604541ef80d705ba0f0c1e68599071e05c4396827713ee06b42b1818a85bb002c1ef85fc81af002c1ef85fd08160b7403a818901ae10540058497084a0f0c2cc85ef04620a6c060800d06510b76005811507be16642fe8171053309dc5c3408380160f7c0bc8171081605e417a80750106067c00583df07860f3426c85ef0e5a0a6416e82f98836217216ec5ef08720a4c63f80f50bcd0a662cb840b02f201d41f0811305f2142415582dd083610e414c83f103ae) (ReplayFast.packedGroup 6 0x42600581df0da204741f082831a5a06c41e781090da609fc35b803503ce02d421b428b9a5a002c4d28225019e1a62064c11507be063c2498af11a7210a202dc00b03be1b441ef868d0862353c020c06510b900fe01f800b03be000402083350506016c30486d10c8a032436a83c3078e1b4c36e80a1070a0a2c3468065105d0a2e08a818f051610541bb86b6846f20bc1cc892a8193000400581df0506191436880c90d1a01944318839073a215a064c3910002002c0ef82830c8a0454249828b0d6e027c064811d0002045447b8145105a0c2c1be88f481930324078862a80b70104141803f023a002c02d818b046e0a2c69681e70d7a190c067899910720c2c1bc825485170454166423780020f841c8834d023a0f7c11b822b093a20e41e684310d4202cc4cf42378316047469681e707220a0c0058001022a2a3c43189a5009e033c0ff864f06fa0c2c12a418b823a002c478822b1271016e0208283051620bc15a83c30de6195c02d85f50316019434c418b822a0f7c0c7818b046e112a0c5caf1022a124c08e800b03be044c0d68d39031626bc35742b5905e010419a803f00160f84000811507be0d341628255078e0ad40c7849315e210542148d3906c20e66185892c86c3000437886bf0df218441c28376856b0f7c2188933061e116a145c04105060474005811507be0ad41e383c31a5a0a2c2cf8cad0862081c176822502fa0cde115883885db0474005899f04562a92103c2070d2d0b362cf8cac856b010414183e1000204541ef834d0de6185c32b809f0d8a167c1e68cad0e2210c434c8065083a2172141c3e100020f241e7834c808300fc00583b31a5a03cc0d883cf07aa042413f82830442185c362870301460102079c00b0766077c07982718daa088600580f91a92269207cc51d0016344a079c00b07660474079822b151e2a6449c8863073203e432b40f39a5a002c1d9811d022a266c4d288f1133220e41cb81e70de6195c36280650b3e352a01fcd2d01e600fc1ef8c5f05e20f2408e828b04e103ce01f83df0442317c17883c9078e0bb41f08115022607fc2cf847b195a00341f884310c16106c147885d095603cc04282f703360b32138c3df18be0b1417883c707c20454020818f09262bc42148d3907e2120c23589368083002c0ef83df086224cc2c786930d1a0954187882e807f0f7c1108c5f05e20f241e382ed023a0f8408a803f008200840da808505ee011c1388429031e106c42e82b5066e120c027828b03d225b219bc115022607fc10b860b03360a3c166c36103b2024426142b5822a00bc4c5427187be0bb4020802105e2088401f81b5010a0bdc62f83c9078e04741f0811507e611ec0ff846b04e20ad45198a451246032c4c742b5822a07fc08e82cd051717ec0f383690e5d09c643d8c1910e1010601f83df05e20f241e38115022612242188d0f09562174670841a807f009401f8b6307f900fe01283df0442317c17883c9058a0f1c1c8811302de0ffc1fe800d05160ad465c8173007e09c4020877a807f044c0b982c507c20454255803f092634e41248d2d0906052c0d3428b858a047400581df07c204542a1828b0956124c69c848302961adc0d38254856b0474005811505aa1f6c3da879718561f72110c3df07420bc20d3cd5f0d7904761ef84b9023a05e40d381bf09f60f1c21841a7823a05e42b084b8823b12e41e184b9078a002c0ef811d09ea1b740d383df0da208841f886d70852105c52f4221823a002c0ef86d10da612e45c686cf056a295a0d3c4b9078e002c0ef811d0da60f8423d833714c504761f0811509ea13dc27d811d034e11ec0ff846b14c5069e205800b034e0fc420684bd16c2123c110440d858a002c0ef848b0016095411f849b09421c2211fc70b056a1b920d3c4b908de0f7c17683c907420b14205800b07c204540898429031e1124038828f04fa03cc0d384830442074411f849b0e2a1034343423f822a1c2436586390cba091c05a80c513510886006811304420dfc62d823e823b002c27a84610816044c350846709361a7c5fd82210cee047434444fb878a12e2233c4f70d2e13d41f0847b08ce298a27bc3c3097113d61e384b889b31a4c34b82b50d1d12e627a846f09ee13ec26c87030972296c1b8892689eb11bc25c840b09ea264a27dc3df06260bc227bc3df0e5a11ba27ac39b14b5136623784b90816002c0ef89a704aa2adc1cd86d489730f8400083df0e5a0d3225bc6a10d32127434644a18016077c36d86e3056a0952245c6d10df2126c37b446f997a264a230c1131395104e1ef84310299102e0058acb0016044c1f489e283a3297467f899c8397072c0e843f9811630e45f243db90ae05f450c43d9943605f442c43c18016149a1dbc3a3149d09665fd84c104b2049a12aca571956265a0bacd4304aa05d21c7c35f087e0d12194c1e71a050c9e0938c17198506be0d785bc86470f2c65a43119412163400b43078b6a0c0e28c8a0885f3002c5a1403587aa00d217ac3e913390aa619d856705510ba64a783e912050b7619e8b0d14110b5653a8b3913290b3601788fa839f073c2d042cb94d60a661f38a9085171e443dc80cb0f4509c63f78553107909ae0ea829a84970d94157424586de1672121c08b16d509061b78bf2847b0dc4056406380163172030c3dd0922))))) (q (q (q (ReplayFast.packedGroup 6 0x8843864067998e25ca02dc5ed0d6900f601e803f0012002c1f0806500ea01ec1e883210082339c12a861d00b50196004811d07be30241e783d507a60bb40c5830b00cd00f6004803f023a003401e82ed00ca041c1ea83d30c16062c033c20903010196004803d05da0fcc01f8055023a002c1f0800100ea0c041f883d100f60c6c1908d3f0ac234b412a81fb00b60784032834f162a03e4132817b012e088438886570cde0cec27281390b0e14a42a78d3d037901961f0803f00ea0c6c000800b00f634fc1e880090642095402d811503fe002400582af05aa07ec01f807506020474247818b01962c546028351136900f601f823f07be3022004c195007a136c004403d807a00241f08483079e002c0ef86dd007a002435b826d08ca065420a803f00aa04740008645099a175c2988d2d03ce0cc201ec00908ca065420a803f0016077c000811500ca0a2403386d900d60f3436e803d0d1a13340c485d303f208641ae860880cf002400581df08ee019c36e406b80120f84242847b07a200240ca83e1090a11ec26e8065007e002c0ef8115061607e403a8217084a199c0d186d680cb002c0ef806b0dba0f5400581df001201ac36e819509ba182c000800b03be1914004806b0dba11dc36c84e9079a1b4c2328195082a00fc02a811d0406086410a860900ca1a94036826f0d1a109c21286d10dae0cb42d3406d821603fc29685290a4215640e2855680d700242328195082a00fc08e800b03be0f840008115098a139401e868d0312019c36c847b079e19140858273099a174c2e784f303f2080c10c82150ab2182435281c71571019e0ca803f0016077c01e868d0312082a01ec4c5032a00fc1ef8179064a10c2004c19507be01ac604806b032a00fc08e800b03be0f840008115001207fc35b83cf0792079c3698b7b069a091a004c00b03be01ac01f806d0da2019c2f5832f00aa000405284a9007a1354304800d0cce1b640d08008814b002c0ef806b007e01b435b800b03be01ac1ea86dd032a0f3c1e486d3186211b4109406b832a047400581df07c2000408a864500d61b741308427079a0f1c60f86d30c3a0d3461886b7048e02940f4821284c3065401f823f864a01d2035c00b03be045411f82830002002c0ef864504e6065420a803f00aa04740f5846d08d204e436986d90a6200342eb807b0ac601ac1e18c31056908fe000800b03be19141398195082a00fc02a811d022a13342eb8531027207fc10486b6832b002c0ef823f032a09c435b8261032a08fc01f83e104e2120c1ea84df089201d2138c03f06160b320cac23f07c20654138828b87a2120a138c00b03be065435b826184e20fec08e4195847e0c2c11f83e1032a1874673820b801a182a0cac00b03be08fc000864504e200fc02a811504c20a3c148828104fa03fc34685290a62175c0ff86dd09ca042c00583e10226119467384cd08321b5c1f9812f0cce076425f81950d4a168c10542718016077c11f803f023a0f840008d2d03ce1adc145830b059a0f1469f8270861704540ff83e107aa09fc23d800d03f10b3616680748517002c0ef811d1a5a079c35b803f07be0a2c17883c90ac20b3613e844885170c6c01f428383fe1ada11fc00b03be0f3436e83cf079608fc346844905261b44141841708721b5a141c00b03be08fc34683cb079e112413e86b705220f3436e80010c8a09cc1e186d507be1cb401f8055023a045415a89870bae079c2988138847f00fc0bc83cf00f508961f0800119e507ee08e800b133608ac54c40658002019430441b18bf60da430a40c9963604c2032c6d30142191201fc065007e03240d888390016269469681df07be0f146988319133e05f425b41b1819200fc08a8319031d032603280c881f3088434c40c583ce062a032c11d007e002c0ef8065018a0f1407c86d5045603ce0198a8e818b047401f83c5018a08ac079410987de0b52079c00b10c600fc08a83d30632063c17680b3051618fa062c03f00ca0f14696800b03be045436a8319031e1a34062839b044a2a92062c11507b22a4a032c03f00830f840008c0e807f04740058113008200fc0848cc7045601941e4864f018a18c45a486a90392232a01fc041001603cc12a803f023a06c441c830b133106c6005822b151e0c2c43140f3807e0de416283cf01e5042601f80c9966a2662032c6f3007e010406782210506193a01fc03f07be0bc4020811d00160e841e383c3058a095402d80c908621a4c17680b3066e218a01fc3df05e2010401f800b07c204541e182c507420f1c12a805b0432032421882ed083601941f8847b03f60a4c21c4065847e107426c405b823a0f84241818b00b60824361405b86e20dd454b40418016077c368805b07be0bc4032868d00020f1c1e484311a9e0104322406587be016c17883c70786002c0ef86d300020f7c02d82f10792191408e83e101921adc24180a507f5016e00581df0da20f8400081090c8a016c1e18b8d078e1b4c36e806501921adc24180a508da10da032c05b00160f1c1e183b30002077c08486450da20f7c34684311a9e01942e683ed07de21fc69b886e80b706c41e6803f0016077c00081090c8a016c57880bc856b002c0ef86d5023a0f8400081150996133424c846503d211a436d89850db20dfc1a541b1800204241f0834d01e5) (ReplayFast.packedGroup 6 0x44c21882870146075c18684390836069424781fe814700241d4801907be10c4149885d00320054049800b08360fcc1f88025188205bc3c2877b0efa0c24245403580120f8401a40a1801200040884035820a182c01a406782260774004800b01aa094403385e080b7044c02d83ed1135016e22380150126044c0ee806d00b61bfc22786aa80b70054223806d1aae024c08981dd00b602841ac835506ae073c00a8d57001a125404986b309ce181400a83e101460f0c1e384828147119400c86a9001a0024005800101460f3c17d80e30c821ad4430809f0719028e00c86a907be0bc4232810f07c21ab424180a3188e136c4ac830512c1028635186cb08a21b02036c00d000201b41b282270929016e2238015001a006400483e1000204541ef8479007a07fc0fc82c508ee0a3c13f827d01b6038c03a843101ea01b41a4805b082606fc584820706b61a5202dc01907be10c4089844703ba073432086ad00b61814050893280db00241d28364802b0054036811503fe0f841e783d508f501b600a83c9002a01b400483e1020a0f5468f801d020d01b600a809307c2000422f83d5079e347c1a6846b020e0d9403640458226096c0228652802b024c004800b07c2000405280dd01c6218400a8251137608cc22f827b04ea11f403b801907be10c403a8115019e06fc06280ff03d20c342bc80b301d902961e183c70149041e08a81ff0002002407183cf020d042623e810788d601da07fc38903d620ba052c3e1022a11ec0ff80a481f3002400083c704f6038a062c01900ea044c3518181009e0312067c6a10d3a11a43454077817a01da052c3e11a3e02f40d880a4818b065c41540bd803200241ef8b008127002c04984c0812f0064160803f034e1e62049c0090002097c1298cca80d31304231406784ea08ca02ccd2d10b605f454d404185260a5c119401d801609341194019812e0f2c1f0828b00b200641e583d108d60f4c020801d06ea0dcc28a8368803b01a41e883df0796016423583f100ce0f4c00583c510c210ac020801d0032024c36386cd0d161064253896118ce0dbc4aa409380ce0f4c00583c510c2010408a846d0d421c440958247124a246c48f831306420e5c1ed405980ce0164037c015017901b6004800b07c2036406a8d47012501661e583d30189007603483cb00b219941fb83d108d635641e980670362005400e80be80b30f4c00c8069079600240058001078a0f4403380dd04a208cc14980591ab211ac23683f70ce901660d8806d094900661e5801907a21c2a00cc06907961b0c005811507be13141e280cf0cda006423583f107a6019c38288610d2e10ac0958419123e07ac514401980d20f2c067866d078a0f8426284830d86002c08a80ff01f2019c1e9801510c2195400c86970be601bc0958059109d03fe38180090016000408980e11a8e34ac356824f04a61a04384811909322842067c3c500d20f2c26280cf07ee11ac07c801d19f903e638183e1098a120c361800b022a03e4369849d15a6294c0f3897081f30f8426284830012035406240cf801200041e980dc818b06c449b406980d2315c06240cb83fe316c23d40c587fe316c03440778a6e2a32035c2190c1501a61e8806702260454034807700d606d40b2800900020f141e980dd04a203142df80f4818b019c01e83cb07a606c400583c510c2002400080dd07c2120c035806905860f7c650804705de17e421583f3014b11ac109406b80ee01a4005802100d62cf203bc01500cd01a604b83cb00ee031403481b1004a0b0c08a80cb014a0154020800f048e02d449b400f8cda185400786e081970f8414540c580ee00941e5816f014a040c0044077804a01dc0b783cb012e0f4c052c1b10f25025e01e806680f700f424140778016021c035c293052e08cc033c00900020f141e980e280cb010c37440558c66181a01fc11502961ecc08a814b096900f6208801580160a4414a82328013002c08e803f001234b401e8179002a0c040c581e700ca0dac5b2805480cb0194696811d0012062c0f3803d002a0c040bc800b058609545b28371008207ea032cd2d023a00240c581e7007a00fc00a830102f2002c16385c700ab0c8412a4015807a015413e80150c1604d425740559a5a002400580150582095401e8179007e015408e83df0316079c35e81a706d60f341e18a3d0d9a0bc43628267093a033c1c989b70a620c242eb84ca802b019c69680090016005409f806b05ae0b541f78066802b019403d801502c601aa00ac07b1a5a04740048065007a062c0f38179025a14fc27f82c7007e0fd400a8077072901ee033800900ca00f40d4800b167a0b5c084406d84463512032cd2d00120474062806d00ca0b1c332803d02f234b4004800b07c204540ff860b025a0c7c26d800d0a7e095423d856f17c1019601e800905da11242af83d500c901b601e8d2d001200fc02a811d02260a3c148818904fa041c14282ed0cca18ec03281bb03ce07a40f183310cc614b41f881d909e619cc223848680d7002408e800b1ad21e92032c6710cea105c335403d807e019401e8041007e158418d80f8807b00fc1928009007a0bb420c806a80cf002408e800b0226019a035c041007e15841e8831b04421c4201ec06d008201b401e806b007d01b601f806580ca01d2035c5610636)) (q (ReplayFast.packedGroup 6 0x275a09dc441011d04e607f8230826b03fc017883c825b101c18d8590823b07246788240810f08d4207808681ff0474203812b045203fc08e412b87de042a08ec02b02330fa440b411587d22a42089c3ed152900361d5800c821f0fa454f410b87d229b2084c3e911c5041e0b487f682070d3c5d240ff880e31141f7802f032503f620383a717d903e6015802f0fdd03d61f683e915bd03be1f783e915a903b65ab8a6681d30fa456240dd858e0b8c17982ac81b705f45b340d9805a1ff206ac43b091e347a067c3731821032e0bf8152818b03f455a83f50e4102f657b8c8a816b0a7404040b389a214e2052c35f0b49028e0e481bc800300045ba40a18002079204fc0011721025e000813a812700045b740918002145a047c001164d02160008bfc810700045a740818002157203dc001116d01de0008b4a800b0004002407383c20072037c309032101ae4b9806b133101b61f489b880d70fa465940658b5e0192033c41f0a7501965d8801c80bb0dcc02c405b8afe142c65f4059860e11ca02ac36f0e7d013e1b881e70a8101361b881e716a9011e21d848f036e0ffc10b8d1e808b348c63a8b7f1765010e187817d178101060e4835316a900fe0008532802f123c00b812e807b00041f1403586ea162428d8a088043066c1c7401f8186075c66c401d95ee2bd415d8c29026100660588146802f11fc140815d03f100560008bf4801f04c429f84ff0a32005c5d58a08801b111417f82fd06be101c6988ba280170fa454d4001801a002c1ea8cb70001002e00783e1002a003462d8108801307a40f3895c80030024005800101f20f1c2e14015801e00341f0811501960034140806a801f00340008009079e0f0c03780e2801b0054021800f07e601340898115002a00340078043003e05941fb8021003205dc1f9805b001200041ef839f085a00741e1808505e20f3c1e6814d01ba106c1288047168e075c2b280c504ba0874050848f135a0694033401d801e00541fb801d00320b1400a800f07e6010c13a804e803b010c00f8113022a0054006800f02ca00840428019058a0fcc1ef839f085a002400583e1000208cc00e8c0704a2014c01a80d905e20d340a6833300da123c1ea84d5083601dc12e85050bba181c0478628806b00641ef842d0012000406e803d078e06c420d8932803f002c020400f803e009400c8043002a003401a838307fa003c0418b6302de00fc35e85e90d1601743bb400f808600540068035070602f400f802500320b04004800b022a040c03a886107860e940d880970426003c2ed8054806b010c00a800d0032002c1f08035008a01d4026827710c2112421283c300f5011600a800d006a007c012804300b60064022808316c605bc255848f0f0501161fe801f8086016c00a800d0032002c08a801f07e20134022848f006a03a40c7805904a208cc149827b010e106c255887e80b3005400680430c32016c463806d0121013600c800900160f7c081807100ea09dc4308449078e2e7a022c045002a010c0068383003e0b6424a822507020fc405e80930032002c1f0811507be013c119801d00e6124c128824f08c610b4026872702ce019402c404f808600641ef827b04f209dc218841b009e0f5a022c015003e0fc402180190012002c000811507be0b1413183cf07860f342fe81ff10c2037420d807504a208cc149808709561134419863b0cca027c2ff401f808a007a039c00b07c208cc00e829704a2093c23180850556014a022c01500860064004800b022a0f7c0bb83f105ae01140818075010209dc4308c6b0319011600a83f1017a010c02d800d0032002c08a83df02260114119827b04f209d413b8429083605340eb80c504ba087424780a100da06942f0404f817a053400c83e1022a0f0c42e84830362013c280821c808b0a5c128824f18e20212021c015001a024c00c800900020f7c02182f101c601cc082810307aa0f3c01a860b058a028c01283f10089028e00a804300e60034000800901c6040c08280e107ee0584010829b01de0212039c0430032005400680a507ee0fcc59e81a9036a01cc00c83df085a0bc4160814d00020024071800b07c204542cf83d508360f3c01a821d069a097436686c50d6e1b0c0d380a3093a0dcc56e40a58002002402180e307be00641788015001a024c005810502060f541e780350c160b1402283f116c605bc01f86cd0d8a1adc0d3849d0fc9011600c811507be10a40c784130836087412e86bd0c0e1b2c36686b70cca1b1c345810f042206640c24043879200541e1800d0032002400083df01b6010c3058045078e10c421483f3035a0fc4012829b014a03bc5be4045808600541e18009001a182c0d8800101b6024c1f08113017a0f1c1d28483092a084c022825708c5028e00c82370d79011600a800d0c160f84241801908920b1403a8413036211642ee8115022605240624043801200541e1800101b60064162800d01260f841478293014601c403a8189008a09f41428483036202f41d28495042602cc22c85dd01ea011c21c80cf00861b9c35d80b51a59033e08981b3121502ce00a800d01260f8408981d708c5028e1e3829307860064162811507be028c13e818f0852029600a83f307c2120c0d883f1188200940b7809681470a4c147805b002a003400c811507be) (q (ReplayFast.packedGroup 6 0x61c60a81e1035608fc4608a5b0f9624bc0e48d0307da0d3c00f8a94847f06841b8827b055a232c1cb827901ee08fa156c371055a0e5c60882850b0e1f0c2a780a2855b0dc453287d502ee0a141708c8484f722fc3e48a59141207241b341ab84f601661448059055a230452d87cb125e07241f68a95003e03541a781aa855b349c02c829f85120ab41b8829f056b22fc52c81c907da2a2c00f80d5069e07845aa42ad87de01dc494429f831634741f7807714dd062e1f7807714e90166693818b152e2a4c4608a9914b61f2c02c892e83170a441b8829703160e5c68e87cf118a2a8c52f81eb0509062e5528aab14ca0c240c5429795122a3454788bf04022962148c92d126e24e4037893284f7061c192827a851701fc643428993a60184693828793ba27441cb889b182a07840c38c0d0f5223fc142c37105b90a0e5188a08820f041c4614281869e007a13fc3e904e509ee26b807483ab0754231427986e228ba13bc31b17a509ce20a82608453101c114800c84e30d94158426f87ca27ba136c08b00ed09a61b9847084cb01844e7426183c601843c689ce841f0d0c08641118116044202cc37500b1062e107818a84bf0b241a98a04840307ac100418b980a062c64d425d861210ca12bc39b0456128a00fc155003d03ee1ba80fa81b72bf429280da84ab0eb41a683cb093d0936151800480c301840f1423186d62812030c9d700c2272a10ac375042901b659489fc80c301b44e8806103b201da030c9d300c201b44e889bf11fe0c241b881e7190a05dc44d406193aa09344e9823100da2744184825513b60184595425593a20dbc57988ff113607ac0bb423180da274414e840913ba2e2403789da80c30184247801f069e02cc1b585ca80db275c4ea806d05ee0f944ec8b9519722c244e982c7069e329447f406d93aa272c1f289d9046201b20c8c31b16f901b64e9806d184e277426487a911360a740c888ff06e201644ed808100c2007a02cc1eb00b106464e9806d184e226c1a788ff10ce16042ad85af13a613243d489dd01620dc40558ca903c203544ed406d939626fc4eb806d113627744ea83e513b209544e9825713b6064402382c711fe096e0f38c8306e205da12bc1e906de11cc2da85af0a3216e40a388fe84ab0d7c5848231900208c4129c08b075a13f2128c24d13a9093e487890a849b0f944ec423799722c241638a4284670c6c2d6419185ae064412540db861e036a118c02b12e501760f5805c844f00b43fb4225805a1db2110c3e91481087614f82130176001210cc02d1001076e2a78d1083330b6c0cc419587ee076a06cc0d9032a266210bca19005a201210ac1ef00b1084e5ff80830f1a063c3c6821307ce26ca109c03313290846016880e84172f241b58a0882ff34640bf40fb898e03ea104c92107ca24720edc125182612440ed420787161f32102c8a707ca2292101c1e90b910606018818083f724c41f2893483db2b240f641f5824a1d5c09341ed95620f9455741e59ac608120f1c12b137907765258a7282fb102401e406782fa019c57e41d9811606620ebc03110a5073e1f68968838f133c2a841c584d20efa0dfc43b199d01860fa806083770f7421040d9806603620dac3ad07f1000615180008207045c08141a79a1228520bfca7107ca29b20a7cb05029d05de2b68af7163a07b2085c34f19190046058801081c7040407141038bee05dc0d3817f00da04ac081803300d6022c0198ceb125e079c276813d027e1f2c16b8b5b005a2052081c12b021617dc0bb81a103ce0dc4064813f0236040c1a341a187d224c2085c10b0f1a058a085c1a700da0684035808b0bee042c0da41b786be2e920daca79017629aa0d9c2d716b5042e0d381f70215063e0c78a6883632b041f38aac835b0fa41f788d683532ef462641a780ee04aa0d2c11b0261068603681a0834701ac0d0c03302390666019806a819b0334035419780662a120cac02b102501ce267848f00e5064e1f488b4807f10f401f419185ae33920c7c3e7150d040e0818b54819304c4064853f05c216120c6c35f17ad062e07b8b02830b0f9c52a417f82fe05da0c0c85b07ce214a0bfc0310af505ee1f483ed153905de036811c82df0fa446e41678f562f0a0b2c3e710b50586151806282a7342c52a414d891e04bc5b4847c826b100c0474073980211f41b58072823b0fa4543406d80da04745b5806c801b11141d5840717ee0bc400683cb068904762228407021901b6036811d13a501b60368c99063604d2036c06d026a03fe20383ab06360bc2036c0ff023a01b209ac0ff026a05345b58bf701160bdc64e414d823a03fc09a814d19620bdc651414d87de101c62289aa826b04740a683b1193204d408a414d81fe20e407f813b80521ff209ac08b1869047609d811d026a32c417b89cd1a4204ee08e813519620bdc0954135823a101c62281530299047609d811d0636326208ec11d026a25ca0a6c135080e0a844ba83eb05f225ea09dc11d176a20f208ec14d02c2101c09d83e914ba2a7c08e88c2829b053407e816387d229ea0b0c161080e0fbc45d8a55039224a40f3837115b606f20b0c14d02c2326418b80ee82c304d464e4153826a0bd20a6c119005215ea09cc8530052203a09ac14d026a04e42038228829b03fc4de414b880e023a0a4c9cf062a) (ReplayFast.packedGroup 6 0x9260e388bb14ce29ac0e889288337066c67382ea845f123c59b41d9950a29dc45f892d03a3079c1b883030275071e0e3822f03b207441098b56848315bc09d41d9838e0764117c3e7045d08fe21f819b069907660e38c6303b2342c19a823f07ce00ac653423f87ce0b2401583eb11862a7421f899d075a24c41a681e706d60a0a117c02d150d076614c81c719f60d4c60c81d9005a1f220eccc3f005a24b20e8cc190531071e1f38816807b0a8c01e414d829a01ea0daca73125229d45c58a6e82cb00c40b241af8a2220ba0d5c16d024505c60fb892e823b100c09484cf023a04bc0bc81708347076c12041998f1a05860b08a7a832f2a9c1f28a9e83272a140228a8c83170aec15c836b06020f5a0c3ca8b07ca2a1a0c1c9271a3a297a0bdca870062216a0b9c127024a07d40d780e082d3057c16b847482c72aac5418045153105861f28a7e827714fc2a68cd281bb03742a240f9827603e20abc2130b7504ee017813a829b084c5dc41498016271200fc01f018501a603480c28177084c05d400b8016030a087c43b0299035e06b883c807f101c01f40d7821e273c06b810f006209cc0a489fa81af0c5406b415584e62832087c031021d047621e84cf091e053423e8301038d043e0f189d1021e018208cc56f029d04561518405007b110c01e41139212084c482410f83e62ed2086c273121903e607c88388083084c02040f387d20fb447340c3818603cc41e40c383c6043406180f301ad030e06180f303e60182086c0f3176903fe045801481f7290c15840f38af603ec07983e907de09b453640fb80620fa454881e307d203ec5438405188a00a440b40fb87d2030c5438a9b01f60dc449840fb861e172c014834f1612205a07bc081152d03761f680dc810f021c39b823481e715ec01782f481bb0fa43f440c38186037406b883c81bb030c139814881970d7c58440c38186058a062c2f7075a06d41e58c3681871e340f1406f805a296200fc00b003e024c037806b006601a4005801f0126058408e806080df002c034801f02c20184005806f03c5027e57982bb0f9e0b24537406f97ae0d7c0bd401f8016027c037808b003e030c0d1401f801601bc00f80c500d1007e0f1801f013d031622184090219007e005801f02f5027e00580610186027c0ec80771379027e062806080d301a40cc8083001501a6034809f07da2ca204fc0c30016084c1f6806104dd01a6034809f13fa0fa4573409f801603fc005806f0116084c061809f14c2084c1f48aef15d62b7c57681d101f625a204fc06113e101a604f8069184e047204fc069184e002c10989eb07820182034c09f0186032c60a8187001608bc1478c97032610fc1af80688197027c062c0c313a1027e04f800b087e0a8c0be409f8016007c0f1406f849a002a00fc35f1612132418d83a117a60f3c1c7400b803e0fbc0058a6d07d2007a005c78d0015007e00580c504c1002e037809f003e274c0058cdf0225007e00f809f80de002c04f80cb19be29844e540cb80de002c04f80cb19be000c0318c1503c203d44f88905113e1c942e240cb801630540f08cdf0006018c0bd89d913b60dbc2e2889a813f027c037826502c6078c1f4817b026e015454f87ab118624c40f580a2813f17dc03089de80df01dc0f1405987ca276404f81e280af0dbc2cd401f822a0162005c01f0016045200fc9d30017007c00580c50256098200fc78d0017002c00f81f700de015c533801f03ee29a452a8a7503ee22ec49483711a3a30445378587182a153c0f080a280df015c0658c150e42078409e80dd14ae22f449581c909d601ba06ec0cb00ae002c60a81e101e630540f0810f072e06841b88279182203dc2c0858301122bdc2bb830101ba0ada087c92d06e2132413d40f3919624e454784c90559032e02b81630196002c02b801f01e60464087892682330dc468e8c11002613243e7410f910a0a441f6893500aa03541a781e1169a2bfc05140f3925a0dc415a82968197041c02bc9cf00160a1c130400b83c6002c065801f00ae2c22005c0cb0bee032c0b180cb0186041c079800b003e043c065400b80160fa44ce8257153d03ce06580f3003e043e1f683e9026e015454e410787d22a82079c0cb018603cc0aa8381021e04640058173098e055c1b781070e7a05a452e415782e6092449583730e79041e263817306de1cf40838169040224c20aac3d1179e138a079c01f019607dc4658a8314ea2aac5328939039207ac3d581bc81970984061c187063a1014604807480df13243e3405980c227b202ac18301960554061829a803f01ec00f89cf07de01dc533404187d22b8a00fcd27003e01ac0cb801f1a4e0104035805501e600cc1cd88bf14b208ac0e48729160e0a04545405580c227744e58c1503c2319447f4041808204544e94041803e349c144806b008200cc1f784c914d10106693801f00d600cc5468a8f13321f241b785b30b022bdc03b805514d1007e14480771946007c0ab80411a4e0a7a020c01f00ee0a24693815700822a1454b8a931532296c12e892e80830a441b8829703160e5c68e81ab008207ac551404180b2010446288cb00de2322020c0410356028c2a68b05182230cc1b78a728357297c0378a6280832aac532804114e9016654688bf14b229a4020c36f0081007e1448d2700b2)))) (q (q (ReplayFast.packedGroup 6 0x48a03fc0230272017402b807302ba02a4094807f016603143e38a8103d200cc4cb892b031a02c453c80b9070207fc59f40c5818a03240228a93125e09045d340c9952e053c49b40c5804610f41af818d07462e742b685710a9613c401981fd134502ce1498439087a123c67280b309a63134163836b08fa04f40f0854112560c443e340bd89a604ba039c15d02da06ac093815904d5015e011805d087a04d4076802300ba10f409a83c102ba02a402b8039023a0594535885314e6348c1224057804604e402e80eb087a04d41e080a90596015c1f383530f9a30fc4984057804610f409a840302ba1f14019899500e629cc0f481db0406161c2db816b045a015a039c023010a105421e848f099e01cc097847d0a9216041b581e116ba0704064833d037a16e40a18141038a1882054ca5702720174054815280e7008c21e80728153008c21e813500fe05743e18a5f061232f44c98927031a296c1b88c850ad215b427c850b163a123400c8a0902da298c0f0822e80ff31440af8b51174a0b5c5de80c480bb01fc02e803110a9017602e807f01d9017603f81110272008c14e80a908120204000805d02be06ca02eca8314f21f1c53e8a8100ba24aa054ca83004604a40ae8039015229e43e3892b026e079c05881ff07022a0405c8b3e8153057421f835f04b20abc22e81d507e205c4054407f80fe060405e8027027101fe011813900fe02f608880fb023203dc15283e705960d4c55082c9072e2d34154858105be02f207bc0fb022203dc54c8a75029e24e207bc0fb0222046407b8a6b072e095c49440f78272044407d811900460a7407b8045029e24dc09bc43b091e06fc2d281c3069e2d343758d1e81ef008c0ae892f03ce04ec2e4851902da006450480f7152e0dac09b840882331f2c08c858a81f7044409c80fb02c2318c1f3803312620b24011833503ce00d41418a4b194e056a0b0c0230f8a24a40f3813b006614644ca80191412022c539815b86d608fa09bc4dd025d01fe03f815f0515044652b8d0b14aa04e401380fb004629943e18a5b03060e5c4938b11050a0b1c0f081ef14c610ec047848f037503ee011815d19f210fc1af808b04b20abc0ea845d01520fc4000840902e22cd2070c35318e9031622c840080ff056c0e9406f82be2d4416b8ce902d1008e03f81390046086c0bf402382fe031403f802302720bdc5848cb9183a0d3c16383dd02ea30dc00a813707ca01bc54a8a7f04620382062c17f00fe031409c40e1832a339a011c1ed004601fc17b8271004607b403f80c585ee031405080878aca021a050c31b074230da011c02303d901fe0bf818701c2028459680fb02c20664598807f051a081c0e881fa80ff2cc408880fb02e601fc0418c5916f20e8c1558323149d05ce10381fb0276079c28c820b02e5044607d8b31022205840cc8207032e2aa454a839704ae24d20cbc3e5126230b4548411181f605840fd802702761464103801902e604440cb419982be2d44609851f191d0626408802b132d00e60af828b007105ee1a983e70f9a2a7c164823882eb0b9c138405b86aa016c64f417393660f9465d89a082e3062419284e1085d052e0af81a918a1051e0b88928804700440af8c5105ae304c5af80228273004401cc15f1826314401c815d16be321a07ec2a718e903ee008803998a205d45a8401180221f0c00881c700721f1407d800d044a1f2207dc76d01f608943e480fd00521dda07dc7cb0f8e01143e98441005a052c3e440398022071c3e2876d01f6089401587c90f4a094c045803881f700443c4876d0faa071c3e287cb0272089401487c90eee0c5407d87cf0fa61e4c1b9820082731f2c3c487c70233053c3c940e185660662037ca7f154e011454a4039875a05cc0ba897d064e0382008c06f166201bc0fd806f0252079c2e48175024a07d409e8cfd178a04c414782950a7e14f40fc84ff0a96004466083e511850046463881b0162004401c871e814302841f2817a8143217c0188a8a80df01bc05081c70f1a203c09c8211005629a46308994814301bc0e380a10f1a2952050c78d014103ee18b826281b30b4c67240a1842629ac4078a75117600b4534831514de04e40508a7300ba24a2050c8bb04263494494836b03ce33b450481c306cd01be12480d901f6028403740fb81b2092453288b9101a295c0378029005621444c9825314b6249c07d8a6304aa085452f406f80de203207dc43b012e123c67282c704ca03ea06cc24901b2028408c81d9044e00b4408881503a21fe208ccb95001a0bf206cc24901b204645ca800104a60b9c1c783cf04ee03e208cc0d9049204644088815008a207421d8097091e33941328b2306d6066a08cc1190056265c4cd8897008a097404b8ce5058e096c478411980520a740a3811908ca01140b188bd10aa24ac12a805d14f9046609481af03ce17241378119027509be540809703522c640df41af835e24dc21d8097091e3394132831b07520baa132c259168211720a3c129118229e449781e7027602c42e48519028e03dc54b81bf080a2c640d4425d8056268a06cc24904ba33e404580d884bb0764113802d103e204440a87f9072e095e0f3828484ab0ea4629414f83ce0dc40bb814f027509260e38a55038e092421f880f042200ac534899501160952126c4050001) (ReplayFast.packedGroup 6 0x26044778145112a0a0c3d1405586be08a45eb806b00f60154030407b97ae01ac034806080e3003c038810307820982039c2e7000101c6083800f13b9019e5c18a36809703940258bdd013101860198a18806f00dc10b405d87022cea02cc0611381014e1b9805280af0dd40f5828280a707ac2d440518092024c029808b00a206e2029c05116d6336c4254051801e040c06b4035806a285a024c1510185011e10f82230249011600781e701ae06940de4019801e010c02289db0032274c4ea81e307ca02944ec4019801e01144ed804313ba018406b8129072e078c0288b1300920c041638053016a313c023801908462be2029c00f04a101461b888fe80932c3c6084045801e078c007804506ea23fa022c00f008a274c02189dd05b6003c44d81e900ca15245858cc104562764035843f06be022c5ed404583d2010c00789dd072e0dbc19e80650b01010e007810313aa010c02c89d68087003c139403f931a00f61f2898880730c641d48c30806b003c4e781031505009e48c878d0bb1008e3dd83e50f7d00761f683e91491006e4278029101100660078218802b003c0aa40118742314a007c011001e006c00a8023001e04e4008801d0436084c00c803f062a04a4535819d0369007600d8023001e004401f813900320c543c6814d1a4a29cc5378a7506d607a423981db0b6d005605d80148037003c09c801114ba086c0c2401998f60c541098073052610ec24780b3013e024406c82bf037e0484013821300f601d4080808c8023006c5ab8011003a006c02880191496006a00cc01b054a008c00781390022006403982930542025c040814b0166101c0df8121004f31f45b083631a2d006e00e8023001e04e4008801900e60a3c00d80390a0e0bdc65c81f317de058c11a80f1058e16b41e88301004e2a0453e806710a9009e00783a9004604e40398105031615b42b8856f0a9613c409d81fd126d006e00e8023001e04e400c82a10876025c040848f0166101c09e81bf0242006c2e48a6710a629bc0f08c7700850076008801914ba295c52d81850046003c09c885105ee2c2465c81f3069e0b1c52f8c69010e08e418785ad07a2043c53140118046003c1508027003200d45ab8023001e006401a801d049a00441f3885b1542036c54d4011803200d4011800f0272004452540358046003c09c8011049a032c5338a7310a629bc2d58928802309340398293051e052c059801101fe06fc09080f118f90076011800f0272032c0a94019801e04e41508019006a007401e8039008a012453c4045806a011400c801d001e04e401e803900a30f9c54880e11185011600c8035003a003c09c803d149600e60078a6b14ce29cc0f481a306de076c20384050b6e29d42398a6e803b008c007813900e60a3c1508097010202cc20381bf0242007451f8147002900d600781390032297401e81848033008c09c815d001e032c1268039008a00640968a4b07ce1f344988aa11536230c10a8a7a803300d445d8a6712521f1400c8a72806b22e452a8a57124e1f0c1648a6303de00d2022c15d0072032c022404983ee0342022c48f012e0b640cf403d8466023400a4027880e0be200dc2f71972006c028401d85ee014c18d85ad01e10046203843b04860eac66e83cb076e0f4425984ad097611545978480801f004400788be8023003c4618011001e0f9c45d40118f1a04e4008800f003a22f40118073053a23040228027010a2324011805d027a02ca013c0450046232409b88ca803b04e40118b95001e009c01080111a0a1724024835f00e600c400e83b707960f3c0388826803b0d7c1578b95087e099400083f1081205c441340119172003e01e818f0022015c00e833f004601fc21e85b10f1a162c10e808f004601cc149892903ce1724007813d024a06a41a08a7308b2115c134407f80fe08743c6808f0046075c53a892903ce003c09e8125038606f42a4854d0ab62c1450480cf06d629cc5bd80b2811f084c10e8a6a80ff1f341f3878d0f89004600e833f0021015e0a9803d8f1a007600e805714ed007600e803d00fe023a00cc0190a3204ea047c057150a2a340c98c7506a629a203fc03d00ae007409c8023150e2a340f483e714d20d7c01382af0f9224b41638034807b015c52c401d80ae29dc011813900e60074059813d007a017602e8022807b015c00e8023029602cc03f803d036210ec24781bf024217240f0847f06d629a43e4825f150900f600e8139007a023c204409f84fa31ca047c023016604f4039805d891e0174163819e80ff008c09c801d016604f4039843b011e3394163840900bb123c21d84d3017a2fa423e402186f6008200ec05714ee008c09c843b02ba01cc247829309ba11f423d81e104ea0dac00e805d078612c202ec5810a920dac01181e100ae06fc0e1805d037a06c202ec0a50b4a0d3c0de8339157d015e03f80ed02720174011805700e601fc062815d0152027c0af8b51038600c401980c903ba07a40de854915ee038c07e829881c70a2c0eb40c981920a2c0b2409f82720174011805700e601fc062815d015200c401980e3059605ec539836f03b615c404f40e3866a0a8c06483e7194e0342064c29310a626541d7808b045a038a062c023087a123c0a584d3017a11f41b581e1016604f4098853f0ade027c07640b38352)) (q (ReplayFast.packedGroup 6 0x2419a802700b2035c3d382d7191202343ff8039006d009e00a800b003a05740b487b0804b002c00a8a22804300040048371002a002c608833d14320e4418c8c30803f00540058d32803b002c0048079002b005400e800903ee22ea00ec0110002079c004801f06e2007429f8af503e10076007801f004200040048011185a07dc00a89e701ae079c1b88177057a0c0412d82c7066a023400e82b3001604cc0988179027a01d461180d303fe0e0402880950e65008600880090002096c0f3837102ee0af41958335011a00741c3805f018207dc05180210a920b442ad8af50ae608f4099852912f1007e00a800f001207dc00f802107d2009419f87de804b003c00a80ef003d0086008800103ce143200fc00903ee273200ac01100120054000801f04b61e340f38021014607241f484ed0a9a04f409f850f004a1f8a010c78d0022002400a8001003e096c00789ce803f005400480010022079c00781f7003e0dc400e804f05762c442b683b5163a152c053823d015606f40e08267041a114c08d823b016e1d2c073401f8f1a003c020401580120cd4000808d0f1a00440f3800f058e0abc1a7801d002a007c1d48021014605ba00fc00f00120b1c157834f003a1e3400a854d160a0cec1c8802102de003c3c682c7002a002400882af069e1534582833b07220084000833906da13bc2a38535066a023400e850f018207dc0e48329013a0b3c1dd85751642007c08f80f507d204f46118ae08043035c6298260803f00ec649401580020abc1a7801d0f1a00440f3800f002a236c4f580a303921534194850f0fc20ee40124015855e0d3c00e878d002a22f200ec0110002079c004837110ce2c542c085870602156c57a854f015a04cc5f380448033004400181c9077a098404289f4802b0abc1a7878d0002003c0048011002a006402681c90431006602182af069e1e3400789cf002200040f3800901461534582802d169a208200ac043069e003c00a89cf002200040f38009014607242a680310652143c582809b169a02bc3f285bf10e900561a780090022000402681c900290046008800f0c6d0046509800b80d2002600880090042009c45c40098022003c005800904c2035c00c8c53080a083a00cc0090022003c0058213139e00644e84009803a0044007800b035a002403040118056002c0088071003d00ae005808b034e002450f802b007a00bc019884501422862015c009143e00fc01583e5100d00fe004808b007d007e1098a1702a2273a008c0110016045c061801f0116084c0c480cd014203ba008c01d1151002e0058065011a0424451400b801601940358a0100222792035c06500aa22c40058148802f10ec00b4065801e054450d4011801e00744e9800f04c2035c008808b00d60024019806c803b002c013812b003a002400081e709da04fc09e81c9022e06f42a6850f004a037200ec009042603d40048117003e0072028c00103ce06f40f2854906ea0192013c00b192a0024530400b81d2009c08b800b0441009e651800103ce13b409f813d039206f42a683e90a1e1f9c012c2d7174a042c0124015801e274400c89ca8003009c4988001002a0cd402883e911fa007c0894051802a0004004808880030054004800f0002073c4854001802a0004045800f00d6249c004892d126a010c47f81cb1271005600a800f12620fa447f4015922601ec0a880828003014400a802700021014622831500e625ac4a189530ff601fc485888d005607240b388f880a3020400ac015001e021a00ac00107d2035c629801107520232000c02700fa000404783e500a2009c03e8001011e287c1f4801480a301cc028408f92ce25a41f682730103003c0a8891c80fb015403e800f122501f6040802700e6023c485891d12d6257c44681c900fa059c3cd833f12a5023e1f4810c810325144a18055122a003c13f4073810201cc013808f000204540448260811f01cc0408087010502260a88208810f05444894083801623f2040c073022e01ec10983e900ff247400f895280f7045c005864680e706840078273121a025c1274069866a0152013c07300f601a40fb8027001e0fbc089406980d201ee039807b1296084c02a407b80e607dc03d81571a2901ee4a08213127901ce038807300d301a448b407380e20fbc1f3890b001e2472038c151003d01a600782e880c303cc102405582a2002a024c3e5146d008600789ca801b0f94459400980120034007815114250036004800104da32f4035400986be2e94000804906d60d7c1098009001e33e4157808b058e054450c837b006601844c1400980020124006849701060f0c0ef806b004208ac1e683cf00a207fc0198a1900121d0439c8745018e1264398878b0e8500065ca800104a6032c024835f05ca0f3c5d28bd301f101261af838f056201cc1c78d37078a022c1e4804900d201c450c815100a901c600789d107d226ca034cd37011600cc035800f02a225fa02ac089018501260068497087e0a740be404182de227a006c049001a084c0a8801f008227d2028c15100d10126038800d0092286412980cb132200ac405404980e2003467c808b00662642006c071036e0154006804900aa00c4028400d81960032024c0491431015602a815100420d7c1148bd7042628641db836b142e0abc163803300c3) (q (ReplayFast.packedGroup 4 0x7a010c00b000e125c00e878d0069005e00d801d0f1a005400580210f6e22b400c801700cd006600080150016006c00e878d0f6e22b40588007092e0024008833503fe091c51c838103d6014c3978019008e02e2010c01d0012000419a808d000e000c042801310ce0d3c15782c706e2006c00a800b004203543d888a903c20a0a010c0150016007400480110002001c00180850026219c1a782af058e006c3d888a900ae2882009c00100120dc400d8007002a002c2c0801315ee1ef45798c85086a286200dc007003a1e3400a800b0006006c01080851a660162010c009003a0b5c19a824a803701bc00e4007800e0074004833500360b5c125401b802a002c00d80070045006e0058015000e287c004800100360dc4009801f971e003200dc00b002a001c50f801d0f1a0122003c01d0f1a0054005801100120cd40008027000e007c0ae80bf003622b4058801703fe091c02e8a38802f00040588009066a00740ae808d0016005c06a836b07860f3c0f081f9141209d428980df09f2142c025848c8037002419a8001003a009c00f808d000e009400a800b00220dc4009886718220d3c50c8237055e0b1c12c8d170322211400d802900ae1fd200fc025003e00743c680150016002400089c100b2004c0104027803e00743c680150016) (ReplayFast.packedGroup 2 0x28001001e342400380010006285400789cc800f045c002c00303c5000602a82a300020012001c0770003006c00e878d002a002c0088009066a000400b8a1f0006091c00c8007039a171402d87c0800f002c00a8017001a287a001c00b002a005c50f8009066a000404680070006018c01083710026))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20435 : (runProg 6 (evenMask 217) (s20435,get4 s20435 0) p20435).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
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
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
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
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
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
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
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
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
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
  have Z1466 := (m.sepC 28 (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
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
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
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
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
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
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3128 := (m.lowC 60 0 [61, 62, 56, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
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
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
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
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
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
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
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
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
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
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 62] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5981 := (m.poolC false [3, 20] [15] 0 0 (by decide))
  have Z6053 := (m.poolC false [5, 20] [15] 0 0 (by decide))
  have Z6179 := (m.poolC false [9, 17] [63] 0 0 (by decide))
  have Z6185 := (m.poolC false [9, 20] [15] 0 0 (by decide))
  have Z6245 := (m.poolC false [10, 20] [15] 0 0 (by decide))
  have Z6301 := (m.poolC false [12, 20] [15] 0 0 (by decide))
  have Z6353 := (m.poolC false [17, 20] [15] 0 0 (by decide))
  have Z6355 := (m.poolC false [17, 20] [63] 0 0 (by decide))
  have Z6401 := (m.poolC false [18, 20] [15] 0 0 (by decide))
  have Z6449 := (m.poolC false [20, 24] [15] 0 0 (by decide))
  have Z6453 := (m.poolC false [20, 33] [15] 0 0 (by decide))
  have Z6457 := (m.poolC false [20, 34] [15] 0 0 (by decide))
  have Z6461 := (m.poolC false [20, 36] [15] 0 0 (by decide))
  have Z6465 := (m.poolC false [20, 40] [15] 0 0 (by decide))
  have Z6473 := (m.poolC false [20, 53] [15] 0 0 (by decide))
  have Z6481 := (m.poolC false [20, 57] [15] 0 0 (by decide))
  have Z6485 := (m.poolC false [20, 58] [15] 0 0 (by decide))
  have Z6493 := (m.poolC false [24, 33] [15] 0 0 (by decide))
  have Z6495 := (m.poolC false [24, 33] [63] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 20, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  intro h3 h5 h9 h21 h50 h66 h67 h74 h75 h85 h89 h110 h111 h115 h116 h118
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u5 := posOk (f:=f) (i:=5) ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mpr h5)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u5 (R u1 Z4 1) 5)
  have u17 := (R u5 (R u1 Z13 1) 5)
  have u33 := (R u5 (R u1 Z14 1) 5)
  have u69 := (R u5 Z194 5)
  have u32 := Z1625
  have u96 := Z1626
  have u47 := (R u111 Z2401 111)
  have u48 := Z2454
  have u112 := Z2455
  have u108 := (R u112 (R u111 Z2473 111) 112)
  have u104 := (R u112 (R u111 Z2474 111) 112)
  have u128 := (R u112 (R u111 Z2475 111) 112)
  have u80 := (R u112 (R u111 Z2476 111) 112)
  have u49 := Z2488
  have u113 := Z2489
  have u51 := (R u50 (R u49 Z2490 49) 50)
  have u53 := (R u50 (R u49 Z2491 49) 50)
  have u57 := (R u50 (R u49 Z2492 49) 50)
  have u114 := (R u50 Z2522 50)
  have u52 := (R u116 Z2628 116)
  have good : Claims4 f s20435 := ⟨⟨⟨⟨⟨⟨(R u65 Z31 65),(R (R Z6947 u21 21) u85 85),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z1412 u75 75) u89 89),(R Z7547 u118 118),(R (R Z1412 u75 75) u89 89),(R (R Z1412 u75 75) u89 89)⟩,(R u116 (R Z2680 u114 114) 116),Z4062⟩,⟨⟨Z385,Z7168,Z385,Z385⟩,⟨(R u96 Z1605 96),(R (R Z7658 u21 21) u85 85),(R u96 Z1605 96),(R u96 Z1605 96)⟩,(R Z3050 u115 115),Z4346⟩,⟨⟨Z764,(R (R Z7309 u75 75) u89 89),Z764,Z764⟩,Z1977,Z3363,Z4670⟩,⟨⟨Z1184,(R Z7412 u89 89),Z1184,Z1184⟩,(R (R Z2239 u75 75) u108 108),Z3699,Z6744⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z7008,(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,⟨(R u96 Z1452 96),(R (R Z7576 u21 21) u85 85),(R u96 Z1452 96),(R u96 Z1452 96)⟩,Z2815,Z4120⟩,⟨⟨Z519,(R Z7207 u74 74),Z519,Z519⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R (R Z7681 u21 21) u85 85) u118 118),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R (R Z3130 u53 53) u57 57),Z4418⟩,⟨⟨Z920,(R Z7329 u75 75),Z920,Z920⟩,(R u111 Z2021 111),Z3434,Z4923⟩,⟨⟨(R u32 Z1218 32),(R (R Z7431 u21 21) u85 85),(R u32 Z1218 32),(R u32 Z1218 32)⟩,(R u111 Z2332 111),Z3823,(R Z6777 u75 75)⟩⟩,⟨⟨⟨Z263,Z7087,Z263,Z263⟩,⟨(R u32 Z1523 32),(R Z7613 u118 118),(R u32 Z1523 32),(R u32 Z1523 32)⟩,(R u113 Z2930 113),Z4202⟩,⟨⟨Z618,(R (R (R Z7231 u21 21) u74 74) u85 85),Z618,Z618⟩,⟨(R (R Z1814 u67 67) u115 115),(R (R Z7707 u89 89) u118 118),(R (R Z1814 u67 67) u115 115),(R (R Z1814 u67 67) u115 115)⟩,(R (R (R Z3208 u110 110) u118 118) u128 128),Z4486⟩,⟨⟨Z995,(R (R Z7346 u75 75) u89 89),Z995,Z995⟩,Z2119,Z3506,Z5658⟩,⟨⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z7492,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,(R u48 Z2364 48),Z3864,Z6816⟩⟩,⟨⟨⟨(R u5 Z315 5),(R (R Z7116 u21 21) u85 85),(R u5 Z315 5),(R u5 Z315 5)⟩,⟨Z1572,(R (R (R Z7640 u21 21) u85 85) u89 89),Z1572,Z1572⟩,(R Z2996 u114 114),Z4258⟩,⟨⟨(R Z669 u69 69),(R (R Z7267 u74 74) u118 118),(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u5 Z1886 5),(R Z7789 u118 118),(R u5 Z1886 5),(R u5 Z1886 5)⟩,(R u111 Z3257 111),Z4566⟩,⟨⟨(R u116 Z1034 116),(R Z7379 u75 75),(R u116 Z1034 116),(R u116 Z1034 116)⟩,(R (R Z2183 u108 108) u110 110),Z3618,(R (R Z6465 u21 21) u85 85)⟩,⟨⟨Z1360,(R Z7515 u89 89),Z1360,Z1360⟩,(R u113 Z2519 113),Z3986,Z6848⟩⟩⟩,⟨⟨⟨⟨Z158,Z6969,Z158,Z158⟩,⟨(R u32 Z1419 32),(R Z7558 u118 118),(R u32 Z1419 32),(R u32 Z1419 32)⟩,(R (R Z2731 u85 85) u118 118),Z4078⟩,⟨⟨(R (R Z405 u80 80) u104 104),(R (R Z7178 u74 74) u75 75),(R (R Z405 u80 80) u104 104),(R (R Z405 u80 80) u104 104)⟩,⟨(R u32 Z1629 32),(R (R Z7663 u21 21) u85 85),(R u32 Z1629 32),(R u32 Z1629 32)⟩,Z3075,Z4370⟩,⟨⟨(R (R Z771 u75 75) u80 80),(R Z7313 u75 75),(R (R Z771 u75 75) u80 80),(R (R Z771 u75 75) u80 80)⟩,Z1989,Z3397,Z4686⟩,⟨⟨Z1194,(R Z7418 u118 118),Z1194,Z1194⟩,(R u48 Z2254 48),Z3708,(R (R (R Z6752 u21 21) u74 74) u85 85)⟩⟩,⟨⟨⟨(R u5 (R u1 Z195 1) 5),(R (R Z7042 u74 74) u89 89),(R u5 (R u1 Z195 1) 5),(R u5 (R u1 Z195 1) 5)⟩,⟨Z1466,(R Z7584 u89 89),Z1466,Z1466⟩,(R Z2834 u115 115),Z4142⟩,⟨⟨(R (R Z534 u3 3) u9 9),(R (R (R Z7215 u21 21) u74 74) u85 85),(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨(R (R Z1734 u2 2) u33 33),(R (R Z7686 u21 21) u85 85),(R (R Z1734 u2 2) u33 33),(R (R Z1734 u2 2) u33 33)⟩,Z3141,Z4438⟩,⟨⟨Z936,(R (R (R Z7333 u21 21) u75 75) u85 85),Z936,Z936⟩,(R u48 Z2032 48),Z3460,Z4979⟩,⟨⟨(R u96 Z1232 96),(R Z7442 u89 89),(R u96 Z1232 96),(R u96 Z1232 96)⟩,(R u111 Z2336 111),Z3830,(R (R Z6794 u21 21) u85 85)⟩⟩,⟨⟨⟨Z289,Z7098,Z289,Z289⟩,⟨(R u32 Z1533 32),(R Z7624 u118 118),(R u32 Z1533 32),(R u32 Z1533 32)⟩,Z2958,Z4214⟩,⟨⟨Z628,(R (R (R Z7236 u21 21) u74 74) u85 85),Z628,Z628⟩,⟨Z1822,(R (R Z7724 u89 89) u118 118),Z1822,Z1822⟩,(R Z3234 u47 47),Z4502⟩,⟨⟨(R Z1014 u52 52),(R (R Z7351 u75 75) u89 89),(R Z1014 u52 52),(R Z1014 u52 52)⟩,Z2133,Z3555,(R (R Z6053 u21 21) u85 85)⟩,⟨⟨Z1315,Z7499,Z1315,Z1315⟩,(R u112 (R u111 Z2431 111) 112),Z3872,(R (R Z6821 u21 21) u85 85)⟩⟩,⟨⟨⟨Z335,(R Z7120 u89 89),Z335,Z335⟩,⟨(R u32 Z1576 32),(R (R Z7644 u21 21) u85 85),(R u32 Z1576 32),(R u32 Z1576 32)⟩,Z3006,Z4274⟩,⟨⟨Z694,(R Z7287 u74 74),Z694,Z694⟩,⟨Z1911,Z7813,Z1911,Z1911⟩,(R u48 (R u32 Z3283 32) 48),Z4606⟩,⟨⟨Z1114,(R (R Z7389 u75 75) u118 118),Z1114,Z1114⟩,(R (R (R Z2188 u74 74) u108 108) u110 110),Z3642,(R Z6493 u89 89)⟩,⟨⟨Z1375,Z7529,Z1375,Z1375⟩,(R u50 (R u49 Z2529 49) 50),Z4002,(R Z6875 u118 118)⟩⟩⟩,⟨⟨⟨⟨(R (R Z162 u2 2) u3 3),(R (R Z6973 u21 21) u85 85),(R (R Z162 u2 2) u3 3),(R (R Z162 u2 2) u3 3)⟩,⟨(R u32 Z1430 32),Z7566,(R u32 Z1430 32),(R u32 Z1430 32)⟩,Z2754,Z4090⟩,⟨⟨Z472,(R (R Z7185 u74 74) u75 75),Z472,Z472⟩,⟨(R u96 Z1644 96),(R (R (R Z7668 u21 21) u85 85) u118 118),(R u96 Z1644 96),(R u96 Z1644 96)⟩,(R u116 Z3087 116),Z4386⟩,⟨⟨(R u48 (R u32 Z797 32) 48),(R Z7318 u75 75),(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,(R Z2001 u47 47),Z3420,Z4706⟩,⟨⟨(R Z1200 u85 85),Z7422,(R Z1200 u85 85),(R Z1200 u85 85)⟩,Z2295,Z3758,(R Z6766 u75 75)⟩⟩,⟨⟨⟨(R u5 (R u1 Z207 1) 5),(R (R Z7057 u75 75) u89 89),(R u5 (R u1 Z207 1) 5),(R u5 (R u1 Z207 1) 5)⟩,⟨(R (R Z1513 u85 85) u89 89),Z7594,(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,(R Z2839 u115 115),Z4158⟩,⟨⟨Z567,(R Z7220 u74 74),Z567,Z567⟩,⟨(R (R Z1763 u66 66) u114 114),(R Z7694 u89 89),(R (R Z1763 u66 66) u114 114),(R (R Z1763 u66 66) u114 114)⟩,Z3156,Z4454⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R (R Z7338 u21 21) u75 75) u85 85) u118 118),(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,(R u48 Z2048 48),Z3465,Z5127⟩,⟨⟨(R u96 Z1241 96),Z7460,(R u96 Z1241 96),(R u96 Z1241 96)⟩,Z2341,Z3854,(R (R Z6806 u21 21) u85 85)⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),(R (R (R Z7107 u21 21) u85 85) u89 89),(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,⟨(R u96 Z1548 96),Z7630,(R u96 Z1548 96),(R u96 Z1548 96)⟩,Z2965,Z4226⟩,⟨⟨(R u5 Z638 5),(R (R Z7240 u74 74) u89 89),(R u5 Z638 5),(R u5 Z638 5)⟩,⟨(R Z1844 u52 52),(R Z7730 u89 89),(R Z1844 u52 52),(R Z1844 u52 52)⟩,(R u111 Z3249 111),Z4522⟩,⟨⟨(R u116 Z1019 116),(R Z7359 u75 75),(R u116 Z1019 116),(R u116 Z1019 116)⟩,Z2144,Z3564,(R (R Z6301 u21 21) u85 85)⟩,⟨⟨Z1333,(R (R Z7504 u21 21) u85 85),Z1333,Z1333⟩,(R u112 (R u111 Z2435 111) 112),Z3881,(R (R Z6826 u21 21) u85 85)⟩⟩,⟨⟨⟨(R (R Z348 u67 67) u69 69),Z7135,(R (R Z348 u67 67) u69 69),(R (R Z348 u67 67) u69 69)⟩,⟨(R u32 Z1581 32),(R (R Z7649 u21 21) u85 85),(R u32 Z1581 32),(R u32 Z1581 32)⟩,(R (R Z3023 u51 51) u57 57),Z4298⟩,⟨⟨(R (R (R Z720 u74 74) u80 80) u110 110),(R (R (R Z7295 u21 21) u75 75) u85 85),(R (R (R Z720 u74 74) u80 80) u110 110),(R (R (R Z720 u74 74) u80 80) u110 110)⟩,(R Z1923 u69 69),Z3328,Z4626⟩,⟨⟨(R (R Z1143 u85 85) u118 118),(R Z7397 u75 75),(R (R Z1143 u85 85) u118 118),(R (R Z1143 u85 85) u118 118)⟩,Z2204,Z3651,Z6733⟩,⟨⟨Z1382,Z7536,Z1382,Z1382⟩,(R u116 Z2671 116),Z4018,(R Z6890 u89 89)⟩⟩⟩,⟨⟨⟨⟨Z185,(R (R Z6978 u21 21) u85 85),Z185,Z185⟩,⟨(R u96 Z1445 96),(R (R Z7570 u21 21) u85 85),(R u96 Z1445 96),(R u96 Z1445 96)⟩,Z2796,Z4106⟩,⟨⟨(R (R Z481 u2 2) u9 9),(R Z7198 u74 74),(R (R Z481 u2 2) u9 9),(R (R Z481 u2 2) u9 9)⟩,⟨(R u96 Z1652 96),(R (R Z7672 u21 21) u85 85),(R u96 Z1652 96),(R u96 Z1652 96)⟩,Z3108,Z4402⟩,⟨⟨Z894,(R Z7323 u75 75),Z894,Z894⟩,(R u111 Z2017 111),Z3428,Z4734⟩,⟨⟨(R u32 Z1210 32),(R (R Z7426 u21 21) u85 85),(R u32 Z1210 32),(R u32 Z1210 32)⟩,Z2313,Z3763,(R Z6770 u75 75)⟩⟩,⟨⟨⟨(R u5 Z249 5),(R (R Z7070 u21 21) u85 85),(R u5 Z249 5),(R u5 Z249 5)⟩,⟨Z1519,Z7603,Z1519,Z1519⟩,(R (R (R Z2890 u104 104) u118 118) u128 128),Z4182⟩,⟨⟨(R (R (R Z612 u74 74) u75 75) u80 80),(R (R (R (R Z7227 u21 21) u74 74) u85 85) u89 89),(R (R (R Z612 u74 74) u75 75) u80 80),(R (R (R Z612 u74 74) u75 75) u80 80)⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),(R Z7701 u89 89),(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,Z3181,Z4474⟩,⟨⟨(R (R Z986 u67 67) u115 115),(R (R (R Z7342 u21 21) u75 75) u85 85),(R (R Z986 u67 67) u115 115),(R (R Z986 u67 67) u115 115)⟩,(R (R (R Z2107 u9 9) u33 33) u57 57),Z3500,Z5247⟩,⟨⟨(R u96 Z1247 96),(R Z7469 u118 118),(R u96 Z1247 96),(R u96 Z1247 96)⟩,(R u48 Z2351 48),Z3859,Z6811⟩⟩,⟨⟨⟨Z308,(R (R Z7111 u21 21) u85 85),Z308,Z308⟩,⟨(R u96 Z1558 96),(R (R (R Z7635 u21 21) u85 85) u89 89),(R u96 Z1558 96),(R u96 Z1558 96)⟩,Z2988,Z4238⟩,⟨⟨Z660,(R Z7253 u74 74),Z660,Z660⟩,⟨(R (R Z1866 u104 104) u108 108),Z7769,(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,(R u111 Z3253 111),Z4542⟩,⟨⟨(R u116 Z1028 116),(R Z7370 u75 75),(R u116 Z1028 116),(R u116 Z1028 116)⟩,Z2155,Z3614,(R (R (R Z6449 u21 21) u85 85) u89 89)⟩,⟨⟨(R Z1355 u89 89),(R (R Z7509 u21 21) u85 85),(R Z1355 u89 89),(R Z1355 u89 89)⟩,(R u48 Z2463 48),Z3886,(R Z6837 u89 89)⟩⟩,⟨⟨⟨Z377,Z7150,Z377,Z377⟩,⟨(R u96 Z1601 96),(R (R Z7653 u21 21) u85 85),(R u96 Z1601 96),(R u96 Z1601 96)⟩,Z3035,Z4322⟩,⟨⟨Z735,(R (R Z7302 u75 75) u118 118),Z735,Z735⟩,(R (R (R Z1971 u104 104) u110 110) u118 118),Z3351,Z4646⟩,⟨⟨Z1148,Z7404,Z1148,Z1148⟩,(R u111 Z2226 111),Z3682,(R Z6737 u89 89)⟩,⟨⟨(R (R Z1407 u75 75) u89 89),(R Z7541 u118 118),(R (R Z1407 u75 75) u89 89),(R (R Z1407 u75 75) u89 89)⟩,(R u116 (R (R Z2675 u114 114) u115 115) 116),Z4046,(R (R (R Z6920 u21 21) u75 75) u85 85)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z32 65),(R Z6954 u118 118),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1413,Z7549,Z1413,Z1413⟩,(R u113 Z2718 113),Z4066⟩,⟨⟨Z391,(R (R Z7175 u74 74) u75 75),Z391,Z391⟩,⟨(R u96 Z1606 96),(R (R Z7659 u21 21) u85 85),(R u96 Z1606 96),(R u96 Z1606 96)⟩,(R Z3051 u115 115),Z4354⟩,⟨⟨(R u111 Z765 111),(R Z7310 u75 75),(R u111 Z765 111),(R u111 Z765 111)⟩,Z1978,Z3393,Z4674⟩,⟨⟨Z1191,Z7414,Z1191,Z1191⟩,(R u48 Z2243 48),Z3701,Z6745⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z7014,(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,⟨(R u96 Z1456 96),(R (R Z7577 u21 21) u85 85),(R u96 Z1456 96),(R u96 Z1456 96)⟩,Z2817,Z4126⟩,⟨⟨Z522,(R Z7208 u74 74),Z522,Z522⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z7683 u21 21) u85 85),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R (R Z3131 u53 53) u57 57),Z4422⟩,⟨⟨(R (R Z932 u66 66) u114 114),(R Z7330 u75 75),(R (R Z932 u66 66) u114 114),(R (R Z932 u66 66) u114 114)⟩,Z2022,Z3451,Z4924⟩,⟨⟨(R u32 Z1219 32),(R (R Z7432 u21 21) u85 85),(R u32 Z1219 32),(R u32 Z1219 32)⟩,(R u111 Z2333 111),Z3826,Z6780⟩⟩,⟨⟨⟨Z267,Z7091,Z267,Z267⟩,⟨(R u32 Z1530 32),Z7615,(R u32 Z1530 32),(R u32 Z1530 32)⟩,(R u113 Z2933 113),Z4206⟩,⟨⟨(R u5 Z620 5),(R (R (R (R Z7233 u21 21) u74 74) u85 85) u118 118),(R u5 Z620 5),(R u5 Z620 5)⟩,⟨(R (R Z1815 u67 67) u115 115),(R Z7708 u89 89),(R (R Z1815 u67 67) u115 115),(R (R Z1815 u67 67) u115 115)⟩,(R (R (R Z3210 u110 110) u118 118) u128 128),Z4490⟩,⟨⟨Z997,(R (R (R Z7348 u75 75) u89 89) u118 118),Z997,Z997⟩,Z2128,Z3510,Z5661⟩,⟨⟨Z1307,Z7493,Z1307,Z1307⟩,(R u112 (R u111 Z2428 111) 112),Z3866,(R (R (R Z6818 u21 21) u85 85) u89 89)⟩⟩,⟨⟨⟨(R u5 Z316 5),(R (R Z7117 u21 21) u85 85),(R u5 Z316 5),(R u5 Z316 5)⟩,⟨(R u32 Z1573 32),(R (R (R Z7641 u21 21) u85 85) u89 89),(R u32 Z1573 32),(R u32 Z1573 32)⟩,(R Z2997 u114 114),Z4262⟩,⟨⟨(R Z670 u69 69),(R (R Z7273 u74 74) u118 118),(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R (R Z1892 u33 33) u53 53),(R Z7790 u118 118),(R (R Z1892 u33 33) u53 53),(R (R Z1892 u33 33) u53 53)⟩,(R Z3259 u128 128),Z4582⟩,⟨⟨(R u116 Z1035 116),(R Z7380 u75 75),(R u116 Z1035 116),(R u116 Z1035 116)⟩,(R (R (R Z2184 u74 74) u108 108) u110 110),Z3619,(R (R (R Z6473 u21 21) u85 85) u118 118)⟩,⟨⟨Z1362,(R Z7521 u89 89),Z1362,Z1362⟩,(R (R (R u113 Z2521 113) u114 114) u115 115),Z3990,(R Z6851 u118 118)⟩⟩⟩,⟨⟨⟨⟨Z159,Z6970,Z159,Z159⟩,⟨(R u32 Z1424 32),(R Z7559 u118 118),(R u32 Z1424 32),(R u32 Z1424 32)⟩,Z2748,Z4080⟩,⟨⟨(R u65 Z450 65),(R (R Z7181 u74 74) u75 75),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u32 Z1631 32),(R (R Z7664 u21 21) u85 85),(R u32 Z1631 32),(R u32 Z1631 32)⟩,(R Z3077 u52 52),Z4374⟩,⟨⟨(R u48 (R u32 Z787 32) 48),(R (R Z7315 u75 75) u118 118),(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,Z1990,Z3412,Z4690⟩,⟨⟨(R Z1195 u85 85),Z7419,(R Z1195 u85 85),(R Z1195 u85 85)⟩,(R u48 Z2255 48),Z3719,(R (R Z6753 u74 74) u89 89)⟩⟩,⟨⟨⟨(R u5 (R u1 Z199 1) 5),(R Z7049 u74 74),(R u5 (R u1 Z199 1) 5),(R u5 (R u1 Z199 1) 5)⟩,⟨Z1485,(R Z7585 u89 89),Z1485,Z1485⟩,(R Z2835 u115 115),Z4146⟩,⟨⟨(R (R Z536 u3 3) u9 9),(R Z7217 u74 74),(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨Z1749,(R (R Z7687 u21 21) u85 85),Z1749,Z1749⟩,Z3147,Z4442⟩,⟨⟨Z941,(R (R (R Z7334 u21 21) u75 75) u85 85),Z941,Z941⟩,(R u48 Z2035 48),Z3462,Z4984⟩,⟨⟨(R u96 Z1235 96),Z7446,(R u96 Z1235 96),(R u96 Z1235 96)⟩,Z2338,Z3831,(R Z6795 u89 89)⟩⟩,⟨⟨⟨Z293,Z7099,Z293,Z293⟩,⟨(R u32 Z1535 32),(R Z7625 u118 118),(R u32 Z1535 32),(R u32 Z1535 32)⟩,Z2959,Z4216⟩,⟨⟨(R u5 Z632 5),(R (R (R Z7237 u21 21) u74 74) u85 85),(R u5 Z632 5),(R u5 Z632 5)⟩,⟨Z1825,(R (R Z7726 u89 89) u118 118),Z1825,Z1825⟩,(R Z3235 u47 47),Z4506⟩,⟨⟨(R Z1015 u52 52),(R Z7353 u75 75),(R Z1015 u52 52),(R Z1015 u52 52)⟩,Z2134,Z3559,(R Z6179 u74 74)⟩,⟨⟨Z1316,(R (R (R Z7501 u21 21) u85 85) u89 89),Z1316,Z1316⟩,(R u112 (R u111 Z2432 111) 112),Z3874,(R (R Z6822 u21 21) u85 85)⟩⟩,⟨⟨⟨Z336,(R Z7124 u89 89),Z336,Z336⟩,⟨(R u32 Z1578 32),(R (R Z7645 u21 21) u85 85),(R u32 Z1578 32),(R u32 Z1578 32)⟩,Z3009,Z4282⟩,⟨⟨Z695,(R Z7288 u74 74),Z695,Z695⟩,⟨(R Z1919 u69 69),(R Z7843 u118 118),(R Z1919 u69 69),(R Z1919 u69 69)⟩,(R u48 (R u32 Z3284 32) 48),Z4614⟩,⟨⟨Z1133,(R (R Z7390 u75 75) u118 118),Z1133,Z1133⟩,Z2189,Z3644,(R Z6495 u89 89)⟩,⟨⟨Z1376,Z7531,Z1376,Z1376⟩,(R u50 (R u49 Z2530 49) 50),Z4006,Z6887⟩⟩⟩,⟨⟨⟨⟨(R (R Z163 u2 2) u3 3),(R (R Z6974 u21 21) u85 85),(R (R Z163 u2 2) u3 3),(R (R Z163 u2 2) u3 3)⟩,⟨(R u32 Z1432 32),(R (R (R Z7567 u21 21) u85 85) u89 89),(R u32 Z1432 32),(R u32 Z1432 32)⟩,(R Z2758 u53 53),Z4094⟩,⟨⟨Z475,(R (R Z7186 u74 74) u75 75),Z475,Z475⟩,⟨(R u96 Z1645 96),(R (R Z7669 u21 21) u85 85),(R u96 Z1645 96),(R u96 Z1645 96)⟩,(R u116 Z3093 116),Z4390⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R (R Z7320 u21 21) u75 75) u85 85),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,(R u111 Z2014 111),Z3422,Z4714⟩,⟨⟨Z1201,(R (R (R Z7423 u21 21) u85 85) u89 89),Z1201,Z1201⟩,Z2303,Z3759,(R (R (R Z6767 u21 21) u75 75) u85 85)⟩⟩,⟨⟨⟨(R u5 (R u1 Z212 1) 5),(R Z7064 u75 75),(R u5 (R u1 Z212 1) 5),(R u5 (R u1 Z212 1) 5)⟩,⟨(R (R Z1514 u85 85) u89 89),Z7595,(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,Z2840,Z4162⟩,⟨⟨Z588,(R (R Z7222 u74 74) u118 118),Z588,Z588⟩,⟨Z1765,(R Z7695 u89 89),Z1765,Z1765⟩,Z3157,Z4462⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z7339 u21 21) u75 75) u85 85),(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,(R u48 Z2050 48),Z3467,Z5132⟩,⟨⟨(R u96 Z1242 96),(R Z7463 u118 118),(R u96 Z1242 96),(R u96 Z1242 96)⟩,(R Z2346 u110 110),Z3855,(R Z6807 u89 89)⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),(R (R Z7108 u21 21) u85 85),(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,⟨(R u96 Z1549 96),Z7632,(R u96 Z1549 96),(R u96 Z1549 96)⟩,(R u50 Z2966 50),Z4228⟩,⟨⟨Z645,(R (R Z7244 u74 74) u89 89),Z645,Z645⟩,⟨(R u116 Z1847 116),(R Z7732 u89 89),(R u116 Z1847 116),(R u116 Z1847 116)⟩,Z3250,Z4530⟩,⟨⟨(R u116 Z1022 116),(R (R Z7365 u75 75) u118 118),(R u116 Z1022 116),(R u116 Z1022 116)⟩,Z2145,Z3572,(R (R Z6353 u21 21) u85 85)⟩,⟨⟨Z1348,(R (R Z7505 u21 21) u85 85),Z1348,Z1348⟩,(R u112 (R u111 Z2436 111) 112),Z3883,(R (R Z6827 u21 21) u85 85)⟩⟩,⟨⟨⟨(R (R Z349 u67 67) u69 69),Z7138,(R (R Z349 u67 67) u69 69),(R (R Z349 u67 67) u69 69)⟩,⟨(R u32 Z1582 32),(R (R Z7650 u21 21) u85 85),(R u32 Z1582 32),(R u32 Z1582 32)⟩,(R (R Z3025 u51 51) u57 57),Z4302⟩,⟨⟨(R (R Z721 u80 80) u110 110),(R (R Z7296 u75 75) u89 89),(R (R Z721 u80 80) u110 110),(R (R Z721 u80 80) u110 110)⟩,Z1924,Z3333,Z4630⟩,⟨⟨(R (R Z1144 u85 85) u118 118),(R (R Z7399 u21 21) u85 85),(R (R Z1144 u85 85) u118 118),(R (R Z1144 u85 85) u118 118)⟩,Z2205,Z3652,Z6734⟩,⟨⟨Z1385,Z7537,Z1385,Z1385⟩,(R u116 Z2672 116),Z4026,(R Z6903 u74 74)⟩⟩⟩,⟨⟨⟨⟨Z186,(R (R Z6979 u21 21) u85 85),Z186,Z186⟩,⟨(R u96 Z1446 96),(R (R Z7571 u21 21) u85 85),(R u96 Z1446 96),(R u96 Z1446 96)⟩,Z2797,Z4110⟩,⟨⟨(R (R Z483 u2 2) u9 9),(R (R (R Z7203 u21 21) u74 74) u85 85),(R (R Z483 u2 2) u9 9),(R (R Z483 u2 2) u9 9)⟩,⟨(R (R u96 (R Z1658 u80 80) 96) u128 128),(R (R (R Z7678 u21 21) u85 85) u118 118),(R (R u96 (R Z1658 u80 80) 96) u128 128),(R (R u96 (R Z1658 u80 80) 96) u128 128)⟩,Z3109,Z4406⟩,⟨⟨(R u50 Z898 50),(R Z7325 u75 75),(R u50 Z898 50),(R u50 Z898 50)⟩,(R u111 Z2018 111),Z3430,Z4737⟩,⟨⟨(R u32 Z1212 32),(R (R Z7427 u21 21) u85 85),(R u32 Z1212 32),(R u32 Z1212 32)⟩,Z2314,Z3764,(R (R Z6774 u75 75) u118 118)⟩⟩,⟨⟨⟨(R u5 Z255 5),Z7082,(R u5 Z255 5),(R u5 Z255 5)⟩,⟨(R u32 Z1520 32),Z7605,(R u32 Z1520 32),(R u32 Z1520 32)⟩,(R u113 Z2921 113),Z4190⟩,⟨⟨(R (R (R (R Z613 u74 74) u75 75) u80 80) u108 108),(R (R (R Z7228 u21 21) u74 74) u85 85),(R (R (R (R Z613 u74 74) u75 75) u80 80) u108 108),(R (R (R (R Z613 u74 74) u75 75) u80 80) u108 108)⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),(R Z7702 u89 89),(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,Z3191,Z4478⟩,⟨⟨(R (R Z988 u67 67) u115 115),(R (R Z7343 u75 75) u89 89),(R (R Z988 u67 67) u115 115),(R (R Z988 u67 67) u115 115)⟩,(R (R (R Z2108 u9 9) u33 33) u57 57),Z3501,Z5432⟩,⟨⟨Z1255,Z7471,Z1255,Z1255⟩,(R u48 Z2352 48),Z3860,(R Z6813 u118 118)⟩⟩,⟨⟨⟨Z309,(R (R (R Z7113 u21 21) u85 85) u118 118),Z309,Z309⟩,⟨(R u96 Z1559 96),(R (R (R Z7636 u21 21) u85 85) u89 89),(R u96 Z1559 96),(R u96 Z1559 96)⟩,Z2991,Z4242⟩,⟨⟨(R Z665 u69 69),(R Z7257 u74 74),(R Z665 u69 69),(R Z665 u69 69)⟩,⟨Z1871,Z7775,Z1871,Z1871⟩,(R u111 Z3254 111),Z4546⟩,⟨⟨Z1029,(R Z7374 u75 75),Z1029,Z1029⟩,Z2156,Z3615,(R (R Z6453 u21 21) u85 85)⟩,⟨⟨(R (R Z1356 u74 74) u89 89),(R (R Z7510 u21 21) u85 85),(R (R Z1356 u74 74) u89 89),(R (R Z1356 u74 74) u89 89)⟩,(R u48 (R Z2471 u47 47) 48),Z3974,Z6839⟩⟩,⟨⟨⟨Z378,Z7156,Z378,Z378⟩,⟨(R u96 Z1602 96),(R (R (R Z7655 u21 21) u85 85) u118 118),(R u96 Z1602 96),(R u96 Z1602 96)⟩,(R Z3046 u115 115),Z4330⟩,⟨⟨(R Z747 u47 47),(R Z7305 u75 75),(R Z747 u47 47),(R Z747 u47 47)⟩,(R (R Z1972 u104 104) u110 110),Z3352,Z4650⟩,⟨⟨Z1155,Z7408,Z1155,Z1155⟩,(R u111 Z2227 111),Z3684,Z6739⟩,⟨⟨(R Z1408 u89 89),Z7542,(R Z1408 u89 89),(R Z1408 u89 89)⟩,(R u116 (R (R Z2676 u114 114) u115 115) 116),Z4050,(R (R Z6927 u75 75) u118 118)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R Z6959 u21 21) u85 85),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,⟨(R u32 Z1414 32),Z7551,(R u32 Z1414 32),(R u32 Z1414 32)⟩,(R u113 Z2719 113),Z4070⟩,⟨⟨(R (R Z403 u80 80) u104 104),(R (R (R (R Z7176 u21 21) u74 74) u75 75) u85 85),(R (R Z403 u80 80) u104 104),(R (R Z403 u80 80) u104 104)⟩,⟨(R u96 Z1607 96),(R (R Z7660 u21 21) u85 85),(R u96 Z1607 96),(R u96 Z1607 96)⟩,Z3052,Z4362⟩,⟨⟨(R u111 Z766 111),(R Z7311 u75 75),(R u111 Z766 111),(R u111 Z766 111)⟩,Z1980,Z3394,Z4678⟩,⟨⟨Z1192,Z7415,Z1192,Z1192⟩,(R u48 Z2249 48),Z3704,Z6747⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),(R Z7040 u74 74),(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,⟨(R u96 Z1457 96),(R Z7579 u89 89),(R u96 Z1457 96),(R u96 Z1457 96)⟩,Z2822,Z4130⟩,⟨⟨Z531,(R (R Z7210 u74 74) u118 118),Z531,Z531⟩,⟨Z1712,(R (R Z7684 u21 21) u85 85),Z1712,Z1712⟩,Z3134,Z4426⟩,⟨⟨(R (R Z933 u66 66) u114 114),(R Z7331 u75 75),(R (R Z933 u66 66) u114 114),(R (R Z933 u66 66) u114 114)⟩,(R u111 Z2023 111),Z3452,Z4929⟩,⟨⟨(R u32 Z1221 32),(R (R Z7433 u21 21) u85 85),(R u32 Z1221 32),(R u32 Z1221 32)⟩,(R u111 Z2334 111),Z3828,(R (R Z6781 u21 21) u85 85)⟩⟩,⟨⟨⟨Z287,(R (R Z7095 u21 21) u85 85),Z287,Z287⟩,⟨(R u32 Z1531 32),Z7616,(R u32 Z1531 32),(R u32 Z1531 32)⟩,(R u113 Z2936 113),Z4210⟩,⟨⟨Z621,(R (R (R Z7234 u21 21) u74 74) u85 85),Z621,Z621⟩,⟨(R (R Z1817 u67 67) u115 115),(R (R Z7713 u89 89) u118 118),(R (R Z1817 u67 67) u115 115),(R (R Z1817 u67 67) u115 115)⟩,Z3211,Z4494⟩,⟨⟨Z1001,(R (R Z7349 u75 75) u89 89),Z1001,Z1001⟩,Z2130,Z3515,Z5662⟩,⟨⟨Z1313,Z7494,Z1313,Z1313⟩,(R u112 (R u111 Z2429 111) 112),Z3868,(R (R Z6819 u21 21) u85 85)⟩⟩,⟨⟨⟨Z320,(R Z7118 u89 89),Z320,Z320⟩,⟨(R u32 Z1574 32),(R (R (R Z7642 u21 21) u85 85) u89 89),(R u32 Z1574 32),(R u32 Z1574 32)⟩,Z2999,Z4266⟩,⟨⟨Z671,(R Z7274 u74 74),Z671,Z671⟩,⟨Z1900,Z7792,Z1900,Z1900⟩,(R u48 (R u32 Z3274 32) 48),Z4586⟩,⟨⟨Z1036,(R Z7381 u75 75),Z1036,Z1036⟩,(R (R (R Z2185 u74 74) u108 108) u110 110),Z3620,(R (R Z6481 u21 21) u85 85)⟩,⟨⟨Z1368,Z7524,Z1368,Z1368⟩,(R u50 (R u49 Z2527 49) 50),Z3994,Z6855⟩⟩⟩,⟨⟨⟨⟨Z160,(R (R (R Z6971 u21 21) u85 85) u89 89),Z160,Z160⟩,⟨(R u32 Z1425 32),Z7561,(R u32 Z1425 32),(R u32 Z1425 32)⟩,Z2749,Z4082⟩,⟨⟨(R (R (R Z455 u74 74) u75 75) u89 89),(R (R (R Z7183 u74 74) u75 75) u118 118),(R (R (R Z455 u74 74) u75 75) u89 89),(R (R (R Z455 u74 74) u75 75) u89 89)⟩,⟨(R u32 Z1642 32),(R (R Z7665 u21 21) u85 85),(R u32 Z1642 32),(R u32 Z1642 32)⟩,(R Z3078 u52 52),Z4378⟩,⟨⟨(R u48 (R u32 Z793 32) 48),(R Z7316 u75 75),(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,Z1993,Z3413,Z4694⟩,⟨⟨(R Z1196 u85 85),Z7420,(R Z1196 u85 85),(R Z1196 u85 85)⟩,(R u48 Z2260 48),Z3735,(R Z6761 u74 74)⟩⟩,⟨⟨⟨(R u5 (R u1 Z201 1) 5),(R Z7053 u75 75),(R u5 (R u1 Z201 1) 5),(R u5 (R u1 Z201 1) 5)⟩,⟨Z1502,(R Z7587 u89 89),Z1502,Z1502⟩,(R Z2836 u115 115),Z4150⟩,⟨⟨(R (R Z538 u3 3) u9 9),(R Z7218 u74 74),(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R (R Z1761 u66 66) u114 114),(R Z7689 u89 89),(R (R Z1761 u66 66) u114 114),(R (R Z1761 u66 66) u114 114)⟩,Z3152,Z4446⟩,⟨⟨(R (R Z957 u3 3) u17 17),(R (R (R Z7335 u21 21) u75 75) u85 85),(R (R Z957 u3 3) u17 17),(R (R Z957 u3 3) u17 17)⟩,(R u48 Z2038 48),Z3463,Z4985⟩,⟨⟨(R u96 Z1236 96),Z7453,(R u96 Z1236 96),(R u96 Z1236 96)⟩,Z2339,Z3832,(R Z6801 u118 118)⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),Z7103,(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,⟨(R u96 Z1546 96),Z7627,(R u96 Z1546 96),(R u96 Z1546 96)⟩,Z2962,Z4218⟩,⟨⟨(R u5 Z633 5),(R (R Z7238 u74 74) u89 89),(R u5 Z633 5),(R u5 Z633 5)⟩,⟨Z1827,(R Z7727 u89 89),Z1827,Z1827⟩,(R Z3236 u47 47),Z4510⟩,⟨⟨Z1017,(R Z7355 u75 75),Z1017,Z1017⟩,Z2135,Z3560,(R (R (R Z6185 u21 21) u74 74) u85 85)⟩,⟨⟨Z1317,(R (R Z7502 u21 21) u85 85),Z1317,Z1317⟩,(R u112 (R u111 Z2433 111) 112),Z3875,(R (R (R Z6824 u21 21) u85 85) u118 118)⟩⟩,⟨⟨⟨Z346,(R Z7132 u118 118),Z346,Z346⟩,⟨(R u32 Z1579 32),(R (R (R Z7647 u21 21) u85 85) u118 118),(R u32 Z1579 32),(R u32 Z1579 32)⟩,Z3018,Z4290⟩,⟨⟨Z697,(R Z7290 u74 74),Z697,Z697⟩,⟨(R Z1920 u69 69),(R Z7846 u118 118),(R Z1920 u69 69),(R Z1920 u69 69)⟩,Z3320,Z4618⟩,⟨⟨Z1138,(R Z7393 u75 75),Z1138,Z1138⟩,Z2193,Z3647,(R (R Z6719 u21 21) u85 85)⟩,⟨⟨Z1377,Z7532,Z1377,Z1377⟩,(R u50 (R u49 Z2531 49) 50),Z4010,Z6888⟩⟩⟩,⟨⟨⟨⟨(R (R Z164 u2 2) u3 3),(R (R Z6975 u21 21) u85 85),(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,⟨(R u96 Z1440 96),(R (R Z7568 u21 21) u85 85),(R u96 Z1440 96),(R u96 Z1440 96)⟩,Z2787,Z4098⟩,⟨⟨Z478,(R Z7189 u74 74),Z478,Z478⟩,⟨(R u96 Z1648 96),(R (R Z7670 u21 21) u85 85),(R u96 Z1648 96),(R u96 Z1648 96)⟩,(R (R Z3101 u108 108) u128 128),Z4394⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z7321 u75 75) u89 89),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,Z2015,Z3424,Z4718⟩,⟨⟨(R u32 Z1206 32),(R (R Z7424 u21 21) u85 85),(R u32 Z1206 32),(R u32 Z1206 32)⟩,Z2304,Z3760,(R (R Z6768 u75 75) u89 89)⟩⟩,⟨⟨⟨(R (R u5 Z218 5) u21 21),(R Z7066 u75 75),(R (R u5 Z218 5) u21 21),(R (R u5 Z218 5) u21 21)⟩,⟨(R (R Z1517 u85 85) u89 89),Z7598,(R (R Z1517 u85 85) u89 89),(R (R Z1517 u85 85) u89 89)⟩,(R Z2865 u52 52),Z4166⟩,⟨⟨Z590,(R Z7224 u74 74),Z590,Z590⟩,⟨Z1770,(R Z7697 u89 89),Z1770,Z1770⟩,Z3158,Z4466⟩,⟨⟨Z967,(R (R (R Z7340 u21 21) u75 75) u85 85),Z967,Z967⟩,Z2083,Z3488,Z5235⟩,⟨⟨(R u96 Z1244 96),Z7465,(R u96 Z1244 96),(R u96 Z1244 96)⟩,(R u48 Z2349 48),Z3856,Z6808⟩⟩,⟨⟨⟨Z300,(R (R Z7109 u21 21) u85 85),Z300,Z300⟩,⟨(R u96 Z1556 96),(R (R (R Z7633 u21 21) u85 85) u89 89),(R u96 Z1556 96),(R u96 Z1556 96)⟩,Z2984,Z4230⟩,⟨⟨Z647,(R (R Z7245 u74 74) u89 89),Z647,Z647⟩,⟨(R u116 Z1854 116),(R Z7736 u118 118),(R u116 Z1854 116),(R u116 Z1854 116)⟩,(R u111 Z3251 111),Z4534⟩,⟨⟨(R u116 Z1024 116),(R Z7366 u75 75),(R u116 Z1024 116),(R u116 Z1024 116)⟩,Z2146,Z3575,(R (R Z6355 u21 21) u85 85)⟩,⟨⟨Z1351,(R (R (R Z7507 u21 21) u85 85) u118 118),Z1351,Z1351⟩,(R u112 (R u111 Z2437 111) 112),Z3884,(R (R Z6828 u21 21) u85 85)⟩⟩,⟨⟨⟨(R (R Z352 u67 67) u69 69),Z7144,(R (R Z352 u67 67) u69 69),(R (R Z352 u67 67) u69 69)⟩,⟨(R u96 Z1599 96),(R (R Z7651 u21 21) u85 85),(R u96 Z1599 96),(R u96 Z1599 96)⟩,Z3031,Z4310⟩,⟨⟨(R (R (R Z723 u74 74) u80 80) u110 110),(R Z7298 u75 75),(R (R (R Z723 u74 74) u80 80) u110 110),(R (R (R Z723 u74 74) u80 80) u110 110)⟩,Z1934,Z3335,Z4634⟩,⟨⟨(R (R Z1145 u85 85) u118 118),Z7401,(R (R Z1145 u85 85) u118 118),(R (R Z1145 u85 85) u118 118)⟩,Z2209,Z3653,Z6735⟩,⟨⟨Z1395,Z7538,Z1395,Z1395⟩,(R u116 Z2673 116),Z4030,(R Z6904 u74 74)⟩⟩⟩,⟨⟨⟨⟨Z187,(R (R Z6980 u21 21) u85 85),Z187,Z187⟩,⟨(R u96 Z1450 96),(R (R (R Z7573 u21 21) u85 85) u118 118),(R u96 Z1450 96),(R u96 Z1450 96)⟩,Z2807,Z4114⟩,⟨⟨(R (R Z484 u2 2) u9 9),(R Z7205 u74 74),(R (R Z484 u2 2) u9 9),(R (R Z484 u2 2) u9 9)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R (R Z7679 u21 21) u85 85) u118 118),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,Z3121,Z4410⟩,⟨⟨(R u50 Z901 50),(R (R Z7327 u75 75) u118 118),(R u50 Z901 50),(R u50 Z901 50)⟩,Z2019,Z3432,Z4743⟩,⟨⟨(R u32 Z1215 32),(R (R (R Z7429 u21 21) u85 85) u118 118),(R u32 Z1215 32),(R u32 Z1215 32)⟩,Z2315,Z3813,(R Z6775 u75 75)⟩⟩,⟨⟨⟨Z261,(R (R Z7083 u21 21) u85 85),Z261,Z261⟩,⟨(R u32 Z1521 32),Z7608,(R u32 Z1521 32),(R u32 Z1521 32)⟩,(R u113 Z2924 113),Z4194⟩,⟨⟨(R (R (R (R Z614 u74 74) u75 75) u80 80) u108 108),(R (R (R Z7229 u21 21) u74 74) u85 85),(R (R (R (R Z614 u74 74) u75 75) u80 80) u108 108),(R (R (R (R Z614 u74 74) u75 75) u80 80) u108 108)⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),(R Z7703 u89 89),(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,(R (R (R Z3205 u110 110) u118 118) u128 128),Z4482⟩,⟨⟨Z989,(R (R Z7344 u75 75) u89 89),Z989,Z989⟩,(R (R (R Z2109 u9 9) u33 33) u57 57),Z3503,Z5498⟩,⟨⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z7487,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,(R u48 Z2359 48),Z3861,Z6814⟩⟩,⟨⟨⟨Z310,(R (R Z7114 u21 21) u85 85),Z310,Z310⟩,⟨(R u96 Z1560 96),(R (R (R (R Z7638 u21 21) u85 85) u89 89) u118 118),(R u96 Z1560 96),(R u96 Z1560 96)⟩,(R Z2993 u114 114),Z4246⟩,⟨⟨(R Z666 u69 69),(R (R Z7260 u74 74) u118 118),(R Z666 u69 69),(R Z666 u69 69)⟩,⟨Z1873,Z7781,Z1873,Z1873⟩,Z3255,Z4550⟩,⟨⟨(R u116 Z1030 116),(R Z7375 u75 75),(R u116 Z1030 116),(R u116 Z1030 116)⟩,Z2162,Z3616,(R (R Z6457 u21 21) u85 85)⟩,⟨⟨(R (R Z1357 u74 74) u89 89),(R (R Z7511 u21 21) u85 85),(R (R Z1357 u74 74) u89 89),(R (R Z1357 u74 74) u89 89)⟩,(R u113 Z2515 113),Z3978,Z6841⟩⟩,⟨⟨⟨Z379,(R Z7163 u118 118),Z379,Z379⟩,⟨(R u96 Z1603 96),(R (R Z7656 u21 21) u85 85),(R u96 Z1603 96),(R u96 Z1603 96)⟩,(R Z3047 u115 115),Z4334⟩,⟨⟨(R Z748 u47 47),(R Z7307 u75 75),(R Z748 u47 47),(R Z748 u47 47)⟩,(R (R (R Z1974 u104 104) u110 110) u118 118),Z3355,Z4654⟩,⟨⟨Z1167,Z7410,Z1167,Z1167⟩,Z2229,Z3688,Z6740⟩,⟨⟨(R (R Z1409 u75 75) u89 89),Z7543,(R (R Z1409 u75 75) u89 89),(R (R Z1409 u75 75) u89 89)⟩,(R u116 (R (R Z2677 u114 114) u115 115) 116),Z4054,(R (R Z6934 u21 21) u85 85)⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z141,(R Z6966 u118 118),Z141,Z141⟩,⟨(R u32 Z1418 32),(R Z7557 u118 118),(R u32 Z1418 32),(R u32 Z1418 32)⟩,(R u113 Z2724 113),Z4074⟩,⟨⟨(R (R Z404 u80 80) u104 104),(R (R (R Z7177 u74 74) u75 75) u89 89),(R (R Z404 u80 80) u104 104),(R (R Z404 u80 80) u104 104)⟩,⟨Z1624,(R (R (R Z7662 u21 21) u85 85) u118 118),Z1624,Z1624⟩,(R Z3074 u52 52),Z4366⟩,⟨⟨(R u111 Z770 111),(R Z7312 u75 75),(R u111 Z770 111),(R u111 Z770 111)⟩,Z1983,Z3395,Z4682⟩,⟨⟨Z1193,Z7416,Z1193,Z1193⟩,(R u48 Z2253 48),Z3706,(R Z6750 u74 74)⟩⟩,⟨⟨⟨(R Z192 u67 67),(R (R (R Z7041 u21 21) u74 74) u85 85),(R Z192 u67 67),(R Z192 u67 67)⟩,⟨(R u96 Z1458 96),(R Z7580 u89 89),(R u96 Z1458 96),(R u96 Z1458 96)⟩,Z2833,Z4138⟩,⟨⟨(R (R Z533 u3 3) u9 9),(R Z7212 u74 74),(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,⟨(R u50 Z1726 50),(R (R Z7685 u21 21) u85 85),(R u50 Z1726 50),(R u50 Z1726 50)⟩,Z3135,Z4430⟩,⟨⟨(R (R Z934 u66 66) u114 114),(R (R (R (R Z7332 u21 21) u75 75) u85 85) u89 89),(R (R Z934 u66 66) u114 114),(R (R Z934 u66 66) u114 114)⟩,(R Z2026 u104 104),Z3456,Z4971⟩,⟨⟨(R u96 Z1229 96),(R Z7435 u89 89),(R u96 Z1229 96),(R u96 Z1229 96)⟩,(R u111 Z2335 111),Z3829,Z6793⟩⟩,⟨⟨⟨Z288,(R Z7096 u89 89),Z288,Z288⟩,⟨(R u32 Z1532 32),Z7617,(R u32 Z1532 32),(R u32 Z1532 32)⟩,Z2946,Z4212⟩,⟨⟨Z622,(R (R (R Z7235 u21 21) u74 74) u85 85),Z622,Z622⟩,⟨Z1818,(R Z7716 u89 89),Z1818,Z1818⟩,Z3222,Z4498⟩,⟨⟨(R Z1011 u52 52),(R (R Z7350 u75 75) u89 89),(R Z1011 u52 52),(R Z1011 u52 52)⟩,Z2131,Z3553,(R (R Z5981 u21 21) u85 85)⟩,⟨⟨Z1314,(R Z7496 u118 118),Z1314,Z1314⟩,(R u112 (R u111 Z2430 111) 112),Z3869,(R (R Z6820 u21 21) u85 85)⟩⟩,⟨⟨⟨Z334,(R Z7119 u89 89),Z334,Z334⟩,⟨(R u32 Z1575 32),(R (R Z7643 u21 21) u85 85),(R u32 Z1575 32),(R u32 Z1575 32)⟩,Z3005,Z4270⟩,⟨⟨Z689,(R (R Z7284 u74 74) u118 118),Z689,Z689⟩,⟨Z1905,(R Z7809 u118 118),Z1905,Z1905⟩,(R u48 (R u32 Z3280 32) 48),Z4598⟩,⟨⟨Z1095,(R (R Z7388 u75 75) u118 118),Z1095,Z1095⟩,(R (R Z2187 u74 74) u110 110),Z3632,(R (R Z6485 u21 21) u85 85)⟩,⟨⟨Z1374,Z7528,Z1374,Z1374⟩,(R u50 (R u49 Z2528 49) 50),Z3998,(R Z6864 u118 118)⟩⟩⟩,⟨⟨⟨⟨Z161,(R (R Z6972 u21 21) u85 85),Z161,Z161⟩,⟨(R u32 Z1426 32),Z7562,(R u32 Z1426 32),(R u32 Z1426 32)⟩,Z2750,Z4086⟩,⟨⟨Z471,(R (R Z7184 u74 74) u75 75),Z471,Z471⟩,⟨(R u96 Z1643 96),(R (R Z7666 u21 21) u85 85),(R u96 Z1643 96),(R u96 Z1643 96)⟩,(R u116 Z3080 116),Z4382⟩,⟨⟨(R u48 (R u32 Z796 32) 48),(R Z7317 u75 75),(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,Z1996,Z3418,Z4702⟩,⟨⟨(R Z1197 u85 85),Z7421,(R Z1197 u85 85),(R Z1197 u85 85)⟩,(R u48 Z2261 48),Z3756,(R Z6765 u75 75)⟩⟩,⟨⟨⟨(R u5 (R u1 Z205 1) 5),(R (R (R Z7056 u21 21) u75 75) u85 85),(R u5 (R u1 Z205 1) 5),(R u5 (R u1 Z205 1) 5)⟩,⟨Z1508,Z7590,Z1508,Z1508⟩,(R Z2838 u115 115),Z4154⟩,⟨⟨Z565,(R Z7219 u74 74),Z565,Z565⟩,⟨(R (R Z1762 u66 66) u114 114),(R (R Z7692 u89 89) u118 118),(R (R Z1762 u66 66) u114 114),(R (R Z1762 u66 66) u114 114)⟩,Z3153,Z4450⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z7336 u21 21) u75 75) u85 85),(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,(R u48 Z2039 48),Z3464,Z4996⟩,⟨⟨(R u96 Z1238 96),Z7454,(R u96 Z1238 96),(R u96 Z1238 96)⟩,Z2340,Z3852,Z6803⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z7105,(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,⟨(R u96 Z1547 96),Z7629,(R u96 Z1547 96),(R u96 Z1547 96)⟩,(R u50 Z2964 50),Z4222⟩,⟨⟨Z634,(R (R Z7239 u74 74) u89 89),Z634,Z634⟩,⟨(R Z1842 u52 52),(R Z7728 u89 89),(R Z1842 u52 52),(R Z1842 u52 52)⟩,Z3248,Z4514⟩,⟨⟨Z1018,(R (R Z7357 u75 75) u118 118),Z1018,Z1018⟩,Z2136,Z3561,(R (R (R Z6245 u21 21) u75 75) u85 85)⟩,⟨⟨Z1327,(R (R Z7503 u21 21) u85 85),Z1327,Z1327⟩,(R u112 (R u111 Z2434 111) 112),Z3880,(R (R Z6825 u21 21) u85 85)⟩⟩,⟨⟨⟨(R (R Z347 u67 67) u69 69),Z7133,(R (R Z347 u67 67) u69 69),(R (R Z347 u67 67) u69 69)⟩,⟨(R u32 Z1580 32),(R (R Z7648 u21 21) u85 85),(R u32 Z1580 32),(R u32 Z1580 32)⟩,(R (R Z3020 u51 51) u57 57),Z4294⟩,⟨⟨Z705,(R Z7294 u75 75),Z705,Z705⟩,⟨(R Z1922 u69 69),(R Z7847 u118 118),(R Z1922 u69 69),(R Z1922 u69 69)⟩,Z3324,Z4622⟩,⟨⟨(R Z1142 u85 85),(R Z7395 u75 75),(R Z1142 u85 85),(R Z1142 u85 85)⟩,Z2203,Z3649,(R Z6732 u75 75)⟩,⟨⟨Z1380,(R Z7534 u118 118),Z1380,Z1380⟩,(R u50 (R u49 Z2532 49) 50),Z4014,(R (R Z6889 u21 21) u85 85)⟩⟩⟩,⟨⟨⟨⟨(R (R Z165 u2 2) u3 3),(R (R (R Z6977 u21 21) u85 85) u118 118),(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,⟨(R u96 Z1444 96),(R (R Z7569 u21 21) u85 85),(R u96 Z1444 96),(R u96 Z1444 96)⟩,Z2795,Z4102⟩,⟨⟨(R (R Z480 u2 2) u9 9),(R (R (R Z7190 u21 21) u74 74) u85 85),(R (R Z480 u2 2) u9 9),(R (R Z480 u2 2) u9 9)⟩,⟨(R u96 Z1649 96),(R (R Z7671 u21 21) u85 85),(R u96 Z1649 96),(R u96 Z1649 96)⟩,Z3105,Z4398⟩,⟨⟨Z883,(R Z7322 u75 75),Z883,Z883⟩,Z2016,Z3427,Z4726⟩,⟨⟨(R u32 Z1209 32),(R (R Z7425 u21 21) u85 85),(R u32 Z1209 32),(R u32 Z1209 32)⟩,Z2312,Z3761,(R Z6769 u75 75)⟩⟩,⟨⟨⟨Z247,Z7069,Z247,Z247⟩,⟨(R (R Z1518 u85 85) u89 89),(R Z7600 u118 118),(R (R Z1518 u85 85) u89 89),(R (R Z1518 u85 85) u89 89)⟩,(R Z2866 u52 52),Z4170⟩,⟨⟨Z591,(R Z7225 u74 74),Z591,Z591⟩,⟨(R (R Z1787 u3 3) u33 33),(R Z7698 u89 89),(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,Z3163,Z4470⟩,⟨⟨(R (R Z985 u67 67) u115 115),(R (R (R Z7341 u21 21) u75 75) u85 85),(R (R Z985 u67 67) u115 115),(R (R Z985 u67 67) u115 115)⟩,Z2084,Z3498,Z5241⟩,⟨⟨(R u96 Z1245 96),Z7467,(R u96 Z1245 96),(R u96 Z1245 96)⟩,(R u48 Z2350 48),Z3857,Z6809⟩⟩,⟨⟨⟨(R u5 Z302 5),(R (R Z7110 u21 21) u85 85),(R u5 Z302 5),(R u5 Z302 5)⟩,⟨(R u96 Z1557 96),(R (R (R Z7634 u21 21) u85 85) u89 89),(R u96 Z1557 96),(R u96 Z1557 96)⟩,Z2985,Z4234⟩,⟨⟨Z648,(R (R Z7252 u74 74) u118 118),Z648,Z648⟩,⟨(R u116 Z1860 116),(R Z7743 u118 118),(R u116 Z1860 116),(R u116 Z1860 116)⟩,Z3252,Z4538⟩,⟨⟨(R u116 Z1025 116),(R Z7368 u75 75),(R u116 Z1025 116),(R u116 Z1025 116)⟩,Z2152,Z3613,(R (R Z6401 u21 21) u85 85)⟩,⟨⟨(R (R Z1354 u74 74) u89 89),(R (R Z7508 u21 21) u85 85),(R (R Z1354 u74 74) u89 89),(R (R Z1354 u74 74) u89 89)⟩,(R u111 Z2453 111),Z3885,(R Z6836 u89 89)⟩⟩,⟨⟨⟨Z353,(R Z7147 u118 118),Z353,Z353⟩,⟨(R u96 Z1600 96),(R (R Z7652 u21 21) u85 85),(R u96 Z1600 96),(R u96 Z1600 96)⟩,Z3032,Z4314⟩,⟨⟨Z724,(R Z7299 u75 75),Z724,Z724⟩,Z1957,Z3339,Z4642⟩,⟨⟨(R (R Z1146 u85 85) u118 118),Z7403,(R (R Z1146 u85 85) u118 118),(R (R Z1146 u85 85) u118 118)⟩,(R Z2212 u47 47),Z3665,(R (R Z6736 u21 21) u85 85)⟩,⟨⟨Z1404,Z7539,Z1404,Z1404⟩,(R u116 Z2674 116),Z4034,(R (R (R Z6905 u21 21) u74 74) u85 85)⟩⟩⟩,⟨⟨⟨⟨(R (R Z188 u66 66) u67 67),(R (R Z6981 u21 21) u85 85),(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,⟨(R u96 Z1451 96),(R (R Z7575 u21 21) u85 85),(R u96 Z1451 96),(R u96 Z1451 96)⟩,(R (R Z2813 u51 51) u53 53),Z4118⟩,⟨⟨Z518,(R Z7206 u74 74),Z518,Z518⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R (R Z7680 u21 21) u85 85) u118 118),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R Z3128 u57 57),Z4414⟩,⟨⟨(R (R Z904 u2 2) u17 17),(R Z7328 u75 75),(R (R Z904 u2 2) u17 17),(R (R Z904 u2 2) u17 17)⟩,(R u111 Z2020 111),Z3433,Z4909⟩,⟨⟨(R u32 Z1216 32),(R (R Z7430 u21 21) u85 85),(R u32 Z1216 32),(R u32 Z1216 32)⟩,(R Z2319 u47 47),Z3821,(R Z6776 u75 75)⟩⟩,⟨⟨⟨Z262,Z7085,Z262,Z262⟩,⟨(R u32 Z1522 32),Z7611,(R u32 Z1522 32),(R u32 Z1522 32)⟩,(R u113 Z2927 113),Z4198⟩,⟨⟨(R (R (R Z616 u75 75) u80 80) u108 108),(R (R (R Z7230 u21 21) u74 74) u85 85),(R (R (R Z616 u75 75) u80 80) u108 108),(R (R (R Z616 u75 75) u80 80) u108 108)⟩,⟨Z1796,(R Z7705 u89 89),Z1796,Z1796⟩,(R (R Z3206 u118 118) u128 128),Z4484⟩,⟨⟨Z992,(R (R Z7345 u75 75) u89 89),Z992,Z992⟩,Z2113,Z3505,Z5592⟩,⟨⟨(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R Z7489 u21 21) u85 85),(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,(R u48 Z2363 48),Z3862,Z6815⟩⟩,⟨⟨⟨(R u5 Z314 5),(R (R Z7115 u21 21) u85 85),(R u5 Z314 5),(R u5 Z314 5)⟩,⟨(R u96 Z1561 96),(R (R (R Z7639 u21 21) u85 85) u89 89),(R u96 Z1561 96),(R u96 Z1561 96)⟩,(R Z2994 u114 114),Z4250⟩,⟨⟨(R Z668 u69 69),(R Z7262 u74 74),(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u5 Z1875 5),(R Z7788 u118 118),(R u5 Z1875 5),(R u5 Z1875 5)⟩,(R u111 Z3256 111),Z4562⟩,⟨⟨(R u116 Z1031 116),(R (R Z7378 u75 75) u118 118),(R u116 Z1031 116),(R u116 Z1031 116)⟩,Z2170,Z3617,(R (R Z6461 u21 21) u85 85)⟩,⟨⟨(R (R Z1358 u74 74) u89 89),(R Z7513 u89 89),(R (R Z1358 u74 74) u89 89),(R (R Z1358 u74 74) u89 89)⟩,(R u113 Z2517 113),Z3982,(R Z6843 u118 118)⟩⟩,⟨⟨⟨Z380,Z7167,Z380,Z380⟩,⟨(R u96 Z1604 96),(R (R Z7657 u21 21) u85 85),(R u96 Z1604 96),(R u96 Z1604 96)⟩,(R Z3049 u115 115),Z4338⟩,⟨⟨(R Z749 u47 47),(R (R (R Z7308 u21 21) u75 75) u85 85),(R Z749 u47 47),(R Z749 u47 47)⟩,(R (R (R Z1976 u104 104) u110 110) u118 118),Z3357,Z4666⟩,⟨⟨Z1180,(R (R Z7411 u21 21) u85 85),Z1180,Z1180⟩,(R u111 Z2232 111),Z3697,Z6741⟩,⟨⟨(R (R Z1410 u75 75) u89 89),Z7545,(R (R Z1410 u75 75) u89 89),(R (R Z1410 u75 75) u89 89)⟩,(R u116 (R (R Z2678 u114 114) u115 115) 116),Z4058,Z6946⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20435 ok20435)
