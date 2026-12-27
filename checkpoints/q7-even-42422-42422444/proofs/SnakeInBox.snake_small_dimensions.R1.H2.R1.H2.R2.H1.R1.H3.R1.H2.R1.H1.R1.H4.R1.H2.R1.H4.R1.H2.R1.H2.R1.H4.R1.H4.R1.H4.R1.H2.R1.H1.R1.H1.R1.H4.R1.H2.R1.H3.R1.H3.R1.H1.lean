import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1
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
private def s34773 : Store4 := (node (node (node (node (node (node (lf 1204363) (lf 6198817661073102192664) (lf 1125993373519118378) (lf 1204363)) (node (lf 3288702993) (lf 9372026969911710318676) (lf 3288702993) (lf 3288702993)) (node (lf 130306960629957) (lf 90169484050468) (lf 130306960629957) (lf 130306960629957)) (node (lf 1153054011597390000) (lf 107761669881924) (lf 1153054011597390000) (lf 1153054011597390000))) (node (node (lf 46732801155093) (lf 9150422815860589019164) (lf 1098986069137719364) (lf 46732801155093)) (node (lf 1396180759832100919) (lf 93468018163745) (lf 1396180759832100919) (lf 1396180759832100919)) (node (lf 102762089264516544363790356) (lf 97865662644274) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 114852675792889672658288700) (lf 7231925398996240449556) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 8043492070650799079562) (lf 9372080983420424912926) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 4094124077) (lf 1098966830100152346) (lf 4094124077) (lf 4094124077)) (node (lf 104576584825608357357961242) (lf 909811792090447884) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3522857) (lf 7748434236359582302234) (lf 3522857) (lf 3522857))) (node (node (lf 10920940896786848227364) (lf 9371900852629469298742) (lf 10920940896786848227364) (lf 10920940896786848227364)) (node (lf 9445588753034933305504) (lf 107759522054177) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 729169) (lf 1126029657402867724) (lf 729169) (lf 729169)) (node (lf 5829855753602429288464) (lf 882795694300626980) (lf 5829855753602429288464) (lf 5829855753602429288464)))) (node (node (node (lf 13624500363) (lf 9371765728147973521432) (lf 882803391418892338) (lf 13624500363)) (node (lf 32439284441139) (lf 141303619682337) (lf 32439284441139) (lf 32439284441139)) (node (lf 999913480378728590) (lf 882786899952435220) (lf 999913480378728590) (lf 999913480378728590)) (node (lf 136355885252788) (lf 1126015365093998674) (lf 136355885252788) (lf 136355885252788))) (node (node (lf 954848893111279762) (lf 9298140883638609985564) (lf 1126015363751788626) (lf 954848893111279762)) (node (lf 8120639513) (lf 141303619895412) (lf 8120639513) (lf 8120639513)) (node (lf 121510330671253) (lf 1126010966644834378) (lf 121510330671253) (lf 121510330671253)) (node (lf 69826975227999) (lf 7748542319452104507412) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 8117414157133615939732) (lf 7527109346167288709164) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 12684992669) (lf 1062939679260966945) (lf 12684992669) (lf 12684992669)) (node (lf 8191345281055680184474) (lf 1098968476816801804) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 3440961) (lf 909811794104107034) (lf 3440961) (lf 3440961))) (node (node (lf 102815948431499) (lf 9150512904345811009594) (lf 102815948431499) (lf 102815948431499)) (node (lf 5772001352) (lf 1157562556744679498) (lf 5772001352) (lf 5772001352)) (node (lf 2105553) (lf 81373390880788) (lf 2105553) (lf 2105553)) (node (lf 6346391609265000529936) (lf 9224317882944665042980) (lf 6346391609265000529936) (lf 6346391609265000529936)))) (node (node (node (lf 113810124955787) (lf 7526983236581629083676) (lf 97863917699122) (lf 113810124955787)) (node (lf 64324987412501) (lf 17248092278) (lf 64324987412501) (lf 64324987412501)) (node (lf 14027448465) (lf 84671523045402) (lf 14027448465) (lf 14027448465)) (node (lf 113643749955258445950943320) (lf 6051225691885624573972) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 117659959279762) (lf 7822194193255813709854) (lf 117659959279762) (lf 117659959279762)) (node (lf 67624059232299) (lf 1098959680723755028) (lf 67624059232299) (lf 67624059232299)) (node (lf 1777753) (lf 134149546360948) (lf 1777753) (lf 1777753)) (node (lf 2105593) (lf 1062930883302752276) (lf 2105593) (lf 2105593))) (node (node (lf 8191210140627843104910) (lf 7896026214343152943150) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 12819325087) (lf 1157536166317735978) (lf 12819325087) (lf 12819325087)) (node (lf 16980353243) (lf 97863514603532) (lf 16980353243) (lf 16980353243)) (node (lf 3391835) (lf 1125984577426096154) (lf 3391835) (lf 3391835))) (node (node (lf 90673421238059478307651620) (lf 8855355999663247949896) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 50033081294923) (lf 141304022384744) (lf 50033081294923) (lf 50033081294923)) (node (lf 68177238007884) (lf 882795696448110628) (lf 68177238007884) (lf 68177238007884)) (node (lf 6862999522521609830416) (lf 7231925411090868355114) (lf 6862999522521609830416) (lf 6862999522521609830416)))) (node (node (node (lf 936836693155233928) (lf 8043555121041219354652) (lf 909834884787814468) (lf 936836693155233928)) (node (lf 101716973625493) (lf 141300800765964) (lf 101716973625493) (lf 101716973625493)) (node (lf 120410819158163) (lf 882798994580340778) (lf 120410819158163) (lf 120410819158163)) (node (lf 69277487677498) (lf 738671709728833556) (lf 69277487677498) (lf 69277487677498))) (node (node (lf 405355854314045467) (lf 7527109338470707314718) (lf 405355854314045467) (lf 405355854314045467)) (node (lf 105015911276715) (lf 909811792090505242) (lf 105015911276715) (lf 105015911276715)) (node (lf 14564270233) (lf 693635708220506124) (lf 14564270233) (lf 14564270233)) (node (lf 3424537) (lf 738675008666370074) (lf 3424537) (lf 3424537))) (node (node (lf 99517413531813) (lf 9372026949020989390894) (lf 99517413531813) (lf 99517413531813)) (node (lf 96718788214909369626001440) (lf 945853786940391474) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 14967070935) (lf 111058593857548) (lf 14967070935) (lf 14967070935)) (node (lf 3424633) (lf 765702103988781092) (lf 3424633) (lf 3424633))) (node (node (lf 61026184060971) (lf 9298140910026889052236) (lf 61026184060971) (lf 61026184060971)) (node (lf 59928551710789) (lf 81372987424780) (lf 59928551710789) (lf 59928551710789)) (node (lf 69826438094895) (lf 1098971777097170986) (lf 69826438094895) (lf 69826438094895)) (node (lf 9371927853336512643088) (lf 909820590197129258) (lf 9371927853336512643088) (lf 9371927853336512643088))))) (node (node (node (node (lf 110512261177481) (lf 6862900447727854010392) (lf 9224434979833511772202) (lf 110512261177481)) (node (lf 7583703057) (lf 9372062999808240975958) (lf 7583703057) (lf 7583703057)) (node (lf 1062970472097464516) (lf 111060204978250) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 66528305913909) (lf 945866981952340042) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 378330957880688661) (lf 8043699236229295472668) (lf 945866979804856394) (lf 378330957880688661)) (node (lf 12819292339) (lf 107761669537825) (lf 12819292339) (lf 12819292339)) (node (lf 134704738771155) (lf 107761267179588) (lf 134704738771155) (lf 134704738771155)) (node (lf 139105067245789) (lf 8707664924895688933396) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 8043618172539877081226) (lf 9371864816135868874792) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 4094074909) (lf 84671053348890) (lf 4094074909) (lf 4094074909)) (node (lf 121510733439131) (lf 84669777526796) (lf 121510733439131) (lf 121510733439131)) (node (lf 3457327) (lf 9002812833374113513498) (lf 3457327) (lf 3457327))) (node (node (lf 11879653513) (lf 9372026953419035902006) (lf 11879653513) (lf 11879653513)) (node (lf 5637734469) (lf 1126007667169984545) (lf 5637734469) (lf 5637734469)) (node (lf 1827037) (lf 137447141720076) (lf 1827037) (lf 1827037)) (node (lf 7526956208386795044880) (lf 7748542328248197529636) (lf 7526956208386795044880) (lf 7526956208386795044880)))) (node (node (node (lf 42334217707533) (lf 7896161310237346398232) (lf 8707773027779420438578) (lf 42334217707533)) (node (lf 3892756531) (lf 17248141448) (lf 3892756531) (lf 3892756531)) (node (lf 122059683872910) (lf 1062930885047582740) (lf 122059683872910) (lf 122059683872910)) (node (lf 69827109511223) (lf 9530425448) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 10671562899) (lf 9372080982320913285148) (lf 10671562899) (lf 10671562899)) (node (lf 16711622839) (lf 738671705165406228) (lf 16711622839) (lf 16711622839)) (node (lf 8117540287063797563540) (lf 1098993766927073362) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 140204578693311) (lf 9002920916466635718676) (lf 140204578693311) (lf 140204578693311))) (node (node (lf 1288063580436160538) (lf 9371783753541599313964) (lf 1288063580436160538) (lf 1288063580436160538)) (node (lf 4228341815) (lf 141298250924068) (lf 4228341815) (lf 4228341815)) (node (lf 9224371956382669815962) (lf 882798990016725004) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3547567) (lf 909811795043631130) (lf 3547567) (lf 3547567))) (node (node (lf 95669055742090) (lf 8043744288718243676218) (lf 95669055742090) (lf 95669055742090)) (node (lf 7047094345) (lf 115456103563297) (lf 7047094345) (lf 7047094345)) (node (lf 66528037642281) (lf 801725405597155354) (lf 66528037642281) (lf 66528037642281)) (node (lf 7379409277394614468624) (lf 90167873175588) (lf 7379409277394614468624) (lf 7379409277394614468624)))) (node (node (node (lf 927828394321764490) (lf 8855148809891132719132) (lf 9003074055346641010738) (lf 927828394321764490)) (node (lf 93091568025198314593337380) (lf 88521021014028) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 16174948553) (lf 765702105733611556) (lf 16174948553) (lf 16174948553)) (node (lf 113643749955257345633878072) (lf 7453178241490100633620) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 10330573028833030774804) (lf 6641611579735509680158) (lf 10330573028833030774804) (lf 10330573028833030774804)) (node (lf 67623924949035) (lf 141297177247764) (lf 67623924949035) (lf 67623924949035)) (node (lf 8120901717) (lf 90169483231244) (lf 8120901717) (lf 8120901717)) (node (lf 3482023) (lf 81371780202516) (lf 3482023) (lf 3482023))) (node (node (lf 270361) (lf 8855274920576303972398) (lf 270361) (lf 270361)) (node (lf 17114325175) (lf 93465870680097) (lf 17114325175) (lf 17114325175)) (node (lf 14832803997) (lf 97864454127628) (lf 14832803997) (lf 14832803997)) (node (lf 3440993) (lf 1098962979259269146) (lf 3440993) (lf 3440993))) (node (node (lf 103915460059301) (lf 9371873840927309676616) (lf 103915460059301) (lf 103915460059301)) (node (lf 120410416455883) (lf 1126029660020228204) (lf 120410416455883) (lf 120410416455883)) (node (lf 139104396091597) (lf 1062939681543258148) (lf 139104396091597) (lf 139104396091597)) (node (lf 7822257235954015617040) (lf 801734199542693930) (lf 7822257235954015617040) (lf 7822257235954015617040)))) (node (node (node (lf 10403094675) (lf 9371720694350722990108) (lf 945863681269973060) (lf 10403094675)) (node (lf 134702859460773) (lf 141303082745868) (lf 134702859460773) (lf 134702859460773)) (node (lf 119860996235410) (lf 1062942979675488298) (lf 119860996235410) (lf 119860996235410)) (node (lf 139654890217690) (lf 738671710668357652) (lf 139654890217690) (lf 139654890217690))) (node (node (lf 102815008792731) (lf 8855274911780210950174) (lf 102815008792731) (lf 102815008792731)) (node (lf 138001528610987) (lf 945840589646340122) (lf 138001528610987) (lf 138001528610987)) (node (lf 67626206978131) (lf 882786895388639244) (lf 67626206978131) (lf 67626206978131)) (node (lf 3375389) (lf 6567806586843004485658) (lf 3375389) (lf 3375389))) (node (node (lf 12080971941) (lf 9371864822732938641460) (lf 12080971941) (lf 12080971941)) (node (lf 1564833) (lf 1157554858552557618) (lf 1564833) (lf 1564833)) (node (lf 14967038159) (lf 115456103563276) (lf 14967038159) (lf 14967038159)) (node (lf 3539321) (lf 7231925407792333471780) (lf 3539321) (lf 3539321))) (node (node (lf 97318524510351) (lf 9372081008709192351820) (lf 97318524510351) (lf 97318524510351)) (node (lf 44535388872717) (lf 97865662087180) (lf 44535388872717) (lf 44535388872717)) (node (lf 69276682272814) (lf 909824990793777202) (lf 69276682272814) (lf 69276682272814)) (node (lf 5829873772398985314328) (lf 909820591136653354) (lf 5829873772398985314328) (lf 5829873772398985314328))))) (node (node (node (node (lf 109962438246537) (lf 7822131139562495524888) (lf 9224471008630530801706) (lf 109962438246537)) (node (lf 16174686383) (lf 9372081016405773746266) (lf 16174686383) (lf 16174686383)) (node (lf 61028331806795) (lf 9530572910) (lf 61028331806795) (lf 61028331806795)) (node (lf 65978550091828) (lf 1098989369283215434) (lf 65978550091828) (lf 65978550091828))) (node (node (lf 99516071190675) (lf 8043708243428550230044) (lf 1062960569982451786) (lf 99516071190675)) (node (lf 3825655861) (lf 17248141416) (lf 3825655861) (lf 3825655861)) (node (lf 121510330785941) (lf 107761267294276) (lf 121510330785941) (lf 121510330785941)) (node (lf 9445872513900345131228) (lf 9224173758960495902740) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 85837127663781805736280084) (lf 9372062974519473537064) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 8389107741) (lf 765702099425329185) (lf 8389107741) (lf 8389107741)) (node (lf 138003676356819) (lf 765702099425329164) (lf 138003676356819) (lf 138003676356819)) (node (lf 3359031) (lf 7748515301152875118618) (lf 3359031) (lf 3359031))) (node (node (lf 828759099802157192) (lf 8855337977568157040698) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 116561924391109) (lf 141300801011786) (lf 116561924391109) (lf 116561924391109)) (node (lf 1826977) (lf 801722107062272020) (lf 1826977) (lf 1826977)) (node (lf 9297843639466133225488) (lf 9002920925262728740900) (lf 9297843639466133225488) (lf 9297843639466133225488)))) (node (node (node (lf 41784394874893) (lf 9372026936926361485336) (lf 9224281861844227407922) (lf 41784394874893)) (node (lf 102266796671155) (lf 93467615510561) (lf 102266796671155) (lf 102266796671155)) (node (lf 7583965261) (lf 738675010411200538) (lf 7583965261) (lf 7583965261)) (node (lf 69277286588470) (lf 129751902503020) (lf 69277286588470) (lf 69277286588470))) (node (node (lf 14429708441) (lf 7600815249972386922526) (lf 14429708441) (lf 14429708441)) (node (lf 12416524441) (lf 882786895388745748) (lf 12416524441) (lf 12416524441)) (node (lf 5973401683) (lf 134149546344552) (lf 5973401683) (lf 5973401683)) (node (lf 140754602934462) (lf 8707809040083765051412) (lf 140754602934462) (lf 140754602934462))) (node (node (lf 1288081174635479071) (lf 8855355984270085161004) (lf 1288081174635479071) (lf 1288081174635479071)) (node (lf 4228309039) (lf 1125990074983677985) (lf 4228309039) (lf 4228309039)) (node (lf 6241869853) (lf 1062942977795899404) (lf 6241869853) (lf 6241869853)) (node (lf 3490121) (lf 945840591525789722) (lf 3490121) (lf 3490121))) (node (node (lf 59926672416811) (lf 9298140900131284402234) (lf 59926672416811) (lf 59926672416811)) (node (lf 119310502109321) (lf 1157559258746617938) (lf 119310502109321) (lf 119310502109321)) (node (lf 65978214719528) (lf 84671925649434) (lf 65978214719528) (lf 65978214719528)) (node (lf 7895918111459421437968) (lf 1062939679932645412) (lf 7895918111459421437968) (lf 7895918111459421437968)))) (node (node (node (lf 1187857) (lf 7895963154052764991516) (lf 97864454619186) (lf 1187857)) (node (lf 101716973740181) (lf 141298250317836) (lf 101716973740181) (lf 101716973740181)) (node (lf 1728595) (lf 945846090828759076) (lf 1728595) (lf 1728595)) (node (lf 2056315) (lf 693635713857699860) (lf 2056315) (lf 2056315))) (node (node (lf 14563877001) (lf 7822203200455068467230) (lf 14563877001) (lf 14563877001)) (node (lf 94905178124558541550665754) (lf 765700457674129434) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 14564384981) (lf 111060204470284) (lf 14564384981) (lf 14564384981)) (node (lf 3375377) (lf 1125981278891327508) (lf 3375377) (lf 3375377))) (node (node (lf 1319065) (lf 7896134300734210031662) (lf 1319065) (lf 1319065)) (node (lf 9371806279240076607646) (lf 93466407551009) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 6376087639) (lf 1062957271447273484) (lf 6376087639) (lf 6376087639)) (node (lf 3539297) (lf 9224470999834437779482) (lf 3539297) (lf 3539297))) (node (node (lf 130304812884133) (lf 9372026963314640552008) (lf 130304812884133) (lf 130304812884133)) (node (lf 119860593524939) (lf 17247944814) (lf 119860593524939) (lf 119860593524939)) (node (lf 138554573168844) (lf 1125990076326559780) (lf 138554573168844) (lf 138554573168844)) (node (lf 7527172381168909221904) (lf 7748515309948968140842) (lf 7527172381168909221904) (lf 7527172381168909221904)))) (node (node (node (lf 1466515) (lf 6862999529118679597084) (lf 107759522349124) (lf 1466515)) (node (lf 9002857885867424759972) (lf 137449758998540) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 48933972369429) (lf 1125993374458789930) (lf 48933972369429) (lf 48933972369429)) (node (lf 139654822838458) (lf 7453250299084138692628) (lf 139654822838458) (lf 139654822838458))) (node (node (lf 120407060603019) (lf 8043699237328807100446) (lf 120407060603019) (lf 120407060603019)) (node (lf 138001260109979) (lf 88521021653018) (lf 138001260109979) (lf 138001260109979)) (node (lf 52232909905947) (lf 1062930883167813644) (lf 52232909905947) (lf 52232909905947)) (node (lf 3490077) (lf 765696606027989018) (lf 3490077) (lf 3490077))) (node (node (lf 1499305) (lf 9372062981116543303732) (lf 1499305) (lf 1499305)) (node (lf 1548449) (lf 1125997774183022642) (lf 1548449) (lf 1548449)) (node (lf 14966972575) (lf 129749620686860) (lf 14966972575) (lf 14966972575)) (node (lf 3441021) (lf 8707664933691781955620) (lf 3441021) (lf 3441021))) (node (node (lf 105015105904783) (lf 9298140911126400680014) (lf 105015105904783) (lf 105015105904783)) (node (lf 100344827939109294114947140) (lf 9127657484) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 62129722695729) (lf 97866065231922) (lf 62129722695729) (lf 62129722695729)) (node (lf 6641530511643681980440) (lf 945849387618811946) (lf 6641530511643681980440) (lf 6641530511643681980440))))) (node (node (node (node (lf 11476787339) (lf 9150296712871999160344) (lf 882803390479368242) (lf 11476787339)) (node (lf 11879653521) (lf 10805583884) (lf 11879653521) (lf 11879653521)) (node (lf 12322920488879407095882) (lf 693635715602530324) (lf 12322920488879407095882) (lf 12322920488879407095882)) (node (lf 136905641074869) (lf 1062964970310697042) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 117108525703317) (lf 9298122869240100470812) (lf 1126010965705277514) (lf 117108525703317)) (node (lf 3825639449) (lf 9530515566) (lf 3825639449) (lf 3825639449)) (node (lf 134704738771141) (lf 1062960571861532746) (lf 134704738771141) (lf 134704738771141)) (node (lf 9445872510601273245884) (lf 882786898207604756) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 121508719730843) (lf 9297942734051098345516) (lf 121508719730843) (lf 121508719730843)) (node (lf 16980091067) (lf 882795691481792545) (lf 16980091067) (lf 16980091067)) (node (lf 120410684874907) (lf 945846087204503564) (lf 120410684874907) (lf 120410684874907)) (node (lf 3473723) (lf 9002893898167406329882) (lf 3473723) (lf 3473723))) (node (node (lf 3892674603) (lf 9298077849736501100602) (lf 3892674603) (lf 3892674603)) (node (lf 5839118409) (lf 1098989367538040865) (lf 5839118409) (lf 5839118409)) (node (lf 1810593) (lf 81373390766100) (lf 1810593) (lf 1810593)) (node (lf 7822122127965194256400) (lf 8707809048879858073636) (lf 7822122127965194256400) (lf 7822122127965194256400)))) (node (node (node (lf 96217938927759) (lf 6346391615862070296604) (lf 9002956961756329164850) (lf 96217938927759)) (node (lf 1482805) (lf 10805641320) (lf 1482805) (lf 1482805)) (node (lf 7583965201) (lf 909811796251590682) (lf 7583965201) (lf 7583965201)) (node (lf 66528440393833) (lf 137448483930222) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 100066162573458) (lf 6862963501421172195358) (lf 100066162573458) (lf 100066162573458)) (node (lf 1531963) (lf 1157540562887917588) (lf 1531963) (lf 1531963)) (node (lf 7986667603) (lf 129751499849836) (lf 7986667603) (lf 7986667603)) (node (lf 1056889) (lf 81371243282452) (lf 1056889) (lf 1056889))) (node (node (lf 122606218076303) (lf 9298122878036193493036) (lf 122606218076303) (lf 122606218076303)) (node (lf 8523341871) (lf 882798990016725025) (lf 8523341871) (lf 8523341871)) (node (lf 8389369933) (lf 1125993373518610444) (lf 8389369933) (lf 8389369933)) (node (lf 3457359) (lf 1062934181703385114) (lf 3457359) (lf 3457359))) (node (node (lf 59927477723179) (lf 9372026955618059157562) (lf 59927477723179) (lf 59927477723179)) (node (lf 118760746287240) (lf 17247879272) (lf 118760746287240) (lf 118760746287240)) (node (lf 68727060930637) (lf 84671925764122) (lf 68727060930637) (lf 68727060930637)) (node (lf 6862963493724590800912) (lf 1125990074984284196) (lf 6862963493724590800912) (lf 6862963493724590800912)))) (node (node (node (lf 10035389090458612408332) (lf 6862963500321660567580) (lf 1125997771565744178) (lf 10035389090458612408332)) (node (lf 134702859460787) (lf 141299189956620) (lf 134702859460787) (lf 134702859460787)) (node (lf 6040485971) (lf 1098968478159634468) (lf 6040485971) (lf 6040485971)) (node (lf 69827243499579) (lf 6272631656766815633428) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 50029859676187) (lf 7896017198347805163550) (lf 50029859676187) (lf 50029859676187)) (node (lf 138001394393267) (lf 882790193923629082) (lf 138001394393267) (lf 138001394393267)) (node (lf 14564368585) (lf 9530359820) (lf 14564368585) (lf 14564368585)) (node (lf 3490065) (lf 7453223280784909303834) (lf 3490065) (lf 3490065))) (node (node (lf 28590255439909) (lf 9150548926545760272430) (lf 28590255439909) (lf 28590255439909)) (node (lf 499745) (lf 882803388063301665) (lf 499745) (lf 499745)) (node (lf 6376054815) (lf 945866977925742604) (lf 6376054815) (lf 6376054815)) (node (lf 3482023) (lf 7453250307880231714852) (lf 3482023) (lf 3482023))) (node (node (lf 1062952877965025450) (lf 8855365009061525962828) (lf 1062952877965025450) (lf 1062952877965025450)) (node (lf 119860593516682) (lf 1126034055449444385) (lf 119860593516682) (lf 119860593516682)) (node (lf 1135039063399170220) (lf 945849389766295594) (lf 1135039063399170220) (lf 1135039063399170220)) (node (lf 8043735258429244735504) (lf 9002893906963499352106) (lf 8043735258429244735504) (lf 8043735258429244735504)))) (node (node (node (lf 14161436819) (lf 7527109337371195686940) (lf 9224434994127162933316) (lf 14161436819)) (node (lf 9002857885867424645268) (lf 141297580097562) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 64327135158293) (lf 97865662529586) (lf 64327135158293) (lf 64327135158293)) (node (lf 68727732019261) (lf 765693307895758868) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 120407194820747) (lf 9298140884738121613342) (lf 120407194820747) (lf 120407194820747)) (node (lf 9224227824150619963546) (lf 84669777584154) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 50033349713947) (lf 738675003700232204) (lf 50033349713947) (lf 50033349713947)) (node (lf 3490079) (lf 765696606967513114) (lf 3490079) (lf 3490079))) (node (node (lf 57727649128485) (lf 9150422830154240180278) (lf 57727649128485) (lf 57727649128485)) (node (lf 2105529) (lf 1157540566109143108) (lf 2105529) (lf 2105529)) (node (lf 778321) (lf 137447141605388) (lf 778321) (lf 778321)) (node (lf 3359103) (lf 7453367401470543560740) (lf 3359103) (lf 3359103))) (node (node (lf 3288719405) (lf 9372062995410194464846) (lf 3288719405) (lf 3288719405)) (node (lf 121509793849541) (lf 9127772172) (lf 121509793849541) (lf 121509793849541)) (node (lf 132507057660081) (lf 909834886398427204) (lf 132507057660081) (lf 132507057660081)) (node (lf 7895909108658213191704) (lf 1062942977796407338) (lf 7895909108658213191704) (lf 7895909108658213191704)))))) (node (node (node (node (node (lf 1196170) (lf 6346391613663047041048) (lf 1062942977930657834) (lf 1196170)) (node (lf 7583703085) (lf 9372081013107238862932) (lf 7583703085) (lf 7583703085)) (node (lf 990906280989769924) (lf 93468018933802) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 2007157) (lf 1098986070748332100) (lf 2007157) (lf 2007157))) (node (node (lf 46732801187861) (lf 9297996768450533867548) (lf 9224471022924181962820) (lf 46732801187861)) (node (lf 12416639155) (lf 141298653839402) (lf 12416639155) (lf 12416639155)) (node (lf 102762974726248130400632852) (lf 1125997772505301042) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 114852675792889672121417788) (lf 7453286327881157722132) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 8043618172539944263826) (lf 9371765736944066543656) (lf 8043618172539944263826) (lf 8043618172539944263826)) (node (lf 4094124061) (lf 1157559254988521498) (lf 4094124061) (lf 4094124061)) (node (lf 104576584825608357357895706) (lf 945840589646282764) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3391789) (lf 801725403047018522) (lf 3391789) (lf 3391789))) (node (node (lf 11879653541) (lf 8855401025763917086774) (lf 11879653541) (lf 11879653541)) (node (lf 1613893) (lf 1098986069003108385) (lf 1613893) (lf 1613893)) (node (lf 729121) (lf 134148204118028) (lf 729121) (lf 729121)) (node (lf 6346364587667236257808) (lf 9002893903664964468772) (lf 6346364587667236257808) (lf 6346364587667236257808)))) (node (node (node (lf 909820593553129611) (lf 8043618169236979400728) (lf 9224254840246463135794) (lf 909820593553129611)) (node (lf 31889461510195) (lf 10805641228) (lf 31889461510195) (lf 31889461510195)) (node (lf 114363102478478) (lf 909808497716707348) (lf 114363102478478) (lf 114363102478478)) (node (lf 138554908508340) (lf 129751902421096) (lf 138554908508340) (lf 138554908508340))) (node (node (lf 954862087250813074) (lf 9371927859933582409756) (lf 1126029657402867816) (lf 954862087250813074)) (node (lf 12416639157) (lf 17248141430) (lf 12416639157) (lf 12416639157)) (node (lf 134705007206549) (lf 115457848574034) (lf 134705007206549) (lf 134705007206549)) (node (lf 69826975227967) (lf 909808495569223700) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 990895282853224602) (lf 7600896322462261133356) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 16980091053) (lf 1157554857613033508) (lf 16980091053) (lf 16980091053)) (node (lf 9224371956933029675162) (lf 90167872618508) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3473729) (lf 8707773014585280905242) (lf 3473729) (lf 3473729))) (node (node (lf 102816082649227) (lf 9298086856935755857978) (lf 102816082649227) (lf 102816082649227)) (node (lf 1646665) (lf 141301337882706) (lf 1646665) (lf 1646665)) (node (lf 1712289) (lf 1125981280233537556) (lf 1712289) (lf 1712289)) (node (lf 6420178585559972954128) (lf 1062939679261524004) (lf 6420178585559972954128) (lf 6420178585559972954128)))) (node (node (node (lf 113811198697611) (lf 7822131141761518780444) (lf 97864454570034) (lf 113811198697611)) (node (lf 64325255864357) (lf 17248141324) (lf 64325255864357) (lf 64325255864357)) (node (lf 14027432137) (lf 1098962980601495578) (lf 14027432137) (lf 14027432137)) (node (lf 113643749955258445950943288) (lf 6272586620770541846548) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 1253401) (lf 7895981169550786134046) (lf 1253401) (lf 1253401)) (node (lf 34638576115755) (lf 1098966829697499156) (lf 34638576115755) (lf 34638576115755)) (node (lf 5973401685) (lf 1126034056389017716) (lf 5973401685) (lf 5973401685)) (node (lf 2105585) (lf 9003074038853966594068) (lf 2105585) (lf 2105585))) (node (node (lf 1318945) (lf 9150404811357684154414) (lf 1318945) (lf 1318945)) (node (lf 17114325179) (lf 945849385739436065) (lf 17114325179) (lf 17114325179)) (node (lf 14832853149) (lf 1062947375842476044) (lf 14832853149) (lf 14832853149)) (node (lf 3539291) (lf 1062934181837635610) (lf 3539291) (lf 3539291))) (node (node (lf 90673421238059478307651596) (lf 9298077857433082495048) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 5235114059) (lf 141303082762348) (lf 5235114059) (lf 5235114059)) (node (lf 68177238007852) (lf 909817294212382756) (lf 68177238007852) (lf 68177238007852)) (node (lf 8043591143241168617488) (lf 7453286339975785627690) (lf 8043591143241168617488) (lf 8043591143241168617488)))) (node (node (node (lf 936845490254913678) (lf 8855211860285916020764) (lf 9224281871739832057924) (lf 936845490254913678)) (node (lf 134702591025317) (lf 115454224113676) (lf 134702591025317) (lf 134702591025317)) (node (lf 119861130461395) (lf 909820592344612906) (lf 119861130461395) (lf 119861130461395)) (node (lf 140204713140443) (lf 8707601874500905631764) (lf 140204713140443) (lf 140204713140443))) (node (node (lf 49481915793435) (lf 7600896314765679738910) (lf 49481915793435) (lf 49481915793435)) (node (lf 105015911276699) (lf 909815645750247450) (lf 105015911276699) (lf 105015911276699)) (node (lf 16711884953) (lf 738671705165299724) (lf 16711884953) (lf 16711884953)) (node (lf 3473689) (lf 9002749782979330211866) (lf 3473689) (lf 3473689))) (node (node (lf 98967590600869) (lf 9372062977818008420398) (lf 98967590600869) (lf 98967590600869)) (node (lf 1564861) (lf 1157540564901183538) (lf 1564861) (lf 1564861)) (node (lf 14967070927) (lf 1126010965704917004) (lf 14967070927) (lf 14967070927)) (node (lf 3449251) (lf 9002776810074652622884) (lf 3449251) (lf 3449251))) (node (node (lf 61027123585067) (lf 9371927886321861476428) (lf 61027123585067) (lf 61027123585067)) (node (lf 42336231399437) (lf 84671522357260) (lf 42336231399437) (lf 42336231399437)) (node (lf 69276749652046) (lf 93468018786346) (lf 69276749652046) (lf 69276749652046)) (node (lf 9372026932528314974224) (lf 8707773023381373927466) (lf 9372026932528314974224) (lf 9372026932528314974224))))) (node (node (node (node (lf 110512261243017) (lf 7379409281792660979736) (lf 1098971775352291370) (lf 110512261243017)) (node (lf 11879702701) (lf 9372081014206750490710) (lf 11879702701) (lf 11879702701)) (node (lf 1062970472298815684) (lf 115458251489362) (lf 1062970472298815684) (lf 1062970472298815684)) (node (lf 68727329169461) (lf 111060204716106) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 46182978224149) (lf 9298077833243826683932) (lf 9002956974950468698186) (lf 46182978224149)) (node (lf 12819292339) (lf 111060204470305) (lf 12819292339) (lf 12819292339)) (node (lf 119311307530389) (lf 1062957273326649412) (lf 119311307530389) (lf 119311307530389)) (node (lf 139105067245757) (lf 801722104914788372) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 1286173) (lf 7896161319033439420456) (lf 1286173) (lf 1286173)) (node (lf 8389107765) (lf 141297579900954) (lf 8389107765) (lf 8389107765)) (node (lf 138003542139083) (lf 1098962979258581004) (lf 138003542139083) (lf 138003542139083)) (node (lf 3522863) (lf 801725403986542618) (lf 3522863) (lf 3522863))) (node (node (lf 12416524425) (lf 9372062982216054931510) (lf 12416524425) (lf 12416524425)) (node (lf 5637767237) (lf 1126007669787672644) (lf 5637767237) (lf 5637767237)) (node (lf 1827033) (lf 693635716005183508) (lf 1827033) (lf 1827033)) (node (lf 7600743184681767469072) (lf 909817291662245924) (lf 7600743184681767469072) (lf 7600743184681767469072)))) (node (node (node (lf 42334217805837) (lf 9298122867041077215256) (lf 909824988646293554) (lf 42334217805837)) (node (lf 102816619602099) (lf 81372987531284) (lf 102816619602099) (lf 102816619602099)) (node (lf 5436465229) (lf 81372988162068) (lf 5436465229) (lf 5436465229)) (node (lf 66528440148023) (lf 137448483930216) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 12282175635) (lf 6420223629252828135454) (lf 12282175635) (lf 12282175635)) (node (lf 12416622761) (lf 765693303332282388) (lf 12416622761) (lf 12416622761)) (node (lf 9003002018649834406036) (lf 1126015364691345490) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 140754603163870) (lf 909808496508747796) (lf 140754603163870) (lf 140754603163870))) (node (node (lf 1288081172622204954) (lf 7527172396562072010796) (lf 1288081172622204954) (lf 1288081172622204954)) (node (lf 4228341807) (lf 1098968476816801825) (lf 4228341807) (lf 4228341807)) (node (lf 6241869909) (lf 909820588183601164) (lf 6241869909) (lf 6241869909)) (node (lf 3375433) (lf 9224281848650087874586) (lf 3375433) (lf 3375433))) (node (node (lf 102266125508746) (lf 9371909862027747311674) (lf 102266125508746) (lf 102266125508746)) (node (lf 7047159881) (lf 115457378861138) (lf 7047159881) (lf 7047159881)) (node (lf 62129453998121) (lf 882790198889971738) (lf 62129453998121) (lf 62129453998121)) (node (lf 7526983229984559317008) (lf 1125990074984235044) (lf 7526983229984559317008) (lf 7526983229984559317008)))) (node (node (node (lf 927837190414786698) (lf 9150296715071022415900) (lf 1062947376514039858) (lf 927837190414786698)) (node (lf 93091568025198314593337364) (lf 141297579147276) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14027399313) (lf 801730902752641060) (lf 14027399313) (lf 14027399313)) (node (lf 140754200461528) (lf 7748326146669990330388) (lf 140754200461528) (lf 140754200461528))) (node (node (lf 10268876937) (lf 6862972508620426952734) (lf 10268876937) (lf 10268876937)) (node (lf 67623924949019) (lf 1125981278890631188) (lf 67623924949019) (lf 67623924949019)) (node (lf 5973385241) (lf 93468018163724) (lf 5973385241) (lf 5973385241)) (node (lf 3514795) (lf 1125981278891261972) (lf 3514795) (lf 3514795))) (node (node (lf 270353) (lf 9297996778346138517550) (lf 270353) (lf 270353)) (node (lf 12819226783) (lf 141298653577258) (lf 12819226783) (lf 12819226783)) (node (lf 16980353229) (lf 1125997771565187084) (lf 16980353229) (lf 16980353229)) (node (lf 3473761) (lf 84670315085850) (lf 3473761) (lf 3473761))) (node (node (lf 130303739125925) (lf 9298122893429356281928) (lf 130303739125925) (lf 130303739125925)) (node (lf 113813212455051) (lf 1157562559026380908) (lf 113813212455051) (lf 113813212455051)) (node (lf 139104396091565) (lf 90169483837476) (lf 139104396091565) (lf 139104396091565)) (node (lf 8043618164838932889616) (lf 801734200079564842) (lf 8043618164838932889616) (lf 8043618164838932889616)))) (node (node (node (lf 12013707411) (lf 7895990175650529263644) (lf 9002956971651933814852) (lf 12013707411)) (node (lf 134702859460757) (lf 10805428236) (lf 134702859460757) (lf 134702859460757)) (node (lf 119861130453138) (lf 93467616067626) (lf 119861130453138) (lf 119861130453138)) (node (lf 139654890217658) (lf 9224110708565712601108) (lf 139654890217658) (lf 139654890217658))) (node (node (lf 102814874558611) (lf 9150422816960100646942) (lf 102814874558611) (lf 102814874558611)) (node (lf 138001528610971) (lf 945844442769276954) (lf 138001528610971) (lf 138001528610971)) (node (lf 51133398278171) (lf 909808493555515404) (lf 51133398278171) (lf 51133398278171)) (node (lf 3391773) (lf 7231889373497756303386) (lf 3391773) (lf 3391773))) (node (node (lf 12081004709) (lf 9371873829932193398836) (lf 12081004709) (lf 12081004709)) (node (lf 2105535) (lf 97863917256737) (lf 2105535) (lf 2105535)) (node (lf 17114587351) (lf 1098993765584617484) (lf 17114587351) (lf 17114587351)) (node (lf 3375485) (lf 7453286336677250744356) (lf 3375485) (lf 3375485))) (node (node (lf 11879702671) (lf 8855401038958056620110) (lf 11879702671) (lf 11879702671)) (node (lf 59928820162573) (lf 107761266884620) (lf 59928820162573) (lf 59928820162573)) (node (lf 1974385) (lf 945853787812806706) (lf 1974385) (lf 1974385)) (node (lf 6198808653873847435288) (lf 9224281857446180896810) (lf 6198808653873847435288) (lf 6198808653873847435288))))) (node (node (node (node (lf 109962438312073) (lf 7895918115857467949080) (lf 1125993373519233066) (lf 109962438312073)) (node (lf 11879686313) (lf 9372063014101892137072) (lf 11879686313) (lf 11879686313)) (node (lf 6375989323) (lf 134149949161588) (lf 6375989323) (lf 6375989323)) (node (lf 68177573347380) (lf 111060204830794) (lf 68177573347380) (lf 68177573347380))) (node (node (lf 99516339626131) (lf 7896161312436369653788) (lf 9003074068540780544074) (lf 99516339626131)) (node (lf 3825655833) (lf 129751902421025) (lf 3825655833) (lf 3825655833)) (node (lf 134704470319301) (lf 1126007668109951044) (lf 134704470319301) (lf 134704470319301)) (node (lf 9445872513900345131196) (lf 7453367392674450538516) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 85837127663781805736280076) (lf 9372080988917983051816) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 12685107381) (lf 1157518573728776228) (lf 12685107381) (lf 12685107381)) (node (lf 138003676356811) (lf 801730896981164044) (lf 138003676356811) (lf 138003676356811)) (node (lf 3424567) (lf 882790196339834906) (lf 3424567) (lf 3424567))) (node (node (lf 1400875) (lf 9150485882748046737466) (lf 1400875) (lf 1400875)) (node (lf 13691846853) (lf 1062960569982205985) (lf 13691846853) (lf 13691846853)) (node (lf 1810649) (lf 882786900355088404) (lf 1810649) (lf 1810649)) (node (lf 5829873768000938803216) (lf 909817292601770020) (lf 5829873768000938803216) (lf 5829873768000938803216)))) (node (node (node (lf 87420906365067) (lf 9372062965723380514840) (lf 945853785262669874) (lf 87420906365067)) (node (lf 100067639189650) (lf 97867340513330) (lf 100067639189650) (lf 100067639189650)) (node (lf 5436448785) (lf 765696608175472666) (lf 5436448785) (lf 5436448785)) (node (lf 65978684325942) (lf 1126029658745159788) (lf 65978684325942) (lf 65978684325942))) (node (node (lf 14429905049) (lf 7895963155152276619294) (lf 14429905049) (lf 14429905049)) (node (lf 16711622825) (lf 909808493555621908) (lf 16711622825) (lf 16711622825)) (node (lf 7986683991) (lf 9127772264) (lf 7986683991) (lf 7986683991)) (node (lf 2105473) (lf 9002956945263654748180) (lf 2105473) (lf 2105473))) (node (node (lf 10671579279) (lf 9371864818334892130348) (lf 10671579279) (lf 10671579279)) (node (lf 4228309023) (lf 801734195516096545) (lf 4228309023) (lf 4228309023)) (node (lf 6241820749) (lf 93465870680076) (lf 6241820749) (lf 6241820749)) (node (lf 3539273) (lf 9002956948562189631514) (lf 3539273) (lf 3539273))) (node (node (lf 24741897609229) (lf 9371927876426256826426) (lf 24741897609229) (lf 24741897609229)) (node (lf 118761216090308) (lf 141301337997394) (lf 118761216090308) (lf 118761216090308)) (node (lf 61579698176040) (lf 1062934183985119258) (lf 61579698176040) (lf 61579698176040)) (node (lf 8043492064049366286352) (lf 9224434976534976888868) (lf 8043492064049366286352) (lf 8043492064049366286352)))) (node (node (node (lf 1225023081257508876) (lf 8043537106642709839900) (lf 1125997771565678642) (lf 1225023081257508876)) (node (lf 134702591025331) (lf 93461307203596) (lf 134702591025331) (lf 134702591025331)) (node (lf 50033618231379) (lf 90169081135140) (lf 50033618231379) (lf 50033618231379)) (node (lf 69827377979483) (lf 9002704743684521541652) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 7969822190145161560200) (lf 6862999530218191224862) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 94905178124558541550600218) (lf 1157518573057687578) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 14564384969) (lf 115458251046924) (lf 14564384969) (lf 14564384969)) (node (lf 3408145) (lf 6272631660065350516762) (lf 3408145) (lf 3408145))) (node (node (lf 1319057) (lf 8043708253324154880046) (lf 1319057) (lf 1319057)) (node (lf 516153) (lf 141298653642794) (lf 516153) (lf 516153)) (node (lf 6376087631) (lf 107759522054156) (lf 6376087631) (lf 6376087631)) (node (lf 3408241) (lf 1125984577426210842) (lf 3408241) (lf 3408241))) (node (node (lf 846773498580123812) (lf 9372062992111659581512) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 981897982156300426) (lf 137449758998638) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 138554573168812) (lf 801734201690177578) (lf 138554573168812) (lf 138554573168812)) (node (lf 8043699229632225706000) (lf 882798992432857130) (lf 8043699229632225706000) (lf 8043699229632225706000)))) (node (node (node (lf 1728659) (lf 8043591149838238384156) (lf 1062957271581818948) (lf 1728659)) (node (lf 9002857885867424759956) (lf 141304022384652) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 51132995625029) (lf 882803392626851890) (lf 51132995625029) (lf 51132995625029)) (node (lf 2072701) (lf 7748398204264028389396) (lf 2072701) (lf 2072701))) (node (node (lf 120409073885339) (lf 8043735266125826129950) (lf 120409073885339) (lf 120409073885339)) (node (lf 138001260044443) (lf 141297579786266) (lf 138001260044443) (lf 138001260044443)) (node (lf 52232909840411) (lf 81371242594316) (lf 52232909840411) (lf 52232909840411)) (node (lf 3359007) (lf 8707628899397204787226) (lf 3359007) (lf 3359007))) (node (node (lf 1499311) (lf 9372080995515052818484) (lf 1499311) (lf 1499311)) (node (lf 2105533) (lf 1157562555134066738) (lf 2105533) (lf 2105533)) (node (lf 17114587295) (lf 7382827020) (lf 17114587295) (lf 17114587295)) (node (lf 3473789) (lf 801730901007810596) (lf 3473789) (lf 3473789))) (node (node (lf 12819226767) (lf 9371927887421373104206) (lf 12819226767) (lf 12819226767)) (node (lf 100344827939109294114947084) (lf 129751499767820) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 111225898279995991998988336) (lf 1098976175143682098) (lf 111225898279995991998988336) (lf 111225898279995991998988336)) (node (lf 6862891440528599253016) (lf 9002956957358282653738) (lf 6862891440528599253016) (lf 6862891440528599253016))))) (node (node (node (node (lf 13624270987) (lf 9297870665461944008728) (lf 8707746006181656166450) (lf 13624270987)) (node (lf 16174686377) (lf 88520619204628) (lf 16174686377) (lf 16174686377)) (node (lf 114912858300559) (lf 738671711876317204) (lf 114912858300559) (lf 114912858300559)) (node (lf 139104664330421) (lf 115458251276370) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 117110136316053) (lf 9371909845535072895004) (lf 115456103743570) (lf 117110136316053)) (node (lf 8120639541) (lf 17248141422) (lf 8120639541) (lf 8120639541)) (node (lf 119311307415701) (lf 111059802112074) (lf 119311307415701) (lf 119311307415701)) (node (lf 2089087) (lf 9002893894868871446548) (lf 2089087) (lf 2089087))) (node (node (lf 121508719730837) (lf 6862999537914772619308) (lf 121508719730837) (lf 121508719730837)) (node (lf 12685058221) (lf 945846087204503585) (lf 12685058221) (lf 12685058221)) (node (lf 138003407855771) (lf 90166933094412) (lf 138003407855771) (lf 138003407855771)) (node (lf 3506491) (lf 882790197279359002) (lf 3506491) (lf 3506491))) (node (node (lf 3892690987) (lf 9371864826031473524794) (lf 3892690987) (lf 3892690987)) (node (lf 647241) (lf 1157559258209747018) (lf 647241) (lf 647241)) (node (lf 1777873) (lf 1062930885450235924) (lf 1777873) (lf 1777873)) (node (lf 8043483056850111528976) (lf 945846089083928612) (lf 8043483056850111528976) (lf 8043483056850111528976)))) (node (node (node (lf 113810124972175) (lf 6641539521041959993372) (lf 945853786202193970) (lf 113810124972175)) (node (lf 33538661834789) (lf 17248092264) (lf 33538661834789) (lf 33538661834789)) (node (lf 14027448525) (lf 945840593270620186) (lf 14027448525) (lf 14027448525)) (node (lf 66528440393817) (lf 134149949014132) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 117658348617874) (lf 7379472335485979164702) (lf 117658348617874) (lf 117658348617874)) (node (lf 33539064487979) (lf 141297177133076) (lf 33539064487979) (lf 33539064487979)) (node (lf 14564384979) (lf 1126029658342506604) (lf 14564384979) (lf 14564384979)) (node (lf 1056881) (lf 1098959680724336660) (lf 1056881) (lf 1056881))) (node (node (lf 12819095695) (lf 9298140892434703007788) (lf 12819095695) (lf 12819095695)) (node (lf 8523341855) (lf 1157532867782803498) (lf 8523341855) (lf 8523341855)) (node (lf 8389369885) (lf 882803388063301644) (lf 8389369885) (lf 8389369885)) (node (lf 3391829) (lf 84669778165786) (lf 3391829) (lf 3391829))) (node (node (lf 59926403964941) (lf 9298276008120105762874) (lf 59926403964941) (lf 59926403964941)) (node (lf 118761216090248) (lf 141303619682408) (lf 118761216090248) (lf 118761216090248)) (node (lf 68727060930605) (lf 1125984578768420890) (lf 68727060930605) (lf 68727060930605)) (node (lf 7379472327789397770256) (lf 1098968476951674916) (lf 7379472327789397770256) (lf 7379472327789397770256)))) (node (node (node (lf 97316511015049) (lf 7379472334386467536924) (lf 909834883848290372) (lf 97316511015049)) (node (lf 99517816152213) (lf 107756703195148) (lf 99517816152213) (lf 99517816152213)) (node (lf 6040502355) (lf 90169081249828) (lf 6040502355) (lf 6040502355)) (node (lf 69277555056730) (lf 7231862348601457147924) (lf 69277555056730) (lf 69277555056730))) (node (node (lf 50031738724379) (lf 8043591150937750011934) (lf 50031738724379) (lf 50031738724379)) (node (lf 103916399583387) (lf 882794047985975322) (lf 103916399583387) (lf 103916399583387)) (node (lf 16711885013) (lf 134149948997644) (lf 16711885013) (lf 16711885013)) (node (lf 3522833) (lf 7748371185964799000602) (lf 3522833) (lf 3522833))) (node (node (lf 2953117733) (lf 9371909855430677545006) (lf 2953117733) (lf 2953117733)) (node (lf 466993) (lf 882803394304573490) (lf 466993) (lf 466993)) (node (lf 6375989279) (lf 111057654333452) (lf 6375989279) (lf 6375989279)) (node (lf 3506545) (lf 7748398213060121411620) (lf 3506545) (lf 3506545))) (node (node (lf 1062952877763674276) (lf 9298086866831360507980) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 1679437) (lf 1157562559563251828) (lf 1679437) (lf 1679437)) (node (lf 69826572574799) (lf 93468018671658) (lf 69826572574799) (lf 69826572574799)) (node (lf 9371900831738748370960) (lf 882798993372381226) (lf 9371900831738748370960) (lf 9371900831738748370960)))) (node (node (node (lf 1220629) (lf 7822257242551085383708) (lf 1098986069003452484) (lf 1220629)) (node (lf 1499191) (lf 90169483231265) (lf 1499191) (lf 1499191)) (node (lf 48933972254741) (lf 1062947377721999410) (lf 48933972254741) (lf 48933972254741)) (node (lf 68727329366109) (lf 9002776801278559600660) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 120409073868947) (lf 9371927861033094037534) (lf 120409073868947) (lf 120409073868947)) (node (lf 9224218816401005428890) (lf 88521021702170) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 67626072694811) (lf 765696601867108364) (lf 67626072694811) (lf 67626072694811)) (node (lf 3408169) (lf 9224137733462011756570) (lf 3408169) (lf 3408169))) (node (node (lf 57728185999397) (lf 9371783759039157452854) (lf 57728185999397) (lf 57728185999397)) (node (lf 1450145) (lf 141300398358596) (lf 1450145) (lf 1450145)) (node (lf 778273) (lf 129749754937356) (lf 778273) (lf 778273)) (node (lf 3383707) (lf 7748515306650433257508) (lf 3383707) (lf 3383707))) (node (node (lf 3288719401) (lf 9372081009808703979598) (lf 3288719401) (lf 3288719401)) (node (lf 130305886871749) (lf 137448081276940) (lf 130305886871749) (lf 130305886871749)) (node (lf 140753663525072) (lf 945863683417456708) (lf 140753663525072) (lf 140753663525072)) (node (lf 8043483061248158040088) (lf 93465871188010) (lf 8043483061248158040088) (lf 8043483061248158040088)))))) (node (node (node (node (node (lf 92919001391241) (lf 6420178589958019465240) (lf 9003074050948594499626) (lf 92919001391241)) (node (lf 3288670225) (lf 9150666042126304673878) (lf 3288670225) (lf 3288670225)) (node (lf 1062963875027697860) (lf 97866065444914) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 68727597867093) (lf 107761669947460) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 28589181566997) (lf 9371783744745506291740) (lf 1126007667170394180) (lf 28589181566997)) (node (lf 12416639155) (lf 97867340562482) (lf 12416639155) (lf 12416639155)) (node (lf 102762974726248130400518164) (lf 909834885995774020) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 114852675792886373586534460) (lf 7748434233061047418900) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 8043618172539944263818) (lf 9371783751342576058408) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 8389107771) (lf 84670314455066) (lf 8389107771) (lf 8389107771)) (node (lf 121510733439179) (lf 84669374873612) (lf 121510733439179) (lf 121510733439179)) (node (lf 3457325) (lf 8707664928194223816730) (lf 3457325) (lf 3457325))) (node (node (lf 12416524453) (lf 9371909859828724056118) (lf 12416524453) (lf 12416524453)) (node (lf 46734412161093) (lf 1157559257807093828) (lf 46734412161093) (lf 46734412161093)) (node (lf 663585) (lf 7919747084) (lf 663585) (lf 663585)) (node (lf 6420151563962208682000) (lf 882795694837497892) (lf 6420151563962208682000) (lf 6420151563962208682000)))) (node (node (node (lf 24740957921293) (lf 7896107267041817853976) (lf 7748542335944778924082) (lf 24740957921293)) (node (lf 3624304691) (lf 17248092172) (lf 3624304691) (lf 3624304691)) (node (lf 999913480378728590) (lf 945837294735736852) (lf 999913480378728590) (lf 999913480378728590)) (node (lf 1135043461982617780) (lf 9530359912) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 954862087519248530) (lf 9372026939125384740892) (lf 1126029657402949740) (lf 954862087519248530)) (node (lf 12416639145) (lf 141304022548602) (lf 12416639145) (lf 12416639145)) (node (lf 134704470204565) (lf 1062964969908043858) (lf 134704470204565) (lf 134704470204565)) (node (lf 115457138711704186634616894) (lf 8707773011286746021908) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 990895282853224596) (lf 8043618180232095678508) (lf 990895282853224596) (lf 990895282853224596)) (node (lf 16980091037) (lf 90167335747617) (lf 16980091037) (lf 16980091037)) (node (lf 9224371956933029609626) (lf 1125990074983677964) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3506497) (lf 909811794506760218) (lf 3506497) (lf 3506497))) (node (node (lf 837765199746654346) (lf 9371873833230728282170) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 5973286981) (lf 1062964968028782625) (lf 5973286981) (lf 5973286981)) (node (lf 9445732885817342951584) (lf 738675010813853722) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 6641539514444890226704) (lf 90167336304676) (lf 6641539514444890226704) (lf 6641539514444890226704)))) (node (node (node (lf 113811198828687) (lf 7895918118056491204636) (lf 1125997771565629490) (lf 113811198828687)) (node (lf 64325524299813) (lf 141297176444940) (lf 64325524299813) (lf 64325524299813)) (node (lf 16174948557) (lf 84671523110938) (lf 16174948557) (lf 16174948557)) (node (lf 113643749955258445950812216) (lf 6567734525950431543316) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 10330573028833030774804) (lf 8043555122140730982430) (lf 10330573028833030774804) (lf 10330573028833030774804)) (node (lf 67624193450027) (lf 1157559254585868308) (lf 67624193450027) (lf 67624193450027)) (node (lf 8120901719) (lf 81373390077964) (lf 8120901719) (lf 8120901719)) (node (lf 3416479) (lf 1062930883839623188) (lf 3416479) (lf 3416479))) (node (node (lf 270367) (lf 9371765740242601426990) (lf 270367) (lf 270367)) (node (lf 12819292335) (lf 141298653528106) (lf 12819292335) (lf 12819292335)) (node (lf 14832804045) (lf 97863917256716) (lf 14832804045) (lf 14832804045)) (node (lf 3375457) (lf 1062934182374506522) (lf 3375457) (lf 3375457))) (node (node (lf 97318390292645) (lf 9371864833728054919240) (lf 97318390292645) (lf 97318390292645)) (node (lf 6040420427) (lf 1157559260491448428) (lf 6040420427) (lf 6040420427)) (node (lf 61579966644268) (lf 945846091231412260) (lf 61579966644268) (lf 61579966644268)) (node (lf 9371765723749927010320) (lf 7748434245155675324458) (lf 9371765723749927010320) (lf 9371765723749927010320)))) (node (node (node (lf 936845490254913672) (lf 9150359765465805717532) (lf 945863680867319876) (lf 936845490254913672)) (node (lf 134702591025301) (lf 17247830028) (lf 134702591025301) (lf 134702591025301)) (node (lf 981902380739747986) (lf 945849389363642410) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 139105067032763) (lf 738671710131486740) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 49481915809819) (lf 7822257243650597011486) (lf 49481915809819) (lf 49481915809819)) (node (lf 138001528610995) (lf 909811795781828634) (lf 138001528610995) (lf 138001528610995)) (node (lf 1794139) (lf 765693303332175884) (lf 1794139) (lf 1794139)) (node (lf 3490073) (lf 738675009203240986) (lf 3490073) (lf 3490073))) (node (node (lf 98967590600869) (lf 9372080992216517935150) (lf 98967590600869) (lf 98967590600869)) (node (lf 1564857) (lf 97867340251186) (lf 1564857) (lf 1564857)) (node (lf 17114587355) (lf 115455700910092) (lf 17114587355) (lf 17114587355)) (node (lf 3473785) (lf 765702104525652004) (lf 3473785) (lf 3473785))) (node (node (lf 1360147564766560303) (lf 9372026965513663807564) (lf 1360147564766560303) (lf 1360147564766560303)) (node (lf 59929625469003) (lf 90169080578060) (lf 59929625469003) (lf 59929625469003)) (node (lf 69276749652014) (lf 1125993374861443114) (lf 69276749652014) (lf 69276749652014)) (node (lf 9372062961325334003728) (lf 909820590599782442) (lf 9372062961325334003728) (lf 9372062961325334003728))))) (node (node (node (node (lf 92369178460297) (lf 7526983234382605828120) (lf 93466408108074) (lf 92369178460297)) (node (lf 11879702697) (lf 9372026973210245202010) (lf 11879702697) (lf 11879702697)) (node (lf 1695823) (lf 9530572904) (lf 1695823) (lf 1695823)) (node (lf 68177774944340) (lf 1062960572264185930) (lf 68177774944340) (lf 68177774944340))) (node (node (lf 46182978256917) (lf 9371864809538799108124) (lf 945866980341727306) (lf 46182978256917)) (node (lf 1499315) (lf 141300801323082) (lf 1499315) (lf 1499315)) (node (lf 121510330785989) (lf 107761267228740) (lf 121510330785989) (lf 121510330785989)) (node (lf 139105067180253) (lf 9002812830075578630164) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 15944730714125) (lf 9298122875837170237480) (lf 15944730714125) (lf 15944730714125)) (node (lf 4094009373) (lf 1125988427864424474) (lf 4094009373) (lf 4094009373)) (node (lf 138003542139035) (lf 84670314397708) (lf 138003542139035) (lf 138003542139035)) (node (lf 3391797) (lf 9224173762259030786074) (lf 3391797) (lf 3391797))) (node (node (lf 97318121808009) (lf 9372080996614564446262) (lf 97318121808009) (lf 97318121808009)) (node (lf 117111747322053) (lf 945866977925742625) (lf 117111747322053) (lf 117111747322053)) (node (lf 1827025) (lf 738671712278970388) (lf 1827025) (lf 1827025)) (node (lf 7895891089861657165840) (lf 8707773020082839044132) (lf 7895891089861657165840) (lf 7895891089861657165840)))) (node (node (node (lf 24191134990349) (lf 9371909843336049639448) (lf 9002920932959310135346) (lf 24191134990349)) (node (lf 102816485367955) (lf 81372988317716) (lf 102816485367955) (lf 102816485367955)) (node (lf 7583965263) (lf 1098959682066612244) (lf 7583965263) (lf 7583965263)) (node (lf 69826975031351) (lf 129751902437484) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 14429659283) (lf 6862945487022662680606) (lf 14429659283) (lf 14429659283)) (node (lf 12416622745) (lf 801729254290505748) (lf 12416622745) (lf 12416622745)) (node (lf 9003002018649834291348) (lf 129751499767912) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 140754603163838) (lf 9224281845351552991252) (lf 140754603163838) (lf 140754603163838))) (node (node (lf 10551960982613844549658) (lf 7600977387255553949740) (lf 10551960982613844549658) (lf 10551960982613844549658)) (node (lf 4228341791) (lf 1157559255659610148) (lf 4228341791) (lf 4228341791)) (node (lf 6241869901) (lf 945849385739436044) (lf 6241869901) (lf 6241869901)) (node (lf 3424585) (lf 945840591123136538) (lf 3424585) (lf 3424585))) (node (node (lf 102266259726474) (lf 8855419042361449857082) (lf 102266259726474) (lf 102266259726474)) (node (lf 12101532535098593321028) (lf 141301337931858) (lf 12101532535098593321028) (lf 12101532535098593321028)) (node (lf 66527500509225) (lf 909811796654243866) (lf 66527500509225) (lf 66527500509225)) (node (lf 7600770206279531741200) (lf 1062939679395774500) (lf 7600770206279531741200) (lf 7600770206279531741200)))) (node (node (node (lf 927837191354318991) (lf 9297870667660967264284) (lf 9224434984231558283314) (lf 927837191354318991)) (node (lf 93091568025198314593222676) (lf 90162369667084) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 16174948497) (lf 882795696045457444) (lf 16174948497) (lf 16174948497)) (node (lf 1153058410180837560) (lf 693635713455046676) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 14563877013) (lf 7379481342685233922078) (lf 14563877013) (lf 14563877013)) (node (lf 67623924883483) (lf 738678859909857306) (lf 67623924883483) (lf 67623924883483)) (node (lf 8120901705) (lf 97866064740364) (lf 8120901705) (lf 8120901705)) (node (lf 3547567) (lf 1098959680858652692) (lf 3547567) (lf 3547567))) (node (node (lf 1319071) (lf 9371783754641110941742) (lf 1319071) (lf 1319071)) (node (lf 17114325167) (lf 1098971775351734305) (lf 17114325167) (lf 17114325167)) (node (lf 14832738461) (lf 909834881834975244) (lf 14832738461) (lf 14832738461)) (node (lf 3490145) (lf 1125984577426145306) (lf 3490145) (lf 3490145))) (node (node (lf 130304812884139) (lf 9371909869724328706120) (lf 130304812884139) (lf 130304812884139)) (node (lf 120410282221707) (lf 134148204118049) (lf 120410282221707) (lf 120410282221707)) (node (lf 132507057627309) (lf 1098968478562287652) (lf 132507057627309) (lf 132507057627309)) (node (lf 9297996761853464100880) (lf 9224173771055123808298) (lf 9297996761853464100880) (lf 9297996761853464100880)))) (node (node (node (lf 14161191059) (lf 8855220867485170778140) (lf 945863681806843972) (lf 14161191059)) (node (lf 134702322458773) (lf 17247879180) (lf 134702322458773) (lf 134702322458773)) (node (lf 1744981) (lf 1098971776694517802) (lf 1744981) (lf 1744981)) (node (lf 1144052860663316666) (lf 6567806583544469602324) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 120407060603027) (lf 9297996769550045495326) (lf 120407060603027) (lf 120407060603027)) (node (lf 102816351084699) (lf 945840592800858138) (lf 102816351084699) (lf 102816351084699)) (node (lf 52232909905995) (lf 945837291111350284) (lf 52232909905995) (lf 52232909905995)) (node (lf 3440925) (lf 7453250302382673575962) (lf 3440925) (lf 3440925))) (node (node (lf 12282355881) (lf 9150548929844295155764) (lf 12282355881) (lf 12282355881)) (node (lf 1548473) (lf 141299190448178) (lf 1548473) (lf 1548473)) (node (lf 14967038111) (lf 115456640434188) (lf 14967038111) (lf 14967038111)) (node (lf 3391869) (lf 7748434241857140441124) (lf 3391869) (lf 3391869))) (node (node (lf 12819226795) (lf 9371909873022863589454) (lf 12819226795) (lf 12819226795)) (node (lf 51132458639373) (lf 111059801817100) (lf 51132458639373) (lf 51132458639373)) (node (lf 62129856946281) (lf 97866065182770) (lf 62129856946281) (lf 62129856946281)) (node (lf 6346382606463792283672) (lf 945849387216158762) (lf 6346382606463792283672) (lf 6346382606463792283672))))) (node (node (node (node (lf 900812294652559497) (lf 8043492068447412797464) (lf 7453367409167124955186) (lf 900812294652559497)) (node (lf 11879686289) (lf 9372081028500401651824) (lf 11879686289) (lf 11879686289)) (node (lf 7449731147) (lf 9530572918) (lf 7449731147) (lf 7449731147)) (node (lf 139104933028053) (lf 1126010967047487562) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 117110136283283) (lf 8043735265026314502172) (lf 1126010965705211978) (lf 117110136283283)) (node (lf 8120639543) (lf 141303083024492) (lf 8120639543) (lf 8120639543)) (node (lf 117112149942421) (lf 945866981549686858) (lf 117112149942421) (lf 117112149942421)) (node (lf 9445872513900345000124) (lf 7748515297854340235284) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 85837127663781805736230924) (lf 6862972516317008347180) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 12685107373) (lf 801730896981164065) (lf 12685107373) (lf 12685107373)) (node (lf 138003676356763) (lf 882795691481792524) (lf 138003676356763) (lf 138003676356763)) (node (lf 3522871) (lf 8707745992987516633114) (lf 3522871) (lf 3522871))) (node (node (lf 32438747504683) (lf 9371846811632964010042) (lf 32438747504683) (lf 32438747504683)) (node (lf 14228717765) (lf 1157554860163170378) (lf 14228717765) (lf 14228717765)) (node (lf 1810641) (lf 909808498119360532) (lf 1810641) (lf 1810641)) (node (lf 6862891436130552741904) (lf 9224281854147646013476) (lf 6862891436130552741904) (lf 6862891436130552741904)))) (node (node (node (lf 96216999387275) (lf 9372080980121890029592) (lf 8707809056576439468082) (lf 96216999387275)) (node (lf 102266662445202) (lf 107762945163332) (lf 102266662445202) (lf 102266662445202)) (node (lf 7583965257) (lf 801725405194502170) (lf 7583965257) (lf 7583965257)) (node (lf 69277219209270) (lf 134149948997742) (lf 69277219209270) (lf 69277219209270))) (node (node (lf 12282224787) (lf 8043537107742221467678) (lf 12282224787) (lf 12282224787)) (node (lf 16711622809) (lf 1157536164841340948) (lf 16711622809) (lf 16711622809)) (node (lf 6376054867) (lf 137448081277032) (lf 6376054867) (lf 6376054867)) (node (lf 1056895) (lf 9224317874148572020756) (lf 1056895) (lf 1056895))) (node (node (lf 12819095707) (lf 8855364991469339918380) (lf 12819095707) (lf 12819095707)) (node (lf 8523341879) (lf 801734202965245994) (lf 8523341879) (lf 8523341879)) (node (lf 8389369941) (lf 1098971775351734284) (lf 8389369941) (lf 8389369941)) (node (lf 3391821) (lf 945840592062660634) (lf 3391821) (lf 3391821))) (node (node (lf 59926403964965) (lf 9150666026733141884986) (lf 59926403964965) (lf 59926403964965)) (node (lf 972891882211803272) (lf 1126015363751493665) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 65977744687144) (lf 84671925698586) (lf 65977744687144) (lf 65977744687144)) (node (lf 8855148803294062952464) (lf 1098968476817408036) (lf 8855148803294062952464) (lf 8855148803294062952464)))) (node (node (node (lf 10035389090458612408332) (lf 6641602571436743295004) (lf 1098976173533069362) (lf 10035389090458612408332)) (node (lf 103915996995749) (lf 141298653020172) (lf 103915996995749) (lf 103915996995749)) (node (lf 49483795300435) (lf 1062939681140604964) (lf 49483795300435) (lf 49483795300435)) (node (lf 69827377979451) (lf 693635714394570772) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 1269787) (lf 7379508364282998194206) (lf 1269787) (lf 1269787)) (node (lf 103916399648939) (lf 801729254693158938) (lf 103916399648939) (lf 103916399648939)) (node (lf 16711885015) (lf 9530310668) (lf 16711885015) (lf 16711885015)) (node (lf 3440913) (lf 6567779565245240213530) (lf 3440913) (lf 3440913))) (node (node (lf 1351717) (lf 9298086850338686091310) (lf 1351717) (lf 1351717)) (node (lf 516129) (lf 1125993373518610465) (lf 516129) (lf 516129)) (node (lf 8523604059) (lf 107760058925068) (lf 8523604059) (lf 8523604059)) (node (lf 3441009) (lf 6567806592340562624548) (lf 3441009) (lf 3441009))) (node (node (lf 8707709976289488486564) (lf 9372081006510169096264) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 113263389532298) (lf 141304022384750) (lf 113263389532298) (lf 113263389532298)) (node (lf 131957301805228) (lf 882798994982993962) (lf 131957301805228) (lf 131957301805228)) (node (lf 9298077826646756917264) (lf 8707746001783609655338) (lf 9298077826646756917264) (lf 9298077826646756917264)))) (node (node (node (lf 12013756563) (lf 9371765730346996776988) (lf 9003074065242245660740) (lf 12013756563)) (node (lf 9002839869819446395028) (lf 88521021964314) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 64327135158341) (lf 909824990391124018) (lf 64327135158341) (lf 64327135158341)) (node (lf 68727732084845) (lf 765693307493105684) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 120407194820755) (lf 8855419026968287068190) (lf 120407194820755) (lf 120407194820755)) (node (lf 7010609527555859234970) (lf 1062938033081122842) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 67626341195803) (lf 81371779465228) (lf 67626341195803) (lf 67626341195803)) (node (lf 3408159) (lf 765696606430642202) (lf 3408159) (lf 3408159))) (node (node (lf 12215238824) (lf 7379535399074901999670) (lf 12215238824) (lf 12215238824)) (node (lf 1515697) (lf 909834881834975265) (lf 1515697) (lf 1515697)) (node (lf 778333) (lf 134148204068876) (lf 778333) (lf 778333)) (node (lf 3506557) (lf 801730901544681508) (lf 3506557) (lf 3506557))) (node (node (lf 855780697969082510) (lf 9298239990318203011150) (lf 855780697969082510) (lf 855780697969082510)) (node (lf 114912724082885) (lf 9127706636) (lf 114912724082885) (lf 114912724082885)) (node (lf 111225898279995991730552880) (lf 97866065297458) (lf 111225898279995991730552880) (lf 111225898279995991730552880)) (node (lf 7379400274593406222360) (lf 945849388155682858) (lf 7379400274593406222360) (lf 7379400274593406222360))))) (node (node (node (node (lf 11476885643) (lf 9371657641756916432920) (lf 882803390882021426) (lf 11476885643)) (node (lf 16174686353) (lf 88521021857818) (lf 16174686353) (lf 16174686353)) (node (lf 122609439694991) (lf 765693309640589332) (lf 122609439694991) (lf 122609439694991)) (node (lf 138555110105300) (lf 1098993767329726546) (lf 138555110105300) (lf 138555110105300))) (node (node (lf 117110136348821) (lf 8855419025868775440412) (lf 9224435001823744327762) (lf 117110136348821)) (node (lf 3825541145) (lf 134149948997665) (lf 3825541145) (lf 3825541145)) (node (lf 134704738771093) (lf 1098989368880562250) (lf 134704738771093) (lf 134704738771093)) (node (lf 69827243729007) (lf 882786898744475668) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 846764701413228692) (lf 8855247897879028072492) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 12685058205) (lf 945846090358997028) (lf 12685058205) (lf 12685058205)) (node (lf 138003407790235) (lf 1062939679260966924) (lf 138003407790235) (lf 138003407790235)) (node (lf 3375425) (lf 9224254827052323602458) (lf 3375425) (lf 3375425))) (node (node (lf 102816082665643) (lf 8043708259921224646714) (lf 102816082665643) (lf 102816082665643)) (node (lf 712777) (lf 141300801126474) (lf 712777) (lf 712777)) (node (lf 2105561) (lf 81373390815252) (lf 2105561) (lf 2105561)) (node (lf 9371648630159615164432) (lf 9002956954059747770404) (lf 9371648630159615164432) (lf 9371648630159615164432)))) (node (node (node (lf 113811198713999) (lf 6862900449926877265948) (lf 9224317890641246437426) (lf 113811198713999)) (node (lf 29140480991253) (lf 141303082975340) (lf 29140480991253) (lf 29140480991253)) (node (lf 14027448521) (lf 84671522996250) (lf 14027448521) (lf 14027448521)) (node (lf 66528440295513) (lf 1126034056791670900) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 117659959230610) (lf 7527046288075924013086) (lf 117659959230610) (lf 117659959230610)) (node (lf 33539064487963) (lf 81371242700820) (lf 33539064487963) (lf 33539064487963)) (node (lf 14967038163) (lf 134149546344558) (lf 14967038163) (lf 14967038163)) (node (lf 2105599) (lf 81371780153364) (lf 2105599) (lf 2105599))) (node (node (lf 14966579343) (lf 9372026947921477763116) (lf 14966579343) (lf 14966579343)) (node (lf 12819325111) (lf 909820588183601185) (lf 12819325111) (lf 12819325111)) (node (lf 14832853205) (lf 909824986230177804) (lf 14832853205) (lf 14832853205)) (node (lf 3424597) (lf 1098962979259219994) (lf 3424597) (lf 3424597))) (node (node (lf 59926403915789) (lf 9372062984415078187066) (lf 59926403915789) (lf 59926403915789)) (node (lf 972891882211803272) (lf 17247944808) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 62129722466349) (lf 765702106136264740) (lf 62129722466349) (lf 62129722466349)) (node (lf 7822194185559232315408) (lf 9224471005331995918372) (lf 7822194185559232315408) (lf 7822194185559232315408)))) (node (node (node (lf 114908697059465) (lf 7822194192156302082076) (lf 8707773037675025088580) (lf 114908697059465)) (node (lf 134702322573477) (lf 107762944606220) (lf 134702322573477) (lf 134702322573477)) (node (lf 120410953392339) (lf 1125990075923906596) (lf 120410953392339) (lf 120410953392339)) (node (lf 69277555056698) (lf 7453223277486374420500) (lf 69277555056698) (lf 69277555056698))) (node (node (lf 50031738740763) (lf 9371765731446508404766) (lf 50031738740763) (lf 50031738740763)) (node (lf 138001394393259) (lf 882790198017556506) (lf 138001394393259) (lf 138001394393259)) (node (lf 14564368537) (lf 9530425356) (lf 14564368537) (lf 14564368537)) (node (lf 3375385) (lf 738675008263716890) (lf 3375385) (lf 3375385))) (node (node (lf 3489988645) (lf 9371927869829187059758) (lf 3489988645) (lf 3489988645)) (node (lf 466977) (lf 909824992068845618) (lf 466977) (lf 466977)) (node (lf 8523603999) (lf 1062960569982205964) (lf 8523603999) (lf 8523603999)) (node (lf 3539313) (lf 765702103586127908) (lf 3539313) (lf 3539313))) (node (node (lf 1062952877965025444) (lf 9371900864724097204300) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 59928820162635) (lf 141304022384758) (lf 59928820162635) (lf 59928820162635)) (node (lf 69826572574767) (lf 1062942980078141482) (lf 69826572574767) (lf 69826572574767)) (node (lf 9298122862643030704144) (lf 9224254835848416624682) (lf 9298122862643030704144) (lf 9298122862643030704144)))) (node (node (node (lf 29139004497941) (lf 8043618171436002656284) (lf 107760059269188) (lf 29139004497941)) (node (lf 65424767508531) (lf 90169483993124) (lf 65424767508531) (lf 65424767508531)) (node (lf 64327672045637) (lf 97865662578738) (lf 64327672045637) (lf 64327672045637)) (node (lf 68727329366077) (lf 765693308432629780) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 120409073868939) (lf 9372026940224896368670) (lf 120409073868939) (lf 120409073868939)) (node (lf 9224227823600260169882) (lf 84671053283354) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 67626072629275) (lf 801725399422943244) (lf 67626072629275) (lf 67626072629275)) (node (lf 3424553) (lf 7231925402294775332890) (lf 3424553) (lf 3424553))) (node (node (lf 1333096279248805924) (lf 9371846809433940754486) (lf 1333096279248805924) (lf 1333096279248805924)) (node (lf 2105521) (lf 1062957271447273505) (lf 2105521) (lf 2105521)) (node (lf 761937) (lf 1099008059235991564) (lf 761937) (lf 761937)) (node (lf 3441023) (lf 882795693897973796) (lf 3441023) (lf 3441023))) (node (node (lf 3288719377) (lf 9298122900026426048596) (lf 3288719377) (lf 3288719377)) (node (lf 130306960629963) (lf 81373391028244) (lf 130306960629963) (lf 130306960629963)) (node (lf 140753663525040) (lf 107761669832772) (lf 140753663525040) (lf 140753663525040)) (node (lf 8855139800492854706200) (lf 1098971775352242218) (lf 8855139800492854706200) (lf 8855139800492854706200)))))) (node (node (node (node (node (lf 110511187435657) (lf 6641539518842936737816) (lf 1062942978467528746) (lf 110511187435657)) (node (lf 7583703081) (lf 9372026971011221946454) (lf 7583703081) (lf 7583703081)) (node (lf 1062970472298815690) (lf 107761670094916) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 68727597867061) (lf 1126007668512604228) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 46181367611413) (lf 7527172387765978988572) (lf 8707809069770579001418) (lf 46181367611413)) (node (lf 1515703) (lf 141299190710322) (lf 1515703) (lf 1515703)) (node (lf 119311307530437) (lf 945863683014803524) (lf 119311307530437) (lf 119311307530437)) (node (lf 139105067245805) (lf 801722104512135188) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 8043618171440365453450) (lf 9371846801737359360040) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 4094074925) (lf 88521021767706) (lf 4094074925) (lf 4094074925)) (node (lf 138003542139091) (lf 1062934181702746124) (lf 138003542139091) (lf 138003542139091)) (node (lf 3359023) (lf 801725403449671706) (lf 3359023) (lf 3359023))) (node (node (lf 11342749833) (lf 9371927874227233570870) (lf 11342749833) (lf 11342749833)) (node (lf 5100863557) (lf 141300398473284) (lf 5100863557) (lf 5100863557)) (node (lf 106390194915959185433296928) (lf 137447141654540) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 6862873421732043227152) (lf 9224254832549881741348) (lf 6862873421732043227152) (lf 6862873421732043227152)))) (node (node (node (lf 42333143965709) (lf 9371864807339775852568) (lf 909824988243640370) (lf 42333143965709)) (node (lf 3892740147) (lf 10805690504) (lf 3892740147) (lf 3892740147)) (node (lf 122059751022734) (lf 81372988112916) (lf 122059751022734) (lf 122059751022734)) (node (lf 69827109511255) (lf 134149948997736) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 954862087519273109) (lf 9372062967922403770396) (lf 137447141720174) (lf 954862087519273109)) (node (lf 12416639129) (lf 725164212334313492) (lf 12416639129) (lf 12416639129)) (node (lf 9003002018649834406084) (lf 115457848623186) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 115457138711704186097745982) (lf 909808495971876884) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 1302559) (lf 9297996777246626889772) (lf 1302559) (lf 1302559)) (node (lf 1564735) (lf 90168611422244) (lf 1564735) (lf 1564735)) (node (lf 9224362949183415074970) (lf 801734195516096524) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3522881) (lf 9002920919765170602010) (lf 3522881) (lf 3522881))) (node (node (lf 102266259734699) (lf 8043735281518988918842) (lf 102266259734699) (lf 102266259734699)) (node (lf 7047028805) (lf 1157554860700041298) (lf 7047028805) (lf 7047028805)) (node (lf 66528037642313) (lf 765696608578125850) (lf 66528037642313) (lf 66528037642313)) (node (lf 6862900443329807499280) (lf 1098968476817358884) (lf 6862900443329807499280) (lf 6862900443329807499280)))) (node (node (node (lf 783713206245908618) (lf 8043492070646436053020) (lf 1062947375977168946) (lf 783713206245908618)) (node (lf 64324987297813) (lf 84664610144268) (lf 64324987297813) (lf 64324987297813)) (node (lf 14027432081) (lf 1125984578365767706) (lf 14027432081) (lf 14027432081)) (node (lf 113643749955258445145505848) (lf 7231817312605183361044) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 1261056277933719577) (lf 9297933719155262193694) (lf 1261056277933719577) (lf 1261056277933719577)) (node (lf 32439015923739) (lf 88520619114516) (lf 32439015923739) (lf 32439015923739)) (node (lf 5973401625) (lf 84671925010444) (lf 5973401625) (lf 5973401625)) (node (lf 3449251) (lf 1098959680724385812) (lf 3449251) (lf 3449251))) (node (node (lf 270365) (lf 8043618181331607306286) (lf 270365) (lf 270365)) (node (lf 12819292319) (lf 1157554858015686698) (lf 12819292319) (lf 12819292319)) (node (lf 16980353237) (lf 1098976173398310924) (lf 16980353237) (lf 16980353237)) (node (lf 3408225) (lf 9224434971037418749978) (lf 3408225) (lf 3408225))) (node (node (lf 130304007577771) (lf 8855365006862502707272) (lf 130304007577771) (lf 130304007577771)) (node (lf 6040436811) (lf 141303082827884) (lf 6040436811) (lf 6040436811)) (node (lf 68177036410924) (lf 90169483788324) (lf 68177036410924) (lf 68177036410924)) (node (lf 7527109330774125920272) (lf 8707664936990316838954) (lf 7527109330774125920272) (lf 7527109330774125920272)))) (node (node (node (lf 1220755) (lf 9297933718055750565916) (lf 8707809066472044118084) (lf 1220755)) (node (lf 103915996881045) (lf 129749620105228) (lf 103915996881045) (lf 103915996881045)) (node (lf 117661972979858) (lf 93467616018474) (lf 117661972979858) (lf 117661972979858)) (node (lf 140204578660539) (lf 9002749779680795328532) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 87421711769739) (lf 8043618172535514284062) (lf 87421711769739) (lf 87421711769739)) (node (lf 105015911211163) (lf 1157536165243994138) (lf 105015911211163) (lf 105015911211163)) (node (lf 51133398278219) (lf 801722100888010764) (lf 51133398278219) (lf 51133398278219)) (node (lf 3522841) (lf 9224110711864247484442) (lf 3522841) (lf 3522841))) (node (node (lf 11544101029) (lf 9371765743541136310324) (lf 11544101029) (lf 11544101029)) (node (lf 1564849) (lf 141299190399026) (lf 1564849) (lf 1564849)) (node (lf 14967070879) (lf 1062964968028782604) (lf 14967070879) (lf 14967070879)) (node (lf 3506553) (lf 9224137738959569895460) (lf 3506553) (lf 3506553))) (node (node (lf 11879702699) (lf 9372062994310682837068) (lf 11879702699) (lf 11879702699)) (node (lf 59928551710733) (lf 93467615510540) (lf 59928551710733) (lf 59928551710733)) (node (lf 61580100878382) (lf 882803393029505074) (lf 61580100878382) (lf 61580100878382)) (node (lf 9372080975723843518480) (lf 9002920928561263624234) (lf 9372080975723843518480) (lf 9372080975723843518480))))) (node (node (node (node (lf 109961364504713) (lf 7600770210677578252312) (lf 1125993373519167530) (lf 109961364504713)) (node (lf 11879702673) (lf 9372063002007264231514) (lf 11879702673) (lf 11879702673)) (node (lf 5436465227) (lf 129751902650476) (lf 5436465227) (lf 5436465227)) (node (lf 68177774944308) (lf 111060204765258) (lf 68177774944308) (lf 68177774944308))) (node (node (lf 86321931657363) (lf 7896134290838605381660) (lf 9224317903835385970762) (lf 86321931657363)) (node (lf 1564855) (lf 141301338194002) (lf 1564855) (lf 1564855)) (node (lf 134705007206611) (lf 1098986070345678916) (lf 134705007206611) (lf 134705007206611)) (node (lf 139105067180221) (lf 801722105451659284) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 51129237069837) (lf 9372026945722454507560) (lf 51129237069837) (lf 51129237069837)) (node (lf 8389107757) (lf 1157562553523453978) (lf 8389107757) (lf 8389107757)) (node (lf 122610245066955) (lf 1125984577425457164) (lf 122610245066955) (lf 122610245066955)) (node (lf 3424565) (lf 7453367395972985421850) (lf 3424565) (lf 3424565))) (node (node (lf 101716168319113) (lf 8043681238323460374586) (lf 101716168319113) (lf 101716168319113)) (node (lf 116561924391109) (lf 1157540566511796298) (lf 116561924391109) (lf 116561924391109)) (node (lf 2105567) (lf 765693310043242516) (lf 2105567) (lf 2105567)) (node (lf 8043465042451602014224) (lf 909817292064899108) (lf 8043465042451602014224) (lf 8043465042451602014224)))) (node (node (node (lf 41784394776589) (lf 9371927857734559154200) (lf 909824989183164466) (lf 41784394776589)) (node (lf 102816619585683) (lf 141297177395220) (lf 102816619585683) (lf 102816619585683)) (node (lf 5436465169) (lf 1125981279830884372) (lf 5436465169) (lf 5436465169)) (node (lf 69277286588502) (lf 1099008060980887660) (lf 69277286588502) (lf 69277286588502))) (node (node (lf 12282224793) (lf 7379454321087469649950) (lf 12282224793) (lf 12282224793)) (node (lf 16711622837) (lf 1157522970701611028) (lf 16711622837) (lf 16711622837)) (node (lf 1761367) (lf 9127706728) (lf 1761367) (lf 1761367)) (node (lf 1153061709118423230) (lf 945837292588253204) (lf 1153061709118423230) (lf 1153061709118423230))) (node (node (lf 10551960982613844549658) (lf 8043699245025388494892) (lf 10551960982613844549658) (lf 10551960982613844549658)) (node (lf 8523341883) (lf 141298250989604) (lf 8523341883) (lf 8523341883)) (node (lf 8389369947) (lf 93465468026892) (lf 8389369947) (lf 8389369947)) (node (lf 3457353) (lf 8707809043382299934746) (lf 3457353) (lf 3457353))) (node (node (lf 1417261) (lf 9150566947541339553850) (lf 1417261) (lf 1417261)) (node (lf 114912455598217) (lf 1098993765584617505) (lf 114912455598217) (lf 114912455598217)) (node (lf 65978214719560) (lf 945840593673273370) (lf 65978214719560) (lf 65978214719560)) (node (lf 7822131135164449013776) (lf 9003074047650059616292) (lf 7822131135164449013776) (lf 7822131135164449013776)))) (node (node (node (lf 927837191354310794) (lf 9371657643955939688476) (lf 1098976173398802482) (lf 927837191354310794)) (node (lf 101716973740197) (lf 90170758299660) (lf 101716973740197) (lf 101716973740197)) (node (lf 8855378520966094717072) (lf 909817293809729572) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 140754200232120) (lf 8707556838504631844884) (lf 140754200232120) (lf 140754200232120))) (node (node (lf 12416393353) (lf 7527055295275178770462) (lf 12416393353) (lf 12416393353)) (node (lf 94905178124558541550665770) (lf 765696601867165722) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 8120901657) (lf 107761669537804) (lf 8120901657) (lf 8120901657)) (node (lf 3383707) (lf 9224470996535902896148) (lf 3383707) (lf 3383707))) (node (node (lf 1319069) (lf 7600959373956556062766) (lf 1319069) (lf 1319069)) (node (lf 17114325151) (lf 1157559256062263338) (lf 17114325151) (lf 17114325151)) (node (lf 16980353181) (lf 945863679390810124) (lf 16980353181) (lf 16980353181)) (node (lf 3514795) (lf 1098962979393536026) (lf 3514795) (lf 3514795))) (node (node (lf 130304007577765) (lf 9150666034429723279432) (lf 130304007577765) (lf 130304007577765)) (node (lf 120410416439435) (lf 141303619682414) (lf 120410416439435) (lf 120410416439435)) (node (lf 139104127393965) (lf 90169483903012) (lf 139104127393965) (lf 139104127393965)) (node (lf 9371783738148436525072) (lf 7453367404769078444074) (lf 9371783738148436525072) (lf 9371783738148436525072)))) (node (node (node (lf 1269907) (lf 9371729701549977747484) (lf 9224317900536851087428) (lf 1269907)) (node (lf 6936804533563976614036) (lf 141303619682316) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 48933972369477) (lf 93467616133162) (lf 48933972369477) (lf 48933972369477)) (node (lf 138555311210682) (lf 7231889370199221420052) (lf 138555311210682) (lf 138555311210682))) (node (node (lf 102814874558603) (lf 9371783745845017919518) (lf 102814874558603) (lf 102814874558603)) (node (lf 138001260109995) (lf 1157540563290570778) (lf 138001260109995) (lf 138001260109995)) (node (lf 67626341195859) (lf 81370839941132) (lf 67626341195859) (lf 67626341195859)) (node (lf 3473693) (lf 7748398207562563272730) (lf 3473693) (lf 3473693))) (node (node (lf 1433769) (lf 9372026952319524274228) (lf 1433769) (lf 1433769)) (node (lf 1548465) (lf 141299190513714) (lf 1548465) (lf 1548465)) (node (lf 17114587343) (lf 1126015363751493644) (lf 17114587343) (lf 17114587343)) (node (lf 3416479) (lf 801730900605157412) (lf 3416479) (lf 3416479))) (node (node (lf 11745452175) (lf 8855419053356566134862) (lf 11745452175) (lf 11745452175)) (node (lf 59928551661581) (lf 115457848393740) (lf 59928551661581) (lf 59928551661581)) (node (lf 62129722695761) (lf 1062947378124652594) (lf 62129722695761) (lf 62129722695761)) (node (lf 6420169582758764707864) (lf 8707809052178392956970) (lf 6420169582758764707864) (lf 6420169582758764707864))))) (node (node (node (node (lf 10403045515) (lf 8855148807692109463576) (lf 7748515314347014651954) (lf 10403045515)) (node (lf 16174686381) (lf 9372081032898448162936) (lf 16174686381) (lf 16174686381)) (node (lf 61029271330891) (lf 137448484044922) (lf 61029271330891) (lf 61029271330891)) (node (lf 139104933028021) (lf 115458251227218) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 99516339658901) (lf 8855401011470265925660) (lf 9224471026222716846154) (lf 99516339658901)) (node (lf 3825639465) (lf 9530359841) (lf 3825639465) (lf 3825639465)) (node (lf 134704470319253) (lf 111059802062922) (lf 134704470319253) (lf 134704470319253)) (node (lf 9445872513899808129212) (lf 8707745989688981749780) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 103914386186389) (lf 8855220876281263800364) (lf 103914386186389) (lf 103914386186389)) (node (lf 12685107357) (lf 801730904430362660) (lf 12685107357) (lf 12685107357)) (node (lf 138003407855819) (lf 909817289648668684) (lf 138003407855819) (lf 138003407855819)) (node (lf 3359035) (lf 882790196742488090) (lf 3359035) (lf 3359035))) (node (node (lf 3087368235) (lf 8043699252721969889338) (lf 3087368235) (lf 3087368235)) (node (lf 14228750533) (lf 141300801060938) (lf 14228750533) (lf 14228750533)) (node (lf 2105565) (lf 945837295138390036) (lf 2105565) (lf 2105565)) (node (lf 7379400270195359711248) (lf 945846088681275428) (lf 7379400270195359711248) (lf 7379400270195359711248)))) (node (node (node (lf 113809185431691) (lf 6198817663272125448220) (lf 945853785665323058) (lf 113809185431691)) (node (lf 102266796662930) (lf 141300398620740) (lf 102266796662930) (lf 102266796662930)) (node (lf 5436416017) (lf 882790198487318554) (lf 5436416017) (lf 5436416017)) (node (lf 2039929) (lf 9530425454) (lf 2039929) (lf 2039929))) (node (node (lf 14429905055) (lf 9297915704756752678942) (lf 14429905055) (lf 14429905055)) (node (lf 9150418326558640242840) (lf 945837291111456788) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 65427317907539) (lf 1099008060578234476) (lf 65427317907539) (lf 65427317907539)) (node (lf 1056893) (lf 1062930883168501780) (lf 1056893) (lf 1056893))) (node (node (lf 14966579355) (lf 7896161321232462676012) (lf 14966579355) (lf 14966579355)) (node (lf 4228243487) (lf 1157522972178006058) (lf 4228243487) (lf 4228243487)) (node (lf 6241820701) (lf 93466407550988) (lf 6241820701) (lf 6241820701)) (node (lf 3457357) (lf 9224317877447106904090) (lf 3457357) (lf 3457357))) (node (node (lf 33538124898317) (lf 9298239979323086733370) (lf 33538124898317) (lf 33538124898317)) (node (lf 114362699776136) (lf 141303082745960) (lf 114362699776136) (lf 114362699776136)) (node (lf 1941613) (lf 1098962981004148762) (lf 1941613) (lf 1941613)) (node (lf 9297870661063897497616) (lf 90167873224740) (lf 9297870661063897497616) (lf 9297870661063897497616)))) (node (node (node (lf 1225023082331373585) (lf 6715389547731715719196) (lf 9224471013028577312818) (lf 1225023082331373585)) (node (lf 103915996995733) (lf 97867339808780) (lf 103915996995733) (lf 103915996995733)) (node (lf 5772050515) (lf 90169081184292) (lf 5772050515) (lf 5772050515)) (node (lf 68727731871803) (lf 9224065672569438814228) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 32437673631771) (lf 7600869293167915466782) (lf 32437673631771) (lf 32437673631771)) (node (lf 103916399648923) (lf 1157522971104264218) (lf 103916399648923) (lf 103916399648923)) (node (lf 14564384921) (lf 129751902421004) (lf 14564384921) (lf 14564384921)) (node (lf 3457297) (lf 7231862351899992031258) (lf 3457297) (lf 3457297))) (node (node (lf 29140078370853) (lf 7896161322331974303790) (lf 29140078370853) (lf 29140078370853)) (node (lf 499761) (lf 1157562554597195818) (lf 499761) (lf 499761)) (node (lf 6376087583) (lf 1126007667169984524) (lf 6376087583) (lf 6376087583)) (node (lf 3457393) (lf 7231889378995314442276) (lf 3457393) (lf 3457393))) (node (node (lf 1062946280693907620) (lf 8043708269816829296716) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 119860459298954) (lf 141303619698804) (lf 119860459298954) (lf 119860459298954)) (node (lf 138554371571884) (lf 909820592747266090) (lf 138554371571884) (lf 138554371571884)) (node (lf 9371864802941729341456) (lf 882798992835510314) (lf 9371864802941729341456) (lf 9371864802941729341456)))) (node (node (node (lf 14161240211) (lf 7379535384781250838556) (lf 1062957272118689860) (lf 14161240211)) (node (lf 9002857884217955877012) (lf 84671925854234) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 46734814781461) (lf 945853787410153522) (lf 46734814781461) (lf 46734814781461)) (node (lf 68727732019293) (lf 8707628896098669903892) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 102815008776331) (lf 9150566932148176764958) (lf 102815008776331) (lf 102815008776331)) (node (lf 9224227824150620029082) (lf 1157554856941944858) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 67626072694859) (lf 1125981278890524684) (lf 67626072694859) (lf 67626072694859)) (node (lf 3473695) (lf 9002776804577094483994) (lf 3473695) (lf 3473695))) (node (node (lf 1384489) (lf 8855274924974350483510) (lf 1384489) (lf 1384489)) (node (lf 1515681) (lf 945863679390810145) (lf 1515681) (lf 1515681)) (node (lf 778329) (lf 7919697932) (lf 778329) (lf 778329)) (node (lf 3539325) (lf 9224173767756588924964) (lf 3539325) (lf 3539325))) (node (node (lf 1450033) (lf 9372026966613175435342) (lf 1450033) (lf 1450033)) (node (lf 130306155323595) (lf 134149546344460) (lf 130306155323595) (lf 130306155323595)) (node (lf 111225898279994892218925104) (lf 1125997772907954226) (lf 111225898279994892218925104) (lf 111225898279994892218925104)) (node (lf 7600761203478323494936) (lf 9224317886243199926314) (lf 7600761203478323494936) (lf 7600761203478323494936))))) (node (node (node (node (lf 13624369291) (lf 7895981166252251250712) (lf 9002893911361545863218) (lf 13624369291)) (node (lf 1466419) (lf 17247879201) (lf 1466419) (lf 1466419)) (node (lf 122059751022794) (lf 801722106659618836) (lf 122059751022794) (lf 122059751022794)) (node (lf 138555110105268) (lf 115458251341906) (lf 138555110105268) (lf 138555110105268))) (node (node (lf 810733705035423890) (lf 9150566931048665137180) (lf 1098993765584846930) (lf 810733705035423890)) (node (lf 8120639529) (lf 134149949104244) (lf 8120639529) (lf 8120639529)) (node (lf 134705007206597) (lf 111059802177610) (lf 134705007206597) (lf 134705007206597)) (node (lf 69827243728959) (lf 9224254823753788719124) (lf 69827243728959) (lf 69827243728959))) (node (node (lf 990879889489084564) (lf 9371765739143089799212) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 16980091061) (lf 141298250874916) (lf 16980091061) (lf 16980091061)) (node (lf 9224371956933029675210) (lf 90167335747596) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3408193) (lf 7748542322750639390746) (lf 3408193) (lf 3408193))) (node (node (lf 96218878664843) (lf 8855364999165921312826) (lf 96218878664843) (lf 96218878664843)) (node (lf 712783) (lf 1126010965704917025) (lf 712783) (lf 712783)) (node (lf 1777825) (lf 1098959682469265428) (lf 1777825) (lf 1777825)) (node (lf 6198817656675055681552) (lf 945846089620799524) (lf 6198817656675055681552) (lf 6198817656675055681552)))) (node (node (node (lf 96217938911371) (lf 7379409283991684235292) (lf 1062947375842918450) (lf 96217938911371)) (node (lf 64324987412517) (lf 141303619846260) (lf 64324987412517) (lf 64324987412517)) (node (lf 16174948559) (lf 1062934183582466074) (lf 16174948559) (lf 16174948559)) (node (lf 66528440295481) (lf 137448483930230) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 117659959279768) (lf 7600833264370896437278) (lf 117659959279768) (lf 117659959279768)) (node (lf 33539064422427) (lf 141297177182228) (lf 33539064422427) (lf 33539064422427)) (node (lf 122060287959250) (lf 9127772270) (lf 122060287959250) (lf 122060287959250)) (node (lf 2105597) (lf 1125981278891212820) (lf 2105597) (lf 2105597))) (node (node (lf 14966841503) (lf 9372080991117006307372) (lf 14966841503) (lf 14966841503)) (node (lf 12819325103) (lf 909820591874850858) (lf 12819325103) (lf 12819325103)) (node (lf 14832853197) (lf 945853783786012684) (lf 14832853197) (lf 14832853197)) (node (lf 3359067) (lf 84670315036698) (lf 3359067) (lf 3359067))) (node (node (lf 59927477723149) (lf 9372080998813587701818) (lf 59927477723149) (lf 59927477723149)) (node (lf 1663051) (lf 137449758998632) (lf 1663051) (lf 1663051)) (node (lf 68726792233005) (lf 801730903155294244) (lf 68726792233005) (lf 68726792233005)) (node (lf 9371720687753653223440) (lf 1125990074984349732) (lf 9371720687753653223440) (lf 9371720687753653223440)))) (node (node (node (lf 792721505079378056) (lf 7895981168451274506268) (lf 909834884250943556) (lf 792721505079378056)) (node (lf 134702322573461) (lf 141300398063628) (lf 134702322573461) (lf 134702322573461)) (node (lf 118211795902611) (lf 801734201287524394) (lf 118211795902611) (lf 118211795902611)) (node (lf 68177976049722) (lf 7748371182666264117268) (lf 68177976049722) (lf 68177976049722))) (node (node (lf 31887850700827) (lf 7379535385880762466334) (lf 31887850700827) (lf 31887850700827)) (node (lf 138001394393243) (lf 1157532866709061658) (lf 138001394393243) (lf 138001394393243)) (node (lf 16711885001) (lf 137448483930124) (lf 16711885001) (lf 16711885001)) (node (lf 3408153) (lf 8707601877799440515098) (lf 3408153) (lf 3408153))) (node (node (lf 3490021413) (lf 9298239972726016966702) (lf 3490021413) (lf 3490021413)) (node (lf 401441) (lf 945853783786012705) (lf 401441) (lf 401441)) (node (lf 4649007398023202455582) (lf 1098989367538040844) (lf 4649007398023202455582) (lf 4649007398023202455582)) (node (lf 3408249) (lf 8707628904894762926116) (lf 3408249) (lf 3408249))) (node (node (lf 1433647) (lf 8855419052257054507084) (lf 1433647) (lf 1433647)) (node (lf 44535388921869) (lf 9530572812) (lf 44535388921869) (lf 44535388921869)) (node (lf 62129856700463) (lf 93468018720810) (lf 62129856700463) (lf 62129856700463)) (node (lf 9298140877041540218896) (lf 7748542331546732412970) (lf 9298140877041540218896) (lf 9298140877041540218896)))) (node (node (node (lf 46731190542357) (lf 8855274910680699322396) (lf 1126007667170328644) (lf 46731190542357)) (node (lf 65425170161715) (lf 141298251186212) (lf 65425170161715) (lf 65425170161715)) (node (lf 64327135043605) (lf 1098976174741028914) (lf 64327135043605) (lf 64327135043605)) (node (lf 114852675792889672658419804) (lf 9224137730163476873236) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 6862900449933387776138) (lf 9372062969021915398174) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 4094124085) (lf 141297579835418) (lf 4094124085) (lf 4094124085)) (node (lf 104576584825608357357961290) (lf 882790193923571724) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3457321) (lf 7453286331179692605466) (lf 3457321) (lf 3457321))) (node (node (lf 1333122668064800809) (lf 9371864823832450269238) (lf 1333122668064800809) (lf 1333122668064800809)) (node (lf 2105505) (lf 1157554859760517188) (lf 2105505) (lf 2105505)) (node (lf 761889) (lf 129750291808268) (lf 761889) (lf 761889)) (node (lf 5756068777307456864272) (lf 8707745998485074772004) (lf 5756068777307456864272) (lf 5756068777307456864272))) (node (node (lf 7583703087) (lf 9371909876321398472788) (lf 7583703087) (lf 7583703087)) (node (lf 130306155323589) (lf 84671925911578) (lf 130306155323589) (lf 130306155323589)) (node (lf 140753663295664) (lf 1062957273729302596) (lf 140753663295664) (lf 140753663295664)) (node (lf 9371648634557661675544) (lf 93466408058922) (lf 9371648634557661675544) (lf 9371648634557661675544)))))))
set_option maxRecDepth 524288 in
private def p34773 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x42a6188853b0c921a144c2c75f128b1dbc3b645818d861afc12485b70d7a1b044c58989131a1acc2cb837f06e62514481829f040e42a403d915d0b0219243af87610d8a1b1c3b687550bee15f4342831122c116062c08155215201ec36186bf0ba2174c35e86c1131616742cb84c5099213344c2898112fa117c1c684ad000642ec11b81a122ad16068ae86bd0d8626244a28903040e1b044c5829f049216dc359915f0b0219228aed0a900f61b0c35f85d3035e092435e86c1131626341bc83730c06181c4b3827304f201e411b90d5057206645a250a98d661afc35e898d0d82262c1248451128a240c14f915d215116062c085f70eaa1b1c37e8180a2bf1af43618989040e1b044c5829f04921d9436486ff0301457630284c90a6a192424191150ebd42a636186bf0ba20f6c12486bd13022aec24a8b2d87162dea4a2c6c30d7e174c0d782490d8205dc4a2861f047205848ae49458d7a1b044c58b2d12fa13343618989086a1afc2e98249131a0de41b990a912ce44040b0807904f208dc03d8bbb0c0a260404d8945104145760ac8b1e928b1afc35e86c113160a840a486c30ba6058412485b713121acc06486e10d8e1d542fb81ff128a455a854c6bd0d82262c35f8249131a181c5dd4b2d8d7a1b0c35f85d30ba22cb412486c1131626341bc8bbb0c0e259c8808079215208da596c6c10d7e16842ce8b2c84931af4360898b0d86262435f85a10b3a169c4be82490ba22cb630e88dd871a0eca124c6bd0d862624360898b0b4e25f42d0859d0776092435e86c113161afc36189890b52240c1bc85d32202061c35e86c113161afc4c689670c0e2374596424984921af436189890d82262c2d4890300f208dc11990a98d861afc2e9800303424412124c6bd0d862624360898b0b4e25f42d489030b6e1afc4c686b306fa0de48ae915f043e174c2e890a9071a2604302853522a206440aa816112ce0c2c14d82490d0a459638791638ec61dc28a8c6bf0d7a2634360898b1302181436189890b4e25f42d48903001623748a891050146454a854c6bd0d862624360898b0b4e42a44be46e78d9a1b9a8afd15d0d7a1b0c4c486c11316169c4be85a9120616dc35f898d0d66165c1bf837906e6174c2e8910112ce181c185915f07060e344c084c90a6a1a143b886c70e7a121403d808322c3049443a515f8d7a1b044c586bf131a259c3038bb10d8626242d3897d0b52240c2d0859d0b2e129c5c283bd130211dc0058ac5014e4534051515d8d7a1b0c4c486c11316169c4be85a10b3a0ecc36186bf0ba21af44c486c11316169c4be838d0c392b2656486391575456e06d8657161d456603a8002a2af1afc361837d06e6074c2e95155968e29a40d98b22a2a71af41b9859706fe049443a8a6f158a04345818003002e2a8246ed151229e45441bf88dd226625ee00c800291bb2c0c53786bd0b2e0dcc1bf812310ea043456291510b420df446e80b901ae032c4bd806515421f1400c8025008e067448f515194de1af48a6887500de2c0c0868067158945362cb837f06e604940348122928b06744a24b2d969e29bc35e837d06e64534596514f803a000a8a6c1d30366247a8a5c077000545261788075046d451e20a8bd4a28b005c084514380ee450600b8002a27f091c0af513d8d861afc2e8513b8d7a15bc2d251398a8603c40915137868203dc0a0513586620a441b04867a26a0c141808866a26b216418788828aa31ae426285510b0d44ce1b5858f028103ae07780eb000544c6386824ca25f053c18b833d070144b610581d8820b13642554103820a00040815121887a158c89391210b4a0f2452fc4d9072d180636184490c01297652e8a5f070144ae1c68545080544a63618600a24f14f429f8396a24b1c7c1b051238bda179a890c43d08411de63bc8360a23f05840c8511d8d9a1d4288dc6c70ec1130e29584c28e071dbc38144c38aa2130a88cc6650a49445e0a7854d0245130e26184530b0e12043a391158ede1cea3a6c6cb0e9a161a3bcc71d0ef61de2889cfa109f23e52888c76f0e19443e12683610e1a1dbc38f510d89be193a885c2cb1f8144261729107851208da528c81b0c0e2062527ca51149e0e02882c213063605840e951038ec61c3a880c161063609c287fc31b04260e0287ec38d077943ee2a58698a1f30cf417a50f784c243d60c28168a1e70cfc17c47178ef61c5a878c2ef035943be3b786eaa1db0d843ab87590e4543ae35b86bb0b8527ee24a846893eb1b0c35f86bd13f617744fa50e981960282866c3a3074e2e1c8668394a1cf08fc0af50e587b60e2a871c6c30d7e4342870c47508b1435636186bf21a9437e04a8002a1bb043407150db8472089a86cc4b908b5435e3038226a1ab072c2e950d380ce000a868c3fb0ba1433e1e68002a19b118400150cb87ce0f12864c07308cd431e00181a102d54316086808ca187124c30e50bd80da42f2860c093000542ee36086bf06f20dcc30f90bb04dd42fe11f8226a17b125405250bb8d821afc24b861ca173090411350b787b60f124b1c62d12c5246636086bf04ba187a48bc6c30d7e246448b495f87c20f1248cc6c30d7e16f42df895e922f24642dc8916a16b10542f350b380e2000a858c10d006142be0dd83e7125d42b620a83c6a15710d410385ab0be942a62d0859d0765) (ReplayFast.packedGroup 6 0x1af44e249dd8d861b0435e8a13121e27442d68a3a938b16e42df893c9267129485449098c0e0c2c12586490e1a1dbc3af488d8d9a1b6a413c827227a0df41b981dd104e44f435e86c113ce1afc4f486c313ca165c1bf837d06f20dcc49985bb176e169c2d489c51212064400487d7104222348aa914d229e048a4c5c66b12fb0ae40cc496980f2000a413c1550d821af44f386bf13d21b0c4f285a10b3a165c1bf837312fa169c2d489c5121226243eb898b029627740b089690616278c092888d07760a6c0058827099e01f4064824d22221b7a4f1c6c10d7a279c14d86bf13d20c2c36189e50b5224242d389c500f6093438686c50dbe28fc0058827099e03224eec98b0d7a1b044f386c313ca25f42d389c50b5224244c487d7227a1afc4f4859706fe0dcc49985bb14d22f14012888d024a266e136816a93171af436089e70d8627944be85a7138a16a448489890fae44f435f89e90b2e0dfc1b986070c0a25a44ee816112662084446809d024926262d0837f06fa002403249818d8e25fe36a805692fb0dcc89e837d0d7a1b0c4f286bf13d22edc2dd893303b21b044f3897d1776181c33a8bc10d7e1af433582b905de089c5b3497d8d7a1afc4f486c112322d9c30f861d047211b44be8ba309262cb24bec6bf0d7a089c22c82b90cae19ac5e049678dd61dbc36f47578d921d5a48fc99b0cae278a481c5a106fe0df41b9800310ea058400880630032076243ac37d06e60772410c5bb004a29a23e2ca37074e28ea397c649075a1d943ac872e84931b0435f861e84071b0c36086bf0d7a1acc2ce8597131a26244c587c512fa10d426685a7130221d45bf882102920a84124891f040616ec2fb87550d8e1b8439680c912ce0eb2124c6bd0d862624360898b0f8a25f42d382490d7e26344818b8e92cf0e0c03d84ac92071af4360898b0d7e26344bf860712ce2dfc41082a10d8626243e2897d0b4e133421a82490b42165c1be8373081607741c1815502c20eb44818733040e0604380c6cd0e0125fe35e86c113162dfc41082a110ea1b0c4c487c512fa169c266843504921afc4c686b30b42165c5e286490b721d944bf86c90e5e0eb41c1840a96ff260435e86c313121b044c587c512fa169c26682490d7e2634359837d06e62dfc85d915300f6026c4b3830b053619243af81dd0d8a0554898515390ea42ec4c0859d0b2e12ac0399152a1772dfc43a898104921af4360898b0d7e26341be837906e6181c4b3809b217609cc03c90b3046e06840ec4b7f8d7a1b0c4c486c113161f144be85a704921afc4c6891f0b762eda43ac6bd0d862624360898b0f8a25f42d382490d7e26342d08597176e16e44bf840b1302129435e86c313121b044c587c512fa169c55d86bf131a09245db85b912fe16ec48f85a10b2e0dfc1be837303b229942038125004221d4086915115e526063e283950d7e1af44c689810d8626243e2897d049216842cb915d0b720e145bf515180de000a854c6c10d7e187251fc5a10b3a0eea3e2c2490d7a1b044c586c313121afc4c685a10b3a0df41bc90a90b52240c3e28a3d077a06442dd85b9123e25fc0b0838d12ce18943038a3e8f8b1af436189890d82262c85485a9120600243e2915112fe1af436189890d7e26342dc82490b2e0dfc1be837314d2009c0148875123e4534091914f03b1454635e86c313121b044c590a90b52240c00487c5049216842cb837f06e6102c203838d22da454448f802510ea45348b8c12322df007c00151518d7a1b0c4c486c1131616a448182490d7e0df41b981dd22a20584312516d8d7e1af44c686c11316260430282490d8626241be837314d229bc2dd862522d6247a8b0c0590daa455e36386e1018d42a612486bd0d86262435f898d0b42165c8b085b912fe45b48ab90a9081545b635e86c313121afc4c685bb123e0924360898b06fa0dcc14f829b1206259c8b5c16103b9455e35e86c11316260435f898d0c0a455c30e8a3ea2af1af4360898b1302132435f898d0c0a1acc32487650d921bfc361898922c216ec48f824906fa0dcc8ab81dd02aa2eec0c0862502c2240a8b0c249176d4576205897ea2af081c104890300121f12854c2490d7a1b0c4c486bf131a0e345c7c97f0b722eda2c0c20908720162124c6bd0d82262c36186bf0b3a165c2e885810492132426684cf130225f4410838d094e12a404d861e8493160436186bf0ba216dc35e86c113162634359859d0b2e163c8ab807b0492180c30286071302259c253809b013a0fec4108875029214ec18890a90d8a1bac3b681110d060354290898709f613f45c750a98d7a1b044c582a102921b7c0624249849216dc35e86c113161b0c4c486bf131a1acc2d0837f06fa457443a853b062242a4342835b053e0a843b6890310421b143a985f7086a10e44be87c5001601928aed15700f609242db86bd0d82262c359915d0c921d7c3b386c50d961db43729161104245a60a480c8a2cf082421c85f6a2c31afc35e898d0d66026404b898112ce14d48afc30b0d094576150829b1042025c4b351578b021af42cb837f06e642ec8b082490b6e1af4360898b0d86262435f898d0d6616741bf83790a760c4434290a90eda0d6c14f82a10d8a240c410875301a617dc005843512f942ee35e86c113161afc4c6859d0b2e180c30284ab1301)) (q (ReplayFast.packedGroup 6 0x284c0568a070dea051c0298353052a080c05788fd0ab204c2029c75f0d7a1b0c029896f0d82284c0568a07098a092438f86f50d7e285418881470d660dcc1b583610666024438a86450c56080c05788fd0006156419b832d12c226e411581a305ea035409543338e3e051c35f86bd0d86285418886b30ebe09241b0874706f21af436086c31426131435983730666000c85986c704e6180c32243338d7a1b043618a13098a1afc50a853b028e1acc2d0858f066623f42ac83370b0e2584219842f104e27dc02183cb08410cce36186bd0b1e0dfc057820306520cc44dc8961007e44da124c6c30d7a0de41b98205040207f4487893d12c20584882819f049242cc13742498196156a056c6bd0d86014c4b7871f0d7e285418881470d82284c35985a106fe0df405880ad016623f4101829506660d8412480cb00ca1f8c1028201121e156c49e42498d7a1b0c029896f0dea051c3608a130b3a0dfc1bc80d304921f8c5228abb14ca043409442498d861af4102820103fa243c49e8961220a067c00140538dea1b7c35e86c3028e1b0450990d71062014c2bb84c5140e02c405988fd04060ccc09840538d7a1b0c3608a130dbe435c418829b0d7e2854303875f0da6051c359859d06fe0de43228649049201ec04180d314021b1c001870f148a1f8c5bc805300b12de636186bd086610dc41389d1071a23fa029c6c30d7a0814487800b13a210dc0294a45800a001c364470f8d7a1b0c3608a130dbe435c418824905361afc50a86070d661d7c32286f5028e04343768a07016202cc47e8203066604a2376c6f50d7a1b0c0a386c1142618ac10180af11fa156409546c78d7a1b0436186ed1425092635e86c10d86284c14d86bf142a181c359875f0c921b7c86b883104721d1c363824915891bb605680ab140e18ac10146c7948a1af436086c314260a6c35f8a150c0e08e4188853b028e042c35985a10b2e163c1bf837d06f2032c03380650fc6009c413911113a21b2421b81910b0e05540528003049a23fc38784950d8e1bb43b881110d02035427a8b78a22316842ce83bd071a0292522ca450196289286bc29b028e133c03e80c4a187052429d807d0e912b265648ac4a1771d6437f49678292259a5e2c6c10d7e430a5dbc4bf017d1c861b080c70e422e9e3b186e0973701a40014b8f8e420d825bfc2cb13712de6328852314192cb61bc837304e201ac13c4b0b8cae283251bc38d095928860a480c900b2279e37087630da9241e500809d12dd1c5635f86bd0d8628543608a130c0a181c500809b12dd023e36186bd0d7e28543608a130d6602a404780ad015601c403788fd114a281c10184c50c560a541998b0b16de035c86b86450d9b1da414086cd0e291c463bd8710811f165c1bf8373011e01bc09048ff8d861af42d0859706fe0dcc20183cd0036007c50681232266229447e80d914f1229e1d38b8709722de2419c01b00051f9603491408e930c4408a474580da119a240c60722bd01062408605008244f41ed846d21522eec5c286cb874e0e1a364c6c30d7a1b242d38a368d931b0c35e890713a1156e1be8379223d120602084810ab515e621687448ab744f423685a10b2e100c033859706fe0dcc8b880a089871b843b1874889031b0435e8041227a130c45384810c1625c404880030b42165c201801f0ab6006c53c451f8d921b5a240c6c10d7a44f402084c3114e0c44240853508da01ec35985a10b2e1a143ba86cb0de20444201851f0122000c2adc0d50d821af41bf83cd0036283c89980d911fd147e03380a4898716842cb837f06e6023c0018403003e048a240c6c10d7a051c0a488a71066279c04b8a210c1625c2020c46d0d821af42d0837f06fa0e5459680410292052c41987e5000e0192020c6bd165a1b0402084cb106611b41ca85a10b3a032c1dd442d8ef61bca020c6c10d7a2cb43618a13227a0fec1c185350d6616842c78b7f0a3e01042c3842d083e27e2020d13d07060fec5968b7f0b2e0dfc1b985790082048c24040418d821af42d0858f00d2010450784c311fe156c4fc91410841130e03480f981f2000a020c6c10d7a16842c785530aae27e447f84210082000a240c53500f61b0435e86b30b2e163c2618a0f0a421494228865109021a0c367d1630e79130e236807b0d821af435984c30aae282447f80b100ce028228fc53500f61b0435e86b30b2e163c3a287470e921b3c36286c70de61bac39d876d0dc2121424086830c16114432889710a3e283c32b84fb09ee13bc4de811115ce229c074809711fe20cc096835301892dfe36086bd06e60c4418288a7137a03ac88b4b2d88da44f41fd838307b614d403d86c10d7e1acc30284c9090a1cec39e86c50d8e1d1c3b8868506b218743598b9b0786103c209858692cf03244b38114876b0ed48544b23830e05a2499d16504950ed649985a10b3a0ecc1da4a3d8196019c05e43b5904e24cc1da913d049209b404d8095002605dc11c8903138a057459149e3873a0e221dac8270d861afc3e285d10b3a16841da89e3147927362c7859d097e1af44f189cd174e12e45e349e38d861afc35e89d50b7227424e2c6c30d7e1af44e289e3142928fe01081d894771b0435f825f0c3d28de2d6890e920f16a448349e78d821afc04c80970c4927962d38a3a93c716f449f49c58d86) (ReplayFast.packedGroup 6 0x1bb416582cd166d1bb65ab82c716e51bae35e85590da72b4c58782c915ad025636186bf104e17644e280948d8b43b42fb457780821b0435e89bd0b5224122acc0db01ae23ea124c6bd049221ba262c2cd0331092635f86bd12ca25748ad894c822b036c58740958d7a0df41b98a6903b2014e029879d00561efa029c027005221a2020c3730b2e0dfc35e86c300a622940928095076a048c8a686bf142a16840018559003e23fc20384a50082280204ac3730b2e0dfc35e86c300a6229404a8123229a1afc50a800301d644e44dc8a0d0cae19b45ed40ad8246005c8a68002812b0dcc2cb837f0d7a1b0c02988a5024a1afc50a86c1142618143038906812317644e28a68811f2b9c1f38a4a80a71afc35e86c3142a0c4429d81470d82284c359837d06f20dcc02986c50dd61db4048808f0b6e1204342868312de180c596827900f6044406a8095127a074c00186510d7e1af43618a150b2e163c01081a10159025635f86bd0d86285429d814700a61b14375837901221acc3608a130eda023c2db848112de0dcc18886850c0609e403d8749165a02542d0837f06fa06bc01287e300c60924001408f812a024436186bd0b42165c1be837906e60dac0ee8407127a13142bb8a4f036a29540108003028e1afc35e86c3142a0c4429d80530d8a1bac08a807b01220de41b9808f00e220c413790c312dd15de26286bd0d860dcc1be809103ba24f42cb85a1012a101c1bf8025037606f43f18b1300c600840f781a8898b1af4361837306fa02440ee893d0b2e168404a840700a61b143b686bf142a0c4429d86c114261acc240868522aa25bc3018021165a000a04ac0910d861af41be8373104e44f40ee893d138a00ac53440918d7e1b0c04880950ba102b64dc85251615025636186bd0d7e28543608a130622014c362876d0a761acc04885b70d0a18145008603090225bc056859d0b2e0e3447f90df09590246056809100a61b1439d86bf0d7a1b0c50a853b0d82284c2d0859706fa0dcc04a840b080e0e0c1c68a010c0a1324242807f1062023c0058003147e059a04ac0ad0122014c362859d0b2e209c26280950da615dc03984a7076a12a2369c09500a61b1404880ad098a209c37586bf0d7a1b0c50a83110a76051c2ce859706fa0de41b9836b022a2974534807b07c227142548a6103b21b1e039855b8042000a04ac0530d8a024405684c5104e1b0c35e86bf142a1b04509859d0b2e0df41bc83730ab6180c303896f012a01ec255827300f215dc5348675138a000c53981d9034219aa2bbc6c30d7a16841bf837d06e6009c0158576812b1af436186bf142a1b04509855b0c0e25bc3018091015a014c36284c5104e1bac29d81470b420dfc1be83730e922b24013802b012a15de3f1893d00c625ec0ec455b812202b402986c5098a209c3b686eb0d7e1af43618a15062214ec0a386c114261acc2d085970b1e0dfc1be83730d021a1432889c503b215dc01383e70fc6018c4c4855b003205a4088800301aa02545648ab50926148c1eb45778ca21afc35e86c3142a0c4429d814706e60dac0898a6f01aa246417b8b7f14b1156e35f86bd0d862854413831100a61b143b6853b0d661a1423685a106fe0df4086802707ce1f8c03180190006156c1ea83d7081a139423085e308b22eb22adc06f15cd1316413876d0d7e1af43618a15062214ec3608a130d660df41b98a010c0a132434289c503b2156c1cb84c48ab71cec375853b028e1d241f78484898b1b0c35e837d06f20dcc1b5807f1062023c00380030fc600840138a6107c22972056c0530d8a1db439d86bf0d7a1b0c50a83110a761b0450986b30b42165c4e884cd015a280430286850b6e0e542058827070a27145c284850c4a058426245598b6e16842cb837d06e6007400f81d9080e271441340ad812202b40c384c581221b0c35e86c1142616841bf837d0d922994086801115e6018c19bc01722a10cce03782f684931afc36185a10b2e006c2e98406815b02440aa80530d8a1c3435f86bd0d86285418886c1142602b44b7818700261b2404d8aba8257061c0b340ad8c0e0a6c126409180a61b1437586bf0d7a1b0c50a853b028e1b0450985a106fe0df403287e3015a180c303896f02561d24012893d02c2277435e86c30b420df41bf80650fc61afc50a853b028e014c36286eb015a180c0958749004e209c0488a010b3a43f2095c6c30d7a024450085a106fa0dfc03287e30b3a165c03d812b049212b2056c6c30d7a014c3628091140216841be837f00ca1f8c3b686eb0d7e2854188853b0d66167434086850b6e02b409583bd04930e344138027144904ae35e86c306fe0de42ce807b01a620c403e896f0b420df403287e313ba28940b08025127902b632886bd0d8616841be837f00ca1f8c35f8a15062214ec0a385970b1e1d24088802701aa209c2058a2f094a12542918bb109f62832048c6bd0d8616841be837f00ca1f8c3b6873b0dd61afc50a83110a76051c3608a130d66165c30284c90d0a16dc0488749090a009c1c1840b104d024636186bd0b3a0dfc1bc807b00fe034c41840538d7a1b0c0a386c114261b7c0298831099e0a8406340538ebe1af436086c314261acc2d0837f06fa02b450384c500a61f8c0328a4501960014487829f14ca2aec323810d0dd9014e35e86c10d86))) (q (q (ReplayFast.packedGroup 6 0x16842cb837d06e6295437f8b4108060f8c2e88b4703b22d1459d86c30d7e16842ce83b3074e270c49585bb13811c3620a8b4a8dff006c54146f38c722d3a376c21500c51b962b286b08dc3250c4b1895887730a2c11b834101710ede1db859b07711b6e19286968daf110c29f85a48beb1aec2fa46438896018a2f9c1ff0be5190630d85470d2904960a781248c1308540ec457980f211aa2a8c3110d051336216876a898716242c68406896f134c2b4843d0b4910c62c3857902610ef618586b703f216fc89a870d02590eb607b8002853f173c1cb412d8d6e14d43058684819301b424b8468818b0a84267858709860312056c05b031a0042048c37306f2165c2ce837f0d7a1afc09683ad0192024400c83bd095a0a7c5018125015a22a21dec6bd0d7e10c441a80cb077910c61d68091003210c4869829f875a024400c829f000510c6064812d0d7e1af41bf859d0b2e0dcc03d84ad08610ef62d0859d01920ef41d686bd0d7e0dfc04880190b3a0de44ea84b7106a434c06944b78d7e1af43608a17099a16841be837f00ca1f9c0a582a122ae1af435f85a106fa0dfc03287e7008210e4104814b12fd02462cb85a10192024420183ad00361afc35e837306d6000c8a688a900de12dc03582f5137e19ac36944b7819204b435f86bd0b3a165c1bc8373095a280c14f80ad810625cc859827281230eb435f86bd06fe165c1be837313d244f40ec893f012200ac05688a8886b16842cb837d06e607642038094853f04b435f86bd0d82285c1bc8373158a0a7c501860912e601c41394431940601fc09288a8853f04b42ce859700e612aa064c12d0d7e1af43608a1700820dfc2d0859d0b2e0de41b9829f0862280c26484b70b4e16a44ea891307760024005843500061f9c41a814b0872015c15086d70eb21b8c064807b010201fc4b988a904e601d409044b7853e12dc8698aba896f1af435f843114061b0450b812d177618244b9829f06f20dcc03d847904e625a45d14431886212dc14f8002896f12dc0338aba896f04b45dd86bf0d7a16742cb837906e601ec25580790c8510c614f812d0d7e1af43608a17008216842ce85970b4e16a44ea891307760e340048435001627a400187e7106a10c40a582a1099e015c36d86d70e521d643a886e3019201ec255845f08c2282c508852d0aa10a7e1d686bf0d7a1b0450b804106fe16842ce859706e6005c00c81231152051c14f85a70b52275448983bb001210d400587e7106a10e415084cf00ae1b5c3ac86e3019201fc03e84b7140625cc1c6816101290a7e35f86bd0b2e0eb41b9837f002e048c454801900020df43208a65168a1bb43708495014a096c58f81d3053d1b861d6801b1722005c57986bf0d7a165c2c78ba30a421b9236cc1ef035919065b383ad0d7e1af41b9836b002e0064320464384e62d9c12089728c830bd45798b45058e26fa14fc1b3127d060614f8180875b19045144059899e10e4104814b0b4e01641d686db0e521cca320c6bd0d7e01043608a17152216a4489818700821af435f86c1142e2a442d389d50b52244c00487e70872002c41a84cf0542052421a84b70192260437044b7825a1afc35e837f0b2e0de41b9807b024a09e4454807d12e510d602086bf0d7a081c104891300121f9a1dac75b06a71d3c36c40c78292031a096c373076a165c1bf81250d7a1afc2d0859d025a0d4c1de87c513a90d4e09686bd0d7e1b0450b80410b4216741a985a7076627521a9c6bf0d7a1b0450b8353099e0a843b688a886a704b42d0859d07660ed435e86bf025a1cec4b988a90c061b0450b80410d66275421a85a7099a0d4c03984b71226081c14f86490ec21d943b187590eaa1bfc2fb81810b6e240c49f81bd14c912de35e86bf106a25cc00280030fce1bb435f86bd003a29948828025127d0d4e35f86bd0b3a165c254871f140504b635e86bf1152051c1da86030d82285c02086b307062f1432189d5086a169c2668abb17461d2439783ad06a60d6c14a829f05421cac398872d131a244c41a877b0e9e1d8c00286f30ece1b543f380b3015e190402c8a0b1202043425b812c8e93010435f86bd0d82279450b46e589f22842321c6bd0d7e22a42d0859d07761afc35e86c1142e190c14f82a11226002c41a4643978a0ed430186bf0d7a1b0450b80410d66190c41a84cf0f3a16a448980090fce082421c86e50c8a1efc4f4838d140601fc3a48ab88f7f051c01391608dcb010421c82090d7e1af43608a17099e051c3b087670ec61d3c36a86e500b20324013807f13d20e34501479d8d7e1af43608a170c8620d4267876d828e180c35986490ece1d3c37280c68c872f140a386030d7e1af43608a1700821acc003800b0fce244c10484390b522e8c3a486430ec218743b1838d0daa27a401380588e931afc35e859d0b1e12e425f8a0a8e5f10d42d384cd0e5d1cee36086bf0472187a38fcabb16f611dc5d146eb894a0e521daca3b076a1afc36085a10b2e42a425284030e3e1afc35e837f0b2e163c1b9836b0042006c1e6801f05ea050409189bf0cda1bac454471f8c3e437c30e471583de013a387c53b0e921bc434240918d861afc04888268de31dd43a786f08e1b251438f45598ab2228c44280dd109d15662ac88ef01b226ca37acaff0bda2bca376ca6515e6043455d46d38da6) (ReplayFast.packedGroup 6 0x2dba101c76d1062023c36186bf0b4216742cb858f04061a742ee89b70ca626b429190cd079211444c885d107662f1c1c18675079d080e36086bd0b42167402089bd0bda169c4ca83b321c62f1c31583a083ff1b4c5b6873b16da2f4450f81df0da61e74396837306d60be404885a10b3a0df41bc817504061a7c3f181ff03ca1c2c38487290eb21d7439183a907660eec04a90e3030e019c5e18b2904de075455f81b5047a246a1d4c1ff0d3e1b0435f86b308be09f431483611376264c33c83a90be5117e4bc85a712e9080e5e886c10d7e1af42ce858f137a080c31c862b179e26ac04a861d08be12fa3cec72d06e60dac17c809117aa1d845ee837306d60be43698b730f3a1f8c2ee819a8fc71b0c36089b50c5208a23cec6c30d821afc35e85a10b3a01044de85ed0b4e2f2c4ca879d0ba11efe36182030bba25da3cec3fb07651db641886c30d7a267c2ee89a48e5b0dcc1b582f917821cb43b0c28d0e9301c411b472d95e60b345b3872d0e7709ec114472d8d7a1b045de8bb90d3a26f4047859d0b1e080c31589ab097e1c7e03980028dff1b0435e86c91221024637080908deb1a742f446e180de025221ac6c10d7a10d22f0c9ed0bba27aa21ac6e1086a18a43138940886b1af436086e1040618ac4ad44258266013a1e7cbd717662f145c342498c5a198204ac08f000502462cb858f06e60dac17c8525012a02445ab8b4115a613f45a58b410d7e1af42d0858f083e10542f089f30caa27c2048c5970b1e14941b9836b05f21afc1248ba115ce0b345c883cf084a02421e7cb9702de1d842bb42498d861afc1e7824903361efc1668af7082a1bd42f342498d861afc1248bcb079f174c0d7819684932f548a385e70bda2f0204ac09516ae2d0456984fd169620c41e3409583be0dcc1b582f90d861afc12480950ba20f6c88b88348493165c2c7852517422b9c5cb82cd106209242f040958b2e163c292837306d60be42d08095079e10d437f8831083e178237fc6c30d7e2f0c3f18925135a16ec4d845e18d7e1af44ce89a50ca6268a21ac6c30f7e06541668af704921bd420a8934879f02545ea8249228e1d2204ac37306fa0762048c6bd0122257432b894c811f023c04a801b049316842c7841e812b023c124871f0dfe1b0c35f86bd06fe16842cb837d06e60dac546801f07960f3c0318a43024629e42e8866903b22a5455282f9012a06ec166886f0ca6249a124c5a10b1e0efc20f411587b60f0a047c71f0dfe1b0c35f86bd011e045400d8a61086a174c5ca81bb049110d638f86ff0d7e1af40d782499316006c5cb801715ce165c1b9837f02461c7c37f86bd0b1e0dac17c85251742092401f876c84932b9c5d082cd0b2e163c2928761049110964a386531295092635e80410492177c4d24115811e1c7c37f86c30d7e1af41bf85a10b2e0df41b9836b03ea2a6c546801f00c6290c09181150ba62a540dd8425086a19a41e680950e5a24c221aca790d7a0dcc1b58aa505f20b3448a89290bc2248a212c6c30d7a014c48b85e10bba24d208ac01f14f20dfc899859706e6048c38f86c30d7e1af41be836b03b217441e68669154a0be42ac869d1545023e35f86bd0f3a1094047866909ca0f1436186bf0ba642b453683e71785023e2cb837306fe005c09186c30d7e174c2d083bf080e1c7c37f858f06d60be4292808f104e20843f1873b022a178401a803f08691cee36186bf0ba616841df8597080e209c39d87489043209c36189df132e275c2ed87be811f0efc2cb858f0a4a0dcc1bf81230d861af4436808f059a13f44ce89ad10fa26cc49285db005629b221ac3bf0b2e0dcc1bf8123086a168420386bf0b1e0dac17c8525114a22a447e88210ca619644cc48218d861afc4ef888913c220843e948fd9242196449748a9877e165c2c785250b42101c5398b0f179642bc0dd892101ba22f2452c3bf0b2e163c292837306fe048c36186bf10da065c04782cd09fa26b443e89b110421f2a047c08f15ed21be4928655127521b653983e7179510963ce83bf08491e760d7871f0dfe1b0c35f86bd06fa0dcc0ec85d107b61e744c5871f035e1bfc3988597002e0dcc38f836b05f20dfc09186c30d7e0df40ec85d107b620d61df85970b1e14941e283c30fc6045608a88318bc2177c02041158d8609242ed894910da196408a47e395fe13f45ea47bf95fe0b345ea479d8e662a6a398c1df032d1c7e00c80210e3e1af435f866b034210962d085970d861afc2e984070b1e290c5468a9507ce109454d84150e611c7e01080190e3e2a323b6c5590ec31a745ce471f80321c7c20a8a9a8e3f00842c780190b42109454d80210b2e00742c7852500321c7c552474994e61b0c35f85a10b2e174c2038bcb07ce1cc238fc021003a000436086bd06f20dcc38f84fd09ee2bbc3a48469092a2f145818761012227e433a860715ee25ac86a82788ec31afc32c865313ea268c0d189548e9313f452586bf0b42165c2018adf07c6209c39dc65313b51c7e36186bf0d7a27bc4f889f30bba19544a981a313391bfe36186bf0dfe2d1c2e8871f07f62d045a583db0e6710541e1470d89fa0f1237fc6ff16960df41b985b703b229542d085970b1e2d0420383e70e1a107c398c8270d861afc4ec872d8bb624b42dd89da8e57253c4e485dd138d1c7e59d86c30d7e)) (q (ReplayFast.packedGroup 6 0x9a40bb8183030e115c2368397072a110c1d183bb0b6616d42cf84c109a6138435d85ef0c7e0e0448283270ce2163c1a781450292204a49fc1990b8e0ae42cb493d89f224ee1e28459126b0f6c498c46d072d24be1ed892d922a0e5a493c1af124e24a60bb8166924f0f6c2de8393074616ca491c3db072e0e4c23683a30ea124860c38162923718e430849198972246419b8e2492331cb479d49178266011a48ac46d08ad244e16c823492230f84487c4f90789241616f89049213098c87a490784820892482c2eb0701240e133816a87bb0f0c1e383e507ba13b42c7475f8a9e0c9409245f18ebe25143404159920605642f881bb1a3d17c60ac84b90e5a3b8422d84e709da13945928b270332065c15c832b084a09ec338866f22921a6c3398f730c5e171c2e182bb04fa18f41ee85f10b1d0b4611c862082b319440da90eb0332065c15c81df09721cb4212827b02ea05dc0ac823904420b441188b6a92073e9447fc1b50332065c15c81df0972056c0bb87378e6e05d247ec17702b51cbe0cc815f05721cba454c3230d31229e11e8224914b11e422b487588ee115a437c23f044921b615c8760906b0a348a44831858e1e72413c31503b1208623a84568fc717c40d885c48f8b09743a547bf8ce619b23cec227033208e43bdc1af02d51dbe0dd83e70eb206641e2876d8ce60ae4272866e8ec70f841c5475983760f9c2e347518c7218342dc85ae8e9f12e4396474b85e201d411a474788f21d0625c84568e7f0e841e1873d87460f6c1c9473b87ce0f0a39cc3e1070d1cde13d842485a30cc414882ff05a21c5c211817902b51cd611c815e8e5f08e411a472d89f2116a395c4e50b2d03160a480c48e1f051c38747298d6e2422393c6b90e5d024600f8090877301c41dc45518d6e1542240c6b909011c9615590fe8c931ae432446478d72191a089c147022504460a381108d4b1ad435246a78d6a1a9a322c6b90c8901560a580548bef1aec2fb46818d6e1a02342c6b70d0919fe35b867e8d071adc34146f98e9e1be2391c7590e711c763ac87368e0b1d6438247158ec61cf2389c7630e251c2e3b787408e131dbc39a47078ef61cfa2c3c7510b0d1bfe3a585868dcb1d1c2c343618e4a0d8235fc72306c104be0a2812e8253051409440578296015a098c14502611af635e86e48c831afc32046c18d82443236dc6bf0db51bb60a986ec8c87054c321412d861604b22c0c14b0b011bf635d91668dc3053c89c46d3829a44da361c44322551ac635f90fa8d5f0aac880406582a60192030c15300c1017e0a9805e8243053c090406382a6018a08fc14f023d04760a7811c8247053c09145ff8d8617fa2fec6c30bf917ee36185fa8d5b1aec85540d382a2034a34cc6bf0d311aae35e86b08c9f1b04327464d8d821932325c6c10c9505060a681408d2f1af435746958d7a1ab2349c6bd0d551a4635f86968c671afc34a462b8d7e1a4a2f9c6bf0d21178619091168b4300841ec459d8ec61bf22cbc6730cdd163e1b08587223a1c9a21ac4a5072d10a63bd870703c9109631a845b0d36139433844238e3a0d821e4c3610e521c9a1bfc06f02664512124c2290492116a1bec01708490de627b83c686e710a42c6842286d71dec38342ed80321c52111c0190db107fe27c83c6815318e431940918a320f62047c2ed046d01060da819880771afc35e80410cd213940ff808f000601cc04886bd0d7e010433484e50cd60bcc17782b90b3a165c2c784bf0a4217cc01d827b02e202d403386e1015205a411c836b04462dba1b5c22916ce0dcc1bf859702421b0c56b8aaf16c629645b48333821a12e42f688968153163c04880410d7a1afc33582f30b2e19a4290808f03de1b8443a81a8807702440f78175007602a40c38a40815302440bb808f03de06a40d7815b165d00ee04881ef02ea1af435f80410cd60bcc33484e5011e17cc2c785970a42167425f86c30d820dfc2d0837d086a20c401d90d5030e0eec032804b07920e4c3e280a9139a17743158627139d02a636188270bba270201dc0910d7a1afc020866b05e619a4272808f03de06a42f9858f0b2e14842ce84bf0b420df41bc8191066602a41b583b3001e00ec2f086d30972229c5d1436b86fa0dcc87181dc8667023c04881ef03521af435f80410cd219ac1be83730dc20772020c08f00820ccc0014095847a057a020c09501221b0c36086bf154a2a1c54d8a9115461a7402085ed152a174c86a81af14fe057c11c823f0c3e2a82199c0950122023c1b9836b03de0ccc0d646f389ca116a370c08f0d861afc2e885d30792067402746d38d861af439546c98d3a1982359c4fd078d1a7e27d845a8bc31b0c35e85e112a119e60d981988123024404ac071012918ae36186c1140a18a44c145f397a243645d64577851a030222fc1df033507fe5518a9b08be2a3428b81fe88bf1af435f83cf8cd20ea627290ac81231af435f80910cd219ac1b9836b05ea03ec04a41ffa1b22a3a048c09103fe2d2c5ab86c30d821afc35e85a10b3a0df41b98b530d3a01045a285ed168e17442e983fb16760ecc0e983a7075205844e9861f0de50ea636086bd00821b2437f85ab13a507fe37081fe840701bc09980c083ff0dcc1b582f90ec21b4c0cd879d0da61cb41b9836b05f202440ff82030f7e05c42bb869d0452) (q (ReplayFast.packedGroup 6 0x17b449385b10f7e1a8c2e083c3078a1ae431f863d032a14bc20b84110b1e05140a380df15d1248e4da873287cb1f140008983064e056432890eb0332065c0f181e1129e0f6c1f383e5072e0e4c23683a300de26d46b285ed12c6248c2d785c302ee18fc182868102d21ddc11c90df0792051c0468ab6936b0f6c1c983a3072e11b449e845708b20f044eb80711e051f164c1832702b2000c4da81af037605ac0b381770f8a274449e8d651a7e17b42d8825d0c7235aa4e8ccfd13be09742f685b10c72342a3e2c0d5002e277c66685ed0b621f1431c8cda936b05640018983064e065c4a783e713a227bc49e8d651a7e248c4da825d1ad527be67e89df136a248c12e8d0a93070c9c0ac898313db06bc0b58239044e06543f1498382b20c9c3288983032e253c1ed839307460e5c23683e503c2066416182bb21d620c43a08f2d15d217b449185af0b8618fc34089eb928a44924c1c98322a1279613d896a93af17b42d786270bc5260e19389d702b220c40dd898313bf335400b8d0493af0c9c0ac8831032e253c1ed83e7072e11b44e887411a0527461938197129e0f9c00b89b719a5260e0d7892702d61efc11c8195044d24fe1f0898a8cc711b4276c4e508d10dae0dd8198864f056419389eb0b6e24fc0cc81af02d6059c11c89d113060f1427289d700f22464276866308d60dac17289a293af061c63e498387c2260c49385bf09da26fc83d49d182b21e7449fc159064e27ac2db82b913a2198c4c183c509ca277c49f904f035e275c0b5498387c22792331c07909da264411b89c704f6267c34d8663130618d24f2c3db203a248c1cb8493209d274615c8159064e27ac3b785b7043e27941e284e50cde24fc0d7816b02ce0aac4eb89d093cb0f844f28d5293d71dbc6b949e988da119a4f2c3db07ce248c1cb84931b0527860d7816b04720f6c2df839708da184a4efc6390ce219bc34d86730c5e1834257846d08c5277628d807708d5276e0d7892886d719a41b5846893b31dec0cc49d793822602276c07909d9275610981d893a30c7c4ca875304e5273e15682a3028202e24e6c31b04160e024e4c673137d271e338866b0a8226524e2caef15d60e024e1c6390b69270630d866e937f18e430749bd8c02086c1c98445225126ee25f80ba93730f9c1f08d3a9233095448944ed84ba26d2273d11b0c91115606580a2881f250c6434327864e103c7988d690376066415c82c70ec240da207c327066e386a193c40f064e12e43968f3b0e723c5a193c40f0972056448c8455078a139427684e7064d103e2db840e936f0f6c1cb877988da1d02353c7790d4d26d60b58235035e25f24ccc25d04651806300821b042e059a4b7c26302d100be0dd802e8e4f0f6c1cb41e58c6e18720acc1e50e660564393896e8fc710542f3c3c30b7a179a0acc1e50e66056403983e703ca1c9c68d841502b207941e384e508d2124c24685b70bda178c34d89990fc5269603c823682b31c9c0f281590ea310541e183e71a311c9e3a8807303ca1d440da8197129e0f840cc82b90b6e10541e384e508d211ac338866f095e1a6c2b586ab0a8e25442f1862f0c6a0d8c14a86990c061c9a4bbc73513211f8e234846b0cde19c424684930d3215ac4bb475183ca06d40cb894f07ce066415c8159082a0f1c272866f0ce6170c2f68d6483cb07943b78d1e86d7151c34c430b88da11a20f2c1b506d619441858199032e43ac195875120e22e040f24751836a066415c87e307b60e5c1c9849307461d4489f815f047208f44c8904e8ea3124c24a87511d8d268e2b586aa933f19bc33583490d79267633889998cd20c6434c4995863e1a624c9c2a90c99264603c823486d705641b58f9a8e730e9c39c436ba1362ea45d581b50332065c19581e582be056c14b82ff02f2108c1b581e4931b0b1c85c498b878a1394234898988da0e2a3a9c06d092211a2185c3e1078a171c2e283870716057c0ad852b0616182c3a94983895e11aa4c0c07308d125fe28385110b4907ee039846a83cb056c0fd81e492f319bc34c897786c61aaa4bac5470cdd1d4623684950ea125ce24983968ea31d4475c4959882a250a0acc9590e6605624acc8ff12b225be1f083e71a2925ae11c822492b305643998159097225624b1c5ed0b65258678c84791c8d1efe2f685e5078a066c2e0869b09ca0ae43df495b8542163a351c1e30d4617924acc3db08ae11b41c78955874625424a9c3a30741254620a83a0929f0f0c2ef85c48fc706d43f146f98df20d823bed11b0ef91c6e37c871a92931cec66447238e461bfa4a1c3e107851d4e3568681128a1d4a4a0c0cb0025204e1d1846d07291f8e49f84e507891cfe0da815e864f0c9c39f86390c5e1a6c334893f0ce606bc307823902d51cfe365907a864f1f8c484803b127e06bc0dd81b9133605ac0b382690306115c39f8a6b0702241419386710cde1a6c339862f0b821ae431e863f0bde163a39fcabd08ee2e0222ac3e707c2354a207c93d081e12e439f8455078a139449f81bb1a1111561ed83c1072e11b422a440f82b2246425c892f078a0f0c3f184e509da139c409893f035e06e40b58167047205dc0b8914912821ae431c863d0c7e2f34827840f0b1e0b0c11349418c5e16d434d83a30cd20e4c18f86b090271f8c484803b127e06bc0dc816b02ce) (ReplayFast.packedGroup 6 0xe5289ac20b03b9396e72d8e6708ee3e0a72dc47508f2396a899c07505ae08d2898c147029605143c98007107d44be0a3814b005944ae156809b22431374069511f8a86048a30cc2af0c32193288ec21500c9444624c849f070144361fd83d6a2030c8c10581d2a1ff0f5c21d83d8a1fb1a1c337443f887e17fa573c5d515ce175a87dc495072d43d604690ef81b6089a876c5730d2d43ae0f881e905f9438e30e82af0c45437e11a82a3046d435e11e90d582be089c0d782b903552c3e19e816b161e05a255dc43b139a11ac55d8468a19b11dc22c50c3951e158c1eb50b58d0e19bc335834d0d791c6e19682d30e3604ba857c2b9044d42ae12e8168a153054c0a8800ca13708f4113507b8cea171a374c111025e10b43745071974e2e3a832c3110d01413e0238a26807b110401e4bdd802e04cc1bf806f17b703fc5ebc54302492f56006801308961bb20edc071018202e426b84bf04660c4c4d241d783ae0dbc0ed4bd1854605a25e7c013001a134c22583808beb082421c85f493cf0a8426780c713ce015a5e6c4d3097d19161508644979701e45e58237178f0d040a084bd178d2f2e03c8347016e05045e3c56708d52f1627d8458978707440e782fc93470d244d14bc1863e190237dc9450df52ef65b185ff089a004214fc29f0c492eee50182ad02d1280e006864314052ee61a7857302812ece2208064976306141568164975b1a443114bab835606b40e481c503da0bf25d4cdf1082a37a201ec20f007a018a5d1c2110ba5199e2b286670d2d2e8626f84db07292e761a2833d14152d061a68b4096e700845b4816b02ce06ac1898b72972f00845c38408972b15841c084d309a20e525c8c4b70ad20e542688380970f0e5c1eb839309b2158c29e843d07012ca62b08b28970b111c0324b8187c60e1a5bfc1cb0bad1a6e2b6869a96f727bc3404b7989ee11625b7c1ab0352059c0b58b6906262dba5b9ca1103522dbe19f820d05f92db62a6812496d715240924b6982d60aac0b34b67831e05a25b1c4490bfd2d5e0c38b4e96a715141c04b4f82ce0c6c0b44b4b83920dbc5a3c16b063e2b4a204c02107a91016204859508092d1600280d28e271c4c5c74b418ade1aaa59dc18b02e92cde1d38388965f145c2354b2d835a0c540d44b2989a61b5a593c4030ba907360e682dd03552c7e29f8402961f0a945874b13835a06a4587c213062a0bf2585c47f07112c0e0ba8aff867a06b257bc1c503512bce0a9815115e528ee0a6815114752bce0c3800c95df054c0a68aeb83de011a253c4a7133612a2573c31f0b9219041cb4adf8ba6175418f854b0c652b5e21f82110bfd2b4e2eb8ac98ba62b1622285fe957f01b424a8397072a119c23483b10ac21b5a55ec4490bf52aee2688ab98ad20e0255ac51707ad2abe12e8230954b0194030820f145d2a8e00d83d6954313543274703856619320e1c53b128a43bc381868302260b340e14a9b8ad60d2434b4a95835a06a418a8a91842a0772547c3fb07a9216e19185cf0d211eee27182b501a51e5e3cb802700561eea3cbc85b00521e5a546c4d309c202f2543c56d0da52a0e271864c94ff145c1eb800108d1273629f854508d100ee01d89cc92ff00ec4bf49058076241236bc03b0dad12de01d84b694f300ec890472580761c922d2c03b225d0e0601d85a485fb00ec1c042fb85920b34722427785f60d8c17e427584ee0db413a4a7389720e82537c5ff0bf60844536c1c7035129ae272840d07b129a61ed8a65881a0f5251fca3f11f1253606c888292970b240cd494792962534329894694c30b2411349db8b66276c2e24a5988f21162117c22f21f1295644488f101ae265a527c27302d5292e41c88c501b622e2522c2f30355160608985810a3e1bba3b2c7570ec9290e0cc85bf0cbd29060da815a947f26c406b88a093f701b44fd4a3b851a02e2517c019035128a627c8458944b11d41c44a1f8b56056a50ac01b009d15de03885769427007c28c83d691df194c4774a11804206aa505c0210359281625783a08c4f189c1d04a03830e004a500c69d0c5d27e6123815c93ef06cc89f49f584f608e411949f3835e057a4f8c6390c5d1ca61f183c285370a6c39449ef928a1b924f6c4f708b5277e00e82f3035903f607e800293a306cc0ad49b5859208a24c1c2a90c9d253e1078062924f018c03082190025248e08f8123063a028a3e2c5490f7f0c5c09146a38642076234dc34b028118fe00582b101a518f62f685c48b63146c03b8468884b18e42d8440f809e01241d5c20f00c906c619389590c7a0c9c0d883ab02b2419478885ed216a077c20a840f030e05d414683dd9062405a1d5c1b10c7a0c9c0ac83ab07ba1ccc1f084150bce077c1e384f91dfa0a3461b818702e90f7619381970332253c15c83e1082a0f1c27c87611df90eae193815913da0c9c0cb819921d6078c0f0894f05720aec16383e11e262b6425c841512a210941d5827d07b918f60d8863f0c7a0c9c0ac8733082a16f41f081af078e178c272869b007605ac0b386710556060c1788b5b120918fe19381b102b227b431ec327032e06644a782b907c210541e384e50ce21a6c2f185ed066e37f220bc167035e0662208c28f02e90f9605c81b989ae034a0d8c32702b2260c3e283e5035e06c40dd81b902ce05dc03789231aca))))) (q (q (q (ReplayFast.packedGroup 6 0xdec1b4864100fa2b543b48235138a000403584f7154e2b8c1eb910d0b9e2b6c25484770f7901f60a9814d029e054416487a70f0e1e543e787c10aae14c419d807d06121ba2320c3710b3205340a78103161a054c2dd81bf0c661c6c0c9837b02a219043e18ad505921ee43c387950f9201fc553826d03a51f0e11c83710b3205340a78103161a054c2dd81bf0c661c6c12e815f159916ee0a6814f02062c340a983710b3205443cd878f0f961f84164865515aa1f7c31987c30c82097c2dd87d88f8705440a9878f029e1e6c0a681030f8608d403e806b154d1c6e0a6814f02061c6c56681b314911da603c89910c8211a238dc3710b3205340a78103161a054c0df8633035e292438d87690056014c32c87948ed31f1c32c87d68e3705340a7810303021abc57183fb029a053c0818adb13362a9c0a981bf0b3e16640a8871b094e186c4c88ad505921e1c3ca807d0f811c6e0a6814f02060ddc0a9837106f60da44c089c508ee1f2432c87da8d5f05340a7810306ee0dc42d1859906f60da41df84f7080627142498980837f06fc32b86530f9d06fe3e686590fcd06060c0814d029e040c0df913715c60a6400d8a7485330f6c1eb41bf829a053c081818115ea06fc56882990376292214cc5a30b320a64203814d029e040c0c081bf15a229d40cb85978036054c0a685968be314bc32b8502853306040a6814f020606fc568829915c62a8c53a429987860a640cb41bf912a1da40a6814f02060604357913906e2166452487d3004a222443c81bf0ca2195c348888a837f17c43b4814d029e040c0c086af227229243e980251112155c43c8af5037e064c38d47d3829a053c081818115ea1da40a98a49037e1abc89c81930be21f1c3e985570e36054c1b885990ca2195c34887d4912b05340a7810303022bd43579139112a2c3433786730b8d22560a6814f02060604357913915ea171c3288769029a053c08181810d5e44e42c883690d2e247c3298655132d21ce2c883690d2d214e23688478472188a3b4c6af0b46166420346e389ee0f12357c5a1229a282a2f8c2cf0ce206040a6814f020616441b48b0d0be219ee34b86178c2e195c32a88fa8c2f23bc47345f1829a053c0818181161a16641b886910b220da447c88ed0cb21a5c480429983be054c0a6840d053116ee03f8aa68b2f077c0234299809a29d20c0c59106d21aac0a781810b2e03740a680db22a621248a386710531165e0a9814d0b460dec2cb87a70be2168c1bd91290302457c8b28881099e050c0a6814f0b2e20f429885bb059e15642aa85870542054c3d3916106c31b9c44683608b7705342cb85a306f61aec2dd45f1887216ee89488e88b2f0dc42cc82cf0cf6053c0c080d922a621fc16791470cda0a665e48bd30bda2efa0eac43913cd06060c085a306f607548ad42058be219220eac18122ca26bc0a987cb041210e40a8882302a6279c3e54181829a455414c80d70302133c2cb4181829a0a6406b81530f6645541bb837103aa22d4102829d22a623d421c916511ee16a42dd8a2100aa01ec03e86d511b6446c2ce86490302180c0aa82788b770a74102814d029e0dc41bd8025021a292c8b481dd0dc6055485d818083ab053414c80d722aa07541508597a2ca23da0eac14d029e0754265c32f065b1564167c59106d21aaa0eac29901ae054c0a687b30b460dec0ea8209225223d20eac29901ae0cb40a68303228e167c0a183c90eee132c46d81d511ee1c0c301861722ae1a0447c41d58532035c0a684cb11b645540a1832d06062e3c5d3915311ea108c38b83c90eee0dc42cc81d50d32186c16788f28997050c14c80d7065a0c0c5c78ba722aa01f48b442cf80fe45a20eac2990606035c8a3814d029e0dc41bd915711f2154434086070b76180c46d8a4b0d5e058410f81d503260b3a1b0d169021a0152196c14d0d76454c47a4299a2aa054c0a68143029e0dc42cc8151108e1e6c196859711421a641b086170c2a21cc053889505fe0a6404084cb1436454c44e820920e245a21b0c59906e2053c2cb88a10d320534423832d22aa168c1bd889f225222741b0830105fe0af443088730ed2214c2d48b6504ba07723b4c37106f645aa1b0c14f02a61e6c21c820905421ae40a1836106a6053c0a980570f3519ee33886908b2f05340a78847065a45541829165113e0a8426785970d6e053c0a9879b029a211c8a385910286168c1bd836917921a5c2ac855d0cf644a444e82090bda1a9a33dc14d029e211c2ae86b702a61e6c0a19153113a082421c83c90b1e1da433d8648a2cb167c1bb864ea2c719bc34b51478b220da43288697228d45860a9814d0f4e08244744881829a053c47580d9110125360a6814f1299457e0a6814f02a21fcc06c8808a2bb227c06b88f6a2af035c29d88f8a2ab05340a78151102a035c3fd51478b320dc4328869102a605340a785a306f615648a3913d0f964554104915aa2ab053c43e859906e2194434889b10a760c440a688e70aba0cec35a85a306f6455c8aa915ba25226b28aac14302a2208c0a987cb0b3e0ddc21c858f099e45528abc1511046167c1bb82a122ab193c4d751538b460dec894514d8b4616440f784268df30a4c37c8130a28f05340a786590caa28fa89ec14d029e194c4a6c94d11d944e6571913794920f9c57a495592aa) (ReplayFast.packedGroup 6 0x457c26782a1021e180c87e81c301b214c43d388730ab215540ea8437022606fc3a6835704021dd43428a4b0b9625320eac027029a053c0148181021e43f40e180d910e615642aa81530f4e14c430180d722be133c35c85b70286075421983f30e9a0f043b386270c8907560138029038603640a688df0b3e168c47081d507060eca0dfc14d02a61e9c0a188e922c206fa0eac14d029e00a40c0810f21fa009c0e180d910e615640a987a70a62180c06b915f0542133c1bb837106f60da40ea88e5071a2e2c89e85cf1496009452e41d580fe45a424291150dbd070e0a6814f0052060408790fd10e61564013883d0aae054c3ca860301ae457c15084cf0d7216dc0a181d5059e21fc0e18357040221642e685cb10f2165c4a641c3829e050c0a98795029a20f42ab82cf10fe0cec1608433038613bc43c42cf841210e416041d5829a053c41e80290302043c87e88730ab20cec01381530f2a457c06b86b9028614bc296852b059e253443c887b10fe173c30d820910b221c418381d4821f060401480270606043c06c814f0a5a21e4295887b09d221fc06b915f0b6e054c0a787950872082415084cf0b3e166402b86d506a62e9c3ad91690dfa01ec2d384ad071a21da181c153029e009c014810f01b21e54274887f087208242ab80d722be133c35c814305810b3e0a7852f0a5a25342e488788583161c44680568387054c0a787950b6e050c2be843310f217342e48867129a0f243bb8682821f168c1bd810f004e05340a7883d0a62054c3d380d70052457c15086b9030216dc0a182cf0ab20b040e18433087210bc47088e911c617342e48ad714962534465830d0d060ce44f541c38052009c0a6814f0ab20b042aa883d0a62035c8af84cf0d7206042db814306e216643a687750aa2070c4a642c186e2166432886332279044e21b8112837f10e4089c3610b0d043e2ff916081af009c01480d701b2053406d916511d5035e013802922ca05340a7888101ba212a013c59f06ee009c3278112804f009c087814f06b605443fd84cf018e009c087855d037e053c0a9879b040221840c0802910fa082416085cd111214e41ab85b70dbe251406b868283ab133c1508720821f18d40a78153004e1e6c087815113ce1fea06bc6510b220da40a6814f005206fc01380d710f9043e0a7802710fa054c3cd802906f610e421782c1087e224206bc6550d2e1562013c02903aa0c0c013810f029a053c265402782a6053401481d501ae1ecc0c086bb0d6e0b0447c85c911e2009c50c430382a6053401481d501ae1ecc0c08591029e0da4100820914960b042e5916302a6053401481d501ae1ecc10482c10302053c1008a4b0b9a23c401385cb037e19b430b8a70821f00a40ea91550c8200a40ea91550c9a043a0e1c6710c65043e0a181d5060644940e183c90eee1afc28f8153029a00a406b87b3030216dc2c8814f06d2043c02a8575004a009c5258a550b9e06fc34186510cf5070e0a9814d0052075406b87b3060606042db814f086610e452a82c10b9217340df8a4b004a070a087c6bf0b1e147c087805483ab054441191650226054c3e584e9135a08240ea46538a761a12326c2a10c6919062678635a2ca044a2cbc685086627ba2c0c20908721b122aec14f02a61e6c43e80290302080410488610b960b02277c5c922790fce21980270dca1c241f942c1829a053c44e80d711e9044e0148113135d06fe014814d029e28fa097c1cb034d044e0a6814f22b901f60d9815e805300a41678670805305340a7810314ea05340a781030052088c5684029822605340a78103161a16441b8859906d21a5c014863300fa04bc4a38659037d04be2c88153029a168c53a812f009906fe4a3865712c9044e0a6814f02062c341b8859910e600a4319845f022605340a781031602167c1bb8b070c9a0b0432b81bf141d0b060a6814f02062c1c50b81bf8c722bc2014c1bf029a053c0818b0d00fa077c014407d82a605340a7810314ea0134160807d12b90b062c885a3025f165c20f407d829a053c0818112805305340a78103161a01f430181bf00520b0416284e909de04bc2ba855d114628342c08025032d13be0a6814f02062c3408988fa825f04bc274c5a306f617fa097c14d029e040c50e814302a204bc4178a0d04121be40b98986825f05340a78103161a044e57d869d160d00a60a688e71366157419d8029135a082421c812f0dee147c02b4029829e21f40c085b7005224942e585cd1362265c29d8311004e044a014c14f10fa06042db814d020600a418680250b9226c429d81138d0a1bc408941bf829a053c08181bf15aa2c3403e8635058a0b0432c85bb143a167c2c8837702860dc42d1837b06d205444e284e909de2c1c32785ff097e12e45038a09105a082421c84cf12b518d60a6814f0206167c2c8837706e20dec1b485bb138a2c1c57d84bf0d3a12e44d545bb851a2692253c69d0c6906fe0a6814f02062c340df8309859206620dfc14d029e040c58682c900fa29240a6814f020600a40d781810366009456688850ca6220c3578ae3037e260430d816a8053053c5248029004a21e20dfc1af06d20dc41bb837b138a167c0a7859907f6292456d81b3004a2b344cd84a7154e11dc43d407d86e216640a6814f02062c340a985bb037e1c6c0c0859f06ee)) (q (ReplayFast.packedGroup 6 0x1ae41134a1b8002435a44ec07114351f0e3e1806b1139422e16686c89cdb01c40338e6ca0e311d414c506580ce368a6cfc0671b3d3b0e0338e7e9d77019c7654eb780de019c72b4eaf80e2019c74747c180e21f02753c0671d4d3aae0338ebc9d53019c6d04ea380ce3aaa73dc06f00e23c2a3e3c0710f8d39d603780671ca939460338e6895df13945774e4f8392240a5e9c067184d2f260338d98977f16542c684430a460f4a5ddd0db0c452e9e037806718312e3e0378eec93b717b44ed4b8b80de3b4a5c3c06f1de92d9603780711e192c3603880671d21287e0388a1e944301c45104b0780ce39aa0eac62103aa187a581c66916030d0c3554afb84d205aa0f2c67303c92bde311861d15eb0abc55048478ce6211a3f0c0710fc12bc6123891a8fab01c43ea4aef87b60802575c06f00e63cc2571c0671ced2b6e0398fec95a301cc7f8471b87de06f438d4acd80ce367255dc31304e52ae655c807700f236a255ccdaf00ea37aa557c31702392a9e0dd8d22954b11fc7394a958a3a0f5a30ccb410a3a1862543c45103612a0e1ed8ccd037a1712379c3db0de60f5a14cc001053129d61ed863c94e319cc3124a5d87de18f252ac3ef149706f431e4a4980e2019c74048f580e623d2478c07311e11f8603387e0948b17f455e8a3f843a086c0084a3b80e64092510c0671d05287e0378efe943b01c40378efc91d701cc4754a1b80de3ba2479c07311e528660378f02942f285c03b80791dfd285e81280751e3d283e039806f1db528360398f7a941301bc76b4a0780de3b6247bc07311ed280e03980671d292596039896493df019c73849e780ce3a8a4e2c06700de390a4d9c0671cdd26c60378f18935701cc7e8499780e63c424c9c0671d25261e039908a92cb019c757495f80e601bc796495d828e0524042439b87360e1a4adc0671d51253627c83c7128f0e7c39648f980ce23e24a2c06700e6397a492c06700e63ac248fc0671cc523be03988ee920301cc7cc48e980e623a247dc0671cb923e60378e4891ef019c73948f580e23db2479c06700e23a12478c071206923be0378f2e91d701bc0388f0091d3019c0378e4a91cf01cc0388d3e91c70e8c00948dd837642c246dc54d023d232e0378f04914301bc784489f837a44fa44ec0711d0d22561f7838a91230c840d5487985961be23aec00d0c86004a380c47710f11b9e23b84751d751ab6373877682ff1ab40bf87010eb922361d3875a91170fbc3654889847e08f473d488388ea2cda440c06f1dd521ee0378e4690f311d473d487780e23f12439c47f184921c628e83d890cf08f40ae45b58c6e16d2430c0db0119216e0da84c490b33f7478e82c7204521261638040907f08f439f482f80ce39d2416c0671d751f9e0338e608fc301bc72247df858e06623edc06700de39023ecc0671ccd1f5e033806f1ca51f560378ed48fa701bc76e47cf80de019c72747cd80ce01bc72647c980ce01bc72847c780de3c1a3e1c0671d0d1f060338e8a8f7b019c75b47b980ce3b0a3cdc3a718a51e560378ee08eeb0b2c85c476980ce30a23b3c06718591c6e38d838681170904045475b88ee0e223a6c2ef03551c8610782fc8e37287c2e247118b8a177c0cb470f874e056c36585bd0b651c2626884a88e070e9c60644ad89a212b237ec17702b91be633a865e8def1af433546e981e61ba2378c27b0449161e19e82fc8b0316042c346e9862e048236fc665063218ca36ec2c7217d1b6e16382268dab0f6487f8ab88d8b105435946af8d5e367c11e8df28d7f0b1c0cd46bb8a8217ca35cc1af05722842357c23f048e364234bc15d071216b4308467b851a06fa333c0790465193629e854507ad191626d864a8c8312ec233463f874e270a31ac517156a189e55d83d88c330bcc338461789ee257a2e6c2c90081172611f85968b4f019c6c645978596089a2c3cd9708fe38722c0c47508ee367a14cc4590716139414c457d830e280a2bac187177515760108a948ab32e1c1ea40c58d7203122a8c3110e1d14ee1528bd08a730fec861453183da2c0a297d11d154914ae0f38af68a5314ec832452780322bba277c071147513a60dd8196899f006457544cb8a761542219c32116d910be26d861887e70d3c876436189be1c0a1adc2b515050d5e26a899286a70074522432f80f2119a196c3430ccd0c1e2a5885a8607138431f42cf8a9e1b6a160c25d155e0ae44ec42a18882018a100c02107ad075619185470d21070e11b831304f106fe0388232830314a42c48526822700040658a3d150e02e2087c5410c650376156809b04e5036610d843e81af389420a8e0a818f031c14087110db900a61fa8393087a0f52013c029029e053419680d70052009c06c80db029a05440a780dd0fd20a8426781530f261ae40c085b7028619642aa832f021e213429783050d061dd43bb874d079210cc21c8201108221242e68a4a821f0364197802701ae00a406d814d02a2053c06e87e90542054c3c986b9030216dc2cf81430b46043c296852b1082210c2e485cf1092292c18085810b4e237441f410f830200a401380d901b60374087855501ae05340a8814f0fd20a8426786b90286161c373814d02a2053c06387e8821f053c0a9814d0f2610cc21c88410b92212206cc0d70d72009c01481810b6e054c0a68143029e) (q (ReplayFast.packedGroup 6 0x244618a82f491971a1c334488d8396266a43ac3db081a0f42429cf5904da39c2417c0190355169e03888ca805b169c23b87410b4e00b4446915a8b4f00b42d388f91cea12e43e187c88fb312e43e1c41508ae25441c283c28f7b0c7c13947b98e8239ea3b4c07114311d9e0ef81748b4f430c0168e750b4e1f32356c0711ed500b635690c3005a1f0c01685a71d5d1bce0388f548d5b1bcc23b8741005a1ab487646f3805a253451046ad89f2433231bc6870ba514ae1318b66805b01440164473897221d214cc2b9044500b614c852b0d5a2534295847309720a6401689ef11f6212475289e710421b2c89b895a8a5711cc14c86370de624448c5852a8de700044f3874108ea256c4848ec3164e1bcc752463788e612e414c872d11f612e4410845712b611b485d82390c42279c7538637074e18bc2d785db14e51ab64a691568a572c9c76044738532253475142998a5611cc14c8831105e169e1d3800114d114ae2d3829988e60a6472888311cf911ce00084730a561ab44848ec317a61bce36583ef00ce2f82356c7bd0b4f12e414c80010d5a1f9a295c7bd09720a6429588210002367c3b381ef030e3b0c5e881748a5720843ec447388e60a6448f80010a56242476187688a571ef423984b910421ee2239c02d0f7a0a6400084730d0e42d417485a7039614ac56945a7805a1a1c25c80010b4e149c0f7917d122a1bca239c7bd09720a6410f882108e51ef614c87bd1d8a214c1f786cb1d551ef62db87bc90a7019c67a47bd9ca2019c56344738fb2019c5274299800211cc429829910923aa441742998532214c0008ea90f79214e23982991cfa21247624473800211cc4168ea9179120b6000870f83de088c0d482b9035e1b6a379c6231d7e1c948a946db845209ec8c8815a8d5b1bcc3654473853211cc8b98ec510a63aac38790bb0ce617b48384473960e3b3214cc02d0ca216dc5618bbb09720a64301868708ae11b4239846f0c463afc30e823904fa0abc36d882f0c9e2a8436083a709c6272c412867f0d5a45a214ccbbb00020a6423a882d1d530e9c534c6cb14d229ca5ddcac3005a39f416390bf1d9a1a1c5dd89e29587055410f802d0002073456186871d5211b4311861d055e09bc327859f1d6d3aa63a08ea895872c1c0168001039a019c5618d9f0ece07bc11181a905d2071c17e90e3850e2cea754c02d000207345838ecd0d0e42d41748ea91d56149c8be83a7038e0bf41c4846d21c5454e13d8174977711b45dd513787b6185c3ef507182ae170a761cb5715e6061c09581c51d8541960e583529da308e437e41e58bda07942d74ebf92d6188a75bc001216a073434382e90c46099417e8cf783ce29b230bc1af04931a1c2eb402d805a092475b8477166e185a3edc71705a5185e0378f40849300b430b824908ee1f6c5bc8a1e93b3051c0a480868c2f1f6c30b82c9049200b45388227047208f44ec8a0694e311dc5bc46178fb6092423b802d14e233dc1248477005a01c40378ebf0c2e22546804ebf96f2281c8a9916294e31f6c1248477005a29c467bcb79171d29c650d82488fb7430c124c7db005a1f8416480011cea092427284f711f20f5c1ed86cb0f991f6e016800119ee29c44e287db1d7e2e9c579818716ae14ac4848ec38a620bf275fc02d0fae41c489b4cf7805a1f82538c02d138a33dc3e490bb047239d425c84a70d3a280422b82210cba18dc2368a7099ef1f5c583c23f217500b68cc802d161a014623b89e2805b01440169199129a20c458390c31f29014601682c723321f7c0cd822702ae08f475d8ebf1da20e9c53985df0b6500b68cc802d1d8611dc67b8f6718e2061c0b4823900a133de23b919900e23f3411e8051a18a34e2016d19901aa01c4000894d20ca07bc111918d165a06a417b834119ee06bc29882ed008e0144220852f005a061c0868b06a0cb38548619064a31b00048c64cf799ee430c6b14cf780ce33da8ccd19909f6433434f84b91d5d46668cb919909f6438427d82cb04923b328cbc2cb09f6465a8ccc4771789465e22c919588da211e4238226a32709ec8c8c17702e9211e423865ea31f0f8c1e2518d844607bc59681a905ee06bc47ec8fd0a61454e0008b6f0396454a4f1c9e308ad462e20a81fe8c3318644ef51898d0e17428c3c69d0cb546162b58692a3071a1c8c0d0fd0cd62b4c8bfc3670d7945f60d481e915a54476343911ca2f711b4862517989ca43728bbc47f123545d60378ef89d7f019c75f434f869e1aaa768c0671da145ce0338ec8a2e31a1c581856f0cd142d600090b503594476311861f0c9a4472429c29910a642ea766c0671d992c0e3438b0321f945b63438622958f3b145638b6ea2d7393c87b82fca2cf0b2c8b2c4fb0d91458e0378f22a2c301bc7794e7d80ce39f2760c0671d813b160338ec4964f00045b78b270b4629ba8afc06f1e89457615c90fca2b701bc79f4ea580ce3a928abc8f9106227ba593c38316de072c59351558a42009a8a9c36906e20bdc0d54b278b32168c5934a4f96de072c1b88377149d453611f86b8a28f0b2c804513d847216d62da8620a27308f42cb4b6f8002072c5b7513791f21f5c27b90e0a253072c0b5512595be05aa88ec4db0951446e038903aa22b01c482850ed80e240ba0f2c1e50b81430e23b8298a177000486a46b982be) (ReplayFast.packedGroup 6 0x52440d81470fd2052c3c080e1035e16fc0d4803d08122e4c53383e316fa0e5c07587c4840b236c1aa814b06ae05140a48781028603840a387e9108206b410788090b0615fc1ae83590356181c15482a3054a206440086950ca21c6440d883d040a16a45de881686ab052c1ab814502921e040a180e1028e1fa442088090b0a160c1af835d103a236c2db81ab0c0e0c8415482a3054a2064403880106aa2a242a785cb0c66205c30185a90bee1d943244a89828a052415482a3103620f432a861f17b10d560a48147028a1fa419085b7101215fc1ac83550ca21c6440d866d0902447c3b580d50fb51c660a48147028a1fa419085b70b0a0d7c1ac83550a9e172c091881701aa16a42fb871905a5236e0a4814506ae050c07081470fd2052c3c088410356181c1908a9110870a8c5b34841868a2bfa1abc0e101960d5a41cc00104691fee10a820f0351181e0d681ab041e0c8417e4357815e02cc0a381450c0e02ac1ab8845073a44c2226c44d1d7d0d5e001854906ad1b5e1c2845316ed181e0a3814b028a1b5c30387af1086001c528801d003220ec3fd46078dae20e400e914b0c0e20da41cc6d7107220dc05580b308cd20ee059811f0a8602ac2324839872a0e5c1d188db22611fee0a3814b028a1fec2ca811f0f26210c2238391106d1fee3fd8395106f20dc5bb8ab708fe2eba41bc837156211e45c1483788ea11dc56047fb828e052c0a287af1086018c1b7811c8daf181c36b87fb107229440a3814510862104898838502961e4c1b780010042006441b8b7514b6018c18d831f07ce11342ec8b7c90731fec18e83250c451fee36b860701561fec41b81250a9e188a41bc147029605143c991311086210441d8005070a000c0b4883715622c6411e815716b220e40d0823494a302ac00147fb81561b5c30382390ff608ac5288149028e0514898884310820e140428ab08ff7050c05586d70c0e0a9c0a3814504de1fec2c38a512262210c420897b070a2a22528c11d17ae007408447fb838a06360c681668daf181c055855b080a1b5c22384030a9625ec3768ebf0ba51b5e0a3814b028a1e4c001854d06ad181e1ca8397074644c42a680ab00060d5e00e811e81c3052c0a280e1168629442368acf06ae032c05980af155611dc59c8395072e0e8c00391310f62153400184530f6603c408f435781c22d0c3038a5108da2b3c13d86d7014608e412f83568daf03845a18a5108da2b3c0a4814702862aac23b8b39072a0e5c1d783b116a202dc5aa87f908a61fec2b386d696ab050c2a68381026e248a5a8c149028e052c0a287e90f0215342198009234a059c4018801100e055c5884acf8292051c0a28067005a01bc05a80ab16721fa454dc8db072d29460708b430e822d4212ec25d1d55279605a800281f30c8417e821301f11a8e10986a28113091c0a481470111213610a821902c503a6074831721f1181e5a680e1168609ec1468287051e2ccc30389071555181e5a8806701961d040a1846d0146028418e827105fa061c09580f9842a0032070c60701f20384599884d155608f45918b10909f0c8408e484d80e6181c07c80e11666032c051809f0922125c5a6823f16222134091832102d521368a18a808c0f09ec0708357844a2cca07cc0e113ca2cca070d1a101f20384128825701960d5c04e911f22b50d5e0a481470286052c0a287e90efe0d1c5e5805b05f903868d0807908aa468407c884d132201e424b8b4d01c215e41ab86070632032c8cc40e193220ae45678147028a1394070484d932201e405b84670f8a212e065809e81f3468403c80f9132244cc3a580fd019215e48ad8753169a0d5c31983ad0c0f051c0a2883d013220ec4268607109520f60a4814514a2201a07cd1a100f205240a2825704be08ac5a691a70a36043c5aa80f9107a027404b84671022206c1ab8605103120f60a48147028a1fa441e884d013619542338a9b109d469e115857922b6027405b8102a34b0c7409251a3863a2daa8d0caab234208e44ae51a1828e05144c882b92342037c56751a1932201e48d080fd0292051c0a28579016602dc3f451a1932244cc0798b6b22b5123e24784688b0f0a8c2c3519f8d0e43f433585650a7a14828cec46d0145466e0658bd4a333027c0518549024543be8778458a31b36bc70484fd1c41444e8898ee71db613dc76c5113a22613f427d8f88a2fb008417081ed035945ce0108baaa2d312f42355163851205d28adc07908d11b5632686d4a19b00840d44757850601c486681be8e331d5c38c4891803a224407f51579dca1a747705137a24e148a866c28521870ab405c4ecd868e08da75bc1831d6d0bfe17f8ecca16b11342ff50718a9e048a766c29708453b1614681749d8300748ac4ebf843a018a75bc1c502cd3aae58782349d530d1410882fc9ca3188c30e84df055e193a6cfc0d3017133d62ea85d117a70c8c2a3863297a3124c23346278c4e0f5a36ac4d10da92efe0bc815c964f2c9c1ca4bbba1fe44ec1ec4b5385460aa430f4b2996520fe425b83d8964f0e5c5948468960f0e541c984d116a52a9623a8aa4958f06f40af4ac3836a34ca54ac571084d186630c887094d309b40b44a4fa1fe15342054a19803e008476949cb887a2efa4cbc06f132d15d61ba85748aa31adc2a84915803e2a52438c01f10e1)))) (q (q (ReplayFast.packedGroup 6 0x447208cc0b30a9a150c08c80ab08ca0264077c21503a502660a288c3117622f446286d71181025e01b8005054e002c0708193063a46942ca8097051a09ba04bc14302ce18243768bc3067a2f7201ec037000e001415380e1035e00f418e91a516da15241c8816702860514137824d051608ac17e820f012d00f601b8007000a02cc00580e1028a026418b811b11aa23644698195119200f41cc88d6813300dc00281af02c6001c00580e1028a04945b685950a920e44055824d000603bc00b894f012f120404b83850131046e0d781630086051418b811b116e23b4076815715522c84049824105922cac87e8b3082370c5c0d78163008615fc1af835d06b2051408d88ad02ae2aa404982410d0a1dc42ce817c823706bc0b180430afe0d7c1ae8359032a03c434187710b3a046c0ab817c8237051445788ab116600f41cc88b081e306bc0b181450592195c049815701da22d2049d133162900de05982a7001603840a58145006e1e8c0498321062e0c9418e87a70f6e05140a587a50f4215fc1af835d06b203b43d9816d0cae1e7c0b18157008605f437d868281db03c4076800281270d140a2814b0f62050c0928b6d17ae3aa417e85490a9e1eac3d987b504161ebc23187b70b7216b201bc00b01c205140a580b30f6203542bf83590af603ac3d380ab032a000c3d0801f01e20c8421987b3024a1eac2a4854f0f5e11943db84530cae298c5c6850107ce1c1c3b586828017002c52880370016108407081930292052c0a287811006016c19085e1023a447c09181d3101a01ec40a85490a9e14ec00188111036169404988090496201a01bc00b006e0c74860811c806f00dc0058a50806f002c21080e1032605240a581450f02201c02d8037101206544028345007a070409685490a9a204408d880c825b002c869811e823705140a483251036182c2c1857f0b7e04b43b587710ee61c1c38a871d0236047c001807b090600b4242411b87b605140a483251036203c2c2857f0af6046c2a183d3102a0f0432b8ab309fe11dc1f841c1828a05244078143222e447c09182fd101a0f4c40a85490a9e0aa41e08625107a2e6201bc317045e0702005c42101c205240a1814b028a000401b800b0f02016c01a8805032a202418b85870381002e01b81af0842006c0708145054e002c02d805d006a001400385a50b7a025c065811d023e0c742a481630722026412683850903237c0ca88cc849b296c0d98b18813323940ca88d0812f233c0ca88e0808706d40dd8a4c8017052c0a2800b0f561534065811e801705140a58421006e038400583170f4e06543d180430f5a006c06580b3023e1ec42a485430f5e20ec3d9845307822e32005c5830afe0d741ac814b028a0474091807b012e02642a6854f0f4a1ebc3d587b70b7e182c096877122061c54126848502ae0e143cf800b0f5100de07081490296051401b87810f420c842f085a8806f108400d80e1032605240a1814500b600dc27383210bc2213c0e986e1024614ec2a785a505fa0d2433685d9101e203440a881b1012195c24045d9800a025c0b444e7884200dc0a481451006001c27345bd8a9a047c20180990729139e0a288bb117e052440180b30732230a210c4210196139c08e811f06de165403144e789ce03840c9814b028a1e842de811d06c60dbc18b87a7032a07d43d145bd819610822d6c5d908a62e92273c42101c2052c0a283210bc2139c2d4c7ab032615fc1ae83590296051408e911f024601ec04b80990f66153c3d287af0f6e182c12587a7067a0be417a8651043e24cc340424b8c16160c2bf835d06b215ec32b86810ed61dc438391030e2a092c24282c7070a291c5c085f0884305240a581450f021084273c3210dda16540914421829605140a4878101c2064c4018421101206544028345041e07d2210c0e103260cf418b822f05ea08ac0e04357832a20120e0c11d0f8a028a070c1490296051407083570382008400e801909ce16a43c085ad08820a841b781230b1210822d6c1450292052c3c0844d102e203c2d689270b2a111c091880d06420c9440185d90b7a2a4a2d6c1450292052c3c0844d102e00243218bd506de200c88f8123102a15342a7880d0bb20f042de8b928b53139c07081c100320074010800106ae05240a58347177205042c4858d0ace15c449181230f8a0dbc19280630f2219b4007878f0f161e1c32b86c3173e0f043c444e781c2070400c801d06ae05240a3814b028a1fa43bf83471772050422687ff0ae21ff43fb85db152d12061e08b9e838327940e042cf87321fd2102c3990fed07061ab80e10292052c0a28781040a0b3c3fd85b702920d5c0a381450fd20c5c07081430b4a161c15482a5100e206440081c11006067424085ad0b52202c5b18816890305240a28819100e16dc2c1857f06ba139c40d883d0902261432444e78b6e05240a381450fd216142c1835f06ba153c2e58123102e277c2fb86330eaa180c27341c18292051c0a287e9062e15fc1af835902ae070438287730902206c1aac54f01d6048a167c14906ae051c0a287e9040a0c5c07083550a9e0b3c179812286ab05241ab8147028a1fa4102831706aa20342a68b6d1736048a1aac357040a05140a481470fd20c5c0a5878102860d544018215152216942c38b6686ab0f6c1ab8205028a) (ReplayFast.packedGroup 6 0xa9a305c133017515ce2b9834e8c0f0b6c44845e58bda17922fbc57b0ab517c6166819a8bb306240c582fc8b7f16f46258c590482306a2dec5bd18fe091c60f45bd847e08f461645b98926168a2d6c06b046d16a626884be8b4b3cdc1648f008b47168c233425d940a119a013c02704b9168e0138b268b3f009c583424d804e093204bc027012d167601386d48b33009c5dd4591804e189a2c3c02722e5161601385868b07009c594457f804e45aa2bdc02716dd156601386348a9f009c888454d804e2eaa2a4c0271785149e0138bce8a07009c87544ff804e2c3a277c027157d139e0138b12896f009c5ca44a1804e2e42242c02716e512060138b9688c3009c2ac403b804e00ea226c02712fd1086013890487e3009c25b4385804e29e21c0c02722750dee013872486ef009c1c042fd804e0bf21b8c5d10bae0da610b8b6286bb006c29c42a7854e034a1abcb2f0a2e00041ec4347968219a21a2c461072d0b3e0d987de82a701d48a041518396059a0a7c2ef046d053617789a4810311b4197402789de05341678153004e133c542402782a20d1c040802706e20da41a2814f09de0bd20a7c14d029e0dea1a2c4ef059e2a120a8c4ef02a10a860da85c682a30204013814d029e0dc41b482f507e20d72040c4ef059e020419b8a84810302041678a330b3e16440a9814d02a200340b88bb681030dc41678ad5166a13941bb814d029e05440398a57068a0a841ab8385155a043405d845d14662bcc58b826f036621543f6808110b90d5e5ae8a57231e2d6a1a2c2cf15aa145c5b88a33059e2bcc58b833d83661312167c5a30b3e0d5c1d9833d068a0b3c2cc8a270a4e0a84201842114450d161a280731066289a210c153029e1e5c44387d1004a24aa1abc34500e6054c0a6815106ae02e40b8800c87e30dc41b4801f00420bd21abc3570b3e168c1dd4385829e054424a80a086af0d14039821f02a605340a883850176003c5138153029a0dc41b48017099e0bd41ab839487a70fec1c943858e3e0d162cf859102a605340a884bf017e0d14000817102e642a482743458b3e16440a6834486b30f9c0dd907a85430d642c88153029a168c0a882a10002107c026817301710a86150835886f7005c080435986b22bcc513435f82e205a2167c2cf14690d760378100868f01cc2c883710b320da4038806f068d0d661b8837b03a50d5e22e8026868f0bd48aa434582a226ea19ec15302a2003a167c3a714710a862c88153029a168c20f8048849b126c250838084971b34323422f8d3a178a10ac545095508160c2824f02d107065d0864e82fb05c4119416d80d608dc1b3833f07723b140658190828701e41a08ecc825b15942bc411b8c561a64283854722b504663278aa109b6119a07cc6ab0d7a15ac2bc40f189ae137423340eb89ae0302074c3970765038626983b280cb08640324099859a0b2476a409789a2151c1c04093868e02f2021c31f0c6500de03880bc80671874139400b878214b4372870b0a05001600580af000a002c898839d001600140a38145015e02cc422400b800a002c0a38149028a1fa405b87f902961dfc01987ed042a0a8432182cf0fed00ce0a48147000a05143f480b501c2002c001814b0efe064c019800908961fac22680630ffa0dbc10787ef032a1fcc36980f721f215cc2b8822b0ffe1fdc3f8884d0bb6055c59240338292051c00281450fd202d4070800b016e1fe400187f5002605b43f781950fe61b4c2b882048017051c0a4800502961dfc0a287e900662792003c6870c3d001600280b5000a0d1c005831d02860a8c17e800700b6025c0a085890245001e0038005063a05240a580e10326024c1a3814305460bf402180f9006d024e11580e88017001c00280e10292052c0058099062e03ac0498037007e2792049c09301d7026418b836f0016001c002834701c205240a580eb02da00dc031858d0006039c0a040eb800e1d7204cc007000a00f404bc0e70005024e00280330005010e106800c807b466408e40378f0a1e0c0ca87868017050c0708193000a0d1c003832101f20dd442181d2800f02bc002c14b028a05240028781001603840c98143006e14ec00388030642182410a82fd0b4a0d24404881d007a05a4471880b0c8603b400b9143228a20545cd80750cb204945b682730a920e5c87e881117122ed423b8aca807b061c01b4007828a0524002800b01c2001c075880902da0d5a003c1af006e038429d814b028a052400287810016050c0b1831d000e20140ca80eb101100de0a28149000a002c0708193006e00f44018043012e045c18b8325063a202440d8807032a20140b6880102ae2c8455480ed01e2024c598824121fa2caa04bc00b01d603840058005028a05240c98037007a200c0a58781028620240ca8805000e0a8c15288071002055c471880b0c8603b48a19145163601a4016812516da09342a48396807b0c840e94037829605140a480050f02038410a820f100620140ca880901d6002a002c0cb0009001e1a28720800b1d7c01b8007000a002c01e8097023205a404c4119816605142a4812501560dbc1908003118622ec00b82a1073222fa04cc097007a00dc003800b01c2064c1ca80b3028a04640928321062e230c46388c1117203b423188c5013220dc2298657088e100c2058bb5003e)) (q (ReplayFast.packedGroup 6 0xd0405f4149888a17fc10d816680ab1a1c30e916d055e193c8b686870c3a09ac31386870c3a135426f84e30982092429f85d3088a16dc3018651065a19ac37485ff03ee086c108821d029620ec02a8939105624343ee8899053a0094186807f12cd015635b867f0ee21dcc3bb87150a3e120c02a87f910be21444358149061e0a741e483391135015603f8825103e1e34012843700a9052e4fe814b13fe24dc48589571052224c35b830f053a0ce44f584ca8c4f0abc1e6c64f0b162c0a135c62722da097c13582490d0e174c222861d160614fc1bb84df09aa1bac3a2832d0cd61a0429083cd0d6920ee29b853511311ad62ff836714de0bd2340c53f0a3a100a196c32d2305189e12486870ba6111430e85ad8b161ad225bc5350d011286035862685af12041fa83f9096e12842d04117851a005c0998757022e16b417182fd100a07ac10c8046822f045c16b80fe8f7f094c12c82fc8f0f146c2d8874b05e22702053c25f046a1e1c24b80c9014e20ec2a187be916f145c1e848b5999206ec6e448b387f6297c1e9424d87f62a3c29c824c91630f9c31e45c18bda1702126c397072610f412648af85d20bf2456c3e307360f0a2d5c26d014905fe2d5817e915700a42a7839691230e9c4b1480b82ce202c762483985de20e487848878d0e1a2420343698d0e0e4c12483690ba12176065800e8f3300042dc4141817e02f403781408297052c0a387988d6b193c1ba85fe8d4f32240168ca28c8b1ad435346158c2a191215ac4e3056a193a307c23f0c1d1b366468c2b08fe32f2361c6cd0d863fca42ace851d1a11d4740484f9cbe3acc11f8e84909b34ac6ae81b51a2d21161fa837690870e9c585484189b610bc4c18232907b124c234435d86ba006c2a7841b151d095e12b89129077117407980a6906f006c2ac481d891a0dda40cc23d21e91ffe07c86688f2716c403b87ff1229112e21e844b0091126e20d83d4810f124c1ca400594a6001459c808716862a040398b49086620cc59e443387c61cca090c0730976034405e4089819602e2002c005010e2d0c03980870b462d0a002c089162228c40438b43092a1234002814702960514540818716ae0cdc03981750242000c01f80350f2502260438b4309262d3424a8aab08da0222043c819167211440438aab0866126c518877f80ce28f406586fb179a0e52219c433093700145184433810e2aac40c8b390936114421980cb146110ce03380bd0e0202e2043c433162227642368819167201ec1ca8087146110ce4ae8239047a19ec59940878292051c0a5895d010e08e4236816902d60e5c181800908661dfa40cca31005a001440c881d08da11d45a680b18196028c1358265014228f405c8003154202c4838861c903b001440c8a3d095e115a40cc8191555206e12f8232903311dc4ec481788ea1d0240ac25b0cf520462b08524901f01e4013480d9bfe38146fc8a871bf5202e127803a89bb138426e88098b36164c1ca84028d9f0bf42a48b468d031a0436784828b0b0c4c2c2419d833a08b448845638ac610ec1bb420d841a0dd41b384e6900f11b48b080731fde201c5148fe2900f01c47e38ae322c211b4403900504824314698480780e63fbc0168fd50002201c014854f0a260f6420e8ddc900f01cc7f7916108da2f14804480583d605d2401c3ef0376171a400c2ef0feb08d43fa82368917122c32047ff8a320fd41fc801f092a121c1bb87fd0ae202423fec10902020c5c5b647fb803e14642c846c185521b023fbc1b3032d1fd61518a0b14222e7401d47f38456267a3f8c01d01cf072c0a881ab035205ac5b4820d0f0502c607380b101411fbe22183ba8e4b011c392804e8fdb032c3f447eb804215623f4c013001a112c1d947d1819611a423380a3014212f418e854304e20aac29347b793d20e223dac36f06ea09c23d9c0cb0142028c08b80e704e20a8c05c47b187de0e1a3d7d09f047e3e6a3d6d0d31d651eae4458bee8f53125c2d847a7924602823d2c4d701411e8e28b84688f0f125c233459d8af216748ad477d87ce41ea1aac31906a91d561ea83d1003e1e1a352c06f22dd191e2698754866b155419a86290d4a1df432347a185ca19c41a48236841744b4105836303e91e7e17b8277067e06a23cdc23d04823b8a3c8c48d072d1e3e2e891010ba9192626983768beb0c6417e43b58bea0ed43244027804e26623c5c31505fa0ba40ec4653892e1d12188c3110ca51e2610d8b628f0f159c0a041fd83fa015a3c2c569018103f607d80fc8c9310e432443618c460d823c1c313067e0bf23c0c17d02d11dae11c919c8ecb2a3c886838507a51d660dd87590cae06623aac43d07751c9622080648e4310f41bb471d826602e238cc3a718e51c2e3cd8c4c8e0f0b2c1638c708e0b31cc1d38c788e0315b425f46fb8ada02e208ac11507251bb627281068127024c0a046e59cc606ec67146e19cb63dec7ce847f1cbd1b5e16382c91dcd1b5628583d68d9b2a947e884791cdd1b0e3808fd88d7b394c11e8f0888333a4411f8ece878310ac1e084188d2b0c5417a836703a51a1680d83e32051196632c8d4b058e343a32cc2cd059233f2005c5530856002a324c20900ad18d61b7837504e518ae0368627892a168a312c51b2292469c3a5403d8002032c04f832100790a9e05d80c109ba) (q (ReplayFast.packedGroup 6 0x260c23683889307456c57b85610a8244624b4c79912d125fe2a0852489ff199c27f899092f309845b34967897202a24abcee1082a29cc772450b8a26142c1d8c395075f0ec41d748c39186207249cc8250bb2000c17e8175055a00d249bced7126701f467f459988be3b12205c40b05fa36e44128c4488170ab41288253061a39547a784af1149101e20584070926121c2cc899c8e13117438446498ac21922223c4471b39249e0da81b31a850bee166892705f524ae27b84fd1e01249e1238f0881770ec420d4093812602ea491c46701260a9a485c90b1226451c779491385920b1c7a3490b9f8e41341668f048e7b18f439e89628d77072c27145f38be61aec246915a864b0c94838444988920f4a3b8d0d1221a242c2ea431b863609e41ba81dc8837106c3b8490d89b20eea485c323021d24161e985fc91db01cc25e813d054d1a461208a60870b10241c282008a431234290837707ae2324000846a855f1874327836d055e2eb230ec6210d221872472c4870a41238e70c85ed1c2d1a4618f869091c318d446fc31b03b12376249846291b705ac5b48aba903b134440e48d986ce077246bc8271ace06cc7cc4827837622d468c42138426209a2a5caf70a9625ca46ac36503e9234e337822d0cd123464ce822d12f10ebe1d783768e43211424688b70e420e4a467c79912e6160c043484587f22112466d0230d3a4072464c5610ad20f4224dc01b0935231e1ff88c2918b124c01b48c3875e0e4a460c4010f2122fe1bb844d22d122f623685a291770b3427d8660917308dc1898232916b06f40da8d2c913706ec3ef45218a1e14821fec3fd07ee0dda42cc8591133226416682c91df922668858eea87830f3466583c11b79224e0dd81b51a2912ae0c1818505f90d7600d83fb116644341cb912706ba12aa447c25f046921ae69a8d21036a35f210ac395042a0e4a428c6df16ca3c0427b8a1e905f01c440041f180f220da0f4c1e903e200ec3c1882e907711b459b482b83ce0b5417e45e58d3a1792040c4af0101027604e8b6a8c8705dc3f3420f8f7e1c5201ac013001a00d41078642823701e408d831f122520a625c869e904b062440244e789ce0b84111481fa2b601dc4d28991020e469c8d148098ebe041a3fcc01f00ee15623f3c48b0fd91f7600f851d0211071e0e381a68fb711d44f1424b852a092a3e9c11f0a86123a3d2c1bd15851e3611c89c90fe517d619f85f48f130ac45a242a5854a0aac333477787620e52311c6230bae11b487246318c7218c2391c3e711b91c56489823305060bf212bc25705fa094414282328acb43fc1eb83fd06ed10763918f7d000200a438a87d301aa1e243bb846d072e0fe41fd85830fce01ec08f8d1b021a314c6e383b1148a0ddc7d48fa5083a12e41ec888f112e15942ed889a8eef1ddc38a47898e2a0e5423687778e823ea23b8c41d06ed1d1601688f48e4700b438ac0731f2d1ba603e8d668dcb1abc0af46df8dbe40f427e90248dbf13e427d90308d6b18e4500468180de3c5233fc06f1e35189e0dd88b08c1713e452c45ad836a44fa2bfc0711f81159e0f682fc8ac743bc0464553805a23ba293c37506da07743cf81aa8a4314141bb44db88da00dc36144c38c3e188c26d8982852714fc26185248517467c01b40c78526031a0b6c28b02d9018e301806289c72b9c0b544df89b228da08bc071022d10de03b87fa833b0cfc0ce40a780da029a0fec43703f9122e036848a811f01d404744cb80de182a260c26d09fd038621e80e084af01ac12b44838a821b7a207ceb70afd0eae3c485d4861b01c414680bc813706fc04d80b8809f00040278049081e0c341d5440f8002112c2074447847a372a1e6c8b5036606d466b43c1836606f46ee4381874e0ed21a7cfad082a3e32030c4d10f49003e030800e869b0fbc0174219837a06cc801406186ee135c030406390aa11e423f901680c3018c03082190a4d0c3e2a9830e843b087485a43399c1a37fc1f18cd6865b1b940d981b519e10c3e1e0852d0e450c362238392853b12e4777426f8fb6108a07dce2d19b20fbc70040378d0e45b401b861d055e03ec10b85ff0b36193a135c34d067e19aa116c56b16010846465856b160507de33785650cd5052e21d85630702232a0a4c33f007503ee343916d0c3a0abc32782b515ea162c07d834f0d560d2405f40fba2da1a1c30e82af006e174457a864f0b26162c33588cb1ca203ec0a58367038e2444197822d0291052e8b686870c3a0abc01b8af50cd60ad418d814a81f7232c28e880881e7164c2cd84028143085c2ff4037a2da1a1c30e82af0c9e092407988cb22da1a1c33583130ba6111401b8001045a03ec35a40378d0e162c12480f3119614fc335803708a20284178814881431a1c30e824901e6232c8b6866b006e162c29f831308a2174c22282af014209bc0b3821b0842052686785208143138c29f80a10f4d03ce343861d065a092434385d3088a16b458140a18a2a03cc1bb84e3014101568bf85fe806f1a1c8c086870c3a0ad401b916d04be0c4c343861d0ba6092415783cd088a14fc02a80fb01e6028202ac6b500021e9a01bd16d0d0e18742e98055095e092422286270a7e0524115822d03ee12bc01b41f789c603042b38376829309248b686870c3a174c18982af029209ba0a5c2fd0b0a) (ReplayFast.packedGroup 6 0x108e49986ca86030c0478982d31e823b742118f0314723cf485f82b9059236c41118ef088473cec00584151e7e0c04789862b1c9a0b4c7a08edd14663cf437a81df13f20c2e0bb8ec486032a4c00542d3801619144af8aad15862aa42288acb05a636d4575897a85a7114451181930ca20c2c560823d12ba219c0af8bbf044a089c0bd82b906520c0416982230e2e29dc2114ac192f6362a137cadd15b23c6c723823d10ce057c5df8225044e05ec13f826e861710543158f1b19fe1cec1e38ac109ca08fc1854acb9e163bf43158e4500e62b2c5598f089597124c5e8883d1b522bdc332822284df0c041374ac388a22b0c5558a23944642ea561c45111d62aaa560c62b1e2a3c64558c497006d2ab6005864512be2a4c789862b1c9a2aa4781823d044e0a646d84aa985de1d82549cf3b082a1ca4682495f88a23694507897a92670f8c67c464580162a4c499895f155201cc3228aad156216e435ec62b157e06cc35e815e956319145568f1b0d363c5c20a83c709ca11ac25e8b03126f3c6411f8936955b3bf4556862b1e122afc4fb8e448c8b3bac0398645118a2ada556c5b91df922fe03988be95533c4c7788f030c56393411e807d1a09257e4af8aa580e62aaa4afc45112be2a92499ca9300162aa45568ab100f22adc4998abf12ef06cc4bb4abf8c56168c2368d0d19c22bc46854abb9b162bc46db49338cf608e44994ab79df23bac77b862b1c862ace12388bd917a246a558cab11e963c5c46287c4956301e420a83c72212139407c883d11961a6c78d4aad9e263bc43158e4d155a3cf44fb8d04955b01e4462883d1e7213948658d04955301e40058aa915570e9c4c58b3708da119c25789511a112aa603c8aa593163412549c00b1dba3b9422888f91dc210541e38a0f09ca11ac23484af097a254461883a71dae231c40e4a899e3a3c445188f168347068c8694a859b7636d45188dae95033d1c7a18a311e5d29e620a822e8c5b12bc316430b8616246a35ec23f0d7929be27289fa94cf11b44aa4a638dd612940338317072e110c1dd8593019a1e9a52fc41507860f9c6864a5b9e960c9c7a14a579dde3cd40d88f2e8ea70e7c4f64453882a1f0c4f18453078d155614582b90aa9141e283875294a73bc40548ef692ef066415c897694a320fc72b4a4d88da0e541cb8a4787460f6c0f2439187b611b41c846459de63bd420a873b19f5185e1dc82f88aab00dc236838b07b6185c0cc4305847e12e431c80a90c1e42fc3a0827d04fe0c1423689f1177e116c4aa85550c8928e60398810946f1b8c49a8b78946b032c3d3454380f212544fd832f097612f42928595139a150c1c890e9077528ce03c8810946310541bc481189262f4441e854b102128a6236891a944f12e44f64a23847a23a250fc3e30d9528162728a0493170f8c4c54a1787160f1423684e522b52816257857891f33b4c0ac8ede8f8b3d0c0ac8ef48d373c540ac8eea85db11b401b41a3819600f404f80a30f8a069a041c0b90d3602f2005c083140a23e47938f290346020c005816904723c844b3891b04f611e417648f9810623e4502c187187123e604190ab1dfe05a411c81671212089413d81751b5a167e0f9803a853f09b44cd84a5053d020e00581a31e52020c7938f2112ce1d1c13d82ed987239240d1845111f2032c51e80890df61c045e6859b0b3d020e0d18f2900163c8461c83171c921d042368397072a36b41ed83a314e610340418f2303ca3c92041c3db1db2002c20083af1a0204f41768eed0366057c04180308017002c787420fa212083a4f2c3a7071211b489e815c80173ca40058f27102e068a005cf291e4a30e40d18ae115ca279425c8f21166e0e9c365846f14e6002c22d49e9846a08cc26182b90ce619724f2c1a3005a3c8425c8b37094e11b423b827b016239224c2c779006d25c609d8046862f032c03384a5072e43a4051831d222d0c364a0801301a208520e1c06b04be223c25280a5062e445c1cb41a392e2087c0e181a31e3e30e4186818716ae05a4315807317a2119c13980dd054602f2186c30d1e1d25c661c8f1f1dfe070c4b6c205051a19ec4c189a48f6f096c27f41c39db23ca40e1830d1e1e27947938c391e4218e411f821f03463c7c4fe8e4904ea241c316c07304f60484060864b12da18b42b98970861b3c841d381a31e3e01cc3db41c383463c7c77f8a17065e27a461c89851e1e1254186828d0cf6033c0e149859e3e068c4c249ff847219ea4f4ca171e3e068c5e88f0f130b3bfc197846d166e3c820d1cf21034612bc79489e901523c9a0d1cf1f04f6068c61c8187025605d40d781df00e6000c0cf81971dd9068e4c28f0f1db209ec0d18eff13d23c9c11f8f211e3e3ca431c80730b4611b430849fd80e612543e849e9930a3c3c4f2cf1f13b3124c4e0c0730b45261678f83831e420e9c79489851e4e12ec61c89c302ee1fb45858e48930b3c7c03984bd1e423c7c1d389851e4620ec57b8469006e25fa4c2c7b11a01068e78f8667134a068c1028c391307061c095814902e9068e78f8667134a01e445c89851e1e260c61c8003094209e41b28375167624e40d181f4930726942498982930b3c7c4d282b900f222e425789851e4e3c8461c8f290c723c945008f2b221205342ec8eed1377117c0ba49859e3e269479083a71e3e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x152e1fd8cf4866b124c2a5420787f61dc20bfc20702fd0a5614a833482db20540b645098b1214220e6c01903991bd6039881c8be71bd4507411b823617ca447c3f5072d20ae0f6882a8d032d8c48245538aa61a0238ad1090e29095e03882568e1314f4384479187f6175a2a2c3f90f210226033808889bf151426f481b80d6206a04ec31d01391f46035888e8163019c058477f851a1dfa3d9c0010f6510c603387d0828b0514218409b80ce026a511c4fd211514262a0809722b5123e03b8509091d1e3601b8fb4846b08d43c6823692bb01c47ba495780e23da24a0c06d000524de03b914e926700640d6405b80b6011a3d3cff3006e3fba26cc0671d31132e06587ed1282164c26984d909961e9a176c2ed205923e60388a3a90ab15cc335406390aa018c23b903891bb005c28a81390201233e2a284a8916f34f44fb902c8d2b0a2c34a86369073322c5438c9082132f6c08447878d0e0bcc4ef81f70cd61aac3a5c68704d5189628d87870e96452417886250cde0a8c13c868f0235207646388c10fff168c24388be854f0a9c23347b586de1ed48cc46998cd6150434c47c584be206c34384c28f430bb47014563847a158a3a1c58d01410fc628b8001156a0f641c883f908c60fc41ca47138ad2109a1abc357116e12ec25e83fc8deb00b450446e180d245ba350c51307b11a6e00f9158839b073417e850314d910fe1fd8a8f221a199421f85d08c5b11b401b86e08bd30f6c858456b87b606bc12483c08a0301cc2ac440b80d62002203d0d319dd0f2628b89fa87230fd42a283fb0a2e0f24000840684df145c03c826f107a0e421e4c517107a2cbc40e856b13390e4608d87a10ffd0d7605085d0860b0e8c4e14301875e0e4a126c01b049a0d7217acbcd00290aee46788dc85332f1c338428180e61faa137c5170af2456c26883fb11921c820cac17905a6002c0ca8a311ea61f642148a88832b002c0bc82d31e5a3cdc20a8f350d3a178c2f585ed1502065477783c307b617443398a85053219720cacf3707860f6c2e886730cba0ae43b085a482f705cc0f687bf046105e6005814905ea05e479d817b1dc23c1c0168f170002194457c8f4b0e820c143e4846d1e92435c01b87c482f70b4c798817985ea00040a4865105a6002c3168195005a0e440bc819302f610a478590d71ce905ee77e90d304dd05e6016800108160c042148ef9161239d45828867047a05e40bd8225044e0ca414082bb0e250c0678d874121a60c044b04195882a3cb45748aed1e023cd4474823d10ce089485d822702be2efc0bd83291dde0aec0ca83c907860f1c2f487430a5a1a84280462d80160bd41698edb005a3b5c772842989720cae533874085ff129401b42fb835e29d217ac2f51e763b8417d8ef512f636d217dcafd1a1227440d9912f0fee05e40cc815f065610a417f42f585a6002c17a841505f6114c316897b1b7229cc40987408c5b25ec6d542fb92f636ba17ac2fb00160524169840b082a0bd4229862d1e363be41e18a5f07b63d14686836900fa08fc7a7462d88a610545398741074611b4180873307b60e3c49b8eea85eb002c17d841505a605242058eef078e139452b82f51a063ccc211c23f00f9102e780841507863c2c1ed8a730fb20e8c1c98efc87230b4c7968f3f0972002c20a87410f860f0c23687271e250bee0058edd08463b5c1698edb1dca002c20a895707461d041c883c285eb0a2c34388cb0686244417a836f15a50526005821f02921f1c10f84150e660f6c475802d143a39ec115c393074629ca0a4caa90456052477a8d09053b06cc397414984560b4c8848149053a0bec3168761051a19ec16c840a8c5b002c169822b02920a7417d91090fb2105425c873314e60f6c1d1845708da0e3c6d58c3712c20a34412825685f719ec11c807d1a050a768848ef9053a0bec529871504f6369c61988b912710526884820f06de0dd417d81490c5a0a34205867a8c5b002c180c7d9082a1ccc25c8a7307b60e8c22b846d071e00dc34d414980160b4c79a81590e663cbc61d83db051619ec2ec824902923b1217dcda718660a34412422b843e1f540058ee105a63b6c77284b91dba108c76b82fb041e08ac0f382ef029e20e44cf861b12a90bee8848edb1dc6255c4b383a304f630c445c85d9061908ae0058ee511f24424169820f05161a1c01b836f1082187c6d2822b127230c2169c30105a6002c316893305f63d4c7858aa51e3618ac72a823d044e36e415c82c904463be217dc07305f51af60bb876685f7002c16983010c5a24cc55286f50c5620444ae8abf0b4611b455d897b156e06cc35e819905f6057a4afc1df22a51bd678e8efd1e2e105434e86f5186e077c4af8e470fce032c0b880bd078e12bc27289f101923c624afc23d10ce464c112493380f2002c16983010c5a24cc5558f1b0c5628cc72a8f4f157e27dc6dc897b1df124ce03c83010c5a0b4c0058aab12660b4c519862d060218ac03c85a308da2afc55d897b12ee2ada4aec62b1cae2acc7a849339e3a3c5c20a879b8dea1c5e0ef86458cf63b44762462d86020b4c0058ee71dca191476a8ee108463b5c3158a391c823b8c13a879b0c72241c500862d186119161698ee71dca002c18080791dc2455c20a84231dae18ac5198ee30c621bd413d8c3103be199c45c8b3b04f1) (ReplayFast.packedGroup 6 0x3e5c7cf8207882a17b411741c383863e542148fbe8387021c5188f92810f0b243648a3122260cdc6e1406b80d6021c7b98f61040e3eb40e1853918ad070e043806b1ee63d840e182078d4a3b84163836b1a3d021e0438275040e092e1fd8a7f0856163429042078a72092c55d83fb151e44341038345089223941c7864708cd09d604384f107d613c41fd88330a45092e00d8c00817716fc1134087810e092c13a80bb08a21e64480800281770aec05d8fb28603006c20d83d881773154238800100523724161850b01750b0e24c849f0a9e106c35042bb9f323ec434e88bb1b920cdc76f42758496021c496827505760f2416184b103760dac3ef82b9060210744194301803617b431e85c307b619cc48a86d503ee0c0461844b18036348c25c874108b611b44d18be4879325f406a84b085771e4c15d83c91a4a06ec3ef86a51dcd0f2600d90d305920dac67186a519f213ec4148ac0857734641848fa084eb1e642ac876b04ea349444d8ee684eb124c164884709ca0aea125c3c904963e647d78dc910663ec43a3891e8497021c496824b04ea215c16144b19db61dc43ef42c39b8e0f0431e87df07b624546d2427590ae1e4a125c3c9010e24b413a86d714320b0c163897d04963984196891d1c81092e1208907114a11e43a384b10c22092c5538ace92fb3b6c3b88f97123b29d448a46d79f4e34840dd863d0fbe0f6c48a8ee284eb01ac13a8087125a075c4be8a5f143229141648fab1cd634942f68241037624721e4c087125a1b5c036883307921e4e6e882c90782066236bc087125a1b5c7d78e63048226341138edf05921e4c7d94a5f98b228641648c5c943342e419681988daf021c49686d71cc2399c19685ed0fbe219472087931cd51b5e50c83f100ee25f436b90b8943328641c8ca5f0a2e1e8c1c8848d1192234250cc97d21720b24163916f1dcd25f66908fbd061306ec1844087810e215c6de4087925a3d7c72c897d1ec63d742f680871eb63d946de84b90e82006c22d846d1892268e27280bb872e0e541ec83f9017521fe27d90dc810f344472c806b0f321dac2a28ed3023e04340438f670ab30fc42ac40878ca20b2c13b887f157a021a4becd112172090415c89a31eb625f47ae49a388f2296404690c509ca2e2c0858ed31432041a4bec2411a2225f47b387930a2e0fc4769917b08d125f612086750b8224d4309492d80d624b24aec4b9094d24b67aa8f711ede344c0dd895d1eee24b47b68f750e8218f423683db1b7e312c2858aa292bb3d5468981bb1b7e131400d87d5000524b61f888371b7d219633a85c290af006c869476b80ee146441e42359b4a37443b588ba845b268c11b41c39f5a13c4275406b843e2afc116806b1066371c37081c300d620cc6e2823507f6148e1cb846d0e82373a11acdc50a4636f46e78ac31b9a08d41e6897c8a47373c4148da4845b25742918071045913c6000824d0ec908b655f822d07d6126e25c83fb12590fae56a8002845b1a6c55f83eb1f2e3eac7ae8e611dba3e8c25c88a51f4e083c68d81d706de0dd408681bb023a217c5508761051a219411688570c5221a21f5c69b157e126c55b83eb09d720cc6e543eb87d611c64198dc887d712e455687411066116c27584f10bda363453e8a7b079a332445284710c7a06642e183eb057e2dea561c8331ba1126e7cd8fa11f3217b476d8e5f1eb6075c68c881d021a126c2fe871510c60c7408e449b9db6397c68c810d06de047443185fb07ea126c6e2452392ba1a6c55f852300e22b0a291c65107f6148c1cb846d15aa2b6456e8bc51dc12b7600d869d1176369256cc8291da52b5600d8dc495971a7445d4ac3956e2b0c56588291dc12b2e561869d11762ab2561cf991db61dc4262495d8d362afc5618fbf12ba3e7c7348ad507f62b2c124820f042e4622565cfbb14b213945654ad59f523edc7d885ed1cd23d947728d2303ae04340dd8acf1f76083c1b7811d10c617ec1fa849b1b9d2b3e52c863d09ca0f6c565caa31b9d2b0e34d8abf1dca3e7c7b28e6909f60b34560d0dd1a452afe250843704de25a41468ab295770fec4b94ab380f22aca55bc8331b792ace4d189a4955b20cc6d2453987f6231c21583968a470fec88685390a4619341cb4933a1a639a242acf871f0a3e0c25c86b487fb006c20d83fd07a91dae6e8869d1b9d1a2e2368a7e8c0f00745cd42db802e04cc39241a585b606922a8c65f0aa2038a281c2250ed60e22052c26d0149135e281893285e70bcc4ef83530f0e44d4303868b10a9003e26b8593001d2aae0b081a6954b11b422a4a9382d6072c01149f5894e27d403e4a1787c6285a544c1591ee127264e48ad2950b277428d85b1095a1a344694a8189ca08442354a7787c61c32536d0291a7a409c52a8f6a94cf277428d821094bf0fc4597412da30a04b43494a578a32007c2ce4a5389ca1b2251dc9b51c2928e6292915a93d73054609891b1819268e11988b904f20d9417c40a5814a1a8e0b486a302d50a0e14182890e2a0bf418f87f285ab3adc17e825505aa2642482c5a3047228a2178c51b13ba0bc48a489a30ce1235e1ff838e904f08fc48d4721a336059a341c683177e27aa290c4870e4110ae2438520861f10ac18740638706018a3e2c06b0f8905ee0f3817a870b0e141c9481d8326235a3b8c193104d)) (q (ReplayFast.packedGroup 6 0x2140078d17046a0cdc16982c71f160e9c36587df071200ac23684ed01c5021615d8235001e021c21b80991796037c5e5828d0cf60c3405c8239199236346d280c3021a021206fc5170f462cbc46984bd051a19ec3ab861b03b6022413c409980d6003c21b80df019602646e88517165e141c3f380c911a612f40c588d1064a1a3c04fc271013d02666e780991b8e0eae1d386c9028b198c1c440df886e0eac6e88dcf0132363453e8cc91b4a04346e383a70d96066c36483890a660fa40f184f508f6051406f43ab8a2e1e8c597846d11a6151c2568687199222546e440878576003c043827f8036434c1d58837051a19ec2c889a50242209455982530f7e141420d878302862852043c00f0036434c1d58837010e3ddc13f8f74810f021c164859109ca19848ab869d158224ca043cee71a4a39ac16380868757006c28c81330ffa284a15dcc4f0576300400d90b2861b0a3433d89a5117209440b682f88577003c60082bb00360cdc13f8c5a857720dc62e427f8132294c2c8423580d63de40358520810f45e42c8400f801e3e6c7b0808700d608d208bc1171f5908d67c08fb7144e3ee41938fad022e1d02043c00f010e3e3a08bc46d08ea1e32043c4eb001f003c1f580868227346408682c716362c747cf8f97074e1b2c3ef822903360e241f683e903f206dc13f827d08f6437406f85570b1d021e7c4806b082a3dec1e183e31a31003e0438113057601ac1df8471051a08d418680cb022e28f404486fb0e022f342cd800e861b0efc028830c846b20d42584087810e044c11a894d1da508d61d5808780d60aec089841508a6021c7c281ff06f23b5c7c381591efe115c236862d006e1ecc869411380d608d40898f79051a3e2c44180511f22206c72e411380d608d429082bb10660a34281800302261d822b5c7bf0465140e0288d8c89630a347be88550466094c12c823705c6176417e88051b8108d611a8ab71eb108d625882351ed601ac7bc82bb1f2612e44108f9100a239740658f8b074e1d04281846d0ab309ec0584235846a20cc6df423580d614844198da51b9e12e441082351b9a371c365856b0fbd14864198dc0896345bc8a08dc28577315c15d84b108a63142258c06b18990aee0358c4f18023144626801b057612e462d42bb98a61c2c36583db01ef29941d040bb8372080a043cf7b09723e12035c0f700e603dc03580871ec202ec1f28f73057612c41a28e6489630b4c0018799131a3ed215dd1431b95060624a87b281ef021c7cd806b1f1e03dc49e879481ef021c7cd806b1f1e03dc49e8ee081ef45046e540bb98ae021e04380bb0de6021c05d8f55030203dc1f28f5a81ef01ac05d8f59082a03dc15d43aba28236f20c0cc490177021c05d845111ea0eac20a80bb03020f0c85683db09ca15e41c984af12a50f964b4867b051a22e4250827906ca0dd459d893903e90eae05d818100d625a47c88f8b1f26241433d418180d603dc05d8181010e3dac16983ab1eea288c7bb43ab9ed61bd45448f7481ef02ec1d589690006128433d828d134a22e407b875704f10eae05d9143010e36fa0c0c0bb010e01ac0c08c4b0c560a344d288b90756124c41e8bd11466199457b43ab851a269415c867b04f20a942cc41818302070c6004181810e312a05dc08700d602ec0c083ab032a462c47a43ab80ea12c20c0c0bb010e01ac1d583e51eda14842918dc51cbe065468c810d051a3e7c33d8237117224e408e910906863e8488981810d3a228a291c28d01961dfc51e86fb0b5114868a08dc489630cdc6df43e587ca11c68c5819487cb000c00b8dbf106a0f265188dd087570eac62841c3822e070a1d5c0bb00d6021c6258415057620d41e4430d882a28c40ff8e6b106a06520e1c28d0266080c3ab83e48177021c035830d0d5a3dac7c9828d046622e411b82b91b860cdc49c91091f2a444c364408780d6021c05d81c300e63d6420a821f00061e647b183451eba39647b283c3048224d448d41c3989202ee0e1808700d602ea1a2c07300061e644fe40bb817601cc20a8c0100061e646648dcd1b8e189c1e18dc907b61bd41cb8dd1092a0b2485c8d8c817701cc20a821f0176000c8a1879905a61acc1a289fd1cd639a437a81591cc50d1603980030f320d1437a898d1f5e05647dd4345931a3ef205dc415043e450c16982c718b61acc62e815918aa231431580ba838701ac0438c4f1b8601cc00187991f22450c005898d09de3972043c06b010e3d647ad841503fe3b4c19b8dbc810f021c0e1806b1f1210546e28f89066e065416383c3033608a43ef83db03be09ec0d78393075605d2117c345006d021e0358087082a10a411743c9882a28c40ff8195066e3742043c1c300d6021c7c88f93189e1d0423684791b860e5c72e88fb066e0d3e2008a34810f070c10f806b010e00dc6278dc3066e0d161b48695071a28fc562408780d63e540438f92861b01ac62741c380d6070c7ac8f5f082a1cec68841c380d6070c1e48345038601ac1a7830d02b21054117c22f05770aec1e3430d9f22313c7c585ed1f26109431c81770b5e0e8c1864345838601ac1a283c99f123e640ac8f9e868b070c0358345069f0d3c7c681ff02f20cdc6e4434584ea0564117893b057713e40ca42759f163e4c5268740845f0cdc6e741c380d6070c7c48f991f42) (q (ReplayFast.packedGroup 6 0x140e8a088330a66191c2818fdf1fee1b147f845039066450429986470132155c34a84f58a06288c27a46959d6a194c331c67b047201f46b74653a07a0b1c84d4557992a423c84682cd21121a742ab828d104a131432e81af036a19cc56990868c8f06547984533a28220cc299862d0c8319043a7900d1462404a320cfe910523faa316c1951de914ce4199141013214cc306874f0c5a28c419e8d848c5b13e4308d0ad214d18360ca8f4b144e3d32299c00b0a66426419e8d608a6720a475685331ac61d040d985f388da1c9c858457983fe105463e456b832a31022aec4b90d3e32822a2ce950a8a405a2abd08f1d4240942a2c23d14c1016e0f5805a8a67426483184731d5914c684e8849207914867a38a511e19140e26281b31ad113d626281b31ad913b652a8d2c89d708f403e44d593fe057a258c81d116a3fba23dd05320a220a478344719e8a35fc803833d214910766838d4322ce36021f6c32d1cee06f467243eba066405c81a888b1a7d0fa614781f306a10646155819106f609e410d863687930fec1b4427588f2022a048c01d012108d63399186823b0a340a6408f846a026400480531d822f2c03c828d0eae269445c82e1011e0bf40c48c0082270d9413a408f9d8a1d5c415406b894201e433d828d134a023c45c8bc70eae25a413c4009813201cc089809900e601ac08e8009082a1ca4664406b823a01ac6e1430d89ca164208ac073106500260298099001204541868f79082a370462682bb1efe1cec68a430d88a228343f541158012014c04c8115082a0c3460086f51292372208ac053013204541e4430d80321c7a08ac3f10fd5002618680091f0e370420a86b3066e3b5a004c415077e02640298009126e0b4c3598dd08013014c1f48019082a07bc1118b2d05ee0d941b3853106820644267800902290fa68a18098879308d46e1430d846a370c04c86c700a5024603b8519012243fc213856908d50c1626a861c84ff01cc249883d17a21514447850f09760dda11ac05300321c7c04c41178032088c0f790cd165a10dc46c82f6813308d47db8305046a3e6c13f8f8f01323e943a08739022d0c1611a8f9b04fe3e3c5138fb884ff08d404c8f9b00a6094e016855a846b094c038827f0132094c0168383060a08d42f943058132094c016827f1f1210540298dc51286314415d890084ff02641298053005a3db47cf827f1f420e0c2f982cb083a1b2c57786c884ff00b46e2802d18a20aec023427586ea0a142b541db8576176454881750096133c09e80af083e10f400a40998132076c7cd82751f6e1e5425c872d1f1d076e04c8dcb04ea02647c084f103b509d604c8113823a372a04cc1130132255c0388f6d04ea3dac20a81ff0fa909d62788dbf03b7011c02940998132014c55481131b7e04764bd80528227014c1298113023a3de420a8f7b03fe17ca08ec11d1f0e076c6e082bb1899076e0238dc0823b3dec2f984fb05961b247c2411384a609fc08e81131f12076c0298dc5057631420edc7511f31044e029811d0226462c0ed411384ea281c0898c4f0577088c0f782e921c6073213ac1db129a23ec7c68f930972229413a8f9083b701bc0ca411d823a3e840ed8a0e823b01bc0ca911323163e4c08e8f9484ff094c2788053008e37142788053008e0e141ed8dcf1b92371c03384b90b8236343a08673114a11b46e68e510729011e00081ef219a1574596804703ba0834138c0b502e9095e2c580d284a7014c129800300323712129c55b229e000c00c81950227462c6e1409980a6044c0358099046b3e840edc6c51f1102664bd8098823b0b2c364411380a601ac8a7819481330f246e1406b8ab6014e007807300d6003c029874512ad014e035800f02260264035800f022628240338f851ef6014c08e8f7f11261f7a08ec62d0e81014e0078073001e01ac0298f81005a3e6a029c06b001e014c089cf57005a3d6a029c053043e01d43a28f7b1f0e3e145658ed680a7014c0168f6d013300b450781131289014e7bd8f871f0a1a7445d8a08801f02640358053001e372c7c088371f1e047468f412194ce2a1204cc0531b96014c0358f811a3e02647c7811d87c61b2c7d24099801e026408e40a79036194c05980a6823b014c6e580531ec23ee47b982c900d63e040078c571f4a347c1d386cb071208a41ed83e307de11b413d8f8f1f5a11a42338121119214141fe409984fe0262029c053023a01ac7ac8f571a220f8c3658f5c823b014c55b408589121902029c06b001e014c0428dc11b8e037e1d38145215902660e1828d0cf60c344d288b91566094c17c8367067e06448b14085810a014c007806b01be047404c84331a45026620a895903b60264558850709161fb445f8177078601741f1885d1a360c146904099882a256404c81db8e52347208ec00f010a014c19b83bf05a610543598d2507c61b2c7d540df810a014c20a83c307c62f9204cc3a9010f11ac234821111a6151c256408580a6003c03580851f0a05647bf83a91efa3e1423584690422234c2368f830ce618e43064085882a0efc7c383370d660b4a029c0851b86021415d8235001e021c7b59143001e3e4c68b828d0cf6269409088b9104a08e47c581d301323e54096830d05f21a7408e833f0772458c365878900a50266884820f04ae3e448bb8e5c810f) (ReplayFast.packedGroup 6 0xcdc22a45d18ba2406c3ec904a8ba32a1c4ac90208abb00dc236868708b20e2c27283db160609243a185d0869f20cc1a79141024e11564a68178869f115441981270aba3fa430681272282318c1178fe70e8211b423c8397069e39c2308d0d9217e1db4307460d9f9e261440b8fe68abb20cc22a8099024e45040bc855d058e19e42f485551a9915760938179058e157411785e9a17e19e46af455d858e19e45f64545a0060f141f38d3288ab15144198099024e45040bc85e90aba3f8c7f4874108da34ac0de815f047208f422a8e708bd3318c2aec4f921b242b4806454590660264093833702f22534299c7df03662132298c9f71a7d128e01b849d09460ff428983008a4316f40af4095812a06cc6a78ced1aca0e9c1c48b0b08da00dc6b540958a62025429045318e6a4472290cced109e01f2050c79101424342281c23d107e1ba2031c46d006e018a27ac03708da193425484590b16139458144d9897218f422d83db09ca2a8a238c17705720fb60ef84b90e6d0ace1f68c69058e117c15943ed909231bc42484b908b613945f38c1d154606f42f442b38db6426c1f64127824e01c4159812708e2136481e861111d5136626c8099105a049a238c4d9056602640f781270002282c8668b2d035e13d406a847089eb23ac0f790cd035e282c15c86da89cf27cc0d444d98566049c04c84d900e23fdc7e288f700de140a26cc12700e2049c0338127056602642ae84e709b23c04166867911cd136609382b309b202642ae84e70566026427a8127056602641648229129609ec0ef81750a8a165c89c8177109e27944b244f58592426c72544e780ce139c79b44d989b201c409344d98566049c2ae84d90c8e026427a8611207913d603384f51ce644e47fb44f589ce13d434a44e78ca63ad226cc55d0566049c126809909b23f14780903d10b640d226cc06709b2139c7398503a2723bba273c2c900823cbc89c8eb089b314c47fb447b919a408220ecfdd008241e2159c12700e21074093802d08f60acc23d8503083a139c093802d0002023c2908a3121ae1362290c08f024e00b400090d71325139e23d8503083a049c016870b005a3e1c00084e700d2435c74f447b883a11ec29086df0d8e24ec414902e8a4311ec29084fb127611ec2908099083a44e40938ea722ce3a8a290c41d08f6026428181270a6613e429090ad1d75148600085208a67000429080671d59148611e90af0db111ee20e81270a4228dc23d4503883a140c0478127005a14cc7e0806f10b2426c4d94533824e14cc016860d05670acc80e460d805a2534831905f22ce4182299c127005a2874093802d0c1a0b24299909b10f51836016806f1e391486037800a8a07107429086410a42140c20e8127146e2e3a290c503083a026435685208a6700b403486d48a431074093806f0c1a002a281c41d024e140c299806f0c59140e20e8099024e11ec38086a1231640c223dc06f09cd10760938071024e026420e81ef219a06bc5058001165a01bc238c8fd05ed107604c8127005a157420e847108f63f5c7e08eeb22ce3f6a23dc12701321074238855d049a11ec7e38ee91a4e06f427d84590be639b223dc12701321074238855d08f633ec69991671a6d11ee04c8127083a11c4126855d08f63bd4414900c88f711ec7799167200d11ee0de815f047a27148b38e7c88e300b47ee8d391f9a093403390091cfe06f404a441d8aba0264093802d0a4210742388efd067a34ea238c02d113219e467f8d5522ce354a20ec5210aba0264126841d124e11ec2388f05121645948254471948205dc26281971e16077c8a9895c883b0934290855d0132155c28185cd083a11c2290c55d0132049c016852110b219e46ab45218aba0264093824d0a423c3449390591a9612e458685f308ad14862908d0f10923602290c06703661f7c290455d80de049a281cd450b9a35ea093c97b066e049c41986470132140c2ae86631fe21b147ef46638dae15762ae86631fed157637d855d0dae1c7e6968ff108663f7a37dc55d0dae3f447e282cb217e3fcc18b8c648daf0cf46ac86c51ad1184681b86c5204915767fb8d6f059e40f22acc67917dd049e0938337106602642ac855d05561bea2acc337024e026441984e705561842093c97b024e026441983370ab2157441486d71fd2114c80646d790521b5c4a682cf1ac115760058195144e3d2a2acc12710660cdc28184e70a661c0422989e3206242642368475058e15741148559212d1c064a690948aaf0b2433c4127824e0cdc281883301321c042ab470ba0c6462c83f47018556184437dc6ad10523fa4518900c8d5b1ab419e882914623612356c2cd105219e46b046118a661ab427c874f0c211ab66b1856b93fe01f22abc1951e2e148c2b5412792f60cdc04788330d5a049c31685571f9228c47e145578aae1bce7f291671fd1049e36a81270daf0b3427d86d7067a28c46a246d7a05e1b2481541278d3e0b3427d80e5024e12bc060827b13691b560058195146e3c5a356c97b066e20cc35685331df51ab619b808f1066139c35686c7a062462c82946ad89ce1a8616386791b0e462c6b144e7832a3d32159d02314624052154c2b3055205d2155c01903de3b140be82ab09cd140e4bd85028d2b423c19e8d588a6314c479b4557928e1aca299c94d1fd5)))) (q (q (ReplayFast.packedGroup 6 0x7bc00c90f100321c3c2bc8c74802b176400a80af02e901ee4a69026809325ec01c404589ca436201cc0450092087c08f8877023e0114093804918ca44243b0867b05b200e2022c04500e20122022c049024e047c02291090ec219ec16c803918dd011608f8127009201ec09c808f008a052a01cc28d104a176417e8175055a1d5c05e813d00720bd2022c01b0cf608e43b0864502be07ac3c181af0eae2b4c022866507b101ee024811f024e01ec04a900d1fd2462c41a8148812b049c024808f023e01ec04a814b897220d4316872d0e823f9c23c84751ce23f3c2918c6280f7012408f808f024e01ec803867b1a6e08e4563407b8972006c03d820f0e2a0a0c11c88b902ba05dc0ba845b09ca2a8c1ec86b1068d04e6884820f006e1a1c3e2836f1082187c3f988250322201208fc049011e04063b080ef8cf60ae411c815d02ee166204ac20f00f707ac322404f8886221a024c11f009e040481d8fc5206e3db4093807b204a056481a8095024e00dc2369033166e012480b407b80f6025681c853111e501ee819807b049a128c80b8063166d01ee8198001206a06d431e83db1546144c45583ea809f047c0808099024e01ec7f88ff5012a03bc7f7804f1fe608fc11288f704f627e489f8177035e20144e48fec809f3fbc09386030f4e11b47f68b371fa20126024804e81df3f7c20a88f7047a219c112815f02ee09ec3b385e6812b02547f9823f01de3f4447b88431fd903be2788fef116a057a04acfed012a3f441d380ef0946136c1c440ef812a3f442768fee812b000427880291fde0b0c45a8a75072d01ee03d80ef012a0b1c84d822700ce213a077c07b024e025406a82c701de013c113823d0aaa280a027c03706d2126424f822f07fe0ddc0a5813d009d03be40e87de812b01bc3234049806e00041b48499093e0ffc1bb814b052a04e416f804901de087431b407b848601ec1638001213642fc3d6407b824e078412681e1000223a403d809483c307844744243824e00041228243058e212484d8924848b093425180948487140c47441e1907e23ba08fc101024e078404c811f1f9209141218fc3082a0aca122c2451f8d0ace0ff889c848b00b47e08d271f9606f43a08e6d0be622720f1c5ed0b85047e0f08101005a049c08f8243048a405423881e2848b049c12181e3048624f48178a210e8211e41764243805a13c4810874108da292401b8747203d047e0f08099020200b4093811f048640742e89014848704040f08099023e049c0f18243129a40ba121c74108da0e541cb893d07460f6c815902914e606d4388411f805a049c08f901b11fe408208fc12703ae090c49382451d5e019c08f424584860354493800100f6047c88a904b1a9216b40869055208600a42f682c30bf62a6c431411f81aa000425c874108da0e541cb819908b6160c1fc80db023e217a121c7c70b4e1f843dc846d08f20e541cb88a107460f6c0f2876883c307840808099048600b41228fd71f9e10540ff8880848b049c159824501aa24f47f489ef05a21d1c15c828b1fcd0ace122893d1fc63f947f489ef09721d04452846d1fce0e541cb8a471fc109165c78b87085245d2121c101024e078404c802d04863f6c122802d136601ec26d8740848b00b47ea89b3047a057c0de8d288487049c04c824d048a000415982431cf90ace03d856308da0acc1cb850b0eee0fe41804245800245d4121c7411026090a0f0c1e102020264122812703c60b1c4a682d1a17e089c11e8ea3130a256a14ac0370d0e07dc2a7424583c2040404c812703c60b1c4a6884921363a920f1c06f02f1078608081270132078409384f103c600b412282c7044e42fc11e80671d350916016867f13621d1c30886390f99078e2788001094613d20f0c1e1005a078c2a982c700ce089c11e8e9683c700b40da8849107e19fc3e484d90f9907860f081e3048a0b1c3ef8679217e21aa122d15f0f9e1d1c2758d7c83c706d4424883f21ce1f5a0f0c00100520b0c1ca8e510ce60e5c1ed83a300020a840f0817703c605d40ef82430d7e457a121d0d914d629ca0f1c27b0d820b4411241e190ce27440378a6319e104061a78099106612c40808fc5204a40dc0f09017086634fa0f0d025206e105481d8b6116be049c69f81b30ca640e485683c300fa000c29683db07be091412180170726065c0bc83a303c6078427989510966163a080c34f106604047f88fdf0c820d3c0808ff510663f7c7f88415024e12c404c865106aa3fcc11f90ad07860f6c0af81af0bae175433985eb10de183c4df85e30c760a521aac127228208bc6324101869e12c404c8833024e18342ac86630d2a04040bc86dd1ad5040600b8d691ad642b4399823f09ca0f6c0af813306fe06bc08083550bad1a560d9815f047e1ebc219906a8cc715641a780990962049c01b846d0ca6353c59b8d648ca71a1c33c89d10fee0ae40bb81df0c9b267c0ba455990660d3c04c84b1024e15648a08179058e1b7433c8d6a8ab3049c8a08179045e0b1c2ac460d9ab206cc30644b1869e026441984b1206e409481a84150e7634fa320cfd1086634b2258c4b11fe23fbc7ef84551a5912c6258860d824e45043ef817888ab105439d434f90660d3c22a812688e3462c80e434f869e026441981271f8634f481781b313a2065c238867888ab) (ReplayFast.packedGroup 6 0xf6c2358469095e13442368951074602d41c988190092141c45f805d10b902d685684e508d612bc4a883a3082a0f0c1ed8849058e19e4113839311a608e419280b51096021a05acd7101be354204cc00501320efc01c833705a6003c63582c70cf22fd204cc005077e00e4003833705a6003c20a83c7078613941ed846908da026405a804b01b6319c06f8c6081b71b74163819903662fda05ac00f010e02d46348c670e72318204cc4e513f625cc2df8227058e036c0468c1c800f00e4039897b007201cc0478005077e001c01c833705a6026407f80e5002a1b148229023143e352a072c3bf1022039207fcfcd0d8a3f22072c3bf05a60394829833d1a8903961df82d30d8a352c82b807d068a27dc20c409999061b1463e4015a082351450f901c800f00e4039897b007201cc00a85b7000a00241df8039013245041698007201e13f435985970596038c330865f01ca104c11f8311067613340984007877e0b4c36287332002404c1ed8c71000e20441a28397202222245144099802a16dc0028009077e00e419b82d304ee0b1c36e87df0452089c0cd8679035e09ec11e81df02ea026427e85508133361c20a90ad0e6613941ed84690bae175430a85eb01b2178c4d086291b11012e1d480c8809339bc2198ce4802b03fc01c8005077e002419b82d30092012c3158015000d012e1df88110192001c27286c50a8901260028039077e002407f833705a6012444485970132057a024c3bf05a62044024804b0d8a400a07fc039000a0efc004833705a60b1c42486791af61b146c040b5858e089c3ef823d065900563628014813340240de8d388093012c024846d0ec63f4c7eb82071fb5012e1df900920021ce404c8fdc802b402c69990030f4a1df2003d00f1a7210cc7ee400580721144025800511f2005402580b5000a00e47b5897b000e3f0c69e88b713a23a0c0bb862b099631d2003d027118a00dc41d9014800b00e400a804b016a1144004800503de00640d68007057225ec85f8986800b00e400a804b016a002419b82d30ca216dc07f8fe9167e00147f081171fce08fc4378827217e26fc194827d0a6a0af43414117918a00dc41d8fce81ff0b1c3ef8227035e08e411e85e91562231434386231d2502d601c80730072012c05a8f6b01fe25ec7e140ffa06234f40d984c501fd02d64bd80390096002405a823f024e045c7f54127807208fc0af81b31ac6045e2cb80ffa286002a05ac04b016a00e407f8fe71fd63fa47f28fcf1fc22cdc236846908ce139411a8af681ff012c00480ff212e155c6af40ff809600e400480b5066e0b4c16387df044e19e40ab8d4d13ca356a05ac04b001203fc11f80b5047e049c08b8fea824f08fc03e823f1ac6045e2cb9141001503fe01c8015009603fc84b8d5f0012155c4bd8fe681ff20f45e8856109261e6425d8811066a04cc1bb844b11ad011e09980fe802b011c01c80150096002408b9029205e40ac0938fc3126e07bc05a90270472091c31c85ed1d0616bc0d1862b0e31049e8148039036a44fc741862b14da405208bc23f016a045c7f1807d1ab9045e11f80b50e7e052a05ac01903de139a00ac0150096424c05a8f91205a045c04a8fe6822f3e44424833702f102d601c8f91205a114484b85cd1fce261c4bd404b822a00e200ac015008f01cc01c4015811e0054023812702924054536902a802b011c0938015012a012c7f18d2b11163f82025c039009614cc169404b822e16c200ac039016a07bc00c822303522cb41748a91099e012c09e841f087a10ec00a8973190902d601c81391fc602d411e814b958e34aa09cc0390292417409c88490f5205e20a4c5b9007104e682e883f1d25049e01c811f80e620da05acfcf0c5639c2023c039008e02d40398049022f11b41c483a7212222546ad404988d2119c024854115ed02d601c807300361644282804908da122420d90e507a901260248466808f002401c80470132417482f9063202a418482d869d0bca17b40ef85e3081a17347e7801903522cb4548804a8133124c04c846708c60e5c03b853f0a4a162c157409989260cd4024c305055d011e01c84510036045c21b827f10b2011c7ee8fd71fb61b244d5830c808f10dc42c8047083a012403dc4e500b701cc2c840498cc21b2423d907310923c5a023d0852042173483b4039807207bc00c8127044606a459682e90092016c023809921e206bc15c86db18ed016e2ec8175050e02d402d82fc800f0aec0034047807207bc0938047003243c44ef8049005a01ec0bc81390296047a003c1ef04460ba40e682a9000e052209cc1270072011c02482bb03de023c00c81a9035e43c409c80670a4104e617f814880f700b40f78127003243c42788139024e0aec0478223057242fc03d84a30291052e0f7808f044600640d481af0572052a003c265000d052e0f786da829307bc11182e9039a0aa400c8b2d0d0e2d4c30f819102e904e615d8c7280f700641118cf7087e0aec64740478072012403d812703de277c047804702f200b409c9061231641f209cc095127a43b204ac0190e1d01ee0248039005a049c0f7801921e206a40d7822305d20ae44ef8b2d011e011c0bc80950bb205d413d807b0452047e238901480f712e403d8229127a40ac814892f0c7901ee25c807b114e116c27c89e6812b)) (q (ReplayFast.packedGroup 6 0x89485d827b0b4605740af846d02ee06bc30981750ce6079c569409f9c6a1054359808b8dea38f201ac9d9006a18ac3578225044e05740af827b058e05dc0ba8ddf1bba077c3f14035813e08fc85f886f02ba057c15c827b02ee06bc31590bb02ea06ac2d1803508da030c0458d9b037a331204fce351c5e105439d8cda80bb001c02e8077126e10dc2dc8cd11bae108c708405d820e001c02e88c7009e0b4c04f8dd7058e089c277823d1b29027e04f8e110c561e6486b8d94813f1bd42e48e1480bb001c02e8493072a0e8c4b983db04fe383c70681e51c150176003805d0c560f04372405d813e383c7068e0b00ba334204fc55b024e1abc85d404f84962aec1e988b307f6028407485470c66152c1b78680800f001c02780b5013e3764669807d0aae08fc71086531c39027e05a8e1b082a0efc09b810b003a181c04f8002826f385c35983c31c420f6c1cb83691c3e11b44138e1c816b386c70c84150e76334a04fca1b1b2d013e0838007009e02d404f8137127613dc0a58415073e38e422b915108da336401b87b303661b920a5c93b09ee0f0c1ed8393074629cc71f83691c76108c66e41379bbe105439983db0456378a05ac09f127613dc05a84151c5a377c71c81591c6d02d604f83c307b60e4c1cb83a314e604dc05a8e28826f12946f18e31107e368205acde3016a08fc0af81b51c6102d671a8e2f0c4e336a027c3bf129a042a003c0070d4a334404f8dd70aae01f42758e15047e36540278e10813f00748a8405d837a057c31e823f047a0f6c70884351b29001e08380071b5e38246698e171c36017470c80b51bb21b742ab8e1d013e388202ec1bd00ba21246ec405d94ea0e12003c10700ba042c66881371c1a052c6ca806714c6001c708414b847a44e470a800f1c261d1c7084137837a057c11f823d1c220c5c6ca405d820e017405a8137198e369c2ab807d1b7608fc04f8db6826f017408383fb072e11b405a84f1026e10d40a586dd0e8238ea0a5c107000e378209bc3fb072e11b405a8131026e08f45e28da2826f165c66f807d1bc9017608381370782052c6d98da7008220fc0af82211b16298c02e414b82be08fc11e814b03161f7c6ee418b90920c5c6f0414b8fbe363a09bc38507b604dc6d88cc71b6a292c6d941378042434c1c283db0ab604dc66c8acd1c5a06f4858413780420e141ed855b21ae2f246cd8a4b198904c646383d311660fec050809f01d21a340824107980a04dc0838c0702623042083c1370296041c0c58077107a13948568c10831704dc0a581070316302c60b84f721b230520c5cc11082a01bc1798bdf180642b439d867909ca45746074137826e041c21b8c08826f04dc083818b1812068c48a83db180e1b2c606418b826e30240a581070346007c0c5851d10e224541e690ff084e0f6c0af858b0ade08f41dd86690dd619cc1508d9a826f30440e68c03020e076c0348c091816007460b8c1512ba436413d84e50b4243fc21381370f09076e00e90d717f907360838c030c3230220c5c51d22e221c20bcc43319b5052e0a58c13047e01f45ef414b820e304c60180e5803a03920a4cc070fb6302a083c1071809049e036855a820f2ffc083814b180605240938c0900e621246078c11082a1b141e38a81182d052e083814b02f2300c0c581a3982e155c5ef418b8a2e03245fe8073047a1e8c23690c517bd05e60a58107180605e460b8c0b0d3e12e460a41799816212460a8985181d052e0a481071805052616390bf182504f61ed868a82731abc35c4107820e2ffa085c1951b69041e0858107024e18ac6088c09180e04c62198bde824f304460490ad09f2302a027c6eb094a394402783968217041c01090d2820f2ff40858106822f334c8b38cdc821744e45ff4107982e2ff4083810b02f230246058c11181a105403980df07860f1c60383db12622062085c2811815041e5ff800901ff30248c58c1081cb08fc86a408d847a023484d810b05721bb422c40db8042284456983190f3d02de27083ba816b00843b2409f918e1a1c050409987f6245204acdb1198e29546d9405d90de08a41638db68093147448a801f149e041a00acc77005a31ca007d17b006d002601090d6800f08fc30180cb0f6a1bf43ae4005807201cc0078015000a0efc0038049016a003c0048005077e001c024801903de06a40d780390c560174462852080bb001c00780390c5600141df8049003207bc0d481af165a2a440ee84cf041a201405b8bd10a4101260f78019035a0ba40d48b2d03b5005600780950011003e0028049007201740078d27000e3f2420a84331f820f0c1f386f51f8d003e002803900ba0124003800f066e036c00a9051204210cc6a4401581b6056404c8015215a1394235808711a61f9c0658211064a1a3c0c5809e81b716e406d90511a92415485689f709ca27ec74740db8b72056437a8927208e412489f90ad14de3a2202ec04918be01740248005016b31f45f4843318e502666a190470866406a02ec039009200140038c4b00ba056482884551a91017602e8be90c5616f403e405d918a31ea024c007000a00e404c833700920efc169800f00ba3fec6998a1f1fae16e41a286f5201639e410c913e80bb1b7442482c70cf2089c6c18d7b047a2ac46794049877e00e419b82d3001e105485683c309ca) (q (ReplayFast.packedGroup 6 0x103412e4035820e001c004801f006a0114027804b00ee038402e80df1c2a02346eb404b8216022c04881170dba0b1c0cd87df0452089c0ef81af04f608f40ba818915a619cc02584fd0cbd012e71e8e390096368a048ce0f151638546eb8e131c1628ec164894b0b2e1f7c34e8b370d960ef432e408b82160394061884900e602443628e2c809f013c7034045806a007c00480070116011403b801d01c225041d38b3708da119c86a84af047a111c1d084151b290116004801f006a001c045804500e6038459b86cb08da0f6c23484670ac214942ca854106ba175a022c0070012007c01a80450115024670a893f1c65022e2288e071bf2380420a86b30216265c8a74035806a007c004808b086e01cc04f805d01221f7c04a82c7036611b466f8cdd14a611a2048cde51bc6376c16583aa811700d400f800900422504048808b19ee036c0d7815f047a111c6c58da31b420b2c05ac07b0d91022e0398091004216442938505023204e430e846d166e388c44a8b3719a900d600f80071c0e00d4027cdd50aae333a01ac007001200844a090d71b25007e00f81070012001c01a8de91bda01cc6f880df1bcd00d66f38ded074e00d40278dee806b1ec4666401f800e002400f80350b6211b43fc8b3701c100d670289371baa1fe46fc85b108da05646ff8a671bfa209c701401f8012001c08380350116042c05a80e9003e045c36e8073058e08a40cd827b03be1f7c0ba81af03122b4c3438e3501be389a08bcddf1bb603ee03980de803f375c70582c7074e42fc00f838881d3039406180731092388c06f8e2c81cb375c4248e0c8187376c39c8ddc816b022c0838007001200d4022807301c22cdc2368037016a262c06f8cd8816b384411f80b4808b030c0368a1b0089030e06180e19c4a382c2198cd481871b2c19c893f07de334205ac0b522ee384a05ac4311b29022e0038009006a145c140808b016a000455a83d921fe0f6c389898908c502d63d1846d012b2cdc05a408b9bb60e9c365813d0711013e28b807306ae2cbc043871301c2110442e40359c0236ac01a8df91b5610547028dfd078e1394039846908da209c40c8e030192364a01ac0350502375201ac2c70cf2333a004c035009e00246f580c31bee37c40458a311bd1022e3708094803f11b401b8e108013013c01a80c30012022c00f813700ba114c70a808d8aae3342022cd991b2a1ce46cd401f803a435c5cd8da31b2a28c46ce4009803e1b840048e211b2e426c86b82c91bb100263708009008a368c6c7855719890116016801f08ee0232004c6e10012366437080090d960f6c10080451b41030e027803501ca022c0838035009e039407480fb0aba00b41e0805113c6057c0618116826f377c2298dd6822f36542298d9c81f71f6c71a81791c2103a601a802d020e013c1798353035e057c0ad86af02ee466a072c01f10e2245428e90ff084e15c403786e1003e1ff2027c035009e36a46f580e51bee20a46fa40e59bd637c43ed8df3199a37b42ae8a551bdd02566c884731be9013e01a8107009e025408580e51c3638248c690ac81cb00b44a68e152272165c5e28d95018708e45524095812a36bc71082cb045242fc13d8e1d2272365c70b8b3708da02c204ac25300ba025404fcda7198e155c6dd4095812a0b1c33c811719bd02566f291671bc501766ef8e390aae3362027c035009e042c02e808b9c3638242198cd280bb0174045803708da2cdc70584531c49022e4a68e0b1c1a1c6c668405d929a382c7088475047e1a5a027c035009e017404a8daf1bb20b1c85f808a812b157404a809f016b36c41678cd4813f220c6db82cf19b502566f088171bc50176027803500ba4534045ce1d006e20ec70b405d84a600d2027c035009e001c1e0805d1c4636c44248dda80bb1b2c07d80950fbe377438d8cca809f008432882531c3638648a68e1711c60e9c59b889121aa16bc11d823d02ae132425b85c2806b001c6f380351bf638040458df9009e28c4703404f9bf200d46fd809f1baa203402e8e03047e013a04fce0113be077c04f8dff0f0e0394701409f882a448c6fe408b800e379c3708d93047a022c703809f14c2375204fc0071bce1b846c9801f21ad022e11e86191baa013e03e8cce806b37ec6d580351c0e38048b38e04806b37ec01a8dff129a37e40278dd5058e42fc701805d806e11b43a08e04809f00d46ff8021199e38148698d93047a43143a387a0806b25344248df91baa008486b90d31b25001e003810700ba37ac01a88c7009e37a45d4808b02162ae449b85b9199a374c03e83c30d5e0f6c87d408b8d661bd46fb405d806a041c003805d1bd237c42148df480bb231c1e988b307f603a423687411be900d6003805d1bd637bc6f68df10bda022c21b80351b52374c0da8041098a170c15c8df70ce6145c337405d800e37bc02e86a5011737a45d4873b199901760038da91bde37b46f8894d0bda37a401a8dd3036a29040cb8041098a170c0bb81df057237dc339864c806b2a0c1c24007820e001c01a8077126e000c02e88c70b72022c11f886f02be057413d81af02ee13bc2d1817508da253c30980110ce6137c2eb408b99b637842ab808a80bb01dc2dc83c102be0604357403580ba0efc083800705a600d44ec80b5013e1b7485f82cb0dea379205ac09f047e) (ReplayFast.packedGroup 6 0x3182122c1830a9212ac3478ad2848707343b0867b062612aa11ec53b047908fe2558549120508f61478548847704ac0e789790d9e061c39080cb051e04ec05c42338b0a260a118c035000a002403c82aa845f24242a4816702d609a4255422b915226540b542218b12144c4ce421d80e2009a10cc3a70972115c237845b07420c3c1c342139236204c4e140938a22024a108c1bd116105e62728178840722e411b80c1040604ec17c420d80360ff42828564840f0e9c1c484771bb107fe465834321f9041e295810683d33a246738e8714ba3a2a0f3cf01005a3bf20f2cded1be218f46f7417985964372083c54915f605e2067c019019e036e0e48106819f036c0b54013819e004a0c7cb690f79004e0c783af002507860e5912916d22d2c13941dd8d4a36a20edc2c90f39042e7e8810b1f9d06a60d48071039a24640bc410b9dd6042c0ff41cd85ca071a0d6c1ad1841071e0389106838b44ac06984dd072d070e5e685a9072906b66478747192106ae1fd801f072e2f4c2714105872604141cb41a9849e2d9a0d1c16b042605a20c9c6a3063a06365b58b6d072d062e1ff854909c506261f387590789060612a913282f70b341b5417985fa15240c64173835e42c20b6c83322de36d20aec321008d056666a91431a09055e1d189da829f0fc42dc824b07e20e420a6c4f714b1052e3388573020504f6684833719b104e61fd846081e703cc4674137970240b2098c3a718cd00360b38b4f0c12003208ec5fd01db0dcc227406d81da266c064806d0642447a076c0c901da01b208ccadf008717fc562859500862dfa04fc1ad013e06a208bcbb9017101b603684970b55042e7e784151fad041e3c584d6820315240b340ff8d3219c2077c017001503a64fd85110a0e12541d840e5a1f605ac2f090bc81c304fc1a840db83d206a206cc4a513361bac534843504da0a7c1838360818718f471a40b1898a002a050c3e70e19027e0e282e705f9026e09d83e8808f01bc023409585a6191a048c06f0385022610282d480eb0d940b6406b8afa0022027c5950a11011603390e8807315d40044005800a0022003c155000d00d601c8009811e001e0048007006a0a3407789a4806b001c0048035008a295c03c804f1d82377c6eb80df1bb5013e7608dd4808b001c0048045179601e41468757134a22e40468644808b001c0808007001200d45e5806b012201d403c8095009e300c146867b0aee1d5c02280891172117401b8278812b0474061404f80f2013a048c11d1bad01d608e8dd480d7145c022404f829a0bbc1418173038d00d603580070012013c0c98079051a00d41d689a4809f024403a806b0326013c004409180d6064c00380090c4a2f2c01ac079006901d60358007001209bc21b8075079a25dc66384c519bd01ae003800900f20244003806b001102461f28c0280eb09bc03a408d867e20ac17c4045808a15da045d0f30c8901d655d83fb072e33d4224842a80bb01744d24045a2b60114469404f800e2f2c03c83e5051a15dc3ab80b90976150c06940458a8e0a3433d809b0c3612b201ac3e5051a15dc3ab80b90c5612ec0694009800e00d40048e091c36387c20a80450f363882022c28d00e21d840a782b9009e3762004c00700ea0024022808b1c7e13dc1468a7121c2368440d8e3a8117289c3ec8e3880eb011401a8095000d0116004802d006a001c03a8e151c2601146eb829d19a101160038ec1008901d6004802d006a001c1468761029e0ae40278dd6806b001c03a80350202376201ac0711d820a3401a4075800e002434d80751b720a3433d87db047238ec40d8da108ee431466e407589721d04410845b08da11dc27280751c4e30346cc828d016101d61d386cb10ea29ca027c717033500d68be87f50466013c866837b02e900260048dfb006a00246fc8e01000e105451881ff1c0e20d46d540459052042a01ac0091bf600247028007008a381c01a88291d8236aa022c82f006b3754038829d199d00260048e1f006a37640228007043e386c03a8e09011638845118ab9053a334a045c035012101d666984f10539011601a8dd91c3206d40458006806b001c76080351c3638846d786c5008a382202ec2b90081013e146807110560ab404140098012013c02e809100ea38fc71b8a311c2501d602e8091000e12e40468075013e1d044f6846d12aa38e204fcdd71c1e38544fa8cd0812b253441a810a8123001c41a808d800e01c40118002811701c4397405d800e1a6c02e808d07f60e5c23687411c7e2f146dc405d800e023409884f10a45013e0038ec1009e042c554894d1c2620a470a404f800e011601090b2801300240278007106a03fc08540098012001c04683fb003e13c4146808b000e0a341fd91090ec208cc022866500ba3b12046c00707821352045c67b17820e3c4478a8d077501761e880d9220a1752004c009006a013e6088c17009728c460440359552001a004c0070012305460b88291d822ffa004c801001213c401a4045800e0fec3c7844915ae0f441e98755224e19242bb403580420bbc20590f10e9a0c6c0b98230803f434422480a080130084177817b21e1001e047801f006a00240038de7008a37a466684331be101160228dd31bee012c21b8da880970b3433c8ccc808b37b41d38b370d9611b41ed840900e6))))) (q (q (q (ReplayFast.packedGroup 6 0x43dc2a4823f02cd007e3818c06801f003c00f81c101520e9c71440a981520e220e0c0a90e8106a60048687020e061c591803906ce1d2c119864c815311b423a8200803f387c70b83a7003e05dc4e185b3008a17ac36583db2311007e004815102ce37640d7823d0ece065a007c00f1bf6007c00480a91815007e004822f0d0e07fc00f84e506d242dc704400f8012003c70281a9008a08bc34381ff003e13941b490b71c2506a60048603182a02a60c38b2316ae00e40d4872104e5003e25c8009001e37f44c280450152301c13d81870256094c0ba81af0e623752007c219001208d4022822f04fe1a1c1b4890905fe0f240ff82eb07b60704272861f078a08e46688d95001e002a11ac4b90ef20e5c1ca83fb074608d44aa8e0a846b18e41d089f10bb616ba10cc0091c3638dc10c8e01046a01143a08c1108f2061c3908d9c846b0024117827f06d20f2417583db1c1e243c6da421995322a5c10c8e24840300dc02241e380f2049c6028077000600740418c1718060c245ef4127824e2ffa0b1c079086e024a093c0d500f2020c09381630012024c022814503c638e420a8959215a0f0c70384e507b60e5c4fd846d1b46090443090b883c7049c0b1807901aa00240498045028a13f443c414580f2020c6fb86c51be1049e06a8079024e051402240218042332a093c009010601e409381e3040237dc6d190b9131a0ae46f285870072305a100c0790cea080416590b90cba1a746d041e380f2020c6f88d9d0eea38e2093c083024e38e403c8df101aa38942cb823901ca38044458cd8824f020c03c81e31bee049c4188de483c701e40f182019bda19d42f685c10b8606bc4f08de7125222420f1c2cb0b2e1be411c84e50ef619d4262907b0b860f6c2f682011bb5058e06a8079010637a470a8e0f046a011433a80090b2e08e41548163035e078c705423580f20516049800880f30a3400484ff134a08144c18009028a13fc03c85a308da08e406f89ea828b002410280df008a0a3433389a51306096c0a28703071211fc5fe4145851a269400482050cce260c60340df80f2009c004409380e6024c06ecdf5010616e46f38df71bda0e9c1c4846d08d2119c2728af7046a37c2049c0830b72024c6dc8dbb1b5636c41d3838908da11a423384e515ee08d46da40938b72020c0498e071c5620c40018de51c72008406f8e14812716e416580930147436c5914093980e303438181450125011671381a11c3a028c0228cdb18260024591812b16ae061c0d78bd51c6a38ec51884b9116238f44aa8e2f050203720d0c1a11be600244b68c128343087c60980090247061c0b48b4f0e42045e01c82728147011470880a31c3a045c29c8c12822f3844061ce2f014638740418e3d00e6156c8b78cdb1bc205ec6db40a3814638f40618e2f008a002466d86a501b636dc6f0836b10620ae43b08df28187011424d8e3a8147011432880a3018606ac71740c381461a946db8e2701863784166836b19b5030e0228485090217dc0d783db018638ba051c4510069011600481171c3a38ec25c8e03005a2a7c54e8c13030e389c3a0846d0b0208643e187ed01960114708859301460c743528122822f01cc70180091826061c7138003074e0e24236846709761fa4059812b02ea06bc0ef819f032e3782064c2b91322269411c827b137e19543184093874e46541c440838012024c0a785170ff201cc0d087a3165e1344469808302ee061c0c28171022e034c06482aa822f01cc08b82990171020e2a3816702d22d3c30d899501ba08f4041817481270ac40958b23012601cc001818700722f5401185b113ba146c04e80b31306052a158c09301fe01cc0f0cc0d180e302406f8c10834301cc5e5824481ff01cc00180730b46123414e858d0b7218ac01189dd0a360bc407f816b11b62da48d2810304e615cc18f866c81ff234c468875f039e08f40a584210da609f405c409380e62aa4049862b13b2168c00181e1091a08ac15881c90342267c07f866f0ae6117406042b182ce236c157c16f034d024e49b825305623adc02f83b7055e04bc0e590f7176201cc49b8eb7012612f415b846911a6021c1598096856f24dc04984bd00e63adc2268709056600dc097864b06ca061414389cf056d0ace202811c812701cc049846a856301cc2c5848b097603c449142af80e6303c603893f18110aae60a8c13181a18fc60342a98012061c6044245a212246425582050cf61d8440a828d1d8a00ec4c181b8825f3adc12e812e820308141228100854305a40b581d1095504be75b812f1696159a0f7c1ef145d0a7e75b840f04ba07b4097429d80e61ffa0dcc0b901822ec40dc429583e625c2075c00101d602e2140c1cd040a152209cc139121244742a481610e9605d213fc36907fe0a5213ec2ad056205a2138c06f0e3909be15190c284430df45d98916800f055400381f10069046675b81cb219a28440a085f5030a059413181188283072c5648b7e81b73adc010848509020fd4001824d0a5e036c0a0878b0b0d050616b8365030a24240b482a3055a02fc0a085730441036e75b80db03de133c0c28270849b061c1268ec302d207bc1518b3a84cb153412ec2dd115d094e1268039030e3adc0958b57033e104417e424d80723b0a042c0730109092e8968174848f31bc6368c65102e) (ReplayFast.packedGroup 6 0xf1c62180cf845e13940ff40ab809601a48c5800100e600d40738eb700de2e9c5ff8747019e24246214069802a24f40378c4480970054037804b127a3112025c4b90e5a01bc620402d802a01cc0378071005a012c031cc35127a31da025c02d00e600d400a8001049a004c025806300e2169c8c5904680c701c40318fc9064e4452031c429127a39ea025c001002a01cc01a824d0026446c43b81b111e100b600a8073006a01c4000802d204a31dc278824d013900b600a8073006a01c4016804b21da409c63a812b035e40ac0099029136e18f2009c073006a04ac0c38b2300ce01bc11e806902ea10042e7826b033a00ec0fb801280970054039803500e213c406d809d18f231ec031804a813b01cc01a818702562d5c006912d015605d2031c071035e04ac5f481bb18bd012e00a800108c20f6c038863d0f8242c46a2402d802a01cc01a806f00e2000461a800b1e0604ac2788461035e3c141ed863d0f8d0056038807300960054039804b00e202740168063206502760398035025606bc07e818700de01c480b857f204206640cb82b907da2162031c073006a04ac0d780fd00de01c402581e700ce00b41d388770712131481e806307d5012e039803500de012c016809d18762c8c0c3812b01fa08e40d78eef044a040e4af8196813b012c0168073006a000404e810301ce2fbc353888b1949040e03980351062012c04e802d00e6319204ec04b005a01cc01a80671646061c09580fd047206bc3ef88f715b60e9c1128207071209ec36181751212167a025c09d00e600d407e800101ce3adc033806f00e2321c603804b019e24240d6409d80e600d4033806f0002040c04e89ab1dd626cc630812b047a042c7eb8fdb0e8e459c7ec81391fb90276082806f186e01bc03980351e22040c0338071000204ac0d7823d0cfe066425c82b910b2027409c828a820701cc01a806f00e2040c0828f111e26154c0848b23025608e40d78f170cfe089c2f690d90572216439585c2821301bc61b410580e620c401a410380e600d403789ab1dd63f547e980011fb612e486c872d09ca3f3c630812b1fae0bec1eb40fd80020932076c1c9034902764b08456813310f4026406b839607bc0194055a26e109c2d0404b992631cc61b8c87191a459c64840479782043c8ad400f80de003c3fc8871122a0fdc01a80fd008e43dc4198421152a1f72023c00f0ff200d407e891510e20f2c28e8103101219ba007c00f106a00140238a6700aa01aa023c099008e20d400280fd084203b415c9065009606bc04e40eda28200e204ec00f0332091a025c835000a03f40254099906a001407e80990097040c0254099906a001400789dd0a3602642d8849111a612ec11d8337117e173c2e583b700be03b2025c835000a0274023c835000a011c025409d813a05aa023c00f06fe005c099851d008e1f94084875f03a20522081d06508420bac143818502ea45040fa40fd839e03d60c18166813b16c428d809c81e711b44f1409d813a052a02ac0370d0e015487b826d093a193c30f4055906a0014343803714ce073c00780f3231224242a4842103fe19ac28680550b3612a204cc00f024101ae01b8249133603ca007c835000a003c4ee851b0c5627643f888352286234c347875f0296236c17581cf05420bf425581f5054605d2034c3690726040c1b8400f80d245040074069906a01ac175827f06ce0d941b1809900d209cc0c68135164605a40a583ff170a05bc28a80f5083e0134007406b8fe220d406a822f01520a8411c86350d9e0db40c282a316d206340d78151057203f4035817503be089c0cb889c81fb1a342e7810480d701ac1b8839280d702a441a822f054218d4367836d031a0ab41ff80fd0cd21aac2c588dd042a01ac1dd40fd845e02a441a82a10c6a1b3c5b4836d031a03f40a8c1350296173c37b41498bae174c2228b1e826b04141cb853d12e90496092883114b5049631589d908a240347fd8e792016090456888bc8247236c4bd88e10345046603989cc822701c4089410787c20e6c4a141038d1a0412013c009004e024e1028071051a19ec4c18236804f002440a8071004e01de0228c0b182a1d1c5fe40338096002403c8119008a024c03b87fb006616e40f040dd9c0e38045188df88097003c019810301ba012c60b86a51822302c60a916717fd012e60b8c110096302a081c0090232087402240dd980a00ce08c80450012061c591812b16ae041c855896f14d205440d781cf04662f540d482b5047a05d40ef834b006603746fb8df11bd6374c51885f103ba37a206ec1971bbe37946ec8de31462459c6eb86a51b4d00ce11c81630126123c03981250182037408184e508ba00cc33981231c7229846ef4123840242b48c38e1482330024301814900f2048c0a48083001204d408c8c1117be302420a83c307b60f8c35d8c06826b05240418603181a305c6088073182a1a7431c86310c5e09ec25780c1017a04d41f9835b076e301c38189d2826b00240d580730006008c09a823d02ce138c0c18ac5224904d606080bd026a09f405481c50541052600782350012052430181ab1812302c51b8c16846b08d400441498012052411ac187164604ac5ab81cf17aa00e43678233038e180c06582728433072c89242019c7e076c6f141c19b4238a44218e048153)) (q (ReplayFast.packedGroup 6 0x43dc0f68068803308c47278018813b187c0ea8a630d12017c1bb86a901c1006600c80d901960274605894d17fd0066869809d04623adc130826705fa07b412d826d00e6007400c8043025e047411c8231044a09ec113817505722aaa08ecba9078e24ac08e412f83da08c475b825d138e069c1a4816102e9047636f8f0c813b08c440a823100fe434c021801d023a04bc591809c825f08c4869807f081e07b400e823902c205d413d8225028a36a208ec23100fe434c021801d02560272021c01d04623adc03981cb111a2a4c0d18b69025e010a02fc40500be0edc08e41a38462072c446821916d20a7a091c2271bd100060008122833b00046cf417d800209ba0b7c0010371029600080a482db00041224163800208b20abc00104050546000898a8297000411d4139800205b2024c001009104d600082a6810f0004043413380020a0a093c001041d04860008938823700044f44109800222e2082c0010fa503f6000871480c3000403040f580021e02078c001133103b600080f081b700040be40d980024662062c0011065030e0008918817b000405e40c18002119205cc001017102fe00080c0816f000486340ab850a199a04fc69d0cb902760938c0e80ff00044bd40738002156a038c253001101be00b822080d3027c00e80ec8043006c010406785fe036202cc9d90235009e03c80268097000486f402d8fa2206c26080a7006900a6041880c80070004001402598da2764630401583ea082c07a401387760852000c01500e601bc009802d09e2012c0128059000200a41118db280b301bc0398071004a005401684f1013a30d400a802d004a012c03984f1013a01bc02c82c9187e0dac5f1405980de30ca012c073006a005401684f10026012c0128029013a036c1ed805900ce20c42cb823902d606bc31e8c6a80cf01cc00a802d09e2004c02580250052027402c82cb00e6019c6518c2710fe2fc202ac37506da07645b4402980e613c401a8485090206bc1ed80010b0e088c484907b018500060008073006a00a424281c901fa120475b8b8505ae019c037807105ee0d041b28b9d052a02fc12b805480b301cc00a8013005a13c401a806f00e2000402c8eb701fa12142408b85035e07241ed81e504460a5417b4059809601cc00a802d09e201c404e8059059a317a02cc04b00e600d400a8013005a009402c84fb09e2027406d83f500ce064c037807104ee01a422c846d0d3e197c1ca84b50cee180405b83bb0b162e8489b887d135a208c4d785ef00fd01a60388c7880b301cc03888e702f63f12012c02d002a01cc01a801309e2012c055809d01b60fd4038806f1216019c0c9827700d206bc0b389bd00ca00941ca80b70776162c5d084d3226e016427d89a910fa26b43e58823135e269c25a8537087201fe03f80c480b301cc00a802d09e20274652402580e6005401684f10026012c055809d006a036c1fa8069035e059c03289bd02d601c4037890b00ce064c13b8383071a0414895842f0b1644dc01284fb1949009643e898f135a1f2c41189af004a0162082c07309e202ac4038035013a036c1c6807100de242c0338277042a2114484912104d212ac147813f017e461422f835080d301cc00a8013005a13c402580ab013a036c1ed806700d1036e037807300020e4c1cb89cb121901a60348bf2815701cc278803501fa121424081af07b6329403880ab1a8635ec8b38d7e815701cc01a80fd00ce01a68588c28809701cc00a8013005a13c401a806700de012c07e8485090206bc1ed8069196a32ec31e8ecb2162361a034cf471e8218f47a6404b80e60054009802d09e201bc04e8c4700e6005401684f1002602740388c7119061c1c65d836b17f500b60098073006a00b40258069015625347fb80fd195502ae03980351fd603f46504069809600b4039803500e201a405580fd1fbe1bcc7e140ab80e601a464a8067009601a40388c7518461dd48cb8c9c80d3012c3628069021201a4025874f197d01a6025802d00e600d40388b2301fa08e436285971f91012e016801300e600d4037800b009601a407e8eef14623bd2034c06f00e600d4009804b002a28dc61d404b9df603f4623402d802601bc01680691ea602ac037807300d2002c00a8035059228dc02540ab80d200b473d4069805a004c038806920b201a401691150d8a43b2034c073006a0054009802d03b601cc85082c700e600d449e8417030e3282016c073006a00b44188013005a01a40389031105223e2034c015127a01c40398013020a40f451190368097105c0c38c3a805b01bc005807100e6004c00a802d10a224ec475402d80e6004c00a803500e201cc037879d03b616942148f4c802700540398035000200b41268013013900b600a8073006a01bc025802d001613c406d8c33005a00540008073009601bc005846107b613c461e8c3f17c606ec31e8c40805b019c0398035005a012c03480150156000464f8c230e8e3274484883118c6043e75b8264815701cc01a84f1000211841ed80db106231bc6348c670972115c236839502ae31aa034c04b005a0054039803500de30ec64a84f101b601a2025c04b015604260398ca6815700b40398035009601bc20a8c3b17de1cec652857b00d320c4632404b809601a48c5841500e600d403780ab18662e9c5438747187e) (q (ReplayFast.packedGroup 6 0x2fd204bc08b074e0e0c04b8d5f17da358442189c30c8633aa04bc05f01160e9c1c1802d00e20e24236832f095e15ac04787b701561b3464f8ca10d6a3272045c08b012b0314019408b80be00b40458c971ab615ac0558f8a8117022c016805f00e2114404b80091aee35cc6bc8a2302a6025204bc0ab17e1022e50b805e809f054c023c05f00e20064049828d0cf60424412815703a612f456980470c36013c51c402d80be01e4016801900e2024c1468153011e042404589a4810300647e9869d1fb218c431c827b1402199c257823914520cba016c02d012e039a016c01900be00b40388c7118d631bc34e813118ce0e2404089f0805b017c04d80b1005a0216004805f01220212058c01918d9026e02f8019043a31b204bc01913b2025c02980ab013631b2055c96d00bd026e02f80970032014c4e0846d09fe08e407f409780be01e40aa862b13b201c400c9143051a058a042c05f00e20064146816300be01c400c867b051a02140898259134a06740a182f8808f01c402f804715a62b7c2eb83750bf20464201862b04f101fe02f807f02a6002203fc05f00f601c41028181043a152425582fd02ca3b140238ba280f70b8c0e34073830e105a02fc07300e2006403d800500be026c01f803300fe324c01f8097191e1a446104097807e025a04dc03300e6006402f800501b6318202fc07b000a01c400c805f006601fc06d81310136006c19b807100320e1c1ed8be718e23074619817907ad026e00c8131071211b44c084e518d642b4631405f800a01c400c805f006601fe054828f0fca01fc09d80be80bf01ec002809b059200fc038803301560e9c36583890452252c0cc83db08da09ec0ef81af0bae43244c0817505b612ec25e805f12fd02ae002809b007e00cc5f880c5066e325c53b8c3c813700fc04d807101560e9c1c4846d17f630bc5858b8119863284042805f130102ae0388cb4813700fc0388c16807f061c001803f006501ee04d8005015601ec63e8071025606bc8298d45098a05447838437205501ee0558005013601c403d812b035e066401980c5066e19640a880b1206101ee055807b18ea1ccc1f18be880f7026c0388c8319021a74019801b066e30d4166807b0cc102ae03980050066036c639409b8032026c7e1809d822a00ca04dc01900e23f3404d86b3010e3ba204dc019082a3f22039c073000a276408040738c5601c44ec80050356000c00c808704ee008c01f818500e62702043c337006501c60388005039a027404d80ab01c2021c03881cd013a026c1ba8019021e0ffc0e985d4821f021c460829c81c3073404e809b0546012c15c82a51376073404e809b05460a940ba80e1010e073404e809b054608e41ba801903ea04845628b63071e11b407fcc67123631ba070c08700e2073404e809b0546012c15c82a50706006400481750242077c0cd8024813b0b6434781f70d5619aa04dc08713b218ac03882790cf501c6043814f003203fc0018071007d021e04d809d102a087410281cd010e152428b814909061d8204ec09b01c20274080c00316462d5c02180d9022d038607e80e1020231d463e80fb18f10406007809b00320404005883118c5040600780e1013600644568be310622f9a07ec11f0105038604d800f0032038407e8ab1006e1a1c10e808708ba145c0a481350ae619ac1a0891081fb038404d800f016e000c041803f02ee039c07e8f1b1062408207ec0fd18fe406438c89c281fb20c461b40e780323182070c09b030e2d5c591812b013a02dc0708039233609ca070c09b01b7000c06cc187007d02de0e68100813b000c0c3803f0351026e00281cd01360dbc06c80db02e20dec2ec8191043608e412f89a50baa174c1ed848322b611b404e838b016d03660028009013603360f58ec4816f0064029807d18c102765f586cb17e1026e00281cd024e03f409982390212269417e8251011e021c24189f315a5025e19b801918c22fac610821f186e0414163810d012e139407140979922323400c808703f609dc8c28c930d3a221203fc277230a026a01fc167169e05a411e817500d200fc0be4073891a121c476869306ee026c0c54071830e060c0c2862b138244840b886cf027602e2035cbed0a022fea034c1eb03e60bf202fc50f0419010e0c3862b0fcd007603c8de6803308c475b801d121201c4021825d00320abc0b3401980e601fc00e823100e2010c484810f1d6e01a400c81c9033e02240ba816100d6188430f9121017a02e42b680970b52276402f4071846201fc129404380d208c400e890900323adc02181c905fa07b4044817502c20754035c7bb154202f2021c2311d6e0074484816b04d20bf40f680190112010c0d3406980d608c2021c34102dd007603f8071003a006403b401d8462010c001807f003a01a40f18c0e81130a1c14782fc803b007400c82311d6e01cc0e58141031e2a4a034c0190462024c03f8b2316ae045a021c08905120b844d24019a1a601cc00c801d00d20384118807f00863adc727840f02d205ac05b80d903da05dc0b880cd056a027464d8c971932327464f85ed084903861188b2300d308c400c825b00fe3adc133826100d20bf2021c2310086039a034c07303da08e4118806902c205d413d82251bd101a60f68073034e0ae4091401980fe08c400c801d081e) (ReplayFast.packedGroup 6 0x1c015901d1aa600b4839836b057216ea015c02d20e638046a9889b066e3c5a012c02d003200948068de3200e031469b84551fd1009600c803d005a00948018ddd018a012a012c019005600bc029803d005a001c0128ddf066e03146998ef51fca02848078125009e3f22012c9d9003217b401285af008e18e420a8fe7018a0112012c5ed00320e8c1c983db0c7a06bc0b3812b02ee1094012404793ae0e8201ec019000e375400c8fd7003234a40168fd508aa03147e7402f80560064003802d02aa0024002802f007a3f547eb8fdb01023f7469481f104223f3a01ec007003200ac0aa803d001200140168047200634cc44f8c6b018a39e48a180e90a85011e0aa8005005a0164004804703e2073407c806b079e07c400c8d2b18c6227c0748e7080d700b400c804b9fc642b43998c6909ca0f6c4c081fb097a230a023c02d0032011c80390090c7203245008a050d91011e00c85ed018a011c69c8d2b14f234da023c5ed042206f44328fea807b05540048005005e00b400c900b200a34d410880c51fcd00be0aa802d003227640538fd51fae3f6c7378d29042206f40eb8fcf023e0cdc0968fdd1dd6041434e810d10d100ae00c8ffb005600b400c8ff9018a34bc22a8fe0805700646ed4007808e00ac0038d41003234bc002883102b1001e023802b1aee00f46b9802f003234bc10f880f000e023c6bc81b50d3a1cd408d403d8056011c6b9802f003234bc6ba803d1a82001c6bc869d0cea335432d865d09ca0ae41668d05002e207a003c02b008e35046b9802f12b2356c0258007011d00f601580471aea35cc01780191a5e016c6bc803d058e34143fc833701ae250c6ad403d8056011c00c8bf1217e089c85c8cd500a608e46778407066e00f4095405b8cea0b2404f4047805e00ac00c80470d96332c1f080c51a55011e023802f0056001402d873900d600141d380fd07121b2c236898109ca146432c8199148606bc0958bfa80d7334402fc33700bb20c4005405b9a8a333406289591a79011e017802b008e01e402f806f00360cdc1df805d17f201ac5f1805b059a294a037c05d01f62fb202fc05d17e9012e178804e808f006469b8d3319960a344d282b9008e1ce46954047803203f400d859d14a634e2017c02b005a35c4015802d005e35ec07d80c51ab900be0168cd6805700ac0178047000a0024047802d00320cdc2b58ef2808f011c017802b005a012c81f8f05086e015e1c186850d95012e017802b009600b40498c3e8097054c03c4047843e00bc015802d000a011c0258f4701fa0544005404b80960cdc041404b805e00b419b8e32808f00bc015802d0032011c77983371bb9011e16489b514c2066c0cc827b0472077c0d781751242060c61f806f181d00c6016904a805f015c0dd83ef008e00ac44a83870b8e11f423f867d005e00c408886ef0a3e012a02bc05707de00ac00c86cb1de1015e1f780190d9622b43528fe0808f011c2368894808f0fbc1c38047074e00ac4c084e5231e00647f085191de1011e1f781bb00622254015880307de011c1c385290ee6147c1a6804b83fa13a2023c1bb07de00bc2e2836b0caa195c16283ef070e0e9421c82090d6e14dc0a384e900ae0e04368851f0bbe10b437f8129073a157a015c04b07de0e2c023805f009601d4015845107de06ec0cc85c7070e0afc1d290b1096d01d61f781bb112a1b2c2e383870c0a00bc27485c5073a0ed42ee862e8097011c016804b00ea01f416380fd02a240a203ec07500960014023802d02a2020c039811f193101d60258005008e00ac06a802d0032242c0cc81af025632ea025c047005603540168019051a19ec08489a500e2428c02582f9011a0e9c1b380750772458c46f8aaf01da0c0c3c487970d9501c614689a50572013c33c808e80bf017c023802d00e206bc0d98fb1025632e2038c7df033221b4825405f808e0e0c0dd83ef00be017400281870fce42c43658ebc80bf011c44d836b10da320202ec019051a024c02e8052809f1d8416c81cd040a05b412182fd019a2f2a023c02b005a0064023900907de1b2c80040478106047c00c802d008e22b47f140478106047c00c83ef020e1b2c7f0402b94ee013c1f7802b008e087c02f83870d9622541d2846d065e12bc038808f037a056c0af85c50b8e42c414b829b140205fa038c0190126319a02fc3ef00321b2c7ff404f805619440238019005a0354025828d0cf604244d28c69011a260c322808e8057011c166804f074e1b2c1c4846d22b61394071802b0331013e023817b005a19ec6568239012601f40474047808e0b341b5802d009e40a40628dee809f011c4188004808f00b400c80471fc600b400c80c51bb9011e00c83ef0d96376c0628fe0805b00b4027805f043a01fc042802d012a017c02380de809f00b4053805e805b025c055801900a60024045809d009e017c038802d1a9a355c6a986c502a60652016c02d12ee017a04bc07f012d012e1b2836d05f2012a04bc05f00e20064146867b012e04244d280ed055a0be403a80d2812f017c0388019051a042430b89a48117027402f8071003218ac146867b02122694045824f00fe260c17c81c50771022e02f8071003201fc0b1404f80be022c1d386cb07b6013c1c4846d00f20cbc00d84af01ed013e045805f012e01e4027815101f6)))) (q (q (ReplayFast.packedGroup 6 0x20542388efc803b021c4a68efd01260072021c8310041009601082c914c226d44a58199052207e419881b7221d008600c8051004a013c02480430042319c1c4875b08da3074534826d02ee16d2028c04902620082027c0490086008402781311449013e6368049800200d402180210fb6278c028846d009201146c740498042010c00180510fb6036402490051a6a222c7fe4049830e29a45918043004200f46c78e79018a114c4294045806602940224043800237640008021018a1c7a020c06902e90086000802118ca0004010803d1eb6024c000803d00423d6c7e28b2304722d5c0c3822504f637640ba81f30241008600080210006375406280170215008602080491bae00940218de30e8211b400186a51b1e008460183971b4e04ac1ed81728087010c024c0331bba332c22a8dde8087009402181870e41010601280490082010c0c380cb01b60032020c93d004a01040c3814b0097032c0064049804a0cdc062804900963fa401680430e8e061c5918b571fce25bc11c8069009b1bc40ba404b804a0cdc4a68ef519f6105439d804101b63bca024ce431cf2462c738404398060314631404198060cdc619403d8002055401a402f8ea60de2016c001006a00bc0168019018a00f4020802b1a7a000c02190151116036402b4043805640bc25c833700163f0c69e902b030e059c5ab81af008614ac00480691d0606340ba810d01b640a4522800d0bda02cc44b4043a05e40b408189668083327c63a821d193a1d0407a847904b6308a01ec02f005a0064018803d008225340488c44808300b425c872d005a00f400c802f006201040a98c40808312e419584b90e821f0c048821d102a258201ec019005a00bc0188c810e9e0cdc61a403180560cdc0188f0b23164142018c003066e00ac3a78f071dd233f431380d91e0900be01680c5005e00ac82083371e06462c813402f805a031463c8caf192e462c0488c3c805b0004062802d18ee32540008ca70002105401a83c701220a3461d84fd19560734121880b037d00b6000802b2076409469f8035030e40dc8198337082a3c04359903d0e52405c0b48239005a0f6c1f38397206a11b41b4891b207100b600090250e6640da015c093004b000401a401d800200d400e8c8119221f6c10e8cc0803b000400c801d006a00942398817183e30b414682c0804b000401a8c73043a06b200ec00118de3074630847318c90056000803504b62c8a007c00f0091002600c84a500ce0292003c81500690016032804c800300040418001001200540128007005a0014315806d003a01146ff8e0700b63812002c001004a001c016800513b200746ff8e070612333a002c001002a00940038005005a007402281c11bfe016c7034005800201e40008009005e00940228c05182e1a445fe4001803200ac4ec8001000a00c401e87e5018a150a01ec28d02a6058a018c205102a024c4e084ff224209540348ec5077212aa002c001005600b400280c5066e00bc01890fb01ca12541338293222e0e5406080610fdd00c601580050002031419b8015004a00f4002802b02d608e40b3817713b2000419b8025006220c45308f511ea6084c7a04031800a00ac0b5823902ce05dc01789d9000200b40628337002a00940208be9037640fc0188213209101060168019008100f64ec802d003206bc470816902ee00f4020c1991216196439e8455204d00f60168199058e0b24489873d1e8100be4ec802d0032010c09588e11645000601589d9005a006401780050c5601544e08001091a08ac01e80412242061c0958b570495010605c80bd0ae61174336403d805600bc00289c1091a2764016822b0c5600044cf402f805600bc01284a1051a27644d2866702120ae413c82a5137500be0e6802d00b2081406184ff05fa12ac3f98804805700540128007005a00ac017803d2036406469d90230376047c80a89b90c7900f60038025005600540028019007a0b1c020811f066e2162020c041066e011e7898cff0c4e002a020c02d066e3c5201ec02d00820dac01e4041833206bc0958bea805f00ac0028025000e00b4017901b059200f60398c8a805f00ac0128007003200bc69d836b066e2262017c337004a0b24017802b000a00540038073007a010400d82c9016901060038c84807b10543598c36805f00ac0028025000e00640178337113201ca017c007192100ae003802f012632440038015005600bc01e809319121a742f685e300820e6425389f1191e09ec07840418bca077c1858962807b024c0168c8a805f00ac0128007011e00b40a9802f036a25dc2628cfe805f15ac6a8402b804a001c015808f051a269415c8153005a010483c80711aa100ae0128007012600b4645828d02a6269402782b906d6355a00ac02b005e27640168019007a011c40a84ff138208e412a846d00a64314025807b066e00542558ec480a73ae4763891b1d91012e79d8f4b12363d22023c03d005600940238df1005a411c19b80c51e0e40ac391862b1d15011e012803d005600bc4ec802d106204e402383371e863d2c0058309064e3d32023c02d1c1e020c0d08e2d06b238e201ec02f004a00f46a28831027900f6015802f09fe270411c846d1ae627646c2891b1b0500be01589d9004a00b4047800512ee360c6bd81b5227e18ac679402b804a) (ReplayFast.packedGroup 5 0x23c0078011001a001400f80010712302c23b8bfc80230004047800f002e0044002800d00620094651802100020e9c1c4846d0d960f6c0168bef184a00744568037192a32ac017801b07ae0b248bc8c3a804b003c0478005001a00c43018039074e0e243ad846d005a28b45f08a2b004a222c6178037185100e601f8477184d00c601880390dce00fe3a08cb280730e9c3ad8a25185900c60008ca3074e0e244398ca8805f02ec138401784f6005c11c82250059005e00b817102c9005e11e81af005e0c8c00b84c300720084006801d005a0b1c01840398332008200bc017005e0c540ae402f803227540b44011850e06141b68005001a05d40ef801104c605940d7819700410046010800103360ae45ee802d0d7e00c461d400d803200fc006837506da0764095400d8032004401f818716ae04ac006806903b218240688175015a0ecc05780988023001400880390053024c5ab82731645004600c812b035e061c0b4823904d2087401f8005225a18240ba801104f60e8c0008225071207a423b83ea800b00a40548005030e2c8c11c803303e601340164005800200a4054828f005e07cc09d81750e4a02fc07584bf0b1a15a4002402f806600a640a8019005200bc07980a4805f00a40178043002a00c43ed86a5196e32c439c8c9c80631f6c621402f803200a401780c5002a1c141c48a2508da0112017c019005200543828389144a11b405281371a8d00a600a801d800232943d58ca2802b00640c3804a801f023c00e8029102a00bc00a800f0042406c0248d3b0dc61dbc811402f805e061c0238720805f0054010800f009e076c6494015800200c40008015190d00a6047801d005200040178031a02e321c0238dfa8053023c00e8031001e00a4023804f1922289c64940478042003c1df833701460b1c78b80471e2900a6010800f077e00a406e4031803200bc0078c73203200c46f3404f90720082024c9b9203500be0108001001e00bc833906d036241bc0c48d4e805f0874007802f21023a740a6860b210a20d478d402f80420874007804920ea2a1c01790828093008400787471d2e2a1c74f818919d1003e007821f005a009a007c04f0092008400780510592014c5f5802106d6322a029c0730041003e010800f018a04ac35281af0fbe36aa007cbeb0042322c0dd836b0fbe0ae40078c3680a30314703404f805a379a024cdf900be008200ec021011e00740248003025606bc02787df00660314077404f805a00ca024c01d012a321200ec08f003a008400080871e220f740108001010e3c4405b906d20de288c834401d811e021c00e8043007e30da00ec087003a)) (q (ReplayFast.packedGroup 4 0x400c8035030e2d5c0098175006644b2003c0010006002401a4003800200d4006801121ee002c0098337018a000c003800118ee31d44a68c34801700cc0018011000e003400583a307260f6c0108ccd1bde06ec0f2400b804233346f68df11bde258c35e84e8800700040088035008643dc0068003001e36d40098c408007000400880350086003c00180c5006600545ff4003803200040088035000643dc006802300161ccc20a83db07260e8c0098c3b14e63112009c001006a061c5ab8040801f000401a87e50d4a00cc00a800e800f000400340118002003401a8011040a024c00d80170026070c05e401b8002003401a80f5040a059c0ba803b067e1d22008c001001a00d4008801b16ae2c8c01483650241006e000803500220cdc062801b00c631d200dc001004220c46218c3b1832241c3a38275114a1e7419484c7018d0046000801100ed005e18191210729004e000858d0b16004a008c0010032003401a8b23005600a459d863511a90036008800d0059004600c8001006a0034008818716ae04ac0d7802b2336022411e821703262f5405980171bd21a940008deb1bde37b46f88df51b2236a41998ccc802f37bc6f68df111623332008c027001a3012007c0211822303c6068bdf0c4e3022006c27b12d600041af8034800b) (q (ReplayFast.packedGroup 2 0x240b3800302d609a425580070256242400b800d02de02f409f81c28013000400c81af006a000c484800d0012002c60680331822082c60791910e79002e0108001066e00b400587df1875002e0008021005a00d419b80c500ba00840008035066e000c51b893d188e310462281b1082a30fc06783c68013) (ReplayFast.packedGroup 0 0xf40028001006a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34773 : (runProg 6 (evenMask 217) (s34773,get4 s34773 0) p34773).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1.H1 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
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
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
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
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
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
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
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
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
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
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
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
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1637 := (m.upC 31 0 [27, 15] (by decide))
  have Z1639 := (m.upC 31 0 [23, 15] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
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
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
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
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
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
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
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
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2464 := (m.upC 47 0 [45, 15] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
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
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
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
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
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
  have Z3224 := (m.upC 62 0 [60, 58, 30] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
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
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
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
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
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
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5938 := (m.poolC false [54] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5961 := (m.poolC false [3, 9] [15] 0 0 (by decide))
  have Z5963 := (m.poolC false [3, 9] [63] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5981 := (m.poolC false [3, 20] [15] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6041 := (m.poolC false [5, 12] [15] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6045 := (m.poolC false [5, 17] [15] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6053 := (m.poolC false [5, 20] [15] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 24] [63] 0 1 (by decide))
  have Z6061 := (m.poolC false [5, 33] [15] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6073 := (m.poolC false [5, 40] [15] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 53] [15] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6111 := (m.poolC false [6, 12] [63] 0 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6113 := (m.poolC false [6, 17] [15] 0 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [63] 0 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6121 := (m.poolC false [6, 20] [15] 0 0 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6129 := (m.poolC false [6, 33] [15] 0 0 (by decide))
  have Z6137 := (m.poolC false [6, 36] [15] 0 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6149 := (m.poolC false [6, 53] [15] 0 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6153 := (m.poolC false [6, 54] [15] 0 0 (by decide))
  have Z6155 := (m.poolC false [6, 54] [63] 0 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6157 := (m.poolC false [6, 57] [15] 0 0 (by decide))
  have Z6159 := (m.poolC false [6, 57] [63] 0 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6177 := (m.poolC false [9, 17] [15] 0 0 (by decide))
  have Z6185 := (m.poolC false [9, 20] [15] 0 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 24] [63] 0 1 (by decide))
  have Z6193 := (m.poolC false [9, 33] [15] 0 0 (by decide))
  have Z6201 := (m.poolC false [9, 36] [15] 0 0 (by decide))
  have Z6204 := (m.poolC false [9, 36] [63] 0 1 (by decide))
  have Z6205 := (m.poolC false [9, 40] [15] 0 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6217 := (m.poolC false [9, 54] [15] 0 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [63] 0 1 (by decide))
  have Z6221 := (m.poolC false [9, 57] [15] 0 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [15] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6229 := (m.poolC false [9, 60] [15] 0 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6301 := (m.poolC false [12, 20] [15] 0 0 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6309 := (m.poolC false [12, 33] [15] 0 0 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6311 := (m.poolC false [12, 33] [63] 0 0 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6317 := (m.poolC false [12, 36] [15] 0 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6319 := (m.poolC false [12, 36] [63] 0 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6321 := (m.poolC false [12, 40] [15] 0 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6323 := (m.poolC false [12, 40] [63] 0 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6333 := (m.poolC false [12, 54] [15] 0 0 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6335 := (m.poolC false [12, 54] [63] 0 0 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6341 := (m.poolC false [12, 58] [15] 0 0 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6343 := (m.poolC false [12, 58] [63] 0 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6353 := (m.poolC false [17, 20] [15] 0 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6357 := (m.poolC false [17, 24] [15] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 33] [15] 0 0 (by decide))
  have Z6373 := (m.poolC false [17, 40] [15] 0 0 (by decide))
  have Z6375 := (m.poolC false [17, 40] [63] 0 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6381 := (m.poolC false [17, 53] [15] 0 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6385 := (m.poolC false [17, 54] [15] 0 0 (by decide))
  have Z6387 := (m.poolC false [17, 54] [63] 0 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6389 := (m.poolC false [17, 57] [15] 0 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6397 := (m.poolC false [17, 60] [15] 0 0 (by decide))
  have Z6449 := (m.poolC false [20, 24] [15] 0 0 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6453 := (m.poolC false [20, 33] [15] 0 0 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6461 := (m.poolC false [20, 36] [15] 0 0 (by decide))
  have Z6463 := (m.poolC false [20, 36] [63] 0 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6465 := (m.poolC false [20, 40] [15] 0 0 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6477 := (m.poolC false [20, 54] [15] 0 0 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6481 := (m.poolC false [20, 57] [15] 0 0 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6485 := (m.poolC false [20, 58] [15] 0 0 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6489 := (m.poolC false [20, 60] [15] 0 0 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6493 := (m.poolC false [24, 33] [15] 0 0 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6505 := (m.poolC false [24, 40] [15] 0 0 (by decide))
  have Z6507 := (m.poolC false [24, 40] [63] 0 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6510 := (m.poolC false [24, 51] [15] 1 0 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6517 := (m.poolC false [24, 54] [15] 0 0 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 60] [15] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 36] [15] 0 0 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6549 := (m.poolC false [33, 53] [15] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6553 := (m.poolC false [33, 54] [15] 0 0 (by decide))
  have Z6557 := (m.poolC false [33, 57] [15] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6565 := (m.poolC false [33, 60] [15] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6601 := (m.poolC false [36, 40] [15] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6609 := (m.poolC false [36, 53] [15] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6617 := (m.poolC false [36, 57] [15] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6625 := (m.poolC false [36, 60] [15] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6633 := (m.poolC false [40, 53] [15] 0 0 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6637 := (m.poolC false [40, 54] [15] 0 0 (by decide))
  have Z6639 := (m.poolC false [40, 54] [63] 0 0 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6641 := (m.poolC false [40, 57] [15] 0 0 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6649 := (m.poolC false [40, 60] [15] 0 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6689 := (m.poolC false [54, 57] [15] 0 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6705 := (m.poolC false [57, 60] [15] 0 0 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 60] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 60] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 60] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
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
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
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
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 51, 60] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 60] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  intro h3 h9 h35 h50 h51 h53 h57 h66 h70 h75 h83 h99 h115
  have u3 := posOk (f:=f) (i:=3) ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mpr h3)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u35 := posOk (f:=f) (i:=35) ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mpr h35)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u83 := posOk (f:=f) (i:=83) ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mpr h83)
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u3 (R u1 Z3 1) 3)
  have u5 := (R u3 (R u1 Z8 1) 3)
  have u17 := (R u3 (R u1 Z10 1) 3)
  have u33 := (R u3 (R u1 Z11 1) 3)
  have u67 := (R u3 Z88 3)
  have u4 := (R u35 (R u3 (R u1 Z92 1) 3) 35)
  have u7 := (R u35 (R u3 (R u1 Z101 1) 3) 35)
  have u11 := (R u35 (R u3 (R u1 Z103 1) 3) 35)
  have u19 := (R u35 (R u3 (R u1 Z104 1) 3) 35)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u177 := (R (R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u53 53) u57 57)
  have u114 := (R u115 (R u113 Z2506 113) 115)
  have u117 := (R u115 (R u113 Z2511 113) 115)
  have u121 := (R u115 (R u113 Z2512 113) 115)
  have u97 := (R u115 (R u113 Z2513 113) 115)
  have u81 := (R u115 (R u113 Z2514 113) 115)
  have u116 := (R u115 (R u113 (R u83 Z2605 83) 113) 115)
  have u119 := (R u115 (R u113 (R u83 Z2614 83) 113) 115)
  have u123 := (R u115 (R u113 (R u83 Z2616 83) 113) 115)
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
  have good : Claims4 f s34773 := ⟨⟨⟨⟨⟨⟨(R u65 Z28 65),Z4921,(R Z7677 u116 116),(R u65 Z28 65)⟩,⟨(R u32 Z1215 32),Z5849,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z1967,(R (R Z6734 u4 4) u7 7),Z1967,Z1967⟩,⟨(R Z2892 u116 116),(R (R Z7133 u7 7) u119 119),(R Z2892 u116 116),(R Z2892 u116 116)⟩⟩,⟨⟨Z475,Z5145,(R Z7766 u123 123),Z475⟩,⟨(R (R Z1385 u11 11) u19 19),(R Z6121 u7 7),(R (R Z1385 u11 11) u19 19),(R (R Z1385 u11 11) u19 19)⟩,⟨Z2158,(R (R Z6837 u4 4) u123 123),Z2158,Z2158⟩,⟨Z3181,Z7238,Z3181,Z3181⟩⟩,⟨⟨Z666,Z5312,Z666,Z666⟩,⟨(R u32 Z1521 32),Z6338,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2318,(R Z6938 u70 70),Z2318,Z2318⟩,⟨Z3515,Z7437,Z3515,Z3515⟩⟩,⟨⟨(R Z1015 u4 4),Z5692,(R Z1015 u4 4),(R Z1015 u4 4)⟩,⟨(R u96 Z1658 96),(R Z6553 u119 119),(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u48 Z2465 48),(R Z7030 u70 70),(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z4734,(R Z7527 u119 119),Z4734,Z4734⟩⟩⟩,⟨⟨⟨(R u65 Z239 65),Z5001,(R Z7695 u123 123),(R u65 Z239 65)⟩,⟨Z1255,Z5942,Z1255,Z1255⟩,⟨(R Z2025 u99 99),(R Z6754 u4 4),(R Z2025 u99 99),(R Z2025 u99 99)⟩,⟨(R (R Z2996 u114 114) u121 121),(R Z7157 u7 7),(R (R Z2996 u114 114) u121 121),(R (R Z2996 u114 114) u121 121)⟩⟩,⟨⟨(R Z507 u66 66),Z5185,(R Z7832 u123 123),(R Z507 u66 66)⟩,⟨(R u32 Z1432 32),(R Z6160 u7 7),(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2180,(R Z6862 u4 4),Z2180,Z2180⟩,⟨Z3228,Z7265,Z3228,Z3228⟩⟩,⟨⟨Z720,Z5455,Z720,Z720⟩,⟨(R u96 Z1559 96),Z6381,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2343,(R Z6956 u70 70),Z2343,Z2343⟩,⟨Z3616,(R Z7462 u116 116),Z3616,Z3616⟩⟩,⟨⟨Z1076,Z5729,Z1076,Z1076⟩,⟨(R (R (R u35 (R Z1786 u33 33) 35) u51 51) u163 163),Z6628,(R (R (R u35 (R Z1786 u33 33) 35) u51 51) u163 163),(R (R (R u35 (R Z1786 u33 33) 35) u51 51) u163 163)⟩,⟨(R u112 Z2484 112),(R (R Z7051 u7 7) u123 123),(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z4769,Z7551,Z4769,Z4769⟩⟩⟩,⟨⟨⟨Z341,Z5064,(R (R Z7719 u116 116) u119 119),Z341⟩,⟨Z1317,(R (R Z6024 u4 4) u123 123),Z1317,Z1317⟩,⟨(R u112 Z2065 112),(R (R Z6789 u4 4) u119 119),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z3073,Z7188,Z3073,Z3073⟩⟩,⟨⟨(R u75 (R Z564 u67 67) 75),Z5215,(R u75 (R Z564 u67 67) 75),(R u75 (R Z564 u67 67) 75)⟩,⟨Z1475,Z6221,Z1475,Z1475⟩,⟨Z2242,(R (R Z6881 u4 4) u123 123),Z2242,Z2242⟩,⟨(R u112 (R u96 Z3309 96) 112),(R Z7283 u119 119),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨Z774,Z5526,Z774,Z774⟩,⟨(R u96 Z1601 96),Z6464,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2377 112),(R (R Z6986 u70 70) u116 116),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3735,(R Z7478 u116 116),Z3735,Z3735⟩⟩,⟨⟨Z1117,Z5757,Z1117,Z1117⟩,⟨Z1873,(R Z6672 u116 116),Z1873,Z1873⟩,⟨(R (R (R Z2755 u50 50) u53 53) u182 182),(R Z7085 u7 7),(R (R (R Z2755 u50 50) u53 53) u182 182),(R (R (R Z2755 u50 50) u53 53) u182 182)⟩,⟨Z4827,Z7633,Z4827,Z4827⟩⟩⟩,⟨⟨⟨(R Z401 u70 70),Z5097,(R Z7746 u123 123),(R Z401 u70 70)⟩,⟨Z1347,(R Z6072 u70 70),Z1347,Z1347⟩,⟨Z2116,(R Z6819 u4 4),Z2116,Z2116⟩,⟨(R (R (R Z3131 u53 53) u57 57) u189 189),(R Z7209 u116 116),(R (R (R Z3131 u53 53) u57 57) u189 189),(R (R (R Z3131 u53 53) u57 57) u189 189)⟩⟩,⟨⟨(R (R Z642 u5 5) u141 141),Z5259,(R (R Z642 u5 5) u141 141),(R (R Z642 u5 5) u141 141)⟩,⟨Z1503,Z6317,Z1503,Z1503⟩,⟨(R u112 Z2286 112),(R Z6902 u70 70),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3434,(R Z7407 u119 119),Z3434,Z3434⟩⟩,⟨⟨Z920,Z5583,Z920,Z920⟩,⟨(R u32 Z1642 32),Z6507,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2428 112),(R (R Z7014 u70 70) u123 123),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3860,(R Z7508 u119 119),Z3860,Z3860⟩⟩,⟨⟨Z1152,Z5809,Z1152,Z1152⟩,⟨Z1930,(R (R Z6714 u4 4) u70 70),Z1930,Z1930⟩,⟨Z2807,(R Z7115 u7 7),Z2807,Z2807⟩,⟨Z4897,(R Z7661 u116 116),Z4897,Z4897⟩⟩⟩⟩,⟨⟨⟨⟨Z186,Z4926,Z7681,Z186⟩,⟨(R u32 Z1221 32),Z5861,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R Z1975 u70 70),(R (R Z6740 u4 4) u7 7),(R Z1975 u70 70),(R Z1975 u70 70)⟩,⟨Z2962,(R Z7145 u7 7),Z2962,Z2962⟩⟩,⟨⟨(R (R Z482 u9 9) u138 138),Z5160,(R Z7799 u119 119),(R (R Z482 u9 9) u138 138)⟩,⟨(R u83 Z1397 83),(R Z6129 u7 7),(R u83 Z1397 83),(R u83 Z1397 83)⟩,⟨Z2165,(R (R Z6842 u4 4) u116 116),Z2165,Z2165⟩,⟨Z3190,Z7243,Z3190,Z3190⟩⟩,⟨⟨Z670,Z5389,Z670,Z670⟩,⟨(R u32 Z1531 32),(R Z6343 u123 123),(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2328,(R (R Z6942 u70 70) u119 119),Z2328,Z2328⟩,⟨Z3540,Z7441,Z3540,Z3540⟩⟩,⟨⟨(R u83 Z1021 83),Z5704,(R u83 Z1021 83),(R u83 Z1021 83)⟩,⟨(R (R (R (R Z1736 u2 2) u33 33) u50 50) u162 162),Z6565,(R (R (R (R Z1736 u2 2) u33 33) u50 50) u162 162),(R (R (R (R Z1736 u2 2) u33 33) u50 50) u162 162)⟩,⟨(R u112 Z2472 112),(R (R Z7036 u70 70) u123 123),(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z4742,Z7539,Z4742,Z4742⟩⟩⟩,⟨⟨⟨Z263,Z5036,Z7707,Z263⟩,⟨(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153),(R (R Z5960 u4 4) u7 7),(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153)⟩,⟨(R (R Z2029 u99 99) u119 119),(R Z6759 u4 4),(R (R Z2029 u99 99) u119 119),(R (R Z2029 u99 99) u119 119)⟩,⟨Z3006,(R (R (R Z7161 u7 7) u116 116) u123 123),Z3006,Z3006⟩⟩,⟨⟨(R u75 Z539 75),Z5192,(R u75 Z539 75),(R u75 Z539 75)⟩,⟨(R u96 Z1446 96),Z6177,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2184,(R Z6866 u4 4),Z2184,Z2184⟩,⟨Z3253,Z7269,Z3253,Z3253⟩⟩,⟨⟨(R (R Z745 u7 7) u11 11),Z5463,(R (R Z745 u7 7) u11 11),(R (R Z745 u7 7) u11 11)⟩,⟨(R u32 Z1573 32),(R Z6388 u119 119),(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2347,(R Z6972 u70 70),Z2347,Z2347⟩,⟨Z3620,(R Z7466 u123 123),Z3620,Z3620⟩⟩,⟨⟨(R (R Z1091 u81 81) u117 117),Z5738,(R (R Z1091 u81 81) u117 117),(R (R Z1091 u81 81) u117 117)⟩,⟨(R u35 Z1824 35),(R Z6637 u119 119),(R u35 Z1824 35),(R u35 Z1824 35)⟩,⟨Z2646,(R Z7071 u7 7),Z2646,Z2646⟩,⟨Z4774,(R (R Z7555 u116 116) u123 123),Z4774,Z4774⟩⟩⟩,⟨⟨⟨(R Z348 u67 67),Z5069,Z7724,(R Z348 u67 67)⟩,⟨Z1329,(R Z6042 u70 70),Z1329,Z1329⟩,⟨(R u112 Z2073 112),(R Z6794 u4 4),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z3078,Z7194,Z3078,Z3078⟩⟩,⟨⟨(R Z591 u4 4),Z5222,(R Z591 u4 4),(R Z591 u4 4)⟩,⟨Z1484,(R Z6228 u123 123),Z1484,Z1484⟩,⟨(R u48 Z2254 48),(R (R Z6887 u7 7) u70 70),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3335,(R (R Z7288 u119 119) u123 123),Z3335,Z3335⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5538,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u96 Z1605 96),(R Z6477 u119 119),(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2387 112),(R (R Z6990 u70 70) u123 123),(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3760,(R Z7483 u119 119),Z3760,Z3760⟩⟩,⟨⟨Z1126,Z5767,Z1126,Z1126⟩,⟨Z1899,Z6686,Z1899,Z1899⟩,⟨Z2774,(R Z7090 u7 7),Z2774,Z2774⟩,⟨Z4852,(R Z7639 u119 119),Z4852,Z4852⟩⟩⟩,⟨⟨⟨(R u65 Z437 65),Z5101,(R Z7750 u119 119),(R u65 Z437 65)⟩,⟨Z1351,(R Z6084 u70 70),Z1351,Z1351⟩,⟨(R (R Z2134 u97 97) u121 121),(R Z6824 u4 4),(R (R Z2134 u97 97) u121 121),(R (R Z2134 u97 97) u121 121)⟩,⟨(R (R Z3152 u117 117) u121 121),(R Z7213 u123 123),(R (R Z3152 u117 117) u121 121),(R (R Z3152 u117 117) u121 121)⟩⟩,⟨⟨Z647,Z5264,Z647,Z647⟩,⟨Z1507,Z6321,Z1507,Z1507⟩,⟨Z2301,(R Z6907 u70 70),Z2301,Z2301⟩,⟨Z3451,Z7423,Z3451,Z3451⟩⟩,⟨⟨(R (R (R Z933 u66 66) u81 81) u114 114),Z5624,(R (R (R Z933 u66 66) u81 81) u114 114),(R (R (R Z933 u66 66) u81 81) u114 114)⟩,⟨(R u96 Z1646 96),Z6516,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2432 112),(R (R Z7018 u70 70) u119 119),(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3864,Z7512,Z3864,Z3864⟩⟩,⟨⟨Z1177,Z5816,Z1177,Z1177⟩,⟨Z1937,(R (R Z6720 u4 4) u70 70),Z1937,Z1937⟩,⟨(R (R (R Z2813 u51 51) u53 53) u183 183),(R Z7120 u7 7),(R (R (R Z2813 u51 51) u53 53) u183 183),(R (R (R Z2813 u51 51) u53 53) u183 183)⟩,⟨Z4904,(R Z7665 u123 123),Z4904,Z4904⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z190 u66 66) u67 67),Z4930,Z7686,(R (R Z190 u66 66) u67 67)⟩,⟨(R u96 Z1236 96),Z5868,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z1980,(R (R (R Z6744 u4 4) u7 7) u119 119),Z1980,Z1980⟩,⟨(R (R (R Z2970 u50 50) u57 57) u186 186),(R Z7149 u7 7),(R (R (R Z2970 u50 50) u57 57) u186 186),(R (R (R Z2970 u50 50) u57 57) u186 186)⟩⟩,⟨⟨Z488,Z5167,(R Z7803 u116 116),Z488⟩,⟨(R u32 Z1414 32),(R (R Z6148 u7 7) u116 116),(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2169,(R (R Z6846 u4 4) u123 123),Z2169,Z2169⟩,⟨Z3205,Z7247,Z3205,Z3205⟩⟩,⟨⟨Z694,Z5416,Z694,Z694⟩,⟨(R u32 Z1535 32),Z6353,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2333,(R Z6947 u70 70),Z2333,Z2333⟩,⟨Z3572,Z7446,Z3572,Z3572⟩⟩,⟨⟨(R Z1041 u116 116),Z5713,(R Z1041 u116 116),(R Z1041 u116 116)⟩,⟨(R (R Z1760 u66 66) u97 97),(R Z6608 u116 116),(R (R Z1760 u66 66) u97 97),(R (R Z1760 u66 66) u97 97)⟩,⟨(R u112 Z2476 112),(R Z7042 u7 7),(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z4749,Z7543,Z4749,Z4749⟩⟩⟩,⟨⟨⟨(R (R (R Z272 u2 2) u5 5) u134 134),Z5053,Z7711,(R (R (R Z272 u2 2) u5 5) u134 134)⟩,⟨(R (R Z1302 u81 81) u121 121),(R Z5981 u4 4),(R (R Z1302 u81 81) u121 121),(R (R Z1302 u81 81) u121 121)⟩,⟨(R u48 Z2044 48),(R Z6779 u4 4),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R (R (R Z3021 u51 51) u57 57) u187 187),(R (R Z7165 u7 7) u123 123),(R (R (R Z3021 u51 51) u57 57) u187 187),(R (R (R Z3021 u51 51) u57 57) u187 187)⟩⟩,⟨⟨(R u75 Z545 75),Z5200,(R u75 Z545 75),(R u75 Z545 75)⟩,⟨(R u96 Z1456 96),Z6193,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u35 Z2191 35),(R (R Z6871 u4 4) u116 116),(R u35 Z2191 35),(R u35 Z2191 35)⟩,⟨(R (R Z3262 u119 119) u123 123),Z7273,(R (R Z3262 u119 119) u123 123),(R (R Z3262 u119 119) u123 123)⟩⟩,⟨⟨(R (R Z749 u7 7) u11 11),Z5477,(R (R Z749 u7 7) u11 11),(R (R Z749 u7 7) u11 11)⟩,⟨(R u32 Z1577 32),Z6397,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u48 Z2352 48),(R Z6977 u70 70),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3658,(R Z7470 u119 119),Z3658,Z3658⟩⟩,⟨⟨Z1099,Z5745,Z1099,Z1099⟩,⟨Z1859,Z6644,Z1859,Z1859⟩,⟨(R (R (R Z2650 u50 50) u51 51) u180 180),(R (R Z7076 u7 7) u116 116),(R (R (R Z2650 u50 50) u51 51) u180 180),(R (R (R Z2650 u50 50) u51 51) u180 180)⟩,⟨Z4778,(R Z7559 u123 123),Z4778,Z4778⟩⟩⟩,⟨⟨⟨Z353,Z5082,(R (R Z7728 u119 119) u123 123),Z353⟩,⟨Z1336,(R Z6048 u70 70),Z1336,Z1336⟩,⟨Z2083,(R Z6799 u4 4),Z2083,Z2083⟩,⟨Z3105,(R Z7198 u119 119),Z3105,Z3105⟩⟩,⟨⟨(R u75 Z600 75),Z5228,(R u75 Z600 75),(R u75 Z600 75)⟩,⟨Z1489,Z6302,Z1489,Z1489⟩,⟨(R u112 Z2269 112),(R (R Z6893 u7 7) u70 70),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3392,(R Z7292 u123 123),Z3392,Z3392⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5560,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1624,(R Z6485 u123 123),Z1624,Z1624⟩,⟨(R u48 Z2402 48),(R Z6996 u70 70),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3764,Z7487,Z3764,Z3764⟩⟩,⟨⟨Z1139,Z5785,Z1139,Z1139⟩,⟨(R (R Z1918 u97 97) u117 117),(R (R Z6696 u119 119) u123 123),(R (R Z1918 u97 97) u117 117),(R (R Z1918 u97 97) u117 117)⟩,⟨(R (R Z2781 u114 114) u117 117),(R Z7094 u7 7),(R (R Z2781 u114 114) u117 117),(R (R Z2781 u114 114) u117 117)⟩,⟨Z4859,Z7645,Z4859,Z4859⟩⟩⟩,⟨⟨⟨(R u75 (R u65 Z446 65) 75),Z5116,(R (R Z7755 u116 116) u119 119),(R u75 (R u65 Z446 65) 75)⟩,⟨Z1355,(R Z6098 u70 70),Z1355,Z1355⟩,⟨Z2140,(R Z6828 u4 4),Z2140,Z2140⟩,⟨(R (R Z3157 u117 117) u121 121),Z7230,(R (R Z3157 u117 117) u121 121),(R (R Z3157 u117 117) u121 121)⟩⟩,⟨⟨Z653,Z5280,Z653,Z653⟩,⟨Z1511,(R Z6326 u116 116),Z1511,Z1511⟩,⟨Z2308,(R Z6912 u70 70),Z2308,Z2308⟩,⟨Z3456,(R Z7428 u116 116),Z3456,Z3456⟩⟩,⟨⟨(R u115 (R u83 Z971 83) 115),Z5651,(R u115 (R u83 Z971 83) 115),(R u115 (R u83 Z971 83) 115)⟩,⟨(R u96 Z1650 96),Z6530,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2436 112),(R (R Z7022 u70 70) u116 116),(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3876,Z7517,Z3876,Z3876⟩⟩,⟨⟨Z1188,Z5830,Z1188,Z1188⟩,⟨Z1945,(R (R (R Z6725 u4 4) u70 70) u116 116),Z1945,Z1945⟩,⟨Z2853,(R (R Z7124 u7 7) u119 119),Z2853,Z2853⟩,⟨Z4908,(R Z7669 u119 119),Z4908,Z4908⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z232 65),Z4934,(R Z7691 u116 116),(R u65 Z232 65)⟩,⟨(R u96 Z1244 96),(R Z5879 u70 70),(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R Z2001 u7 7),(R Z6749 u4 4),(R Z2001 u7 7),(R Z2001 u7 7)⟩,⟨Z2988,(R Z7153 u7 7),Z2988,Z2988⟩⟩,⟨⟨Z498,Z5181,(R Z7817 u123 123),Z498⟩,⟨(R u32 Z1425 32),(R (R Z6155 u7 7) u119 119),(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2176,(R Z6858 u4 4),Z2176,Z2176⟩,⟨Z3210,(R Z7253 u119 119),Z3210,Z3210⟩⟩,⟨⟨Z707,Z5429,Z707,Z707⟩,⟨(R u96 Z1549 96),Z6361,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2339,(R Z6952 u70 70),Z2339,Z2339⟩,⟨Z3594,Z7450,Z3594,Z3594⟩⟩,⟨⟨(R (R (R (R Z1067 u5 5) u17 17) u53 53) u149 149),Z5723,(R (R (R (R Z1067 u5 5) u17 17) u53 53) u149 149),(R (R (R (R Z1067 u5 5) u17 17) u53 53) u149 149)⟩,⟨(R u35 Z1770 35),Z6617,(R u35 Z1770 35),(R u35 Z1770 35)⟩,⟨(R u112 Z2480 112),(R (R Z7047 u7 7) u116 116),(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z4761,Z7547,Z4761,Z4761⟩⟩⟩,⟨⟨⟨Z334,Z5058,Z7715,Z334⟩,⟨Z1307,(R (R Z6006 u4 4) u116 116),Z1307,Z1307⟩,⟨(R u48 Z2050 48),(R Z6785 u4 4),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z3054,(R (R Z7169 u7 7) u119 119),Z3054,Z3054⟩⟩,⟨⟨(R u75 (R Z559 u67 67) 75),Z5211,(R u75 (R Z559 u67 67) 75),(R u75 (R Z559 u67 67) 75)⟩,⟨Z1466,Z6208,Z1466,Z1466⟩,⟨(R u35 Z2203 35),(R (R Z6876 u4 4) u123 123),(R u35 Z2203 35),(R u35 Z2203 35)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R (R Z7279 u116 116) u119 119),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z765,Z5497,Z765,Z765⟩,⟨(R u32 Z1581 32),Z6453,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u48 Z2362 48),(R Z6981 u70 70),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3684,(R Z7474 u116 116),Z3684,Z3684⟩⟩,⟨⟨Z1104,Z5749,Z1104,Z1104⟩,⟨(R (R Z1868 u99 99) u116 116),(R (R Z6660 u116 116) u119 119),(R (R Z1868 u99 99) u116 116),(R (R Z1868 u99 99) u116 116)⟩,⟨Z2748,(R (R Z7080 u7 7) u123 123),Z2748,Z2748⟩,⟨Z4802,(R Z7563 u119 119),Z4802,Z4802⟩⟩⟩,⟨⟨⟨(R Z379 u4 4),Z5091,(R Z7732 u123 123),(R Z379 u4 4)⟩,⟨Z1340,(R Z6060 u70 70),Z1340,Z1340⟩,⟨(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169),(R Z6803 u4 4),(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169)⟩,⟨Z3121,Z7203,Z3121,Z3121⟩⟩,⟨⟨Z622,Z5241,Z622,Z622⟩,⟨Z1499,Z6309,Z1499,Z1499⟩,⟨(R u112 Z2279 112),(R (R (R Z6897 u7 7) u70 70) u119 119),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3397,Z7403,Z3397,Z3397⟩⟩,⟨⟨(R (R (R Z905 u17 17) u50 50) u146 146),Z5574,(R (R (R Z905 u17 17) u50 50) u146 146),(R (R (R Z905 u17 17) u50 50) u146 146)⟩,⟨(R u32 Z1634 32),Z6493,(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨(R u48 Z2408 48),(R Z7009 u70 70),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3830,Z7504,Z3830,Z3830⟩⟩,⟨⟨(R Z1145 u70 70),Z5792,(R Z1145 u70 70),(R Z1145 u70 70)⟩,⟨(R (R Z1923 u97 97) u117 117),Z6705,(R (R Z1923 u97 97) u117 117),(R (R Z1923 u97 97) u117 117)⟩,⟨(R Z2786 u114 114),(R Z7111 u7 7),(R Z2786 u114 114),(R Z2786 u114 114)⟩,⟨Z4884,Z7649,Z4884,Z4884⟩⟩⟩,⟨⟨⟨(R u65 Z452 65),Z5139,Z7762,(R u65 Z452 65)⟩,⟨Z1359,(R Z6112 u7 7),Z1359,Z1359⟩,⟨Z2146,(R (R Z6833 u4 4) u116 116),Z2146,Z2146⟩,⟨Z3167,(R Z7234 u119 119),Z3167,Z3167⟩⟩,⟨⟨Z659,Z5305,Z659,Z659⟩,⟨Z1516,(R Z6333 u119 119),Z1516,Z1516⟩,⟨Z2313,(R Z6932 u70 70),Z2313,Z2313⟩,⟨Z3465,(R Z7432 u123 123),Z3465,Z3465⟩⟩,⟨⟨Z1002,Z5660,Z1002,Z1002⟩,⟨(R u96 Z1654 96),Z6544,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u48 Z2458 48),(R (R Z7026 u70 70) u116 116),(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3880,Z7523,Z3880,Z3880⟩⟩,⟨⟨(R u32 Z1203 32),Z5836,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z1955,(R (R (R Z6729 u4 4) u70 70) u123 123),Z1955,Z1955⟩,⟨Z2882,(R Z7129 u7 7),Z2882,Z2882⟩,⟨Z4915,(R Z7673 u116 116),Z4915,Z4915⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u81 81) u97 97),Z4922,(R Z7678 u119 119),(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u81 81) u97 97)⟩,⟨(R u32 Z1216 32),Z5852,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R Z1972 u70 70),(R (R Z6736 u4 4) u7 7),(R Z1972 u70 70),(R Z1972 u70 70)⟩,⟨Z2946,(R Z7134 u7 7),Z2946,Z2946⟩⟩,⟨⟨Z478,Z5146,Z7767,Z478⟩,⟨(R u83 Z1388 83),(R Z6124 u7 7),(R u83 Z1388 83),(R u83 Z1388 83)⟩,⟨Z2159,(R Z6838 u4 4),Z2159,Z2159⟩,⟨Z3182,Z7240,Z3182,Z3182⟩⟩,⟨⟨Z667,Z5362,Z667,Z667⟩,⟨(R u32 Z1522 32),Z6340,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2319,(R Z6939 u70 70),Z2319,Z2319⟩,⟨Z3528,(R Z7438 u116 116),Z3528,Z3528⟩⟩,⟨⟨(R u83 Z1016 83),Z5694,(R u83 Z1016 83),(R u83 Z1016 83)⟩,⟨Z1712,Z6557,Z1712,Z1712⟩,⟨(R u48 Z2467 48),(R (R Z7031 u70 70) u119 119),(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z4736,Z7528,Z4736,Z4736⟩⟩⟩,⟨⟨⟨(R Z244 u70 70),Z5007,Z7696,(R Z244 u70 70)⟩,⟨(R (R (R Z1275 u9 9) u17 17) u153 153),(R (R Z5954 u4 4) u70 70),(R (R (R Z1275 u9 9) u17 17) u153 153),(R (R (R Z1275 u9 9) u17 17) u153 153)⟩,⟨(R (R Z2026 u99 99) u119 119),(R Z6756 u4 4),(R (R Z2026 u99 99) u119 119),(R (R Z2026 u99 99) u119 119)⟩,⟨(R (R Z2997 u114 114) u121 121),(R (R Z7158 u7 7) u116 116),(R (R Z2997 u114 114) u121 121),(R (R Z2997 u114 114) u121 121)⟩⟩,⟨⟨(R Z509 u66 66),Z5186,(R Z7836 u116 116),(R Z509 u66 66)⟩,⟨(R u96 Z1440 96),(R (R Z6164 u7 7) u123 123),(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2181,(R (R Z6863 u4 4) u116 116),Z2181,Z2181⟩,⟨Z3229,(R Z7266 u116 116),Z3229,Z3229⟩⟩,⟨⟨(R Z721 u70 70),Z5456,(R Z721 u70 70),(R Z721 u70 70)⟩,⟨(R u96 Z1560 96),Z6384,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2344,(R (R Z6957 u70 70) u123 123),Z2344,Z2344⟩,⟨Z3617,Z7463,Z3617,Z3617⟩⟩,⟨⟨Z1082,Z5730,Z1082,Z1082⟩,⟨Z1818,(R Z6632 u116 116),Z1818,Z1818⟩,⟨(R u112 Z2485 112),(R Z7052 u7 7),(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z4770,(R Z7552 u116 116),Z4770,Z4770⟩⟩⟩,⟨⟨⟨Z342,Z5066,(R (R Z7721 u116 116) u123 123),Z342⟩,⟨Z1322,(R (R Z6032 u7 7) u70 70),Z1322,Z1322⟩,⟨(R u112 Z2067 112),(R Z6790 u4 4),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z3074,Z7190,Z3074,Z3074⟩⟩,⟨⟨Z565,Z5216,Z565,Z565⟩,⟨Z1477,Z6222,Z1477,Z1477⟩,⟨(R u48 Z2243 48),(R Z6882 u4 4),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨(R u112 (R u96 Z3310 96) 112),Z7284,(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨Z777,Z5529,Z777,Z777⟩,⟨(R u96 Z1602 96),Z6465,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2378 112),(R Z6987 u70 70),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3741,(R Z7479 u119 119),Z3741,Z3741⟩⟩,⟨⟨Z1119,Z5759,Z1119,Z1119⟩,⟨(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165),(R Z6676 u119 119),(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165)⟩,⟨(R (R (R Z2756 u50 50) u53 53) u182 182),(R Z7087 u7 7),(R (R (R Z2756 u50 50) u53 53) u182 182),(R (R (R Z2756 u50 50) u53 53) u182 182)⟩,⟨Z4833,Z7635,Z4833,Z4833⟩⟩⟩,⟨⟨⟨(R Z403 u70 70),Z5098,Z7747,(R Z403 u70 70)⟩,⟨Z1348,(R Z6073 u70 70),Z1348,Z1348⟩,⟨(R (R Z2130 u97 97) u121 121),(R Z6821 u4 4),(R (R Z2130 u97 97) u121 121),(R (R Z2130 u97 97) u121 121)⟩,⟨Z3134,Z7210,Z3134,Z3134⟩⟩,⟨⟨(R (R (R Z643 u5 5) u9 9) u141 141),Z5260,(R (R (R Z643 u5 5) u9 9) u141 141),(R (R (R Z643 u5 5) u9 9) u141 141)⟩,⟨Z1504,Z6318,Z1504,Z1504⟩,⟨(R u112 Z2287 112),(R Z6903 u70 70),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3436,Z7408,Z3436,Z3436⟩⟩,⟨⟨(R (R Z930 u66 66) u81 81),Z5585,(R (R Z930 u66 66) u81 81),(R (R Z930 u66 66) u81 81)⟩,⟨(R u96 Z1643 96),Z6508,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2429 112),(R Z7015 u70 70),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3861,Z7509,Z3861,Z3861⟩⟩,⟨⟨Z1163,Z5810,Z1163,Z1163⟩,⟨Z1931,(R (R Z6716 u4 4) u70 70),Z1931,Z1931⟩,⟨(R (R (R Z2808 u51 51) u53 53) u183 183),(R (R Z7116 u7 7) u123 123),(R (R (R Z2808 u51 51) u53 53) u183 183),(R (R (R Z2808 u51 51) u53 53) u183 183)⟩,⟨Z4900,Z7662,Z4900,Z4900⟩⟩⟩⟩,⟨⟨⟨⟨Z187,Z4927,(R Z7682 u119 119),Z187⟩,⟨(R u96 Z1229 96),Z5862,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R Z1976 u70 70),(R (R Z6741 u4 4) u7 7),(R Z1976 u70 70),(R Z1976 u70 70)⟩,⟨Z2965,(R (R Z7146 u7 7) u116 116),Z2965,Z2965⟩⟩,⟨⟨(R (R (R Z483 u2 2) u9 9) u138 138),Z5163,Z7800,(R (R (R Z483 u2 2) u9 9) u138 138)⟩,⟨(R u75 Z1398 75),(R Z6137 u7 7),(R u75 Z1398 75),(R u75 Z1398 75)⟩,⟨Z2166,(R Z6843 u4 4),Z2166,Z2166⟩,⟨Z3191,(R Z7244 u119 119),Z3191,Z3191⟩⟩,⟨⟨Z671,Z5397,Z671,Z671⟩,⟨(R u32 Z1532 32),(R Z6344 u123 123),(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2329,(R Z6943 u70 70),Z2329,Z2329⟩,⟨Z3543,(R Z7442 u123 123),Z3543,Z3543⟩⟩,⟨⟨(R u83 Z1023 83),Z5706,(R u83 Z1023 83),(R u83 Z1023 83)⟩,⟨(R (R (R (R Z1737 u2 2) u33 33) u50 50) u162 162),Z6566,(R (R (R (R Z1737 u2 2) u33 33) u50 50) u162 162),(R (R (R (R Z1737 u2 2) u33 33) u50 50) u162 162)⟩,⟨(R u112 Z2473 112),(R Z7038 u7 7),(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z4743,(R Z7540 u116 116),Z4743,Z4743⟩⟩⟩,⟨⟨⟨Z267,Z5045,(R Z7708 u119 119),Z267⟩,⟨Z1281,(R Z5961 u4 4),Z1281,Z1281⟩,⟨(R u48 Z2032 48),(R (R Z6760 u4 4) u119 119),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z3009,(R (R Z7162 u7 7) u116 116),Z3009,Z3009⟩⟩,⟨⟨(R u75 Z541 75),Z5194,(R u75 Z541 75),(R u75 Z541 75)⟩,⟨(R u96 Z1450 96),Z6185,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2185,(R Z6868 u4 4),Z2185,Z2185⟩,⟨(R (R Z3258 u119 119) u123 123),(R Z7270 u123 123),(R (R Z3258 u119 119) u123 123),(R (R Z3258 u119 119) u123 123)⟩⟩,⟨⟨(R (R Z746 u7 7) u11 11),Z5464,(R (R Z746 u7 7) u11 11),(R (R Z746 u7 7) u11 11)⟩,⟨(R u32 Z1574 32),Z6389,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u48 Z2349 48),(R Z6974 u70 70),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3652,Z7467,Z3652,Z3652⟩⟩,⟨⟨(R (R Z1093 u81 81) u117 117),Z5742,(R (R Z1093 u81 81) u117 117),(R (R Z1093 u81 81) u117 117)⟩,⟨(R u35 Z1826 35),(R Z6639 u119 119),(R u35 Z1826 35),(R u35 Z1826 35)⟩,⟨Z2647,(R Z7072 u7 7),Z2647,Z2647⟩,⟨Z4775,(R Z7556 u116 116),Z4775,Z4775⟩⟩⟩,⟨⟨⟨(R Z349 u67 67),Z5070,(R Z7725 u123 123),(R Z349 u67 67)⟩,⟨Z1330,(R Z6044 u70 70),Z1330,Z1330⟩,⟨(R u112 Z2074 112),(R Z6795 u4 4),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R (R Z3099 u116 116) u123 123),Z7195,(R (R Z3099 u116 116) u123 123),(R (R Z3099 u116 116) u123 123)⟩⟩,⟨⟨(R u75 Z593 75),Z5224,(R u75 Z593 75),(R u75 Z593 75)⟩,⟨Z1485,Z6229,Z1485,Z1485⟩,⟨(R u48 Z2255 48),(R (R Z6889 u7 7) u70 70),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3337,(R Z7289 u119 119),Z3337,Z3337⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5540,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u96 Z1606 96),(R Z6480 u119 119),(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2388 112),(R Z6991 u70 70),(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3761,(R (R Z7484 u119 119) u123 123),Z3761,Z3761⟩⟩,⟨⟨Z1128,Z5777,Z1128,Z1128⟩,⟨Z1901,Z6688,Z1901,Z1901⟩,⟨Z2775,(R (R Z7091 u7 7) u119 119),Z2775,Z2775⟩,⟨Z4854,(R Z7641 u123 123),Z4854,Z4854⟩⟩⟩,⟨⟨⟨(R u65 Z440 65),Z5109,Z7751,(R u65 Z440 65)⟩,⟨Z1352,(R (R Z6086 u70 70) u119 119),Z1352,Z1352⟩,⟨(R (R Z2135 u97 97) u121 121),(R (R Z6825 u4 4) u119 119),(R (R Z2135 u97 97) u121 121),(R (R Z2135 u97 97) u121 121)⟩,⟨(R (R Z3153 u117 117) u121 121),Z7214,(R (R Z3153 u117 117) u121 121),(R (R Z3153 u117 117) u121 121)⟩⟩,⟨⟨Z650,Z5265,Z650,Z650⟩,⟨Z1508,Z6322,Z1508,Z1508⟩,⟨Z2302,(R Z6909 u70 70),Z2302,Z2302⟩,⟨Z3452,Z7424,Z3452,Z3452⟩⟩,⟨⟨(R (R (R Z934 u66 66) u81 81) u114 114),Z5631,(R (R (R Z934 u66 66) u81 81) u114 114),(R (R (R Z934 u66 66) u81 81) u114 114)⟩,⟨(R u96 Z1647 96),(R Z6517 u119 119),(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2433 112),(R Z7019 u70 70),(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3873,Z7514,Z3873,Z3873⟩⟩,⟨⟨(R u83 Z1180 83),Z5824,(R u83 Z1180 83),(R u83 Z1180 83)⟩,⟨Z1940,(R (R Z6721 u4 4) u70 70),Z1940,Z1940⟩,⟨Z2840,(R Z7121 u7 7),Z2840,Z2840⟩,⟨Z4905,Z7666,Z4905,Z4905⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z191 u66 66) u67 67),Z4931,(R Z7687 u123 123),(R (R Z191 u66 66) u67 67)⟩,⟨(R u96 Z1238 96),Z5870,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u35 Z1988 35),(R (R Z6745 u4 4) u7 7),(R u35 Z1988 35),(R u35 Z1988 35)⟩,⟨(R (R (R Z2971 u50 50) u57 57) u186 186),(R (R Z7150 u7 7) u123 123),(R (R (R Z2971 u50 50) u57 57) u186 186),(R (R (R Z2971 u50 50) u57 57) u186 186)⟩⟩,⟨⟨Z491,Z5172,Z7809,Z491⟩,⟨(R u32 Z1419 32),(R Z6149 u7 7),(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2170,(R Z6847 u4 4),Z2170,Z2170⟩,⟨Z3206,Z7249,Z3206,Z3206⟩⟩,⟨⟨Z695,Z5417,Z695,Z695⟩,⟨(R u96 Z1546 96),Z6356,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2335,(R Z6948 u70 70),Z2335,Z2335⟩,⟨Z3575,(R Z7447 u116 116),Z3575,Z3575⟩⟩,⟨⟨Z1042,Z5714,Z1042,Z1042⟩,⟨(R (R (R Z1761 u66 66) u97 97) u114 114),Z6609,(R (R (R Z1761 u66 66) u97 97) u114 114),(R (R (R Z1761 u66 66) u97 97) u114 114)⟩,⟨(R u112 Z2477 112),(R Z7043 u7 7),(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z4751,(R Z7544 u123 123),Z4751,Z4751⟩⟩⟩,⟨⟨⟨Z328,Z5055,(R Z7712 u116 116),Z328⟩,⟨(R (R Z1304 u81 81) u121 121),(R Z5986 u4 4),(R (R Z1304 u81 81) u121 121),(R (R Z1304 u81 81) u121 121)⟩,⟨(R u48 Z2045 48),(R Z6781 u4 4),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R (R (R Z3023 u51 51) u57 57) u187 187),(R Z7166 u7 7),(R (R (R Z3023 u51 51) u57 57) u187 187),(R (R (R Z3023 u51 51) u57 57) u187 187)⟩⟩,⟨⟨(R u75 Z548 75),Z5202,(R u75 Z548 75),(R u75 Z548 75)⟩,⟨(R u96 Z1457 96),Z6201,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u35 Z2197 35),(R (R (R Z6872 u4 4) u116 116) u123 123),(R u35 Z2197 35),(R u35 Z2197 35)⟩,⟨Z3264,Z7275,Z3264,Z3264⟩⟩,⟨⟨(R u75 Z761 75),Z5480,(R u75 Z761 75),(R u75 Z761 75)⟩,⟨(R u32 Z1578 32),Z6449,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2359 48),(R (R Z6978 u70 70) u119 119),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3660,Z7471,Z3660,Z3660⟩⟩,⟨⟨Z1101,Z5746,Z1101,Z1101⟩,⟨(R (R Z1865 u99 99) u116 116),(R Z6648 u123 123),(R (R Z1865 u99 99) u116 116),(R (R Z1865 u99 99) u116 116)⟩,⟨(R (R (R Z2651 u50 50) u51 51) u180 180),(R Z7077 u7 7),(R (R (R Z2651 u50 50) u51 51) u180 180),(R (R (R Z2651 u50 50) u51 51) u180 180)⟩,⟨Z4779,Z7560,Z4779,Z4779⟩⟩⟩,⟨⟨⟨(R (R Z375 u4 4) u7 7),Z5083,(R Z7729 u119 119),(R (R Z375 u4 4) u7 7)⟩,⟨Z1337,(R Z6053 u70 70),Z1337,Z1337⟩,⟨Z2084,(R (R Z6800 u4 4) u116 116),Z2084,Z2084⟩,⟨Z3108,Z7199,Z3108,Z3108⟩⟩,⟨⟨Z617,Z5236,Z617,Z617⟩,⟨Z1490,Z6304,Z1490,Z1490⟩,⟨(R u112 Z2273 112),(R (R Z6894 u7 7) u70 70),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3393,Z7399,Z3393,Z3393⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5561,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u32 Z1628 32),(R Z6488 u123 123),(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u48 Z2403 48),(R (R Z6997 u70 70) u119 119),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3827,(R Z7488 u123 123),Z3827,Z3827⟩⟩,⟨⟨(R Z1142 u70 70),Z5787,(R Z1142 u70 70),(R Z1142 u70 70)⟩,⟨(R Z1919 u97 97),(R Z6698 u119 119),(R Z1919 u97 97),(R Z1919 u97 97)⟩,⟨(R (R Z2782 u114 114) u117 117),(R Z7107 u7 7),(R (R Z2782 u114 114) u117 117),(R (R Z2782 u114 114) u117 117)⟩,⟨Z4871,(R Z7646 u116 116),Z4871,Z4871⟩⟩⟩,⟨⟨⟨(R u75 (R u65 Z447 65) 75),Z5122,(R Z7759 u119 119),(R u75 (R u65 Z447 65) 75)⟩,⟨Z1356,(R Z6100 u70 70),Z1356,Z1356⟩,⟨Z2141,(R Z6829 u4 4),Z2141,Z2141⟩,⟨Z3158,Z7231,Z3158,Z3158⟩⟩,⟨⟨Z654,Z5293,Z654,Z654⟩,⟨Z1512,(R Z6328 u116 116),Z1512,Z1512⟩,⟨Z2310,(R (R Z6913 u70 70) u119 119),Z2310,Z2310⟩,⟨Z3460,Z7429,Z3460,Z3460⟩⟩,⟨⟨(R u115 (R u83 Z980 83) 115),Z5652,(R u115 (R u83 Z980 83) 115),(R u115 (R u83 Z980 83) 115)⟩,⟨(R u96 Z1651 96),Z6532,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2437 112),(R (R (R Z7023 u70 70) u116 116) u119 119),(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3877,(R Z7518 u119 119),Z3877,Z3877⟩⟩,⟨⟨(R u83 Z1191 83),Z5831,(R u83 Z1191 83),(R u83 Z1191 83)⟩,⟨Z1948,(R (R Z6726 u4 4) u70 70),Z1948,Z1948⟩,⟨Z2864,(R Z7125 u7 7),Z2864,Z2864⟩,⟨Z4910,Z7670,Z4910,Z4910⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z233 65),Z4935,Z7692,(R u65 Z233 65)⟩,⟨(R u96 Z1245 96),Z5887,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2007,(R Z6750 u4 4),Z2007,Z2007⟩,⟨Z2991,(R (R Z7154 u7 7) u119 119),Z2991,Z2991⟩⟩,⟨⟨Z501,Z5182,(R (R Z7819 u116 116) u119 119),Z501⟩,⟨(R u32 Z1426 32),(R (R Z6156 u7 7) u119 119),(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2177,(R (R Z6859 u4 4) u119 119),Z2177,Z2177⟩,⟨Z3211,Z7254,Z3211,Z3211⟩⟩,⟨⟨Z716,Z5432,Z716,Z716⟩,⟨(R u96 Z1556 96),Z6373,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2340,(R (R Z6953 u70 70) u116 116),Z2340,Z2340⟩,⟨Z3595,(R Z7451 u123 123),Z3595,Z3595⟩⟩,⟨⟨(R (R (R (R Z1068 u5 5) u17 17) u53 53) u149 149),Z5724,(R (R (R (R Z1068 u5 5) u17 17) u53 53) u149 149),(R (R (R (R Z1068 u5 5) u17 17) u53 53) u149 149)⟩,⟨(R u35 (R u3 Z1772 3) 35),Z6620,(R u35 (R u3 Z1772 3) 35),(R u35 (R u3 Z1772 3) 35)⟩,⟨(R u112 Z2481 112),(R Z7048 u7 7),(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z4763,(R Z7548 u119 119),Z4763,Z4763⟩⟩⟩,⟨⟨⟨Z335,Z5060,(R Z7716 u123 123),Z335⟩,⟨Z1312,(R (R Z6008 u4 4) u116 116),Z1312,Z1312⟩,⟨(R u112 Z2058 112),(R Z6786 u4 4),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z3055,(R (R Z7170 u7 7) u123 123),Z3055,Z3055⟩⟩,⟨⟨(R u75 (R Z560 u67 67) 75),Z5212,(R u75 (R Z560 u67 67) 75),(R u75 (R Z560 u67 67) 75)⟩,⟨Z1471,(R Z6212 u116 116),Z1471,Z1471⟩,⟨(R u75 Z2219 75),(R Z6877 u4 4),(R u75 Z2219 75),(R u75 Z2219 75)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R Z7280 u116 116),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨(R u75 Z767 75),Z5501,(R u75 Z767 75),(R u75 Z767 75)⟩,⟨(R u32 Z1582 32),Z6456,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2364 48),(R Z6982 u70 70),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3708,(R (R Z7475 u116 116) u119 119),Z3708,Z3708⟩⟩,⟨⟨Z1105,Z5750,Z1105,Z1105⟩,⟨(R (R Z1869 u99 99) u116 116),(R Z6664 u116 116),(R (R Z1869 u99 99) u116 116),(R (R Z1869 u99 99) u116 116)⟩,⟨Z2749,(R Z7081 u7 7),Z2749,Z2749⟩,⟨Z4803,(R Z7564 u123 123),Z4803,Z4803⟩⟩⟩,⟨⟨⟨Z385,Z5092,(R Z7742 u116 116),Z385⟩,⟨Z1341,(R Z6061 u70 70),Z1341,Z1341⟩,⟨(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169),(R (R Z6804 u4 4) u123 123),(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169)⟩,⟨(R (R (R Z3126 u53 53) u57 57) u189 189),Z7205,(R (R (R Z3126 u53 53) u57 57) u189 189),(R (R (R Z3126 u53 53) u57 57) u189 189)⟩⟩,⟨⟨Z628,Z5242,Z628,Z628⟩,⟨Z1500,Z6310,Z1500,Z1500⟩,⟨(R u112 Z2280 112),(R (R Z6898 u7 7) u70 70),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3399,Z7404,Z3399,Z3399⟩⟩,⟨⟨(R (R (R (R Z906 u2 2) u17 17) u50 50) u146 146),Z5576,(R (R (R (R Z906 u2 2) u17 17) u50 50) u146 146),(R (R (R (R Z906 u2 2) u17 17) u50 50) u146 146)⟩,⟨(R u32 Z1636 32),Z6494,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u48 Z2410 48),(R (R Z7010 u70 70) u116 116),(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3831,Z7505,Z3831,Z3831⟩⟩,⟨⟨(R Z1146 u70 70),Z5794,(R Z1146 u70 70),(R Z1146 u70 70)⟩,⟨Z1924,Z6708,Z1924,Z1924⟩,⟨Z2795,(R (R Z7112 u7 7) u116 116),Z2795,Z2795⟩,⟨Z4888,(R Z7650 u123 123),Z4888,Z4888⟩⟩⟩,⟨⟨⟨Z459,Z5141,(R Z7763 u119 119),Z459⟩,⟨Z1360,(R Z6113 u7 7),Z1360,Z1360⟩,⟨Z2151,(R Z6834 u4 4),Z2151,Z2151⟩,⟨Z3175,Z7235,Z3175,Z3175⟩⟩,⟨⟨Z663,Z5306,Z663,Z663⟩,⟨Z1517,(R Z6334 u119 119),Z1517,Z1517⟩,⟨Z2314,(R Z6934 u70 70),Z2314,Z2314⟩,⟨Z3509,Z7433,Z3509,Z3509⟩⟩,⟨⟨Z1004,Z5662,Z1004,Z1004⟩,⟨(R u96 Z1655 96),(R Z6548 u116 116),(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u48 Z2460 48),(R (R Z7027 u70 70) u119 119),(R u48 Z2460 48),(R u48 Z2460 48)⟩,⟨Z3881,Z7524,Z3881,Z3881⟩⟩,⟨⟨(R u32 Z1206 32),Z5837,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z1956,(R (R Z6730 u4 4) u70 70),Z1956,Z1956⟩,⟨(R (R Z2887 u116 116) u119 119),(R Z7130 u7 7),(R (R Z2887 u116 116) u119 119),(R (R Z2887 u116 116) u119 119)⟩,⟨Z4916,(R (R Z7674 u116 116) u119 119),Z4916,Z4916⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z184,Z4923,Z7679,Z184⟩,⟨(R u32 Z1218 32),Z5857,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R Z1973 u70 70),(R (R Z6737 u4 4) u7 7),(R Z1973 u70 70),(R Z1973 u70 70)⟩,⟨Z2958,(R (R Z7135 u7 7) u123 123),Z2958,Z2958⟩⟩,⟨⟨(R (R (R Z480 u2 2) u9 9) u138 138),Z5147,(R Z7768 u123 123),(R (R (R Z480 u2 2) u9 9) u138 138)⟩,⟨(R u75 Z1389 75),(R Z6126 u7 7),(R u75 Z1389 75),(R u75 Z1389 75)⟩,⟨Z2162,(R Z6840 u4 4),Z2162,Z2162⟩,⟨Z3184,Z7241,Z3184,Z3184⟩⟩,⟨⟨Z668,Z5372,Z668,Z668⟩,⟨(R u32 Z1523 32),(R Z6341 u123 123),(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2326,(R (R Z6940 u70 70) u116 116),Z2326,Z2326⟩,⟨Z3531,Z7439,Z3531,Z3531⟩⟩,⟨⟨(R u83 Z1017 83),Z5697,(R u83 Z1017 83),(R u83 Z1017 83)⟩,⟨Z1723,Z6560,Z1723,Z1723⟩,⟨(R u48 Z2469 48),(R (R (R Z7032 u70 70) u119 119) u123 123),(R u48 Z2469 48),(R u48 Z2469 48)⟩,⟨Z4737,(R Z7529 u123 123),Z4737,Z4737⟩⟩⟩,⟨⟨⟨Z261,Z5015,Z7705,Z261⟩,⟨(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153),(R (R Z5956 u4 4) u70 70),(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153)⟩,⟨(R Z2027 u119 119),(R Z6757 u4 4),(R Z2027 u119 119),(R Z2027 u119 119)⟩,⟨(R Z2998 u114 114),(R (R (R Z7159 u7 7) u116 116) u119 119),(R Z2998 u114 114),(R Z2998 u114 114)⟩⟩,⟨⟨(R Z510 u66 66),Z5189,(R Z7848 u123 123),(R Z510 u66 66)⟩,⟨(R u96 Z1444 96),(R Z6168 u7 7),(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2182,(R Z6864 u4 4),Z2182,Z2182⟩,⟨Z3234,Z7267,Z3234,Z3234⟩⟩,⟨⟨(R Z723 u70 70),Z5459,(R Z723 u70 70),(R Z723 u70 70)⟩,⟨(R u96 Z1561 96),(R Z6385 u119 119),(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2345,(R Z6958 u70 70),Z2345,Z2345⟩,⟨Z3618,(R Z7464 u119 119),Z3618,Z3618⟩⟩,⟨⟨(R Z1089 u81 81),Z5731,(R Z1089 u81 81),(R Z1089 u81 81)⟩,⟨(R u35 Z1820 35),Z6633,(R u35 Z1820 35),(R u35 Z1820 35)⟩,⟨(R u112 Z2487 112),(R Z7068 u7 7),(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z4771,(R (R Z7553 u116 116) u119 119),Z4771,Z4771⟩⟩⟩,⟨⟨⟨Z346,Z5067,(R Z7722 u116 116),Z346⟩,⟨Z1325,(R Z6036 u70 70),Z1325,Z1325⟩,⟨(R u112 Z2070 112),(R (R Z6791 u4 4) u123 123),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z3075,Z7191,Z3075,Z3075⟩⟩,⟨⟨(R Z588 u11 11),Z5217,(R Z588 u11 11),(R Z588 u11 11)⟩,⟨Z1481,Z6224,Z1481,Z1481⟩,⟨(R u48 Z2248 48),(R (R Z6884 u7 7) u70 70),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3331,(R Z7285 u123 123),Z3331,Z3331⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5531,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u96 Z1603 96),(R Z6472 u116 116),(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2385 112),(R (R Z6988 u70 70) u119 119),(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3758,(R Z7481 u123 123),Z3758,Z3758⟩⟩,⟨⟨Z1122,Z5760,Z1122,Z1122⟩,⟨(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165),Z6680,(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165)⟩,⟨(R (R (R Z2757 u50 50) u53 53) u182 182),(R Z7088 u7 7),(R (R (R Z2757 u50 50) u53 53) u182 182),(R (R (R Z2757 u50 50) u53 53) u182 182)⟩,⟨Z4848,Z7636,Z4848,Z4848⟩⟩⟩,⟨⟨⟨(R Z405 u70 70),Z5099,(R Z7748 u116 116),(R Z405 u70 70)⟩,⟨Z1349,(R (R Z6080 u70 70) u116 116),Z1349,Z1349⟩,⟨(R Z2131 u97 97),(R Z6822 u4 4),(R Z2131 u97 97),(R Z2131 u97 97)⟩,⟨Z3141,(R Z7211 u119 119),Z3141,Z3141⟩⟩,⟨⟨(R (R (R Z644 u5 5) u9 9) u141 141),Z5261,(R (R (R Z644 u5 5) u9 9) u141 141),(R (R (R Z644 u5 5) u9 9) u141 141)⟩,⟨Z1505,Z6319,Z1505,Z1505⟩,⟨Z2295,(R Z6905 u70 70),Z2295,Z2295⟩,⟨Z3437,(R Z7409 u123 123),Z3437,Z3437⟩⟩,⟨⟨(R (R Z931 u81 81) u114 114),Z5586,(R (R Z931 u81 81) u114 114),(R (R Z931 u81 81) u114 114)⟩,⟨(R u96 Z1644 96),(R Z6510 u116 116),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2430 112),(R (R Z7016 u70 70) u116 116),(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3862,(R Z7510 u123 123),Z3862,Z3862⟩⟩,⟨⟨(R (R Z1173 u7 7) u19 19),Z5813,(R (R Z1173 u7 7) u19 19),(R (R Z1173 u7 7) u19 19)⟩,⟨Z1932,(R (R Z6717 u4 4) u70 70),Z1932,Z1932⟩,⟨(R (R (R Z2809 u51 51) u53 53) u183 183),(R Z7117 u7 7),(R (R (R Z2809 u51 51) u53 53) u183 183),(R (R (R Z2809 u51 51) u53 53) u183 183)⟩,⟨Z4902,(R Z7663 u119 119),Z4902,Z4902⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z188 u66 66) u67 67),Z4928,(R (R Z7683 u119 119) u123 123),(R (R Z188 u66 66) u67 67)⟩,⟨(R u96 Z1232 96),Z5865,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z1977,(R (R (R Z6742 u4 4) u7 7) u116 116),Z1977,Z1977⟩,⟨(R (R (R Z2967 u50 50) u57 57) u186 186),(R Z7147 u7 7),(R (R (R Z2967 u50 50) u57 57) u186 186),(R (R (R Z2967 u50 50) u57 57) u186 186)⟩⟩,⟨⟨(R (R (R Z484 u2 2) u9 9) u138 138),Z5164,(R Z7801 u123 123),(R (R (R Z484 u2 2) u9 9) u138 138)⟩,⟨(R u83 (R u75 Z1400 75) 83),(R Z6140 u7 7),(R u83 (R u75 Z1400 75) 83),(R u83 (R u75 Z1400 75) 83)⟩,⟨Z2167,(R (R Z6844 u4 4) u119 119),Z2167,Z2167⟩,⟨Z3192,Z7245,Z3192,Z3192⟩⟩,⟨⟨Z676,Z5406,Z676,Z676⟩,⟨(R u32 Z1533 32),Z6346,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2331,(R (R Z6944 u70 70) u123 123),Z2331,Z2331⟩,⟨Z3564,Z7443,Z3564,Z3564⟩⟩,⟨⟨Z1027,Z5707,Z1027,Z1027⟩,⟨Z1749,Z6601,Z1749,Z1749⟩,⟨(R u112 Z2474 112),(R Z7039 u7 7),(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z4745,Z7541,Z4745,Z4745⟩⟩⟩,⟨⟨⟨(R (R (R Z268 u2 2) u5 5) u134 134),Z5046,Z7709,(R (R (R Z268 u2 2) u5 5) u134 134)⟩,⟨Z1286,(R Z5963 u4 4),Z1286,Z1286⟩,⟨(R u48 Z2038 48),(R Z6761 u4 4),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z3018,(R (R Z7163 u7 7) u119 119),Z3018,Z3018⟩⟩,⟨⟨(R u75 Z542 75),Z5197,(R u75 Z542 75),(R u75 Z542 75)⟩,⟨(R u96 Z1451 96),Z6190,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2188,(R (R Z6869 u4 4) u116 116),Z2188,Z2188⟩,⟨(R (R Z3259 u119 119) u123 123),Z7271,(R (R Z3259 u119 119) u123 123),(R (R Z3259 u119 119) u123 123)⟩⟩,⟨⟨(R Z747 u11 11),Z5473,(R Z747 u11 11),(R Z747 u11 11)⟩,⟨(R u32 Z1575 32),Z6392,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2350 48),(R Z6975 u70 70),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3654,(R Z7468 u116 116),Z3654,Z3654⟩⟩,⟨⟨(R (R Z1094 u81 81) u117 117),Z5743,(R (R Z1094 u81 81) u117 117),(R (R Z1094 u81 81) u117 117)⟩,⟨(R Z1844 u4 4),(R Z6640 u119 119),(R Z1844 u4 4),(R Z1844 u4 4)⟩,⟨Z2648,(R Z7074 u7 7),Z2648,Z2648⟩,⟨Z4776,(R Z7557 u119 119),Z4776,Z4776⟩⟩⟩,⟨⟨⟨(R Z351 u67 67),Z5071,Z7726,(R Z351 u67 67)⟩,⟨Z1333,(R Z6045 u70 70),Z1333,Z1333⟩,⟨(R u112 Z2076 112),(R Z6796 u4 4),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R Z3101 u123 123),(R Z7196 u116 116),(R Z3101 u123 123),(R Z3101 u123 123)⟩⟩,⟨⟨(R u75 Z595 75),Z5225,(R u75 Z595 75),(R u75 Z595 75)⟩,⟨Z1486,Z6294,Z1486,Z1486⟩,⟨(R u48 Z2259 48),(R (R Z6890 u7 7) u70 70),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3339,(R Z7290 u123 123),Z3339,Z3339⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5541,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u96 Z1607 96),Z6481,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2389 112),(R Z6993 u70 70),(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3762,(R Z7485 u119 119),Z3762,Z3762⟩⟩,⟨⟨Z1130,Z5778,Z1130,Z1130⟩,⟨Z1906,(R Z6689 u119 119),Z1906,Z1906⟩,⟨Z2776,(R Z7092 u7 7),Z2776,Z2776⟩,⟨Z4857,Z7642,Z4857,Z4857⟩⟩⟩,⟨⟨⟨(R u65 Z441 65),Z5111,(R Z7752 u123 123),(R u65 Z441 65)⟩,⟨Z1353,(R (R Z6088 u70 70) u119 119),Z1353,Z1353⟩,⟨Z2136,(R Z6826 u4 4),Z2136,Z2136⟩,⟨(R Z3155 u117 117),Z7227,(R Z3155 u117 117),(R Z3155 u117 117)⟩⟩,⟨⟨Z651,Z5266,Z651,Z651⟩,⟨Z1509,Z6323,Z1509,Z1509⟩,⟨Z2306,(R Z6910 u70 70),Z2306,Z2306⟩,⟨Z3454,Z7426,Z3454,Z3454⟩⟩,⟨⟨(R u83 Z967 83),Z5640,(R u83 Z967 83),(R u83 Z967 83)⟩,⟨(R u96 Z1648 96),(R Z6520 u119 119),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2434 112),(R (R Z7020 u70 70) u123 123),(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3874,Z7515,Z3874,Z3874⟩⟩,⟨⟨(R u83 Z1185 83),Z5827,(R u83 Z1185 83),(R u83 Z1185 83)⟩,⟨Z1942,(R (R Z6723 u4 4) u70 70),Z1942,Z1942⟩,⟨Z2841,(R (R Z7122 u7 7) u116 116),Z2841,Z2841⟩,⟨Z4906,(R Z7667 u116 116),Z4906,Z4906⟩⟩⟩⟩,⟨⟨⟨⟨(R Z192 u67 67),Z4932,Z7689,(R Z192 u67 67)⟩,⟨(R u96 Z1241 96),Z5871,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u35 Z1989 35),(R (R (R Z6746 u4 4) u7 7) u123 123),(R u35 Z1989 35),(R u35 Z1989 35)⟩,⟨Z2984,(R Z7151 u7 7),Z2984,Z2984⟩⟩,⟨⟨Z495,Z5173,(R Z7814 u119 119),Z495⟩,⟨(R u32 Z1420 32),(R Z6152 u7 7),(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2171,(R Z6856 u4 4),Z2171,Z2171⟩,⟨Z3207,Z7250,Z3207,Z3207⟩⟩,⟨⟨Z697,Z5420,Z697,Z697⟩,⟨(R u96 Z1547 96),Z6357,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2337,(R Z6949 u70 70),Z2337,Z2337⟩,⟨Z3579,Z7448,Z3579,Z3579⟩⟩,⟨⟨Z1044,Z5716,Z1044,Z1044⟩,⟨(R (R (R Z1762 u66 66) u97 97) u114 114),Z6612,(R (R (R Z1762 u66 66) u97 97) u114 114),(R (R (R Z1762 u66 66) u97 97) u114 114)⟩,⟨(R u112 Z2478 112),(R Z7045 u7 7),(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z4757,Z7545,Z4757,Z4757⟩⟩⟩,⟨⟨⟨Z329,Z5056,Z7713,Z329⟩,⟨(R (R Z1305 u81 81) u121 121),(R Z5990 u4 4),(R (R Z1305 u81 81) u121 121),(R (R Z1305 u81 81) u121 121)⟩,⟨(R u48 Z2047 48),(R Z6782 u4 4),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R (R (R Z3025 u51 51) u57 57) u187 187),(R (R Z7167 u7 7) u119 119),(R (R (R Z3025 u51 51) u57 57) u187 187),(R (R (R Z3025 u51 51) u57 57) u187 187)⟩⟩,⟨⟨(R u75 Z550 75),Z5203,(R u75 Z550 75),(R u75 Z550 75)⟩,⟨(R u96 Z1458 96),Z6204,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u35 Z2200 35),(R (R Z6873 u4 4) u116 116),(R u35 Z2200 35),(R u35 Z2200 35)⟩,⟨(R u48 (R u32 Z3274 32) 48),Z7277,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨(R u75 Z762 75),Z5484,(R u75 Z762 75),(R u75 Z762 75)⟩,⟨(R u32 Z1579 32),Z6450,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u48 Z2360 48),(R Z6979 u70 70),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3672,(R Z7472 u123 123),Z3672,Z3672⟩⟩,⟨⟨Z1102,Z5747,Z1102,Z1102⟩,⟨(R Z1866 u99 99),Z6649,(R Z1866 u99 99),(R Z1866 u99 99)⟩,⟨(R (R (R Z2652 u50 50) u51 51) u180 180),(R (R Z7078 u7 7) u119 119),(R (R (R Z2652 u50 50) u51 51) u180 180),(R (R (R Z2652 u50 50) u51 51) u180 180)⟩,⟨Z4780,(R Z7561 u119 119),Z4780,Z4780⟩⟩⟩,⟨⟨⟨(R Z377 u7 7),Z5089,(R Z7730 u123 123),(R Z377 u7 7)⟩,⟨Z1338,(R Z6056 u70 70),Z1338,Z1338⟩,⟨(R (R (R Z2105 u9 9) u33 33) u169 169),(R Z6801 u4 4),(R (R (R Z2105 u9 9) u33 33) u169 169),(R (R (R Z2105 u9 9) u33 33) u169 169)⟩,⟨Z3109,(R Z7200 u123 123),Z3109,Z3109⟩⟩,⟨⟨Z618,Z5237,Z618,Z618⟩,⟨Z1497,Z6306,Z1497,Z1497⟩,⟨(R u112 Z2274 112),(R (R (R Z6895 u7 7) u70 70) u116 116),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3394,Z7400,Z3394,Z3394⟩⟩,⟨⟨Z883,Z5564,Z883,Z883⟩,⟨(R u32 Z1630 32),Z6489,(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨(R u48 Z2404 48),(R (R Z6999 u70 70) u123 123),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3828,Z7501,Z3828,Z3828⟩⟩,⟨⟨Z1143,Z5788,Z1143,Z1143⟩,⟨(R (R Z1920 u97 97) u117 117),(R Z6700 u119 119),(R (R Z1920 u97 97) u117 117),(R (R Z1920 u97 97) u117 117)⟩,⟨(R (R Z2783 u114 114) u117 117),(R Z7108 u7 7),(R (R Z2783 u114 114) u117 117),(R (R Z2783 u114 114) u117 117)⟩,⟨Z4874,Z7647,Z4874,Z4874⟩⟩⟩,⟨⟨⟨(R u65 Z449 65),Z5137,Z7760,(R u65 Z449 65)⟩,⟨Z1357,(R Z6110 u7 7),Z1357,Z1357⟩,⟨Z2144,(R Z6831 u4 4),Z2144,Z2144⟩,⟨Z3163,(R Z7232 u116 116),Z3163,Z3163⟩⟩,⟨⟨Z657,Z5303,Z657,Z657⟩,⟨Z1513,Z6330,Z1513,Z1513⟩,⟨Z2311,(R (R Z6915 u70 70) u123 123),Z2311,Z2311⟩,⟨Z3462,(R Z7430 u119 119),Z3462,Z3462⟩⟩,⟨⟨(R u83 (R (R Z983 u67 67) u81 81) 83),Z5653,(R u83 (R (R Z983 u67 67) u81 81) 83),(R u83 (R (R Z983 u67 67) u81 81) 83)⟩,⟨(R u96 Z1652 96),Z6537,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u48 Z2456 48),(R (R Z7024 u70 70) u116 116),(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3878,(R Z7520 u123 123),Z3878,Z3878⟩⟩,⟨⟨(R Z1198 u119 119),Z5833,(R Z1198 u119 119),(R Z1198 u119 119)⟩,⟨Z1951,(R (R (R Z6727 u4 4) u70 70) u119 119),Z1951,Z1951⟩,⟨Z2865,(R (R Z7126 u7 7) u123 123),Z2865,Z2865⟩,⟨Z4911,(R Z7671 u123 123),Z4911,Z4911⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z237 65),Z4936,(R Z7693 u119 119),(R u65 Z237 65)⟩,⟨(R u96 Z1247 96),Z5895,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2018,(R Z6752 u4 4),Z2018,Z2018⟩,⟨(R (R Z2993 u114 114) u121 121),(R Z7155 u7 7),(R (R Z2993 u114 114) u121 121),(R (R Z2993 u114 114) u121 121)⟩⟩,⟨⟨Z504,Z5183,Z7826,Z504⟩,⟨(R u32 Z1430 32),(R Z6157 u7 7),(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2178,(R Z6860 u4 4),Z2178,Z2178⟩,⟨Z3222,(R Z7255 u123 123),Z3222,Z3222⟩⟩,⟨⟨(R Z718 u70 70),Z5439,(R Z718 u70 70),(R Z718 u70 70)⟩,⟨(R u96 Z1557 96),Z6375,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2341,(R Z6954 u70 70),Z2341,Z2341⟩,⟨Z3614,Z7452,Z3614,Z3614⟩⟩,⟨⟨Z1070,Z5727,Z1070,Z1070⟩,⟨(R u35 (R u3 Z1774 3) 35),(R Z6624 u123 123),(R u35 (R u3 Z1774 3) 35),(R u35 (R u3 Z1774 3) 35)⟩,⟨(R u112 Z2482 112),(R (R Z7049 u7 7) u119 119),(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z4767,Z7549,Z4767,Z4767⟩⟩⟩,⟨⟨⟨Z336,Z5062,Z7717,Z336⟩,⟨Z1315,(R Z6012 u4 4),Z1315,Z1315⟩,⟨(R u112 Z2061 112),(R (R Z6787 u4 4) u116 116),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z3060,(R Z7171 u7 7),Z3060,Z3060⟩⟩,⟨⟨(R u75 (R Z562 u67 67) 75),Z5213,(R u75 (R Z562 u67 67) 75),(R u75 (R Z562 u67 67) 75)⟩,⟨Z1472,(R Z6217 u119 119),Z1472,Z1472⟩,⟨(R u75 Z2228 75),(R (R Z6878 u4 4) u119 119),(R u75 Z2228 75),(R u75 Z2228 75)⟩,⟨(R u112 (R u96 Z3300 96) 112),(R (R Z7281 u116 116) u123 123),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨(R u75 Z768 75),Z5505,(R u75 Z768 75),(R u75 Z768 75)⟩,⟨(R u96 Z1599 96),Z6461,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2375 112),(R Z6984 u70 70),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3710,(R Z7476 u116 116),Z3710,Z3710⟩⟩,⟨⟨Z1114,Z5751,Z1114,Z1114⟩,⟨(R Z1870 u116 116),(R (R Z6668 u116 116) u123 123),(R Z1870 u116 116),(R Z1870 u116 116)⟩,⟨Z2750,(R Z7083 u7 7),Z2750,Z2750⟩,⟨Z4806,Z7565,Z4806,Z4806⟩⟩⟩,⟨⟨⟨Z386,Z5095,Z7743,Z386⟩,⟨Z1342,(R Z6062 u70 70),Z1342,Z1342⟩,⟨Z2110,(R Z6805 u4 4),Z2110,Z2110⟩,⟨(R (R (R Z3127 u53 53) u57 57) u189 189),Z7207,(R (R (R Z3127 u53 53) u57 57) u189 189),(R (R (R Z3127 u53 53) u57 57) u189 189)⟩⟩,⟨⟨Z634,Z5257,Z634,Z634⟩,⟨Z1501,Z6311,Z1501,Z1501⟩,⟨(R u112 Z2281 112),(R (R (R Z6899 u7 7) u70 70) u123 123),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3432,(R Z7405 u116 116),Z3432,Z3432⟩⟩,⟨⟨(R (R (R (R Z907 u2 2) u17 17) u50 50) u146 146),Z5580,(R (R (R (R Z907 u2 2) u17 17) u50 50) u146 146),(R (R (R (R Z907 u2 2) u17 17) u50 50) u146 146)⟩,⟨(R u32 Z1637 32),Z6502,(R u32 Z1637 32),(R u32 Z1637 32)⟩,⟨(R u48 Z2411 48),(R Z7011 u70 70),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3832,(R Z7506 u116 116),Z3832,Z3832⟩⟩,⟨⟨(R Z1147 u70 70),Z5801,(R Z1147 u70 70),(R Z1147 u70 70)⟩,⟨Z1927,(R Z6712 u123 123),Z1927,Z1927⟩,⟨Z2796,(R Z7113 u7 7),Z2796,Z2796⟩,⟨Z4892,Z7651,Z4892,Z4892⟩⟩⟩,⟨⟨⟨Z471,Z5143,(R (R Z7764 u119 119) u123 123),Z471⟩,⟨Z1364,(R Z6115 u7 7),Z1364,Z1364⟩,⟨Z2153,(R (R Z6835 u4 4) u119 119),Z2153,Z2153⟩,⟨Z3176,(R Z7236 u123 123),Z3176,Z3176⟩⟩,⟨⟨Z664,Z5309,Z664,Z664⟩,⟨Z1518,(R Z6335 u119 119),Z1518,Z1518⟩,⟨Z2315,(R Z6935 u70 70),Z2315,Z2315⟩,⟨Z3510,Z7434,Z3510,Z3510⟩⟩,⟨⟨(R (R Z1010 u4 4) u19 19),Z5671,(R (R Z1010 u4 4) u19 19),(R (R Z1010 u4 4) u19 19)⟩,⟨(R u96 Z1656 96),Z6549,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u48 Z2462 48),(R Z7028 u70 70),(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3883,(R Z7525 u116 116),Z3883,Z3883⟩⟩,⟨⟨(R u32 Z1209 32),Z5841,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z1958,(R (R Z6731 u4 4) u7 7),Z1958,Z1958⟩,⟨(R (R Z2888 u116 116) u119 119),(R (R Z7131 u7 7) u116 116),(R (R Z2888 u116 116) u119 119),(R (R Z2888 u116 116) u119 119)⟩,⟨Z4917,(R Z7675 u116 116),Z4917,Z4917⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z185,Z4924,(R Z7680 u123 123),Z185⟩,⟨(R u32 Z1219 32),Z5859,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R Z1974 u70 70),(R (R Z6738 u4 4) u7 7),(R Z1974 u70 70),(R Z1974 u70 70)⟩,⟨Z2959,(R Z7136 u7 7),Z2959,Z2959⟩⟩,⟨⟨(R (R (R Z481 u2 2) u9 9) u138 138),Z5148,Z7798,(R (R (R Z481 u2 2) u9 9) u138 138)⟩,⟨(R u83 (R u75 Z1394 75) 83),(R Z6128 u7 7),(R u83 (R u75 Z1394 75) 83),(R u83 (R u75 Z1394 75) 83)⟩,⟨Z2164,(R Z6841 u4 4),Z2164,Z2164⟩,⟨Z3189,(R Z7242 u116 116),Z3189,Z3189⟩⟩,⟨⟨Z669,Z5381,Z669,Z669⟩,⟨(R u32 Z1530 32),(R Z6342 u123 123),(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨Z2327,(R Z6941 u70 70),Z2327,Z2327⟩,⟨Z3536,(R Z7440 u119 119),Z3536,Z3536⟩⟩,⟨⟨(R u83 Z1018 83),Z5701,(R u83 Z1018 83),(R u83 Z1018 83)⟩,⟨(R (R (R (R Z1735 u2 2) u33 33) u50 50) u162 162),(R Z6564 u123 123),(R (R (R (R Z1735 u2 2) u33 33) u50 50) u162 162),(R (R (R (R Z1735 u2 2) u33 33) u50 50) u162 162)⟩,⟨(R u48 Z2471 48),(R (R Z7033 u70 70) u119 119),(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z4740,Z7530,Z4740,Z4740⟩⟩⟩,⟨⟨⟨Z262,Z5028,(R Z7706 u116 116),Z262⟩,⟨(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153),(R (R Z5958 u4 4) u7 7),(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153)⟩,⟨(R (R Z2028 u99 99) u119 119),(R (R Z6758 u4 4) u116 116),(R (R Z2028 u99 99) u119 119),(R (R Z2028 u99 99) u119 119)⟩,⟨Z3005,(R (R Z7160 u7 7) u116 116),Z3005,Z3005⟩⟩,⟨⟨(R Z511 u66 66),Z5191,(R (R Z7851 u119 119) u123 123),(R Z511 u66 66)⟩,⟨(R u96 Z1445 96),Z6174,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2183,(R (R Z6865 u4 4) u119 119),Z2183,Z2183⟩,⟨Z3235,(R Z7268 u119 119),Z3235,Z3235⟩⟩,⟨⟨Z724,Z5462,Z724,Z724⟩,⟨Z1572,(R Z6387 u119 119),Z1572,Z1572⟩,⟨Z2346,(R Z6971 u70 70),Z2346,Z2346⟩,⟨Z3619,Z7465,Z3619,Z3619⟩⟩,⟨⟨(R (R Z1090 u81 81) u117 117),Z5733,(R (R Z1090 u81 81) u117 117),(R (R Z1090 u81 81) u117 117)⟩,⟨(R u35 Z1821 35),Z6636,(R u35 Z1821 35),(R u35 Z1821 35)⟩,⟨Z2645,(R Z7070 u7 7),Z2645,Z2645⟩,⟨Z4773,(R Z7554 u116 116),Z4773,Z4773⟩⟩⟩,⟨⟨⟨(R Z347 u67 67),Z5068,(R Z7723 u119 119),(R Z347 u67 67)⟩,⟨Z1327,(R Z6041 u70 70),Z1327,Z1327⟩,⟨(R u112 Z2071 112),(R Z6792 u4 4),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z3077,Z7192,Z3077,Z3077⟩⟩,⟨⟨(R (R Z590 u4 4) u11 11),Z5220,(R (R Z590 u4 4) u11 11),(R (R Z590 u4 4) u11 11)⟩,⟨Z1483,(R Z6226 u123 123),Z1483,Z1483⟩,⟨(R u48 Z2249 48),(R (R Z6886 u7 7) u70 70),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3333,(R Z7287 u119 119),Z3333,Z3333⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5537,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1604 96),Z6476,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2386 112),(R Z6989 u70 70),(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3759,Z7482,Z3759,Z3759⟩⟩,⟨⟨Z1125,Z5764,Z1125,Z1125⟩,⟨(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165),(R Z6684 u123 123),(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165)⟩,⟨(R (R (R Z2759 u50 50) u53 53) u182 182),(R (R Z7089 u7 7) u116 116),(R (R (R Z2759 u50 50) u53 53) u182 182),(R (R (R Z2759 u50 50) u53 53) u182 182)⟩,⟨Z4850,Z7638,Z4850,Z4850⟩⟩⟩,⟨⟨⟨(R u75 (R u65 Z434 65) 75),Z5100,Z7749,(R u75 (R u65 Z434 65) 75)⟩,⟨Z1350,(R Z6081 u70 70),Z1350,Z1350⟩,⟨(R (R Z2133 u97 97) u121 121),(R (R Z6823 u4 4) u116 116),(R (R Z2133 u97 97) u121 121),(R (R Z2133 u97 97) u121 121)⟩,⟨Z3147,Z7212,Z3147,Z3147⟩⟩,⟨⟨Z646,Z5263,Z646,Z646⟩,⟨Z1506,Z6320,Z1506,Z1506⟩,⟨Z2300,(R Z6906 u70 70),Z2300,Z2300⟩,⟨Z3439,Z7410,Z3439,Z3439⟩⟩,⟨⟨(R (R (R Z932 u66 66) u81 81) u114 114),Z5597,(R (R (R Z932 u66 66) u81 81) u114 114),(R (R (R Z932 u66 66) u81 81) u114 114)⟩,⟨(R u96 Z1645 96),(R Z6512 u116 116),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2431 112),(R Z7017 u70 70),(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3863,Z7511,Z3863,Z3863⟩⟩,⟨⟨(R u83 Z1175 83),Z5815,(R u83 Z1175 83),(R u83 Z1175 83)⟩,⟨Z1934,(R (R Z6719 u4 4) u70 70),Z1934,Z1934⟩,⟨(R (R (R Z2810 u51 51) u53 53) u183 183),(R Z7118 u7 7),(R (R (R Z2810 u51 51) u53 53) u183 183),(R (R (R Z2810 u51 51) u53 53) u183 183)⟩,⟨Z4903,Z7664,Z4903,Z4903⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z189 u66 66) u67 67),Z4929,(R Z7684 u119 119),(R (R Z189 u66 66) u67 67)⟩,⟨(R u96 Z1235 96),Z5867,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u35 Z1978 35),(R (R Z6743 u4 4) u7 7),(R u35 Z1978 35),(R u35 Z1978 35)⟩,⟨(R (R (R Z2968 u50 50) u57 57) u186 186),(R (R Z7148 u7 7) u119 119),(R (R (R Z2968 u50 50) u57 57) u186 186),(R (R (R Z2968 u50 50) u57 57) u186 186)⟩⟩,⟨⟨Z486,Z5166,Z7802,Z486⟩,⟨(R u83 (R u75 Z1403 75) 83),(R Z6144 u7 7),(R u83 (R u75 Z1403 75) 83),(R u83 (R u75 Z1403 75) 83)⟩,⟨Z2168,(R Z6845 u4 4),Z2168,Z2168⟩,⟨Z3193,(R Z7246 u123 123),Z3193,Z3193⟩⟩,⟨⟨Z680,Z5414,Z680,Z680⟩,⟨(R u32 Z1534 32),Z6348,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2332,(R Z6945 u70 70),Z2332,Z2332⟩,⟨Z3566,Z7445,Z3566,Z3566⟩⟩,⟨⟨Z1029,Z5712,Z1029,Z1029⟩,⟨(R (R Z1759 u97 97) u114 114),Z6604,(R (R Z1759 u97 97) u114 114),(R (R Z1759 u97 97) u114 114)⟩,⟨(R u112 Z2475 112),(R Z7041 u7 7),(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z4746,(R Z7542 u119 119),Z4746,Z4746⟩⟩⟩,⟨⟨⟨(R (R (R Z270 u2 2) u5 5) u134 134),Z5050,(R Z7710 u123 123),(R (R (R Z270 u2 2) u5 5) u134 134)⟩,⟨Z1292,(R Z5964 u4 4),Z1292,Z1292⟩,⟨(R u48 Z2039 48),(R Z6763 u4 4),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R (R (R Z3020 u51 51) u57 57) u187 187),(R Z7164 u7 7),(R (R (R Z3020 u51 51) u57 57) u187 187),(R (R (R Z3020 u51 51) u57 57) u187 187)⟩⟩,⟨⟨(R u75 Z544 75),Z5198,(R u75 Z544 75),(R u75 Z544 75)⟩,⟨(R u96 Z1452 96),Z6192,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2189,(R (R (R Z6870 u4 4) u116 116) u119 119),Z2189,Z2189⟩,⟨(R Z3260 u123 123),(R Z7272 u116 116),(R Z3260 u123 123),(R Z3260 u123 123)⟩⟩,⟨⟨(R Z748 u7 7),Z5476,(R Z748 u7 7),(R Z748 u7 7)⟩,⟨(R u32 Z1576 32),(R Z6396 u123 123),(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u48 Z2351 48),(R (R Z6976 u70 70) u116 116),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3656,Z7469,Z3656,Z3656⟩⟩,⟨⟨Z1095,Z5744,Z1095,Z1095⟩,⟨Z1857,Z6641,Z1857,Z1857⟩,⟨(R (R (R Z2649 u50 50) u51 51) u180 180),(R Z7075 u7 7),(R (R (R Z2649 u50 50) u51 51) u180 180),(R (R (R Z2649 u50 50) u51 51) u180 180)⟩,⟨Z4777,Z7558,Z4777,Z4777⟩⟩⟩,⟨⟨⟨(R Z352 u67 67),Z5072,(R Z7727 u119 119),(R Z352 u67 67)⟩,⟨Z1335,(R Z6046 u70 70),Z1335,Z1335⟩,⟨Z2079,(R Z6798 u4 4),Z2079,Z2079⟩,⟨(R (R Z3103 u116 116) u123 123),Z7197,(R (R Z3103 u116 116) u123 123),(R (R Z3103 u116 116) u123 123)⟩⟩,⟨⟨(R u75 Z599 75),Z5226,(R u75 Z599 75),(R u75 Z599 75)⟩,⟨Z1488,Z6301,Z1488,Z1488⟩,⟨(R u48 Z2261 48),(R (R Z6891 u7 7) u70 70),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3341,Z7291,Z3341,Z3341⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5543,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u96 Z1608 96),Z6484,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2390 112),(R Z6994 u70 70),(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3763,(R Z7486 u123 123),Z3763,Z3763⟩⟩,⟨⟨Z1134,Z5783,Z1134,Z1134⟩,⟨Z1912,(R Z6692 u119 119),Z1912,Z1912⟩,⟨Z2780,(R (R Z7093 u7 7) u123 123),Z2780,Z2780⟩,⟨Z4858,Z7644,Z4858,Z4858⟩⟩⟩,⟨⟨⟨(R u75 (R u65 Z443 65) 75),Z5114,Z7753,(R u75 (R u65 Z443 65) 75)⟩,⟨Z1354,(R Z6092 u70 70),Z1354,Z1354⟩,⟨Z2138,(R (R Z6827 u4 4) u123 123),Z2138,Z2138⟩,⟨(R (R Z3156 u117 117) u121 121),Z7228,(R (R Z3156 u117 117) u121 121),(R (R Z3156 u117 117) u121 121)⟩⟩,⟨⟨Z652,Z5267,Z652,Z652⟩,⟨Z1510,Z6324,Z1510,Z1510⟩,⟨Z2307,(R (R Z6911 u70 70) u116 116),Z2307,Z2307⟩,⟨Z3455,Z7427,Z3455,Z3455⟩⟩,⟨⟨(R u115 (R u83 Z969 83) 115),Z5649,(R u115 (R u83 Z969 83) 115),(R u115 (R u83 Z969 83) 115)⟩,⟨(R u96 Z1649 96),(R Z6528 u123 123),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2435 112),(R Z7021 u70 70),(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3875,(R Z7516 u116 116),Z3875,Z3875⟩⟩,⟨⟨(R u83 Z1186 83),Z5828,(R u83 Z1186 83),(R u83 Z1186 83)⟩,⟨Z1943,(R (R Z6724 u4 4) u70 70),Z1943,Z1943⟩,⟨Z2852,(R Z7123 u7 7),Z2852,Z2852⟩,⟨Z4907,Z7668,Z4907,Z4907⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z231 65),Z4933,Z7690,(R u65 Z231 65)⟩,⟨(R u96 Z1242 96),Z5872,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z1991,(R (R Z6747 u4 4) u7 7),Z1991,Z1991⟩,⟨Z2985,(R (R Z7152 u7 7) u116 116),Z2985,Z2985⟩⟩,⟨⟨Z497,Z5179,Z7816,Z497⟩,⟨(R u32 Z1424 32),(R (R Z6153 u7 7) u119 119),(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2172,(R (R Z6857 u4 4) u116 116),Z2172,Z2172⟩,⟨Z3208,Z7252,Z3208,Z3208⟩⟩,⟨⟨Z703,Z5427,Z703,Z703⟩,⟨(R u96 Z1548 96),Z6358,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2338,(R Z6951 u70 70),Z2338,Z2338⟩,⟨Z3589,(R Z7449 u119 119),Z3589,Z3589⟩⟩,⟨⟨(R (R (R (R Z1065 u5 5) u17 17) u53 53) u149 149),Z5720,(R (R (R (R Z1065 u5 5) u17 17) u53 53) u149 149),(R (R (R (R Z1065 u5 5) u17 17) u53 53) u149 149)⟩,⟨(R (R (R Z1763 u66 66) u97 97) u114 114),(R Z6616 u119 119),(R (R (R Z1763 u66 66) u97 97) u114 114),(R (R (R Z1763 u66 66) u97 97) u114 114)⟩,⟨(R u112 Z2479 112),(R Z7046 u7 7),(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z4758,(R Z7546 u116 116),Z4758,Z4758⟩⟩⟩,⟨⟨⟨Z330,Z5057,(R Z7714 u119 119),Z330⟩,⟨(R (R Z1306 u81 81) u121 121),(R Z5992 u4 4),(R (R Z1306 u81 81) u121 121),(R (R Z1306 u81 81) u121 121)⟩,⟨(R u48 Z2048 48),(R Z6783 u4 4),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z3052,(R (R (R Z7168 u7 7) u119 119) u123 123),Z3052,Z3052⟩⟩,⟨⟨(R u75 Z557 75),Z5206,(R u75 Z557 75),(R u75 Z557 75)⟩,⟨Z1463,Z6205,Z1463,Z1463⟩,⟨Z2201,(R Z6875 u4 4),Z2201,Z2201⟩,⟨(R u48 (R u32 Z3280 32) 48),(R Z7278 u116 116),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨(R u75 Z763 75),Z5488,(R u75 Z763 75),(R u75 Z763 75)⟩,⟨(R u32 Z1580 32),Z6452,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2361 48),(R (R Z6980 u70 70) u123 123),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3675,Z7473,Z3675,Z3675⟩⟩,⟨⟨Z1103,Z5748,Z1103,Z1103⟩,⟨(R (R Z1867 u99 99) u116 116),(R Z6656 u116 116),(R (R Z1867 u99 99) u116 116),(R (R Z1867 u99 99) u116 116)⟩,⟨Z2734,(R Z7079 u7 7),Z2734,Z2734⟩,⟨Z4782,(R (R Z7562 u119 119) u123 123),Z4782,Z4782⟩⟩⟩,⟨⟨⟨(R (R Z378 u4 4) u7 7),Z5090,Z7731,(R (R Z378 u4 4) u7 7)⟩,⟨Z1339,(R Z6058 u70 70),Z1339,Z1339⟩,⟨(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169),(R (R Z6802 u4 4) u119 119),(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169)⟩,⟨Z3115,Z7201,Z3115,Z3115⟩⟩,⟨⟨Z621,Z5239,Z621,Z621⟩,⟨Z1498,Z6308,Z1498,Z1498⟩,⟨(R u112 Z2275 112),(R (R Z6896 u7 7) u70 70),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3395,Z7401,Z3395,Z3395⟩⟩,⟨⟨Z894,Z5566,Z894,Z894⟩,⟨(R u32 Z1633 32),Z6492,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u48 Z2405 48),(R Z7000 u70 70),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3829,Z7502,Z3829,Z3829⟩⟩,⟨⟨(R Z1144 u70 70),Z5791,(R Z1144 u70 70),(R Z1144 u70 70)⟩,⟨(R (R Z1922 u97 97) u117 117),(R Z6704 u123 123),(R (R Z1922 u97 97) u117 117),(R (R Z1922 u97 97) u117 117)⟩,⟨(R (R Z2785 u114 114) u117 117),(R Z7110 u7 7),(R (R Z2785 u114 114) u117 117),(R (R Z2785 u114 114) u117 117)⟩,⟨Z4875,(R Z7648 u119 119),Z4875,Z4875⟩⟩⟩,⟨⟨⟨(R u65 Z450 65),Z5138,(R Z7761 u123 123),(R u65 Z450 65)⟩,⟨Z1358,(R Z6111 u7 7),Z1358,Z1358⟩,⟨Z2145,(R Z6832 u4 4),Z2145,Z2145⟩,⟨Z3166,Z7233,Z3166,Z3166⟩⟩,⟨⟨Z658,Z5304,Z658,Z658⟩,⟨Z1515,Z6332,Z1515,Z1515⟩,⟨Z2312,(R Z6916 u70 70),Z2312,Z2312⟩,⟨Z3464,Z7431,Z3464,Z3464⟩⟩,⟨⟨Z989,Z5659,Z989,Z989⟩,⟨(R u96 Z1653 96),Z6541,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u48 Z2457 48),(R (R (R Z7025 u70 70) u116 116) u123 123),(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3879,Z7521,Z3879,Z3879⟩⟩,⟨⟨Z1201,Z5834,Z1201,Z1201⟩,⟨Z1953,(R (R Z6728 u4 4) u70 70),Z1953,Z1953⟩,⟨Z2866,(R Z7127 u7 7),Z2866,Z2866⟩,⟨Z4913,Z7672,Z4913,Z4913⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z238 65),Z4960,Z7694,(R u65 Z238 65)⟩,⟨Z1254,(R Z5938 u119 119),Z1254,Z1254⟩,⟨(R (R Z2024 u99 99) u119 119),(R Z6753 u4 4),(R (R Z2024 u99 99) u119 119),(R (R Z2024 u99 99) u119 119)⟩,⟨(R (R Z2994 u114 114) u121 121),(R (R Z7156 u7 7) u123 123),(R (R Z2994 u114 114) u121 121),(R (R Z2994 u114 114) u121 121)⟩⟩,⟨⟨(R Z506 u66 66),Z5184,(R Z7827 u119 119),(R Z506 u66 66)⟩,⟨(R u32 Z1431 32),(R Z6159 u7 7),(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2179,(R (R Z6861 u4 4) u123 123),Z2179,Z2179⟩,⟨Z3224,Z7256,Z3224,Z3224⟩⟩,⟨⟨(R Z719 u70 70),Z5453,(R Z719 u70 70),(R Z719 u70 70)⟩,⟨(R u96 Z1558 96),(R Z6380 u116 116),(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2342,(R (R Z6955 u70 70) u119 119),Z2342,Z2342⟩,⟨Z3615,Z7461,Z3615,Z3615⟩⟩,⟨⟨Z1071,Z5728,Z1071,Z1071⟩,⟨(R u35 (R u3 Z1783 3) 35),Z6625,(R u35 (R u3 Z1783 3) 35),(R u35 (R u3 Z1783 3) 35)⟩,⟨(R u112 Z2483 112),(R Z7050 u7 7),(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z4768,(R Z7550 u123 123),Z4768,Z4768⟩⟩⟩,⟨⟨⟨Z340,Z5063,(R Z7718 u116 116),Z340⟩,⟨Z1316,(R Z6020 u4 4),Z1316,Z1316⟩,⟨(R u112 Z2064 112),(R Z6788 u4 4),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z3061,(R (R Z7172 u7 7) u123 123),Z3061,Z3061⟩⟩,⟨⟨(R u75 (R Z563 u67 67) 75),Z5214,(R u75 (R Z563 u67 67) 75),(R u75 (R Z563 u67 67) 75)⟩,⟨Z1474,(R Z6220 u119 119),Z1474,Z1474⟩,⟨(R (R Z2236 u99 99) u123 123),(R (R (R Z6879 u4 4) u119 119) u123 123),(R (R Z2236 u99 99) u123 123),(R (R Z2236 u99 99) u123 123)⟩,⟨(R u112 (R u96 Z3306 96) 112),(R Z7282 u116 116),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨(R u75 Z769 75),Z5508,(R u75 Z769 75),(R u75 Z769 75)⟩,⟨(R u96 Z1600 96),Z6463,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2376 112),(R Z6985 u70 70),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3733,(R (R Z7477 u116 116) u123 123),Z3733,Z3733⟩⟩,⟨⟨Z1115,Z5752,Z1115,Z1115⟩,⟨Z1871,(R Z6670 u116 116),Z1871,Z1871⟩,⟨Z2754,(R Z7084 u7 7),Z2754,Z2754⟩,⟨Z4812,(R Z7566 u123 123),Z4812,Z4812⟩⟩⟩,⟨⟨⟨(R Z400 u70 70),Z5096,(R Z7744 u119 119),(R Z400 u70 70)⟩,⟨Z1343,(R Z6064 u70 70),Z1343,Z1343⟩,⟨Z2113,(R Z6818 u4 4),Z2113,Z2113⟩,⟨(R (R (R Z3130 u53 53) u57 57) u189 189),Z7208,(R (R (R Z3130 u53 53) u57 57) u189 189),(R (R (R Z3130 u53 53) u57 57) u189 189)⟩⟩,⟨⟨(R (R (R Z639 u5 5) u9 9) u141 141),Z5258,(R (R (R Z639 u5 5) u9 9) u141 141),(R (R (R Z639 u5 5) u9 9) u141 141)⟩,⟨Z1502,Z6312,Z1502,Z1502⟩,⟨(R u112 Z2285 112),(R (R Z6900 u7 7) u70 70),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3433,Z7406,Z3433,Z3433⟩⟩,⟨⟨(R (R (R (R Z908 u2 2) u17 17) u50 50) u146 146),Z5582,(R (R (R (R Z908 u2 2) u17 17) u50 50) u146 146),(R (R (R (R Z908 u2 2) u17 17) u50 50) u146 146)⟩,⟨(R u32 Z1639 32),Z6505,(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨(R Z2427 u175 175),(R Z7013 u70 70),(R Z2427 u175 175),(R Z2427 u175 175)⟩,⟨Z3859,Z7507,Z3859,Z3859⟩⟩,⟨⟨Z1148,Z5807,Z1148,Z1148⟩,⟨Z1928,(R (R (R Z6713 u4 4) u7 7) u70 70),Z1928,Z1928⟩,⟨Z2797,(R (R Z7114 u7 7) u119 119),Z2797,Z2797⟩,⟨Z4896,Z7660,Z4896,Z4896⟩⟩⟩,⟨⟨⟨Z472,Z5144,(R Z7765 u119 119),Z472⟩,⟨Z1373,(R Z6116 u7 7),Z1373,Z1373⟩,⟨Z2156,(R Z6836 u4 4),Z2156,Z2156⟩,⟨Z3179,Z7237,Z3179,Z3179⟩⟩,⟨⟨Z665,Z5311,Z665,Z665⟩,⟨(R u32 Z1520 32),(R Z6336 u119 119),(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2316,(R Z6936 u70 70),Z2316,Z2316⟩,⟨Z3512,Z7436,Z3512,Z3512⟩⟩,⟨⟨(R (R Z1014 u4 4) u19 19),Z5679,(R (R Z1014 u4 4) u19 19),(R (R Z1014 u4 4) u19 19)⟩,⟨(R u96 Z1657 96),Z6552,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u48 Z2464 48),(R (R Z7029 u70 70) u123 123),(R u48 Z2464 48),(R u48 Z2464 48)⟩,⟨Z4733,Z7526,Z4733,Z4733⟩⟩,⟨⟨(R u32 Z1210 32),Z5842,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z1962,(R (R Z6733 u4 4) u7 7),Z1962,Z1962⟩,⟨(R (R Z2891 u116 116) u119 119),(R Z7132 u7 7),(R (R Z2891 u116 116) u119 119),(R (R Z2891 u116 116) u119 119)⟩,⟨Z4920,(R (R Z7676 u116 116) u123 123),Z4920,Z4920⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34773 ok34773)
