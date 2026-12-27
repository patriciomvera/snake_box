import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H3_R1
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
private def s36528 : Store4 := (node (node (node (node (node (node (lf 1138823) (lf 3424553) (lf 1062960569982205972) (lf 1138823)) (node (lf 130304007577765) (lf 7379409283991684235292) (lf 130304007577765) (lf 130304007577765)) (node (lf 42336231399437) (lf 8855419039062914973748) (lf 42336231399437) (lf 42336231399437)) (node (lf 1990891) (lf 17248600134) (lf 1990891) (lf 1990891))) (node (node (lf 25840603766799) (lf 3424599) (lf 8560235090792355086362) (lf 25840603766799)) (node (lf 1499191) (lf 8855401011470265925660) (lf 1499191) (lf 1499191)) (node (lf 14027432137) (lf 9372062994310682837068) (lf 14027432137) (lf 14027432137)) (node (lf 62129722695761) (lf 909804095509004300) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 10330573028833030774804) (lf 1144021519950659638) (lf 115461874925636) (lf 10330573028833030774804)) (node (lf 12685058205) (lf 8043735266125826129950) (lf 12685058205) (lf 12685058205)) (node (lf 135804116164807) (lf 141296773791758) (lf 135804116164807) (lf 135804116164807)) (node (lf 9150697582724241866934) (lf 134149814779916) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 1318945) (lf 963849493416689680) (lf 1318945) (lf 1318945)) (node (lf 1630279) (lf 8043618180232095678508) (lf 1630279) (lf 1630279)) (node (lf 8389369947) (lf 10335035418) (lf 8389369947) (lf 8389369947)) (node (lf 140204578693311) (lf 9003056021156922195982) (lf 140204578693311) (lf 140204578693311)))) (node (node (node (lf 13355835527) (lf 3359031) (lf 7231817313704694988822) (lf 13355835527)) (node (lf 105015105872015) (lf 8043537106642709839900) (lf 105015105872015) (lf 105015105872015)) (node (lf 130305886871693) (lf 9371909859828724056118) (lf 130305886871693) (lf 130305886871693)) (node (lf 1621361844068098120) (lf 1157554860700041298) (lf 1621361844068098120) (lf 1621361844068098120))) (node (node (lf 7600842271574581174410) (lf 3211625) (lf 7453367401470543560740) (lf 7600842271574581174410)) (node (lf 16577388695) (lf 7600815249972386922526) (lf 16577388695) (lf 16577388695)) (node (lf 8929206034056162730178) (lf 1144030862041382996) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 2007283) (lf 6051225687487578062860) (lf 2007283) (lf 2007283))) (node (node (lf 120409073901723) (lf 6862891436130552741904) (lf 9224281872839343685702) (lf 120409073901723)) (node (lf 12819325087) (lf 7600842277067709333544) (lf 12819325087) (lf 12819325087)) (node (lf 8120901717) (lf 1125988427059118094) (lf 8120901717) (lf 8120901717)) (node (lf 136905641238745) (lf 1125977980355641358) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 12081004709) (lf 6862900447727854010392) (lf 12081004709) (lf 12081004709)) (node (lf 8486466157489704943750) (lf 9150666019036560490540) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 6376087631) (lf 11007172644) (lf 6376087631) (lf 6376087631)) (node (lf 3318163) (lf 909809593067159572) (lf 3318163) (lf 3318163)))) (node (node (node (lf 109962438312070) (lf 3227975) (lf 8560199059796312801302) (lf 109962438312070)) (node (lf 7583703057) (lf 6862999529118679597084) (lf 7583703057) (lf 7583703057)) (node (lf 43435743043599) (lf 9371873833230728282170) (lf 43435743043599) (lf 43435743043599)) (node (lf 1117020816129196200) (lf 17248911468) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 7674638256168252850316) (lf 3342711) (lf 7305793449980110340134) (lf 7674638256168252850316)) (node (lf 16711622837) (lf 8043564129339985739806) (lf 16711622837) (lf 16711622837)) (node (lf 64327135043605) (lf 141300398063649) (lf 64327135043605) (lf 64327135043605)) (node (lf 136905641074869) (lf 7453232280287582666764) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 85837127663781805736280084) (lf 7895963147455695224848) (lf 127556905664586) (lf 85837127663781805736280084)) (node (lf 96718788214909369626001440) (lf 7527172394363048755240) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 51133398278219) (lf 141301337702420) (lf 51133398278219) (lf 51133398278219)) (node (lf 13946297033705294348346) (lf 90169483231246) (lf 13946297033705294348346) (lf 13946297033705294348346))) (node (node (lf 1035927981128999046) (lf 7822203197156533583896) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 14027399367) (lf 8855337970971087274030) (lf 14027399367) (lf 14027399367)) (node (lf 17114587343) (lf 17248337958) (lf 17114587343) (lf 17114587343)) (node (lf 3490065) (lf 891802890870751252) (lf 3490065) (lf 3490065)))) (node (node (node (lf 42334217805837) (lf 3391821) (lf 7748380193164053757978) (lf 42334217805837)) (node (lf 133053390700724) (lf 8043681221830785957916) (lf 133053390700724) (lf 133053390700724)) (node (lf 999912930287337614) (lf 9150503904843137646664) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 62129722466349) (lf 639588114242846732) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 118208171548823) (lf 3441021) (lf 134151559610406) (lf 118208171548823)) (node (lf 16845856923) (lf 7822257243650597011486) (lf 16845856923) (lf 16845856923)) (node (lf 48934106587159) (lf 1157532865769537548) (lf 48934106587159) (lf 48934106587159)) (node (lf 136905775538359) (lf 9224263826554996965388) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 34636696838159) (lf 819734305340571664) (lf 137454792163436) (lf 34636696838159)) (node (lf 9445588753034933305504) (lf 9371900844932887904296) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 138003542139035) (lf 10805755926) (lf 138003542139035) (lf 138003542139035)) (node (lf 68727329366109) (lf 108861181181966) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 128104984289445) (lf 927825094444171288) (lf 128104984289445) (lf 128104984289445)) (node (lf 1486246157188972619) (lf 9150548926545760272430) (lf 1486246157188972619) (lf 1486246157188972619)) (node (lf 2105567) (lf 1157554859760517188) (lf 2105567) (lf 2105567)) (node (lf 3375389) (lf 909834881834975252) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 172045) (lf 3162411) (lf 1126010965704917012) (lf 172045)) (node (lf 130303739076749) (lf 7895918118056491204636) (lf 130303739076749) (lf 130303739076749)) (node (lf 59928551661581) (lf 900819989354315830) (lf 59928551661581) (lf 59928551661581)) (node (lf 16577798375) (lf 945866983227408458) (lf 16577798375) (lf 16577798375))) (node (node (lf 1215997190170869775) (lf 3408225) (lf 127553684439066) (lf 1215997190170869775)) (node (lf 11437260579666835849238) (lf 9150566931048665137180) (lf 11437260579666835849238) (lf 11437260579666835849238)) (node (lf 14027399313) (lf 963883578277150798) (lf 14027399313) (lf 14027399313)) (node (lf 13577380161131920359472) (lf 9395404812) (lf 13577380161131920359472) (lf 13577380161131920359472))) (node (node (lf 32437673631771) (lf 1144046259834699888) (lf 9003074065242245660740) (lf 32437673631771)) (node (lf 4228341815) (lf 9371909846634584522782) (lf 4228341815) (lf 4228341815)) (node (lf 135804116066455) (lf 747686058359308302) (lf 135804116066455) (lf 135804116066455)) (node (lf 66528440393833) (lf 675618010907705358) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 270353) (lf 1143993478646038544) (lf 270353) (lf 270353)) (node (lf 179225630408775) (lf 7600977387255553949740) (lf 179225630408775) (lf 179225630408775)) (node (lf 6241820701) (lf 1157560354500165658) (lf 6241820701) (lf 6241820701)) (node (lf 1153061708849987774) (lf 9003074035555431710734) (lf 1153061708849987774) (lf 1153061708849987774)))) (node (node (node (lf 10268844167) (lf 3391803) (lf 7305649325995941199894) (lf 10268844167)) (node (lf 104465417232526) (lf 7895981168451274506268) (lf 104465417232526) (lf 104465417232526)) (node (lf 130306960629957) (lf 9372026953419035902006) (lf 130306960629957) (lf 130306960629957)) (node (lf 132506789404873) (lf 17248698450) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 26939175854093) (lf 3375473) (lf 7748524313849688014884) (lf 26939175854093)) (node (lf 8120639543) (lf 8855193846986918133790) (lf 8120639543) (lf 8120639543)) (node (lf 1089990970954113218) (lf 9372026971011221946454) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 16846315731) (lf 9002704739286475030540) (lf 16846315731) (lf 16846315731))) (node (node (lf 981886983952629915) (lf 8855139796094808195088) (lf 129755660517446) (lf 981886983952629915)) (node (lf 17114325175) (lf 9150368779262130241576) (lf 17114325175) (lf 17114325175)) (node (lf 8120901657) (lf 88521021014036) (lf 8120901657) (lf 8120901657)) (node (lf 2056315) (lf 8559964868217642598414) (lf 2056315) (lf 2056315))) (node (node (lf 161631833489447) (lf 7895918115857467949080) (lf 161631833489447) (lf 161631833489447)) (node (lf 57729259987013) (lf 7600869301964008489006) (lf 57729259987013) (lf 57729259987013)) (node (lf 8523604055) (lf 1157560355171254308) (lf 8523604055) (lf 8523604055)) (node (lf 3482023) (lf 747682203089190932) (lf 3482023) (lf 3482023)))) (node (node (node (lf 13624254603) (lf 3375433) (lf 9224281846451064619030) (lf 13624254603)) (node (lf 16174686383) (lf 7896026204447548293148) (lf 16174686383) (lf 16174686383)) (node (lf 114912858300615) (lf 8855401027962940342330) (lf 114912858300615) (lf 114912858300615)) (node (lf 7315742795) (lf 1126029660020228204) (lf 7315742795) (lf 7315742795))) (node (node (lf 5704458261) (lf 3473785) (lf 9002893904764476096550) (lf 5704458261)) (node (lf 1531963) (lf 8043591150937750011934) (lf 1531963) (lf 1531963)) (node (lf 119311307530437) (lf 2105377) (lf 119311307530437) (lf 119311307530437)) (node (lf 136355885252788) (lf 9076545758776975998988) (lf 136355885252788) (lf 136355885252788))) (node (node (lf 121506572230797) (lf 7527046280379342618640) (lf 134153975529546) (lf 121506572230797)) (node (lf 1564833) (lf 900812292772921384) (lf 1564833) (lf 1564833)) (node (lf 52232909840411) (lf 270356) (lf 52232909840411) (lf 52232909840411)) (node (lf 138004481663163) (lf 7305793436785970806798) (lf 138004481663163) (lf 138004481663163))) (node (node (lf 10920940896786848227366) (lf 7600878297068635340824) (lf 10920940896786848227366) (lf 10920940896786848227366)) (node (lf 128107132035269) (lf 7822347324439237607470) (lf 128107132035269) (lf 128107132035269)) (node (lf 778329) (lf 1157560355305472038) (lf 778329) (lf 778329)) (node (lf 3293463) (lf 11006148628) (lf 3293463) (lf 3293463)))) (node (node (node (lf 112710479093899) (lf 3195219) (lf 7305793443383040573466) (lf 112710479093899)) (node (lf 1482805) (lf 8043699236229295472668) (lf 1482805) (lf 1482805)) (node (lf 7583965263) (lf 954873080487510088) (lf 7583965263) (lf 7583965263)) (node (lf 13429734148749316948012) (lf 7748272099076415275020) (lf 13429734148749316948012) (lf 13429734148749316948012))) (node (node (lf 118208171532423) (lf 3359103) (lf 108864805060676) (lf 118208171532423)) (node (lf 4094124077) (lf 9150422816960100646942) (lf 4094124077) (lf 4094124077)) (node (lf 47834326425623) (lf 1157536164304470028) (lf 47834326425623) (lf 47834326425623)) (node (lf 136905775440087) (lf 9002920912068589207564) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 86441664234464075638292494) (lf 8043618164838932889616) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 1728707) (lf 981877086065737768) (lf 1728707) (lf 1728707)) (node (lf 138003676356811) (lf 1125988427595989014) (lf 138003676356811) (lf 138003676356811)) (node (lf 114852675792889672121417788) (lf 7748542316153569624078) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 3959808045) (lf 8855401009271242670104) (lf 3959808045) (lf 3959808045)) (node (lf 120410282221707) (lf 981880384600621102) (lf 120410282221707) (lf 120410282221707)) (node (lf 2105565) (lf 1157559257807093828) (lf 2105565) (lf 2105565)) (node (lf 3522845) (lf 13153894420) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 565269) (lf 3309867) (lf 1126015363751493652) (lf 565269)) (node (lf 1062952877965025420) (lf 711654511353249820) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 114912724082885) (lf 7822347328837284118582) (lf 114912724082885) (lf 114912724082885)) (node (lf 16577781927) (lf 13557309514) (lf 16577781927) (lf 16577781927))) (node (node (lf 113809185431687) (lf 3514795) (lf 137449289236506) (lf 113809185431687)) (node (lf 12416639127) (lf 1080949680798302236) (lf 12416639127) (lf 12416639127)) (node (lf 1522266157846528083) (lf 1080977168588996686) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 132507057660081) (lf 6124994649384040972300) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 1270064576834273307) (lf 6420151563962208682000) (lf 9076897070334237114436) (lf 1270064576834273307)) (node (lf 4228309039) (lf 9371927861033094037534) (lf 4228309039) (lf 4228309039)) (node (lf 9076770979996205891734) (lf 891801246435426318) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 113643749955258445950943320) (lf 891790796242714638) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 1319057) (lf 6862891440528599253016) (lf 1319057) (lf 1319057)) (node (lf 127007486189767) (lf 918828890305691692) (lf 127007486189767) (lf 127007486189767)) (node (lf 14832853205) (lf 882795697723179044) (lf 14832853205) (lf 14832853205)) (node (lf 1056889) (lf 135249460641806) (lf 1056889) (lf 1056889)))) (node (node (node (lf 13490266247) (lf 3440961) (lf 7305793441184017317910) (lf 13490266247)) (node (lf 3288719401) (lf 7527055294175667142684) (lf 3288719401) (lf 3288719401)) (node (lf 8707854109071898132676) (lf 900822188377571386) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 128108608430249) (lf 1157562557281550418) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 10035389090458612408334) (lf 3482023) (lf 111061680865316) (lf 10035389090458612408334)) (node (lf 8120639529) (lf 8043555122140730982430) (lf 8120639529) (lf 8120639529)) (node (lf 64327672045651) (lf 9372026973210245202010) (lf 64327672045651) (lf 64327672045651)) (node (lf 68727597867093) (lf 7305649320498383061004) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 15944730714125) (lf 6346391609265000529936) (lf 137452242026566) (lf 15944730714125)) (node (lf 516153) (lf 7822239234749645635624) (lf 516153) (lf 516153)) (node (lf 14564384921) (lf 107756703195156) (lf 14564384921) (lf 14564384921)) (node (lf 68727732002907) (lf 7231817309306648477710) (lf 68727732002907) (lf 68727732002907))) (node (node (lf 100616656707719) (lf 9371657641756916432920) (lf 100616656707719) (lf 100616656707719)) (node (lf 57730333745221) (lf 9150404811357684154414) (lf 57730333745221) (lf 57730333745221)) (node (lf 8523603999) (lf 909818394999078950) (lf 8523603999) (lf 8523603999)) (node (lf 3244301) (lf 1044919782924828692) (lf 3244301) (lf 3244301)))) (node (node (node (lf 909811796654784651) (lf 3490121) (lf 9224434968838395494422) (lf 909811796654784651)) (node (lf 11879653521) (lf 9371765730346996776988) (lf 11879653521) (lf 11879653521)) (node (lf 113813078204559) (lf 9371927876426256826426) (lf 113813078204559) (lf 113813078204559)) (node (lf 876619) (lf 17248977012) (lf 876619) (lf 876619))) (node (node (lf 1237015) (lf 3219847) (lf 111061815083046) (lf 1237015)) (node (lf 8254873627) (lf 7822239229252087496734) (lf 8254873627) (lf 8254873627)) (node (lf 134704738771141) (lf 88520081440780) (lf 134704738771141) (lf 134704738771141)) (node (lf 66528440148023) (lf 8707745985290935238668) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 990895282853224588) (lf 6715398548333900709904) (lf 9224480033421971603530) (lf 990895282853224588)) (node (lf 1548449) (lf 7822347321140702724136) (lf 1548449) (lf 1548449)) (node (lf 67626072694811) (lf 141303619682324) (lf 67626072694811) (lf 67626072694811)) (node (lf 1144052309766652090) (lf 107761669537806) (lf 1144052309766652090) (lf 1144052309766652090))) (node (node (lf 11342766245) (lf 819738703387082776) (lf 11342766245) (lf 11342766245)) (node (lf 15638012101) (lf 9150512897748741242926) (lf 15638012101) (lf 15638012101)) (node (lf 729169) (lf 891820489163980868) (lf 729169) (lf 729169)) (node (lf 3424537) (lf 891803990382395412) (lf 3424537) (lf 3424537)))) (node (node (node (lf 112711552868493) (lf 3342675) (lf 9076680874462378754074) (lf 112711552868493)) (node (lf 93091568025198314593222676) (lf 8043708243428550230044) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 5436448785) (lf 1144024264971616328) (lf 5436448785) (lf 5436448785)) (node (lf 130307900154029) (lf 9076437672385918910476) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 963857191877664902) (lf 3473791) (lf 7748542345840383574084) (lf 963857191877664902)) (node (lf 8389107765) (lf 8855337962174994251806) (lf 8389107765) (lf 8389107765)) (node (lf 103367511432038939215052822) (lf 1062926485121409036) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 135805995245751) (lf 115458116829196) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 105014031999119) (lf 7600977371862391160848) (lf 105014031999119) (lf 105014031999119)) (node (lf 5704851525) (lf 1144006672785571880) (lf 5704851525) (lf 5704851525)) (node (lf 138003407855771) (lf 882794047985975322) (lf 138003407855771) (lf 138003407855771)) (node (lf 69827243728959) (lf 9224281842053018107918) (lf 69827243728959) (lf 69827243728959))) (node (node (lf 1417261) (lf 1080947481775046680) (lf 1417261) (lf 1417261)) (node (lf 8043708269824413548682) (lf 9372026949020989390894) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1777825) (lf 1157536168196784198) (lf 1777825) (lf 1777825)) (node (lf 3490079) (lf 909835981346619412) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 1368199) (lf 3506477) (lf 16375513108) (lf 1368199)) (node (lf 4228243495) (lf 7379454319987958022172) (lf 4228243495) (lf 4228243495)) (node (lf 130305886871749) (lf 7896161326730020814902) (lf 130305886871749) (lf 130305886871749)) (node (lf 66528037642313) (lf 1107996569813041226) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 113810124955783) (lf 3228003) (lf 7748380198661611896868) (lf 113810124955783)) (node (lf 12819292311) (lf 6420223629252828135454) (lf 12819292311) (lf 12819292311)) (node (lf 185823505596499) (lf 9371909876321398472788) (lf 185823505596499) (lf 185823505596499)) (node (lf 9445818463007429755056) (lf 7748308127873434304524) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 120407060603019) (lf 7895891089861657165840) (lf 8707773038774536716358) (lf 120407060603019)) (node (lf 8523341871) (lf 1144001175227432990) (lf 8523341871) (lf 8523341871)) (node (lf 5973401685) (lf 1157554856136638478) (lf 5973401685) (lf 5973401685)) (node (lf 113643749955257345633878072) (lf 1062927584632930318) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 99517413531813) (lf 8855139800492854706200) (lf 99517413531813) (lf 99517413531813)) (node (lf 8486466157489772093634) (lf 963864886579478572) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 14832803997) (lf 1157540563961659428) (lf 14832803997) (lf 14832803997)) (node (lf 2105585) (lf 738672804676943892) (lf 2105585) (lf 2105585)))) (node (node (node (lf 13490266265) (lf 3547567) (lf 9224254824853300346902) (lf 13490266265)) (node (lf 3288702993) (lf 8043564128240474112028) (lf 3288702993) (lf 3288702993)) (node (lf 1695823) (lf 918836586887086138) (lf 1695823) (lf 1695823)) (node (lf 136904835670185) (lf 1157559260223012968) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 11879456911) (lf 3277173) (lf 129753378816036) (lf 11879456911)) (node (lf 12416639129) (lf 6862972508620426952734) (lf 12416639129) (lf 12416639129)) (node (lf 64327135158293) (lf 1117024657305698416) (lf 64327135158293) (lf 64327135158293)) (node (lf 1675407239156768852) (lf 90169349013516) (lf 1675407239156768852) (lf 1675407239156768852))) (node (node (lf 51129237069837) (lf 7822131135164449013776) (lf 8707809069770579001418) (lf 51129237069837)) (node (lf 466993) (lf 9371765736944066543656) (lf 466993) (lf 466993)) (node (lf 16711885001) (lf 108862456250388) (lf 16711885001) (lf 16711885001)) (node (lf 69827243630651) (lf 9002704740385986658318) (lf 69827243630651) (lf 69827243630651))) (node (node (lf 127005875364007) (lf 756688308603781144) (lf 127005875364007) (lf 127005875364007)) (node (lf 114912455614661) (lf 837765196524503086) (lf 114912455614661) (lf 114912455614661)) (node (lf 14967070879) (lf 1044926383820439590) (lf 14967070879) (lf 14967070879)) (node (lf 3375377) (lf 1107970178647539732) (lf 3375377) (lf 3375377)))) (node (node (node (lf 42334217707533) (lf 3244363) (lf 7748371185964799000602) (lf 42334217707533)) (node (lf 12550856885) (lf 8855274910680699322396) (lf 12550856885) (lf 12550856885)) (node (lf 8191291231262545068174) (lf 1116994970491748410) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 137454793089226) (lf 17249026170) (lf 137454793089226) (lf 137454793089226))) (node (node (lf 47832447049751) (lf 3342715) (lf 9076743931454231822374) (lf 47832447049751)) (node (lf 138001394393243) (lf 9371765731446508404766) (lf 138001394393243) (lf 138001394393243)) (node (lf 1098999269854716114) (lf 1157515273583230988) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 1684412239320891446) (lf 9224254819355742208012) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 52228882915351) (lf 7895990169053459496976) (lf 9003074072938827055186) (lf 52228882915351)) (node (lf 2105529) (lf 9371873823335123632168) (lf 2105529) (lf 2105529)) (node (lf 138003542139091) (lf 1157509776696098838) (lf 138003542139091) (lf 138003542139091)) (node (lf 68727732084829) (lf 7453376396575170412558) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 12416524455) (lf 8855337958876459368472) (lf 12416524455) (lf 12416524455)) (node (lf 1663051) (lf 8855392014166615818286) (lf 1663051) (lf 1663051)) (node (lf 106390194915959185433296928) (lf 945863684692525124) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3244315) (lf 11140382740) (lf 3244315) (lf 3244315)))) (node (node (node (lf 918828891648401546) (lf 3473749) (lf 8560181047596826542106) (lf 918828891648401546)) (node (lf 16443220149) (lf 8043735265026314502172) (lf 16443220149) (lf 16443220149)) (node (lf 14027448525) (lf 9371927886321861476428) (lf 14027448525) (lf 14027448525)) (node (lf 1080994218401956012) (lf 738667307118788620) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 1253401) (lf 981891931620196380) (lf 9002920942854914785348) (lf 1253401)) (node (lf 12685107381) (lf 7822347315643144585246) (lf 12685107381) (lf 12685107381)) (node (lf 119311441649815) (lf 1157559254048997388) (lf 119311441649815) (lf 119311441649815)) (node (lf 135805189939383) (lf 127552744914956) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 8191075032088930599054) (lf 927820696397660176) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 954875284611965122) (lf 783720901484331052) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 9224371956933029675162) (lf 1157536165243994138) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 14093889002893577273406) (lf 9076743918260092289038) (lf 14093889002893577273406) (lf 14093889002893577273406))) (node (node (lf 7315365933) (lf 6346391615862070296604) (lf 7315365933) (lf 7315365933)) (node (lf 1679437) (lf 9371765743541136310324) (lf 1679437) (lf 1679437)) (node (lf 2900074) (lf 1157554859894734918) (lf 2900074) (lf 2900074)) (node (lf 3211559) (lf 1107994367903711252) (lf 3211559) (lf 3211559)))))) (node (node (node (node (node (lf 1597575) (lf 3457321) (lf 13556596756) (lf 1597575)) (node (lf 130304007577741) (lf 7526983236581629083676) (lf 130304007577741) (lf 130304007577741)) (node (lf 59929625469003) (lf 9372026952319524274228) (lf 59929625469003) (lf 59929625469003)) (node (lf 1925315) (lf 1157559257941311558) (lf 1925315) (lf 1925315))) (node (node (lf 43432789811215) (lf 3473755) (lf 8707809043382299934746) (lf 43432789811215)) (node (lf 65424767508519) (lf 963856090486456348) (lf 65424767508519) (lf 65424767508519)) (node (lf 16174948557) (lf 1144026463994871884) (lf 16174948557) (lf 16174948557)) (node (lf 62129722695729) (lf 945832893064839180) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 14563877015) (lf 981891933633462330) (lf 9224317900536851087428) (lf 14563877015)) (node (lf 12684992669) (lf 8855392005370522796062) (lf 12684992669) (lf 12684992669)) (node (lf 118211661586583) (lf 1157509776159227918) (lf 118211661586583) (lf 118211661586583)) (node (lf 9372063017957162926262) (lf 135249326424076) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 270367) (lf 1080943083728535568) (lf 270367) (lf 270367)) (node (lf 47834058006599) (lf 837764097012875308) (lf 47834058006599) (lf 47834058006599)) (node (lf 6241869853) (lf 10805788698) (lf 6241869853) (lf 6241869853)) (node (lf 1153061709118619870) (lf 9076842997451894620174) (lf 1153061709118619870) (lf 1153061709118619870)))) (node (node (node (lf 11208417415) (lf 3424567) (lf 8707556839604143472662) (lf 11208417415)) (node (lf 855780697969049742) (lf 756690507627036700) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 130306155323589) (lf 8855419040162426601526) (lf 130306155323589) (lf 130306155323589)) (node (lf 1621357445551554600) (lf 14093533217) (lf 1621357445551554600) (lf 1621357445551554600))) (node (node (lf 7600842271574581174406) (lf 3178861) (lf 7748515306650433257508) (lf 7600842271574581174406)) (node (lf 9076653869361651826838) (lf 7822176178857304195102) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 981902380739748034) (lf 8855419057754612645974) (lf 981902380739748034) (lf 981902380739748034)) (node (lf 16846348531) (lf 7748326142271943819276) (lf 16846348531) (lf 16846348531))) (node (node (lf 120409073868939) (lf 7600761199080276983824) (lf 115462009143366) (lf 120409073868939)) (node (lf 17114325179) (lf 7822203205952626606120) (lf 17114325179) (lf 17114325179)) (node (lf 5973385241) (lf 1157562552718147598) (lf 5973385241) (lf 5973385241)) (node (lf 9445854497302812229816) (lf 6051207674188580175886) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 1368103) (lf 7379409281792660979736) (lf 1368103) (lf 1368103)) (node (lf 1646665) (lf 9372026947921477763116) (lf 1646665) (lf 1646665)) (node (lf 8523604059) (lf 11006910500) (lf 8523604059) (lf 8523604059)) (node (lf 3350935) (lf 10066509844) (lf 3350935) (lf 3350935)))) (node (node (node (lf 109962438312080) (lf 3260743) (lf 111060741341206) (lf 109962438312080)) (node (lf 11879702701) (lf 8043591149838238384156) (lf 11879702701) (lf 11879702701)) (node (lf 52232104501263) (lf 8043735281518988918842) (lf 52232104501263) (lf 52232104501263)) (node (lf 1117024664621220008) (lf 1157559260491448428) (lf 1117024664621220008) (lf 1117024664621220008))) (node (node (lf 1946361877) (lf 3408249) (lf 7453367402570055188518) (lf 1946361877)) (node (lf 12416524441) (lf 783713204902936606) (lf 12416524441) (lf 12416524441)) (node (lf 102762089264516544363790356) (lf 141300800765985) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 136355885498580) (lf 7748380185467472363532) (lf 136355885498580) (lf 136355885498580))) (node (node (lf 85837127663781805736280076) (lf 756683910557270032) (lf 9224416983027188301898) (lf 85837127663781805736280076)) (node (lf 1564861) (lf 7600959370658021179432) (lf 1564861) (lf 1564861)) (node (lf 51133398212635) (lf 141302814277652) (lf 51133398212635) (lf 51133398212635)) (node (lf 13946306040904549089338) (lf 7231871352502177021966) (lf 13946306040904549089338) (lf 13946306040904549089338))) (node (node (lf 1035927981531652230) (lf 7895990173451506008088) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 128107668906183) (lf 9150485876150976970798) (lf 128107668906183) (lf 128107668906183)) (node (lf 14966972575) (lf 1098969579348983846) (lf 14966972575) (lf 14966972575)) (node (lf 3522833) (lf 909817289648668692) (lf 3522833) (lf 3522833)))) (node (node (node (lf 9887797121271134814221) (lf 3457357) (lf 8560036932408750424090) (lf 9887797121271134814221)) (node (lf 16241836212) (lf 8855337961075482624028) (lf 16241836212) (lf 16241836212)) (node (lf 1712209) (lf 918844283468480584) (lf 1712209) (lf 1712209)) (node (lf 68726792233005) (lf 5534662810227242549260) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 118207768879239) (lf 3473789) (lf 135251071254566) (lf 118207768879239)) (node (lf 1126004373065261210) (lf 7896044219945569435678) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 65427317907539) (lf 891801246301208588) (lf 65427317907539) (lf 65427317907539)) (node (lf 140204444672231) (lf 7748542315054057996300) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 52228882882575) (lf 9371765723749927010320) (lf 9224471044914414518380) (lf 52228882882575)) (node (lf 1614019) (lf 8855401018067335692328) (lf 1614019) (lf 1614019)) (node (lf 122610245066955) (lf 17248206870) (lf 122610245066955) (lf 122610245066955)) (node (lf 114852675792889672658419804) (lf 9002902898769591320590) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 12416524453) (lf 9371873814539030609944) (lf 12416524453) (lf 12416524453)) (node (lf 120410416455883) (lf 963865986091106350) (lf 120410416455883) (lf 120410416455883)) (node (lf 1826977) (lf 13153894433) (lf 1826977) (lf 1826977)) (node (lf 3391773) (lf 945863679390810132) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 303117) (lf 3195179) (lf 1062964968028782612) (lf 303117)) (node (lf 130304812884109) (lf 8043492070646436053020) (lf 130304812884109) (lf 130304812884109)) (node (lf 100344827939109294114947140) (lf 9371846809433940754486) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 15638257863) (lf 1157540566511796298) (lf 15638257863) (lf 15638257863))) (node (node (lf 1216014783430770703) (lf 3440993) (lf 9224434971037418749978) (lf 1216014783430770703)) (node (lf 11437512784544570728470) (lf 981870488995971100) (lf 11437512784544570728470) (lf 11437512784544570728470)) (node (lf 16174948497) (lf 9371909873022863589454) (lf 16174948497) (lf 16174948497)) (node (lf 111225898279994892218925104) (lf 1098955282677137420) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 50029859676187) (lf 136352529088632) (lf 134153572876356) (lf 50029859676187)) (node (lf 4228341807) (lf 8855419026968287068190) (lf 4228341807) (lf 4228341807)) (node (lf 9076798002144061571270) (lf 1157516373229092878) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 66528440295513) (lf 738668406630416398) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 1319071) (lf 5829873772398985314328) (lf 1319071) (lf 1319071)) (node (lf 179226167279687) (lf 8043699245025388494892) (lf 179226167279687) (lf 179226167279687)) (node (lf 8389369933) (lf 1157562553523453978) (lf 8389369933) (lf 8389369933)) (node (lf 2105473) (lf 9076861011850404134926) (lf 2105473) (lf 2105473)))) (node (node (node (lf 11342585991) (lf 3350935) (lf 90170020102166) (lf 11342585991)) (node (lf 855780697969049742) (lf 8043555121041219354652) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 121509793800333) (lf 9372062982216054931510) (lf 121509793800333) (lf 121509793800333)) (node (lf 132506789404841) (lf 1157559258746617938) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 44531361898509) (lf 3408241) (lf 8707755005684329529380) (lf 44531361898509)) (node (lf 3825639449) (lf 756691607138664478) (lf 3825639449) (lf 3825639449)) (node (lf 1744981) (lf 1144031961553010774) (lf 1744981) (lf 1744981)) (node (lf 2056435) (lf 9224065668171392303116) (lf 2056435) (lf 2056435))) (node (node (lf 981886983818403978) (lf 702640715028725776) (lf 9224434995226674561094) (lf 981886983818403978)) (node (lf 17114325167) (lf 783718702461075496) (lf 17114325167) (lf 17114325167)) (node (lf 14564384981) (lf 141297579147284) (lf 14564384981) (lf 14564384981)) (node (lf 69827377979499) (lf 82472901722126) (lf 69827377979499) (lf 69827377979499))) (node (node (lf 161631833538599) (lf 8043492068447412797464) (lf 161631833538599) (lf 161631833538599)) (node (lf 57729796874311) (lf 7600878309163263246382) (lf 57729796874311) (lf 57729796874311)) (node (lf 6376054815) (lf 882796797234806822) (lf 6376054815) (lf 6376054815)) (node (lf 3514795) (lf 882790193923571732) (lf 3514795) (lf 3514795)))) (node (node (node (lf 10403045515) (lf 3408201) (lf 115458787917846) (lf 10403045515)) (node (lf 11879686313) (lf 8043600157037493141532) (lf 11879686313) (lf 11879686313)) (node (lf 114912858300559) (lf 8855419042361449857082) (lf 114912858300559) (lf 114912858300559)) (node (lf 893035) (lf 1157562559026380908) (lf 893035) (lf 893035))) (node (node (lf 46732801155093) (lf 3506553) (lf 9076680881059448520742) (lf 46732801155093)) (node (lf 4094124059) (lf 6863008537417445982238) (lf 4094124059) (lf 4094124059)) (node (lf 134704738771155) (lf 134151224172660) (lf 134704738771155) (lf 134704738771155)) (node (lf 2023543) (lf 7305793435686459179020) (lf 2023543) (lf 2023543))) (node (node (lf 846764701413228684) (lf 7600833256674315042832) (lf 135253487173706) (lf 846764701413228684)) (node (lf 2105535) (lf 9371846801737359360040) (lf 2105535) (lf 2105535)) (node (lf 67626341195803) (lf 1318932) (lf 67626341195803) (lf 67626341195803)) (node (lf 1144052310303654106) (lf 7453367389375915655182) (lf 1144052310303654106) (lf 1144052310303654106))) (node (node (lf 10920940896786848227364) (lf 7822239225953552613400) (lf 10920940896786848227364) (lf 10920940896786848227364)) (node (lf 14027399365) (lf 7896134300734210031662) (lf 14027399365) (lf 14027399365)) (node (lf 778273) (lf 1125991177113255974) (lf 778273) (lf 778273)) (node (lf 3326231) (lf 1107975676205760532) (lf 3326231) (lf 3326231)))) (node (node (node (lf 112711552835723) (lf 3227987) (lf 7453367395972985421850) (lf 112711552835723)) (node (lf 33538661720085) (lf 9371864809538799108124) (lf 33538661720085) (lf 33538661720085)) (node (lf 5436465169) (lf 963880279742267464) (lf 5436465169) (lf 5436465169)) (node (lf 13429788191944845393964) (lf 8707502790911056789516) (lf 13429788191944845393964) (lf 13429788191944845393964))) (node (node (lf 118209782210711) (lf 3383707) (lf 9002902928456405270596) (lf 118209782210711)) (node (lf 4094124061) (lf 837756400431480862) (lf 4094124061) (lf 4094124061)) (node (lf 65426781003799) (lf 945844441829752844) (lf 65426781003799) (lf 65426781003799)) (node (lf 136905775440055) (lf 9076707888363561631756) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 86441664369572614550798358) (lf 8855337954478412857360) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 1613893) (lf 9371927866530652176424) (lf 1613893) (lf 1613893)) (node (lf 138003676356763) (lf 738678859909857306) (lf 138003676356763) (lf 138003676356763)) (node (lf 114852675792886373586534460) (lf 8707773007988211138574) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 163834346455084) (lf 963853891463200792) (lf 163834346455084) (lf 163834346455084)) (node (lf 129206375243915) (lf 9371927869829187059758) (lf 129206375243915) (lf 129206375243915)) (node (lf 1810593) (lf 1157560357318737988) (lf 1810593) (lf 1810593)) (node (lf 3359007) (lf 1098986069003108372) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 565285) (lf 3326251) (lf 15570108436) (lf 565285)) (node (lf 8707709976289488437388) (lf 9371657643955939688476) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 130306155323595) (lf 8855364996966898057270) (lf 130306155323595) (lf 130306155323595)) (node (lf 15503777959) (lf 17248632906) (lf 15503777959) (lf 15503777959))) (node (node (lf 96217938911371) (lf 3539297) (lf 7231871364596804927524) (lf 96217938911371)) (node (lf 16577405111) (lf 9372026939125384740892) (lf 16577405111) (lf 16577405111)) (node (lf 1522266157846528083) (lf 9372026966613175435342) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 1153054011597586640) (lf 7231799293808627335180) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 1270064576834289691) (lf 6715299469142098378768) (lf 9224471022924181962820) (lf 1270064576834289691)) (node (lf 4228309023) (lf 9150666011339979096094) (lf 4228309023) (lf 4228309023)) (node (lf 9076798002144061472918) (lf 909815644944941070) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 113643749955258445950943288) (lf 909805195020632078) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 1351717) (lf 7600761203478323494936) (lf 1351717) (lf 1351717)) (node (lf 113812943986823) (lf 9371864818334892130348) (lf 113812943986823) (lf 113812943986823)) (node (lf 14832853197) (lf 1157533966891794468) (lf 14832853197) (lf 14832853197)) (node (lf 1056881) (lf 9076897040647423164430) (lf 1056881) (lf 1056881)))) (node (node (node (lf 11342651537) (lf 3473729) (lf 7453367393773962166294) (lf 11342651537)) (node (lf 3288719377) (lf 7600842270470639566876) (lf 3288719377) (lf 3288719377)) (node (lf 8117504253868195217548) (lf 9371846811632964010042) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 136905372803273) (lf 1157554862176436328) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 10035389090458612408332) (lf 3506545) (lf 115459727441956) (lf 10035389090458612408332)) (node (lf 8120639513) (lf 774706005648179230) (lf 8120639513) (lf 8120639513)) (node (lf 51132995624981) (lf 1117012562677792858) (lf 51132995624981) (lf 51132995624981)) (node (lf 68727597867061) (lf 7453223273088327909388) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 33537051025429) (lf 6715326490739862650896) (lf 9224471024023693590598) (lf 33537051025429)) (node (lf 516145) (lf 7896026211044618059816) (lf 516145) (lf 516145)) (node (lf 14564368585) (lf 107762944606228) (lf 14564368585) (lf 14564368585)) (node (lf 68727732002875) (lf 7305604285601620901902) (lf 68727732002875) (lf 68727732002875))) (node (node (lf 127005875314855) (lf 6715371531134182948888) (lf 127005875314855) (lf 127005875314855)) (node (lf 12101460473106039095364) (lf 7600896323561772761134) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 14967070935) (lf 1157536166049300518) (lf 14967070935) (lf 14967070935)) (node (lf 3293453) (lf 1062934181702746132) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1155085) (lf 3539273) (lf 134150485868566) (lf 1155085)) (node (lf 16174686377) (lf 7379535384781250838556) (lf 16174686377) (lf 16174686377)) (node (lf 122609439694991) (lf 9150666026733141884986) (lf 122609439694991) (lf 122609439694991)) (node (lf 16846266603) (lf 16510099574) (lf 16846266603) (lf 16846266603))) (node (node (lf 30238650343447) (lf 3244411) (lf 8707809049979369701414) (lf 30238650343447)) (node (lf 11585104751533025091610) (lf 8043600158137004769310) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 134705007206597) (lf 141296639574028) (lf 134705007206597) (lf 134705007206597)) (node (lf 69826975031351) (lf 107761535320076) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 1302559) (lf 7527055287578597376016) (lf 127557442535506) (lf 1302559)) (node (lf 2105533) (lf 7896134297435675148328) (lf 2105533) (lf 2105533)) (node (lf 67626072629275) (lf 141303753916436) (lf 67626072629275) (lf 67626072629275)) (node (lf 1130536563082215610) (lf 9002893891570336563214) (lf 1130536563082215610) (lf 1130536563082215610))) (node (node (lf 128104447402149) (lf 9371765728147973521432) (lf 128104447402149) (lf 128104447402149)) (node (lf 15638077641) (lf 927837189072076846) (lf 15638077641) (lf 15638077641)) (node (lf 1056857) (lf 1157533969039278148) (lf 1056857) (lf 1056857)) (node (lf 3473689) (lf 909818389160312852) (lf 3473689) (lf 3473689)))) (node (node (node (lf 112711552966797) (lf 3375445) (lf 9224254827052323602458) (lf 112711552966797)) (node (lf 12416622757) (lf 8855364982673246896156) (lf 12416622757) (lf 12416622757)) (node (lf 7583965257) (lf 9371900864724097204300) (lf 7583965257) (lf 7583965257)) (node (lf 132507057627309) (lf 9224011624975863758860) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 963870386419859607) (lf 3506559) (lf 8560199085085080240196) (lf 963870386419859607)) (node (lf 4094009373) (lf 7600977379558972555294) (lf 4094009373) (lf 4094009373)) (node (lf 119311441748167) (lf 1157554856002420748) (lf 119311441748167) (lf 119311441748167)) (node (lf 140204310323415) (lf 9002956940865608237068) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 122606218043535) (lf 9371864802941729341456) (lf 122606218043535) (lf 122606218043535)) (node (lf 5704884293) (lf 7527055302971760164908) (lf 5704884293) (lf 5704884293)) (node (lf 138003407790235) (lf 1157532866709061658) (lf 138003407790235) (lf 138003407790235)) (node (lf 14093889002893577470046) (lf 8707809036785230168078) (lf 14093889002893577470046) (lf 14093889002893577470046))) (node (node (lf 7315267629) (lf 9372026936926361485336) (lf 7315267629) (lf 7315267629)) (node (lf 8634004080183119200394) (lf 1116988373421981742) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 2105553) (lf 945864784204152902) (lf 2105553) (lf 2105553)) (node (lf 3522847) (lf 945864778902454292) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 1630343) (lf 3359023) (lf 16509747220) (lf 1630343)) (node (lf 3154436111) (lf 7600815248872875294748) (lf 3154436111) (lf 3154436111)) (node (lf 112713566560397) (lf 8855392018564662329398) (lf 112713566560397) (lf 112713566560397)) (node (lf 66528037642281) (lf 1157560357721391178) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 6420178585566483398790) (lf 3260771) (lf 91270471270436) (lf 6420178585566483398790)) (node (lf 16577454263) (lf 6715371534432717832222) (lf 16577454263) (lf 16577454263)) (node (lf 120410953392339) (lf 1080980467123880020) (lf 120410953392339) (lf 120410953392339)) (node (lf 16577896691) (lf 8559964867118130970636) (lf 16577896691) (lf 16577896691))) (node (node (lf 120409073885339) (lf 5829873768000938803216) (lf 111063962566726) (lf 120409073885339)) (node (lf 8523341855) (lf 8855211866882985787432) (lf 8523341855) (lf 8523341855)) (node (lf 8120901719) (lf 10805690382) (lf 8120901719) (lf 8120901719)) (node (lf 136905775554793) (lf 9529622542) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 98967590600869) (lf 9371648634557661675544) (lf 98967590600869) (lf 98967590600869)) (node (lf 7896134315035445444742) (lf 9150566939844758159404) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 14832738461) (lf 1157552658589745188) (lf 14832738461) (lf 14832738461)) (node (lf 3219847) (lf 747680004065902612) (lf 3219847) (lf 3219847)))) (node (node (node (lf 92369178460294) (lf 3178821) (lf 7453376400973216923670) (lf 92369178460294)) (node (lf 7583703085) (lf 8855220867485170778140) (lf 7583703085) (lf 7583703085)) (node (lf 44535523139655) (lf 9371864826031473524794) (lf 44535523139655) (lf 44535523139655)) (node (lf 1117024664621465800) (lf 1157560359734657128) (lf 1117024664621465800) (lf 1117024664621465800))) (node (node (lf 14026940559) (lf 3211639) (lf 134151425392676) (lf 14026940559)) (node (lf 16711622839) (lf 7600842271570151194654) (lf 16711622839) (lf 16711622839)) (node (lf 64327672045637) (lf 9372063014101892137072) (lf 64327672045637) (lf 64327672045637)) (node (lf 1675407239156768820) (lf 9224110704167666089996) (lf 1675407239156768820) (lf 1675407239156768820))) (node (node (lf 33537050976269) (lf 8043492064049366286352) (lf 115462277578826) (lf 33537050976269)) (node (lf 1056825) (lf 8043618178033072422952) (lf 1056825) (lf 1056825)) (node (lf 14564270233) (lf 141300532297748) (lf 14564270233) (lf 14564270233)) (node (lf 69827243499579) (lf 9224065669270903930894) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 819750800968704134) (lf 9371702677753190219800) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 119310502125765) (lf 9371783754641110941742) (lf 119310502125765) (lf 119310502125765)) (node (lf 14967038159) (lf 1157552658723962918) (lf 14967038159) (lf 14967038159)) (node (lf 3408145) (lf 1125984577425457172) (lf 3408145) (lf 3408145)))) (node (node (node (lf 3020136461) (lf 3260747) (lf 90170288537626) (lf 3020136461)) (node (lf 16308953269) (lf 9150422815860589019164) (lf 16308953269) (lf 16308953269)) (node (lf 936862535504150670) (lf 9372062984415078187066) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 1941613) (lf 1157560360539963508) (lf 1941613) (lf 1941613))) (node (node (lf 1252047979033067543) (lf 3375485) (lf 127554489745446) (lf 1252047979033067543)) (node (lf 12819325083) (lf 7379535385880762466334) (lf 12819325083) (lf 12819325083)) (node (lf 1098999269854716100) (lf 747686058225090572) (lf 1098999269854716100) (lf 1098999269854716100)) (node (lf 1684415537855774774) (lf 7453376395475658784780) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 34636696870927) (lf 783705508321542160) (lf 134154512400466) (lf 34636696870927)) (node (lf 1450145) (lf 7896161319033439420456) (lf 1450145) (lf 1450145)) (node (lf 121510733439131) (lf 1157515274254319638) (lf 121510733439131) (lf 121510733439131)) (node (lf 68727732084797) (lf 7748524301755060109326) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 128105521160359) (lf 900803496679899160) (lf 128105521160359) (lf 128105521160359)) (node (lf 50033081294923) (lf 954858786836348974) (lf 50033081294923) (lf 50033081294923)) (node (lf 1827037) (lf 1157540566109143108) (lf 1827037) (lf 1827037)) (node (lf 3277083) (lf 1098969576328445972) (lf 3277083) (lf 3277083)))) (node (node (node (lf 918828892453707914) (lf 3490133) (lf 108861986488346) (lf 918828892453707914)) (node (lf 16443154597) (lf 8855392004271011168284) (lf 16443154597) (lf 16443154597)) (node (lf 14027448521) (lf 9150666036628746534988) (lf 14027448521) (lf 14027448521)) (node (lf 130307833036972) (lf 747674506507747340) (lf 130307833036972) (lf 130307833036972))) (node (node (lf 10330428900450345598996) (lf 878304192522305566) (lf 9076707919149887209540) (lf 10330428900450345598996)) (node (lf 12685107373) (lf 7896134291938117009438) (lf 12685107373) (lf 12685107373)) (node (lf 122609976631495) (lf 1125988426924900364) (lf 122609976631495) (lf 122609976631495)) (node (lf 9372063017957968363734) (lf 129751768203276) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 8191210140627843104918) (lf 8855391997673941401616) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 112163609419970) (lf 819749698503360556) (lf 112163609419970) (lf 112163609419970)) (node (lf 9224371956933029609626) (lf 1157540563290570778) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 14093889002893308837950) (lf 9224317870850037137422) (lf 14093889002893308837950) (lf 14093889002893308837950))) (node (node (lf 7315234829) (lf 6420178592157042720796) (lf 7315234829) (lf 7315234829)) (node (lf 59928820162635) (lf 8043618184630142189620) (lf 59928820162635) (lf 59928820162635)) (node (lf 1925351) (lf 13288128545) (lf 1925351) (lf 1925351)) (node (lf 3260711) (lf 1126008766681628692) (lf 3260711) (lf 3260711)))))) (node (node (node (node (node (lf 1597579) (lf 3506473) (lf 1098989367538040852) (lf 1597579)) (node (lf 103915460010125) (lf 7600770212876601507868) (lf 103915460010125) (lf 103915460010125)) (node (lf 59928551710733) (lf 1144013269855338548) (lf 59928551710733) (lf 59928551710733)) (node (lf 1990851) (lf 1126008769299300422) (lf 1990851) (lf 1990851))) (node (node (lf 43433863553039) (lf 3318163) (lf 9002956948562189631514) (lf 43433863553039)) (node (lf 65425170161703) (lf 9371909845535072895004) (lf 65425170161703) (lf 65425170161703)) (node (lf 14027432081) (lf 7896161339924160348238) (lf 14027432081) (lf 14027432081)) (node (lf 13577380161132188991536) (lf 1044912086343385100) (lf 13577380161132188991536) (lf 13577380161132188991536))) (node (node (lf 972878685320454294) (lf 1144026468625399884) (lf 127556503011396) (lf 972878685320454294)) (node (lf 851282596235411612) (lf 8043744273325080887326) (lf 851282596235411612) (lf 851282596235411612)) (node (lf 135804116164759) (lf 738678859104550926) (lf 135804116164759) (lf 135804116164759)) (node (lf 9372058511608756486326) (lf 137448349712396) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 270365) (lf 9372026932528314974224) (lf 270365) (lf 270365)) (node (lf 1468220762757857351) (lf 9371783753541599313964) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 6241820749) (lf 17248239642) (lf 6241820749) (lf 6241820749)) (node (lf 9445881521099733975230) (lf 9224416950041839468558) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 13355901063) (lf 3522871) (lf 84672461881366) (lf 13355901063)) (node (lf 104465417232550) (lf 9371702679952213475356) (lf 104465417232550) (lf 104465417232550)) (node (lf 114912724033677) (lf 9371927874227233570870) (lf 114912724033677) (lf 114912724033677)) (node (lf 1621361843598065704) (lf 14094180434) (lf 1621361843598065704) (lf 1621361843598065704))) (node (node (lf 7600842271574514024582) (lf 3244397) (lf 107763145932836) (lf 7600842271574514024582)) (node (lf 3825655849) (lf 7895963155152276619294) (lf 3825655849) (lf 3825655849)) (node (lf 1089988771796639938) (lf 9150666042126304673878) (lf 1089988771796639938) (lf 1089988771796639938)) (node (lf 16577880275) (lf 8707556834106585333772) (lf 16577880275) (lf 16577880275))) (node (node (lf 837756402579759242) (lf 7822122127965194256400) (lf 9224317901636362715206) (lf 837756402579759242)) (node (lf 12819292335) (lf 7895990182247599030312) (lf 12819292335) (lf 12819292335)) (node (lf 8120901705) (lf 88520752545812) (lf 8120901705) (lf 8120901705)) (node (lf 9445854497302006923448) (lf 7231799294908138962958) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 30239724216359) (lf 7600770210677578252312) (lf 30239724216359) (lf 30239724216359)) (node (lf 44535120453701) (lf 9372062976718496792620) (lf 44535120453701) (lf 44535120453701)) (node (lf 6376087583) (lf 17248321572) (lf 6376087583) (lf 6376087583)) (node (lf 3416479) (lf 1107967979624251412) (lf 3416479) (lf 3416479)))) (node (node (node (lf 9597722763) (lf 3293511) (lf 9002920917566147346454) (lf 9597722763)) (node (lf 11879702697) (lf 6863008536317934354460) (lf 11879702697) (lf 11879702697)) (node (lf 12322848423588720623630) (lf 8855392020763685584954) (lf 12322848423588720623630) (lf 12322848423588720623630)) (node (lf 1925227) (lf 1108015261510713452) (lf 1925227) (lf 1925227))) (node (node (lf 29139004497941) (lf 3424633) (lf 7748515307749944885286) (lf 29139004497941)) (node (lf 16711622825) (lf 9371729702649489375262) (lf 16711622825) (lf 16711622825)) (node (lf 102762974726248130400632852) (lf 141302814277665) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 136355885498548) (lf 8560036924712169029644) (lf 136355885498548) (lf 136355885498548))) (node (node (lf 85837127663781805736230924) (lf 6420241635954756255760) (lf 129755928952906) (lf 85837127663781805736230924)) (node (lf 1564857) (lf 7896107275837910876200) (lf 1564857) (lf 1564857)) (node (lf 52232909905995) (lf 129753177489428) (lf 52232909905995) (lf 52232909905995)) (node (lf 140204578791611) (lf 7748380186566983991310) (lf 140204578791611) (lf 140204578791611))) (node (node (lf 1384489) (lf 8855220865286147522584) (lf 1384489) (lf 1384489)) (node (lf 14564270279) (lf 900815591307804718) (lf 14564270279) (lf 14564270279)) (node (lf 17114587295) (lf 1157559255793827878) (lf 17114587295) (lf 17114587295)) (node (lf 3211543) (lf 945846087204503572) (lf 3211543) (lf 3211543)))) (node (node (node (lf 95117487743115) (lf 3490125) (lf 91269800181786) (lf 95117487743115)) (node (lf 16241868980) (lf 900805695703154716) (lf 16241868980) (lf 16241868980)) (node (lf 5436465229) (lf 9371864833728054919240) (lf 5436465229) (lf 5436465229)) (node (lf 13429788193594314408012) (lf 7231763265011608305676) (lf 13429788193594314408012) (lf 13429788193594314408012))) (node (node (lf 118209782161559) (lf 3506557) (lf 137450094542886) (lf 118209782161559)) (node (lf 1548349) (lf 8043618172535514284062) (lf 1548349) (lf 1548349)) (node (lf 52232641470487) (lf 1157533965281181708) (lf 52232641470487) (lf 52232641470487)) (node (lf 140204444672215) (lf 8707773006888699510796) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 52231030431767) (lf 7527109330774125920272) (lf 9224480052113669275756) (lf 52231030431767)) (node (lf 1630403) (lf 963862687556223016) (lf 1630403) (lf 1630403)) (node (lf 138003676356819) (lf 1157559254720086038) (lf 138003676356819) (lf 138003676356819)) (node (lf 114852675792889672658419772) (lf 9076689875064563744782) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 15637749925) (lf 7896161310237346398232) (lf 15637749925) (lf 15637749925)) (node (lf 113813212455051) (lf 9371909855430677545006) (lf 113813212455051) (lf 113813212455051)) (node (lf 1810649) (lf 13154656324) (lf 1810649) (lf 1810649)) (node (lf 3473693) (lf 1044942872669356052) (lf 3473693) (lf 3473693))))) (node (node (node (node (lf 565261) (lf 3244331) (lf 14093533204) (lf 565261)) (node (lf 846773498580074636) (lf 8855148809891132719132) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 100344827939109294114947084) (lf 918834387863830582) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 15638257831) (lf 1157552661139882058) (lf 15638257831) (lf 15638257831))) (node (node (lf 96216999387275) (lf 3473761) (lf 134150754304026) (lf 96216999387275)) (node (lf 93696104730989123407757334) (lf 9371927859933582409756) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1728595) (lf 981897976786665550) (lf 1728595) (lf 1728595)) (node (lf 132507057856721) (lf 1107962482066096140) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 50031738724379) (lf 139651063988348) (lf 135253084520516) (lf 50031738724379)) (node (lf 4228341791) (lf 9150566932148176764958) (lf 4228341791) (lf 4228341791)) (node (lf 8191327264458147414166) (lf 882794047180668942) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 66528440295481) (lf 747675606019375118) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 1319069) (lf 6420169582758764707864) (lf 1319069) (lf 1319069)) (node (lf 179226167328839) (lf 8855355984270085161004) (lf 179226167328839) (lf 179226167328839)) (node (lf 6241755165) (lf 747687708901818404) (lf 6241755165) (lf 6241755165)) (node (lf 1056895) (lf 9224434964440348983310) (lf 1056895) (lf 1056895)))) (node (node (node (lf 13490069639) (lf 3375425) (lf 8560036930209727168534) (lf 13490069639)) (node (lf 104465350049934) (lf 774704906136551452) (lf 104465350049934) (lf 104465350049934)) (node (lf 130305886822541) (lf 1144014369366966326) (lf 130305886822541) (lf 130305886822541)) (node (lf 136904835915977) (lf 1108000967859552338) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 10035389081661512728588) (lf 3441009) (lf 108862657576996) (lf 10035389081661512728588)) (node (lf 8120639541) (lf 6862963501421172195358) (lf 8120639541) (lf 8120639541)) (node (lf 64327403610195) (lf 9150666044325327929434) (lf 64327403610195) (lf 64327403610195)) (node (lf 1990867) (lf 6125057699778824273932) (lf 1990867) (lf 1990867))) (node (node (lf 981886983952621706) (lf 9371648630159615164432) (lf 134153707094086) (lf 981886983952621706)) (node (lf 17114325151) (lf 9371729708147047514152) (lf 17114325151) (lf 17114325151)) (node (lf 14564384969) (lf 91270269943828) (lf 14564384969) (lf 14564384969)) (node (lf 69827377979483) (lf 9002686725987477143566) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 100617059377319) (lf 8855148807692109463576) (lf 100617059377319) (lf 100617059377319)) (node (lf 57730333745223) (lf 7822239238048180518958) (lf 57730333745223) (lf 57730333745223)) (node (lf 8523604047) (lf 1157532867514368038) (lf 8523604047) (lf 8523604047)) (node (lf 3547567) (lf 891797393312530452) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13624270987) (lf 3424585) (lf 127553416003606) (lf 13624270987)) (node (lf 11879686289) (lf 8855256896282189807644) (lf 11879686289) (lf 11879686289)) (node (lf 114912858267791) (lf 9150566947541339553850) (lf 114912858267791) (lf 114912858267791)) (node (lf 8255266891) (lf 16375513121) (lf 8255266891) (lf 8255266891))) (node (node (lf 46732801187861) (lf 3539321) (lf 8560181054193896308774) (lf 46732801187861)) (node (lf 4228341787) (lf 7379517371482252951582) (lf 4228341787) (lf 4228341787)) (node (lf 121510330785989) (lf 725157614727577612) (lf 121510330785989) (lf 121510330785989)) (node (lf 69827109511255) (lf 7453367388276404027404) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 990895282853224602) (lf 774698309066784784) (lf 137452510462026) (lf 990895282853224602)) (node (lf 1548473) (lf 8855355982071061905448) (lf 1548473) (lf 1548473)) (node (lf 67626072694859) (lf 2105364) (lf 67626072694859) (lf 67626072694859)) (node (lf 1144052310303654074) (lf 8560172033800502018062) (lf 1144052310303654074) (lf 1144052310303654074))) (node (node (lf 97318121824421) (lf 7896026202248525037592) (lf 97318121824421) (lf 97318121824421)) (node (lf 128107668906181) (lf 8043708253324154880046) (lf 128107668906181) (lf 128107668906181)) (node (lf 761945) (lf 1157562554328760358) (lf 761945) (lf 761945)) (node (lf 3375385) (lf 1125990074983677972) (lf 3375385) (lf 3375385)))) (node (node (node (lf 95118293082253) (lf 3277139) (lf 7748515301152875118618) (lf 95118293082253)) (node (lf 64324987297813) (lf 7822347314543632957468) (lf 64324987297813) (lf 64324987297813)) (node (lf 5436448841) (lf 1080973870054113352) (lf 5436448841) (lf 5436448841)) (node (lf 132507057873101) (lf 78074720927756) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 118209782145159) (lf 3408255) (lf 9076689904751377694788) (lf 118209782145159)) (node (lf 8389107771) (lf 9371783745845017919518) (lf 8389107771) (lf 8389107771)) (node (lf 65427317907479) (lf 1157540562351046668) (lf 65427317907479) (lf 65427317907479)) (node (lf 136905775308983) (lf 9224281840953506480140) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 86441664369572614550765582) (lf 900799098633388048) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 46734412161093) (lf 1080956277868068904) (lf 46734412161093) (lf 46734412161093)) (node (lf 138003407855819) (lf 747686059164614682) (lf 138003407855819) (lf 138003407855819)) (node (lf 2089087) (lf 111060204470286) (lf 2089087) (lf 2089087))) (node (node (lf 163834346553388) (lf 9371909843336049639448) (lf 163834346553388) (lf 163834346553388)) (node (lf 120410416439435) (lf 9150666020136072118318) (lf 120410416439435) (lf 120410416439435)) (node (lf 1777873) (lf 1157562556342026308) (lf 1777873) (lf 1777873)) (node (lf 3408159) (lf 1107993268392067092) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 1171591) (lf 3391789) (lf 15838576660) (lf 1171591)) (node (lf 1433647) (lf 6715371533333206204444) (lf 1433647) (lf 1433647)) (node (lf 114912724082829) (lf 927841587118587958) (lf 114912724082829) (lf 114912724082829)) (node (lf 1108013067185733798) (lf 1098989370558283850) (lf 1108013067185733798) (lf 1108013067185733798))) (node (node (lf 113810124955787) (lf 3162467) (lf 7305658340891777351716) (lf 113810124955787)) (node (lf 101717107859607) (lf 9372062967922403770396) (lf 101717107859607) (lf 101717107859607)) (node (lf 185823237144659) (lf 1144027563506499662) (lf 185823237144659) (lf 185823237144659)) (node (lf 1153054011597390000) (lf 7305586270103599759372) (lf 1153054011597390000) (lf 1153054011597390000))) (node (node (lf 102815008792731) (lf 7600743184681767469072) (lf 9224480030123436720196) (lf 102815008792731)) (node (lf 8523341879) (lf 1080950780309930014) (lf 8523341879) (lf 8523341879)) (node (lf 9076798001593970114710) (lf 945844441963970574) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 113643749955258445950812216) (lf 945833992576466958) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 3020234789) (lf 7895909108658213191704) (lf 3020234789) (lf 3020234789)) (node (lf 127008023060679) (lf 7896161321232462676012) (lf 127008023060679) (lf 127008023060679)) (node (lf 14832853149) (lf 909817295487451172) (lf 14832853149) (lf 14832853149)) (node (lf 2105599) (lf 9224470993237368012814) (lf 2105599) (lf 2105599)))) (node (node (node (lf 13490135185) (lf 3506497) (lf 107762206408726) (lf 13490135185)) (node (lf 7583703087) (lf 7822203199355556839452) (lf 7583703087) (lf 7583703087)) (node (lf 8707854109071898132620) (lf 8043699252721969889338) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 136905372803241) (lf 15570575464) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 9731956877) (lf 3539313) (lf 9224317882944665042980) (lf 9731956877)) (node (lf 12416639157) (lf 9371720695450234617886) (lf 12416639157) (lf 12416639157)) (node (lf 64327135158341) (lf 9372063002007264231514) (lf 64327135158341) (lf 64327135158341)) (node (lf 66528305913909) (lf 7748371178268217606156) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 51129237069845) (lf 6862900443329807499280) (lf 9224480031222948347974) (lf 51129237069845)) (node (lf 516129) (lf 8855256902879259574312) (lf 516129) (lf 516129)) (node (lf 16711885013) (lf 107760797122580) (lf 16711885013) (lf 16711885013)) (node (lf 68727731871803) (lf 7748326143371455447054) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 127004935774343) (lf 7895963151853741735960) (lf 127004935774343) (lf 127004935774343)) (node (lf 12101532535098593321030) (lf 7896044228741662457902) (lf 12101532535098593321030) (lf 12101532535098593321030)) (node (lf 14967070927) (lf 945847192018108454) (lf 14967070927) (lf 14967070927)) (node (lf 3244303) (lf 10334978068) (lf 3244303) (lf 3244303)))) (node (node (node (lf 24740957921293) (lf 3162443) (lf 137449020801046) (lf 24740957921293)) (node (lf 16174686353) (lf 7527109337371195686940) (lf 16174686353) (lf 16174686353)) (node (lf 122609439662223) (lf 1080966173472718906) (lf 122609439662223) (lf 122609439662223)) (node (lf 15906726091) (lf 17248993398) (lf 15906726091) (lf 15906726091))) (node (node (lf 47830836387863) (lf 3277179) (lf 115459861659686) (lf 47830836387863)) (node (lf 12685107355) (lf 8855256897381701435422) (lf 12685107355) (lf 12685107355)) (node (lf 9003002018649834406084) (lf 1157509776025010188) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1684415537923154006) (lf 9002893890470824935436) (lf 1684415537923154006) (lf 1684415537923154006))) (node (node (lf 17044242358287) (lf 7600842263873569800208) (lf 9224416987425234813010) (lf 17044242358287)) (node (lf 1515697) (lf 8855364989270316662824) (lf 1515697) (lf 1515697)) (node (lf 104576584825608357357961242) (lf 137449758998548) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 9372076526007534436538) (lf 9076680867865308987406) (lf 9372076526007534436538) (lf 9372076526007534436538))) (node (node (lf 11879653543) (lf 8043618169236979400728) (lf 11879653543) (lf 11879653543)) (node (lf 15638143177) (lf 9371873826633658515502) (lf 15638143177) (lf 15638143177)) (node (lf 1056849) (lf 909834887673495620) (lf 1056849) (lf 1056849)) (node (lf 3490073) (lf 945847186716147732) (lf 3490073) (lf 3490073)))) (node (node (node (lf 774704907479523466) (lf 3391829) (lf 7453376403172240179226) (lf 774704907479523466)) (node (lf 16443187381) (lf 927827293467426844) (lf 16443187381) (lf 16443187381)) (node (lf 5436416017) (lf 8855401037858544992332) (lf 5436416017) (lf 5436416017)) (node (lf 131957302051020) (lf 675616911396077580) (lf 131957302051020) (lf 131957302051020))) (node (node (lf 963870386017198214) (lf 3539327) (lf 8707773037675025088580) (lf 963870386017198214)) (node (lf 8389107757) (lf 8043699237328807100446) (lf 8389107757) (lf 8389107757)) (node (lf 135804250415315) (lf 10805673996) (lf 135804250415315) (lf 135804250415315)) (node (lf 140204310323383) (lf 9224317869750525509644) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 122608365592719) (lf 7822347307946563190800) (lf 122608365592719) (lf 122608365592719)) (node (lf 1459212463857270853) (lf 7600842279266732589100) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 9224371956933029675210) (lf 891801247240732698) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 14093889002893577470014) (lf 115458251046926) (lf 14093889002893577470014) (lf 14093889002893577470014))) (node (node (lf 3020201997) (lf 1143997876692549656) (lf 3020201997) (lf 3020201997)) (node (lf 8634058123378647646346) (lf 9372062977818008420398) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 1712289) (lf 1157552660871446598) (lf 1712289) (lf 1712289)) (node (lf 3178789) (lf 13288128532) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 10134610055) (lf 3522863) (lf 16778215444) (lf 10134610055)) (node (lf 11142112670088899641358) (lf 7822176177757792567324) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 130306960629963) (lf 954863184882860086) (lf 130306960629963) (lf 130306960629963)) (node (lf 62129453998121) (lf 1157562556744679498) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 7600770206283894702214) (lf 3309923) (lf 9076545771971115532324) (lf 7600770206283894702214)) (node (lf 12282290327) (lf 6862945487022662680606) (lf 12282290327) (lf 12282290327)) (node (lf 133605361361107) (lf 9372026969911710318676) (lf 133605361361107) (lf 133605361361107)) (node (lf 16846332147) (lf 82472767504396) (lf 16846332147) (lf 16846332147))) (node (node (lf 102815008776331) (lf 6198808649475800924176) (lf 9002920943954426413126) (lf 102815008776331)) (node (lf 12819325111) (lf 6715398561528040243240) (lf 12819325111) (lf 12819325111)) (node (lf 5973401625) (lf 17248141326) (lf 5973401625) (lf 5973401625)) (node (lf 136905775554777) (lf 1098956382188765198) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 11544101029) (lf 6198817661073102192664) (lf 11544101029) (lf 11544101029)) (node (lf 8486430125394151096454) (lf 981879285088993324) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1826911) (lf 1157554857613033508) (lf 1826911) (lf 1826911)) (node (lf 3252619) (lf 882787994900283412) (lf 3252619) (lf 3252619)))) (node (node (node (lf 109961364504710) (lf 3293509) (lf 108861718052886) (lf 109961364504710)) (node (lf 3288670225) (lf 783712105391308828) (lf 3288670225) (lf 3288670225)) (node (lf 44535523106831) (lf 8043708259921224646714) (lf 44535523106831) (lf 44535523106831)) (node (lf 1117024664621465768) (lf 1126027460996972648) (lf 1117024664621465768) (lf 1117024664621465768))) (node (node (lf 11879456909) (lf 3252619) (lf 135250937036836) (lf 11879456909)) (node (lf 12416622761) (lf 7822203200455068467230) (lf 12416622761) (lf 12416622761)) (node (lf 51132995510293) (lf 1144046255204171888) (lf 51132995510293) (lf 51132995510293)) (node (lf 1675405039931916340) (lf 7231871351402665394188) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 51129237020685) (lf 7379454313390888255504) (lf 9224317903835385970762) (lf 51129237020685)) (node (lf 401441) (lf 837761897989619752) (lf 401441) (lf 401441)) (node (lf 16711884953) (lf 111061479538708) (lf 16711884953) (lf 16711884953)) (node (lf 67627146502203) (lf 7231862345302922264590) (lf 67627146502203) (lf 67627146502203))) (node (node (lf 1035927981531660455) (lf 7895981166252251250712) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 128106595147973) (lf 7600959373956556062766) (lf 128106595147973) (lf 128106595147973)) (node (lf 17114587351) (lf 1157554857747251238) (lf 17114587351) (lf 17114587351)) (node (lf 3440913) (lf 747687700647411732) (lf 3440913) (lf 3440913)))) (node (node (node (lf 5167620109) (lf 3293515) (lf 7231871359099246788634) (lf 5167620109)) (node (lf 16308986037) (lf 837755300919853084) (lf 16308986037) (lf 16308986037)) (node (lf 999913480378728590) (lf 1144016568390221882) (lf 999913480378728590) (lf 999913480378728590)) (node (lf 68727060930637) (lf 1157562559563251828) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 1252047979033116695) (lf 3391869) (lf 9076843010646034153510) (lf 1252047979033116695)) (node (lf 16845889723) (lf 7527109338470707314718) (lf 16845889723) (lf 16845889723)) (node (lf 1761367) (lf 1157516373094875148) (lf 1761367) (lf 1761367)) (node (lf 140204444672243) (lf 8707754992490189996044) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 52228882915343) (lf 7600878292670588829712) (lf 135254024044626) (lf 52228882915343)) (node (lf 2105521) (lf 8855392010868080934952) (lf 2105521) (lf 2105521)) (node (lf 138003542139083) (lf 909815645481811990) (lf 138003542139083) (lf 138003542139083)) (node (lf 68727732019293) (lf 8560181040999756775438) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 15637749927) (lf 9371864807339775852568) (lf 15637749927) (lf 15637749927)) (node (lf 1486246156383649867) (lf 9371900848231422787630) (lf 1486246156383649867) (lf 1486246156383649867)) (node (lf 1827033) (lf 1157552660737228868) (lf 1827033) (lf 1827033)) (node (lf 3293467) (lf 1107976775717404692) (lf 3293467) (lf 3293467)))) (node (node (node (lf 918828892453732493) (lf 3539285) (lf 9224263834251578359834) (lf 918828892453732493)) (node (lf 134702591025317) (lf 9371900838335818137628) (lf 134702591025317) (lf 134702591025317)) (node (lf 16174948559) (lf 9372026965513663807564) (lf 16174948559) (lf 16174948559)) (node (lf 131957301805228) (lf 882782497342128140) (lf 131957301805228) (lf 131957301805228))) (node (node (lf 84628054252200188107210772) (lf 981891931754414110) (lf 9224281871739832057924) (lf 84628054252200188107210772)) (node (lf 12685107357) (lf 9371873817837565493278) (lf 12685107357) (lf 12685107357)) (node (lf 135804653068499) (lf 1157562552583929868) (lf 135804653068499) (lf 135804653068499)) (node (lf 9372063017957968363702) (lf 9003074034455920082956) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 8191210140627843104910) (lf 954842294161932304) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 116561655931074) (lf 9371765739143089799212) (lf 116561655931074) (lf 116561655931074)) (node (lf 6241869909) (lf 1157552657918656538) (lf 6241869909) (lf 6241869909)) (node (lf 140204578889951) (lf 8707908115977032499214) (lf 140204578889951) (lf 140204578889951))) (node (node (lf 90673421238059478307602444) (lf 6715326497336932417564) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 51132458688581) (lf 7527172400960118521908) (lf 51132458688581) (lf 51132458688581)) (node (lf 1990887) (lf 13288874054) (lf 1990887) (lf 1990887)) (node (lf 3309863) (lf 945866977925742612) (lf 3309863) (lf 3309863)))))) (node (node (node (node (node (lf 13020250246) (lf 3522857) (lf 1107996566926999572) (lf 13020250246)) (node (lf 130304812884133) (lf 7822131141761518780444) (lf 130304812884133) (lf 130304812884133)) (node (lf 44535388872717) (lf 8043618185729653817398) (lf 44535388872717) (lf 44535388872717)) (node (lf 133056612319426) (lf 1157562556476244038) (lf 133056612319426) (lf 133056612319426))) (node (node (lf 43433863667727) (lf 3375457) (lf 9224317877447106904090) (lf 43433863667727)) (node (lf 65424633159703) (lf 8855419025868775440412) (lf 65424633159703) (lf 65424633159703)) (node (lf 16174948553) (lf 8855392031758801862734) (lf 16174948553) (lf 16174948553)) (node (lf 13577380161132188794928) (lf 1062926485121302540) (lf 13577380161132188794928) (lf 13577380161132188794928))) (node (node (lf 1269787) (lf 131954482577520) (lf 129755526299716) (lf 1269787)) (node (lf 1564735) (lf 963857189998084126) (lf 1564735) (lf 1564735)) (node (lf 135804653068487) (lf 1157515273717448718) (lf 135804653068487) (lf 135804653068487)) (node (lf 2039929) (lf 9224470992137856385036) (lf 2039929) (lf 2039929))) (node (node (lf 270361) (lf 9372062961325334003728) (lf 270361) (lf 270361)) (node (lf 1468220762757857351) (lf 7527172396562072010796) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 8389369941) (lf 1157559254988521498) (lf 8389369941) (lf 8389369941)) (node (lf 1153061709118423230) (lf 129751902421006) (lf 1153061709118423230) (lf 1153061709118423230)))) (node (node (node (lf 13356032135) (lf 3359035) (lf 7231862349700968775702) (lf 13356032135)) (node (lf 96768768655502) (lf 6862963500321660567580) (lf 96768768655502) (lf 96768768655502)) (node (lf 130306155323533) (lf 1080963974449463350) (lf 130306155323533) (lf 130306155323533)) (node (lf 136905372803303) (lf 14093918290) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 1187857) (lf 3285391) (lf 9076680879959936892964) (lf 1187857)) (node (lf 3825655833) (lf 8043537107742221467678) (lf 3825655833) (lf 3825655833)) (node (lf 1089990970819895490) (lf 1080981566635507798) (lf 1089990970819895490) (lf 1089990970819895490)) (node (lf 2023667) (lf 84671790792716) (lf 2023667) (lf 2023667))) (node (node (lf 981871590655615114) (lf 8043483056850111528976) (lf 127556637229126) (lf 981871590655615114)) (node (lf 12819292319) (lf 8855220874082240544808) (lf 12819292319) (lf 12819292319)) (node (lf 5973286937) (lf 141297310679060) (lf 5973286937) (lf 5973286937)) (node (lf 9445854496202495295672) (lf 7748308128972945932302) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 161631296618535) (lf 7822131139562495524888) (lf 161631296618535) (lf 161631296618535)) (node (lf 48933166964805) (lf 1144008871808827436) (lf 48933166964805) (lf 48933166964805)) (node (lf 6376054863) (lf 1157559255659610148) (lf 6376054863) (lf 6376054863)) (node (lf 3449251) (lf 738675003700232212) (lf 3449251) (lf 3449251)))) (node (node (node (lf 10403029131) (lf 3342663) (lf 9076707893861119770646) (lf 10403029131)) (node (lf 11879702673) (lf 7822239228152575868956) (lf 11879702673) (lf 11879702673)) (node (lf 12322848423588720590862) (lf 8043744288718243676218) (lf 12322848423588720590862) (lf 12322848423588720590862)) (node (lf 8255283307) (lf 1157560360003092588) (lf 8255283307) (lf 8255283307))) (node (node (lf 46731190542357) (lf 3449251) (lf 107763280150566) (lf 46731190542357)) (node (lf 16711622809) (lf 6862999530218191224862) (lf 16711622809) (lf 16711622809)) (node (lf 102762974726248130400518164) (lf 141303082745889) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 134706416484532) (lf 91268860657676) (lf 134706416484532) (lf 134706416484532))) (node (node (lf 103914386186381) (lf 6862963493724590800912) (lf 9224434997425697816650) (lf 103914386186381)) (node (lf 1564849) (lf 8855337967672552390696) (lf 1564849) (lf 1564849)) (node (lf 52232909905947) (lf 141303082745876) (lf 52232909905947) (lf 52232909905947)) (node (lf 140204578660539) (lf 91268994875406) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 57727112241189) (lf 7379517368183718068248) (lf 57727112241189) (lf 57727112241189)) (node (lf 15638012103) (lf 918829989817319470) (lf 15638012103) (lf 15638012103)) (node (lf 778333) (lf 1107976778603741222) (lf 778333) (lf 778333)) (node (lf 3277079) (lf 1062939679260966932) (lf 3277079) (lf 3277079)))) (node (node (node (lf 112709673787531) (lf 3359055) (lf 9076545766473557393434) (lf 112709673787531)) (node (lf 16241868982) (lf 9371846795140289593372) (lf 16241868982) (lf 16241868982)) (node (lf 5436465225) (lf 927851482723237960) (lf 5436465225) (lf 5436465225)) (node (lf 13429788193594314407980) (lf 7453124193896525578252) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 100615985488007) (lf 3539325) (lf 7453376426261984362564) (lf 100615985488007)) (node (lf 4094124085) (lf 8855274911780210950174) (lf 4094124085) (lf 4094124085)) (node (lf 65426781003847) (lf 909815644810723340) (lf 65426781003847) (lf 65426781003847)) (node (lf 140204444672183) (lf 111060070252556) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 86440483642843358226989070) (lf 7896044212248988041232) (lf 135256305746036) (lf 86440483642843358226989070)) (node (lf 1663171) (lf 9371909852132142661672) (lf 1663171) (lf 1663171)) (node (lf 122610245066907) (lf 1157560354231730198) (lf 122610245066907) (lf 122610245066907)) (node (lf 114852675792889672658288700) (lf 9224263827654508593166) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 8560118009301034123428) (lf 9371900836136794882072) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 129207314784459) (lf 9150566940944269787182) (lf 129207314784459) (lf 129207314784459)) (node (lf 1810641) (lf 17248583748) (lf 1810641) (lf 1810641)) (node (lf 3490077) (lf 1062957271447273492) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 303125) (lf 3260715) (lf 1098993765584617492) (lf 303125)) (node (lf 1062952877965025444) (lf 9150296715071022415900) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 100344827939109294114897932) (lf 9371864823832450269238) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16577781959) (lf 1157554860163170378) (lf 16577781959) (lf 16577781959))) (node (node (lf 113809185431691) (lf 3490145) (lf 135250265948186) (lf 113809185431691)) (node (lf 12416639143) (lf 9150666010240467468316) (lf 12416639143) (lf 12416639143)) (node (lf 50033618231379) (lf 9371927887421373104206) (lf 50033618231379) (lf 50033618231379)) (node (lf 132507057856689) (lf 1125976880844013580) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 50031738740763) (lf 5829855753602429288464) (lf 137452107808836) (lf 50031738740763)) (node (lf 8523341883) (lf 981871588507598878) (lf 8523341883) (lf 8523341883)) (node (lf 9076798002144061571222) (lf 1157532865903755278) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 66528306077785) (lf 882783596853755918) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 1319065) (lf 6715317487938654404632) (lf 1319065) (lf 1319065)) (node (lf 118211393167559) (lf 9150503889449974857772) (lf 118211393167559) (lf 118211393167559)) (node (lf 8389369885) (lf 1157516374705487908) (lf 8389369885) (lf 8389369885)) (node (lf 1056893) (lf 134149948997646) (lf 1056893) (lf 1056893)))) (node (node (node (lf 11342651527) (lf 3408193) (lf 91269531746326) (lf 11342651527)) (node (lf 1450033) (lf 9371720694350722990108) (lf 1450033) (lf 1450033)) (node (lf 130306960629901) (lf 8043681238323460374586) (lf 130306960629901) (lf 130306960629901)) (node (lf 136904835915945) (lf 1157560358258262098) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 82209907429036952849072140) (lf 3457393) (lf 9076689887159191650340) (lf 82209907429036952849072140)) (node (lf 3825541145) (lf 7527046288075924013086) (lf 3825541145) (lf 3825541145)) (node (lf 48933972369429) (lf 1080983765658763354) (lf 48933972369429) (lf 48933972369429)) (node (lf 2007157) (lf 7231862344203410636812) (lf 2007157) (lf 2007157))) (node (node (lf 1286173) (lf 6198817656675055681552) (lf 135253218738246) (lf 1286173)) (node (lf 9371806279240076607646) (lf 7379517376979811090472) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 16711885015) (lf 141298384551956) (lf 16711885015) (lf 16711885015)) (node (lf 69827377979451) (lf 9224047654872394416142) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 96218610196615) (lf 711652312329994264) (lf 96218610196615) (lf 96218610196615)) (node (lf 57729796874309) (lf 7896026214343152943150) (lf 57729796874309) (lf 57729796874309)) (node (lf 6375989279) (lf 891803996489564198) (lf 6375989279) (lf 6375989279)) (node (lf 3383707) (lf 945840589646282772) (lf 3383707) (lf 3383707)))) (node (node (node (lf 13624369291) (lf 3457353) (lf 129752439291926) (lf 13624369291)) (node (lf 16174686381) (lf 819740902410338332) (lf 16174686381) (lf 16174686381)) (node (lf 122609439695047) (lf 981886981670387770) (lf 122609439695047) (lf 122609439695047)) (node (lf 1007723) (lf 16375881844) (lf 1007723) (lf 1007723))) (node (node (lf 5704687637) (lf 3187075) (lf 108862791794726) (lf 5704687637)) (node (lf 8254906427) (lf 7600878300367170224158) (lf 8254906427) (lf 8254906427)) (node (lf 134704470319301) (lf 1157503178955145228) (lf 134704470319301) (lf 134704470319301)) (node (lf 69827109511223) (lf 7748515293456293724172) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 8117414157133615939724) (lf 9371720687753653223440) (lf 9224471026222716846154) (lf 8117414157133615939724)) (node (lf 1548465) (lf 9371864816135868874792) (lf 1548465) (lf 1548465)) (node (lf 50033349713947) (lf 134151224066068) (lf 50033349713947) (lf 50033349713947)) (node (lf 1144052310303523002) (lf 8707745986390446866446) (lf 1144052310303523002) (lf 1144052310303523002))) (node (node (lf 101716168335525) (lf 8855256894083166552088) (lf 101716168335525) (lf 101716168335525)) (node (lf 14564270277) (lf 8855364992568851546158) (lf 14564270277) (lf 14564270277)) (node (lf 761937) (lf 891820483057057825) (lf 761937) (lf 761937)) (node (lf 3408153) (lf 882796790993436692) (lf 3408153) (lf 3408153)))) (node (node (node (lf 112710479126669) (lf 3293523) (lf 107762474844186) (lf 112710479126669)) (node (lf 11363716799950966136868) (lf 7896134290838605381660) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 7583965261) (lf 9372026963314640552008) (lf 7583965261) (lf 7583965261)) (node (lf 132507057873069) (lf 9002650696090946486284) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 819742003801809030) (lf 3441023) (lf 9224263857341322543172) (lf 819742003801809030)) (node (lf 4094074909) (lf 8043681222930297585694) (lf 4094074909) (lf 4094074909)) (node (lf 65426780905495) (lf 1157552656979132428) (lf 65426780905495) (lf 65426780905495)) (node (lf 140204310421719) (lf 8707809035685718540300) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 87421577519247) (lf 9371846788543219826704) (lf 87421577519247) (lf 87421577519247)) (node (lf 5167980613) (lf 9372026945722454507560) (lf 5167980613) (lf 5167980613)) (node (lf 120410684874907) (lf 1157516374034399258) (lf 120410684874907) (lf 120410684874907)) (node (lf 69827243728991) (lf 9002920913168100835342) (lf 69827243728991) (lf 69827243728991))) (node (node (lf 163834346553390) (lf 9150666008041444212760) (lf 163834346553390) (lf 163834346553390)) (node (lf 8634058124478226456770) (lf 1080959576402952238) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 2105561) (lf 909835987185123398) (lf 2105561) (lf 2105561)) (node (lf 3440927) (lf 1126007667169984532) (lf 3440927) (lf 3440927))))) (node (node (node (node (lf 1237127) (lf 3457325) (lf 1099008059235991572) (lf 1237127)) (node (lf 3288719399) (lf 6862945485923151052828) (lf 3288719399) (lf 3288719399)) (node (lf 121509793849541) (lf 9371873831031705026614) (lf 121509793849541) (lf 121509793849541)) (node (lf 1908841) (lf 1157559258209747018) (lf 1908841) (lf 1908841))) (node (node (lf 113811198697611) (lf 3195235) (lf 7453232293481722200100) (lf 113811198697611)) (node (lf 12819292327) (lf 1144000075715805212) (lf 12819292327) (lf 12819292327)) (node (lf 185823505580115) (lf 963886876812034132) (lf 185823505580115) (lf 185823505580115)) (node (lf 1153054011328954544) (lf 7453160222693544607756) (lf 1153054011328954544) (lf 1153054011328954544))) (node (node (lf 102814874558603) (lf 7822104113566684741648) (lf 7748542346939895201862) (lf 102814874558603)) (node (lf 4228243487) (lf 9372026940224896368670) (lf 4228243487) (lf 4228243487)) (node (lf 1777753) (lf 1157552657113350158) (lf 1777753) (lf 1777753)) (node (lf 113643749955258445145505848) (lf 1044913185855012878) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 1315079681447624741) (lf 8043483061248158040088) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 127007083520135) (lf 954857687324721196) (lf 127007083520135) (lf 127007083520135)) (node (lf 14832804045) (lf 1157536165915082788) (lf 14832804045) (lf 14832804045)) (node (lf 2105593) (lf 9224480000436622770190) (lf 2105593) (lf 2105593)))) (node (node (node (lf 13490266257) (lf 3522881) (lf 9076680872263355498518) (lf 13490266257)) (node (lf 3288703017) (lf 7895990175650529263644) (lf 3288703017) (lf 3288703017)) (node (lf 8707854109071898083468) (lf 8855355991966666555450) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 132506789159081) (lf 17248878696) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 97316511015053) (lf 3178869) (lf 127554355527716) (lf 97316511015053)) (node (lf 12416639145) (lf 6715398556030482104350) (lf 12416639145) (lf 12416639145)) (node (lf 46734814781461) (lf 1144034160576266330) (lf 46734814781461) (lf 46734814781461)) (node (lf 68727329169461) (lf 8707601870102859120652) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 33537051025421) (lf 7526983229984559317008) (lf 8560235117180634153034) (lf 33537051025421)) (node (lf 499761) (lf 819747499480105000) (lf 499761) (lf 499761)) (node (lf 14564368537) (lf 141300398063636) (lf 14564368537) (lf 14564368537)) (node (lf 69827243630683) (lf 84671925010446) (lf 69827243630683) (lf 69827243630683))) (node (node (lf 100617059360903) (lf 8855193843688383250456) (lf 100617059360903) (lf 100617059360903)) (node (lf 12101532535098593321028) (lf 8043618181331607306286) (lf 12101532535098593321028) (lf 12101532535098593321028)) (node (lf 17114587355) (lf 1157540564095877158) (lf 17114587355) (lf 17114587355)) (node (lf 3293455) (lf 1098962979258581012) (lf 3293455) (lf 3293455)))) (node (node (node (lf 42333143965709) (lf 3195211) (lf 7231862351899992031258) (lf 42333143965709)) (node (lf 8855234388183685070992) (lf 8043618171436002656284) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 999913480378728646) (lf 9372026955618059157562) (lf 999913480378728646) (lf 999913480378728646)) (node (lf 16846250187) (lf 16778535034) (lf 16846250187) (lf 16846250187))) (node (node (lf 47832447000599) (lf 3309947) (lf 9002956955159259398182) (lf 47832447000599)) (node (lf 16845873339) (lf 819742001921966110) (lf 16845873339) (lf 16845873339)) (node (lf 990910679573217476) (lf 738678858970333196) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 1684415537923153974) (lf 9076680866765797359628) (lf 1684415537923153974) (lf 1684415537923153974))) (node (node (lf 34636696870935) (lf 7822203192758487072784) (lf 129756465823826) (lf 34636696870935)) (node (lf 1515681) (lf 927833890537193512) (lf 1515681) (lf 1515681)) (node (lf 121510733439179) (lf 141304022384660) (lf 121510733439179) (lf 121510733439179)) (node (lf 68727732084845) (lf 9224254820455253835790) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 128104984289447) (lf 7896107267041817853976) (lf 128104984289447) (lf 128104984289447)) (node (lf 8560262142083443769540) (lf 7896161322331974303790) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 663585) (lf 1157536168062566468) (lf 663585) (lf 663585)) (node (lf 3522841) (lf 1062940778772611092) (lf 3522841) (lf 3522841)))) (node (node (node (lf 918820095555379338) (lf 3424597) (lf 7748524308352129875994) (lf 918820095555379338)) (node (lf 12685058213) (lf 7896161312436369653788) (lf 12685058213) (lf 12685058213)) (node (lf 7583965201) (lf 8855419052257054507084) (lf 7583965201) (lf 7583965201)) (node (lf 131957302050988) (lf 693631310173995020) (lf 131957302050988) (lf 131957302050988))) (node (node (lf 963870386419851398) (lf 878288799225069596) (lf 111063828348996) (lf 963870386419851398)) (node (lf 8389107741) (lf 9371864810638310735902) (lf 8389107741) (lf 8389107741)) (node (lf 119311441748119) (lf 17248124940) (lf 119311441748119) (lf 119311441748119)) (node (lf 140204310192311) (lf 8707908114877520871436) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 7010483411371519295630) (lf 7896134284241535614992) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 117111747322053) (lf 8855220876281263800364) (lf 117111747322053) (lf 117111747322053)) (node (lf 8191345281055680184474) (lf 1157533966220705818) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 115457138711704186634616894) (lf 9002956941965119864846) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 7315234853) (lf 6198817663272125448220) (lf 7315234853) (lf 7315234853)) (node (lf 8634058124478159274122) (lf 1144009971320455214) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 9445732885817342951584) (lf 1062958374515998790) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3162407) (lf 1098987168514752532) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 11208351879) (lf 3391797) (lf 1126034055449444372) (lf 11208351879)) (node (lf 97318524477583) (lf 7895963154052764991516) (lf 97318524477583) (lf 97318524477583)) (node (lf 121509793849485) (lf 9371900852629469298742) (lf 121509793849485) (lf 121509793849485)) (node (lf 66527500509225) (lf 1157552661676752978) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 7600842263877932630150) (lf 3342691) (lf 7305793448880598712356) (lf 7600842263877932630150)) (node (lf 16577388711) (lf 7379454321087469649950) (lf 16577388711) (lf 16577388711)) (node (lf 133605361377491) (lf 1117009264142909524) (lf 133605361377491) (lf 133605361377491)) (node (lf 16443662547) (lf 9002686724887965515788) (lf 16443662547) (lf 16443662547))) (node (node (lf 120407194820747) (lf 6420169578360718196752) (lf 9076707920249398837318) (lf 120407194820747)) (node (lf 12819325103) (lf 7379481348182792060968) (lf 12819325103) (lf 12819325103)) (node (lf 5973385289) (lf 1157559254183215118) (lf 5973385289) (lf 5973385289)) (node (lf 136905775456473) (lf 1107963581577723918) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 12080971941) (lf 6420178589958019465240) (lf 12080971941) (lf 12080971941)) (node (lf 8486466154191170060422) (lf 9371927868729675431980) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 6376087639) (lf 11006148641) (lf 6376087639) (lf 6376087639)) (node (lf 3285391) (lf 891795194289242132) (lf 3285391) (lf 3285391)))) (node (node (node (lf 109962438246534) (lf 3211591) (lf 9224263832052555104278) (lf 109962438246534)) (node (lf 7583703081) (lf 9371729701549977747484) (lf 7583703081) (lf 7583703081)) (node (lf 52232104534087) (lf 927843786141843514) (lf 52232104534087) (lf 52232104534087)) (node (lf 1080992019110232232) (lf 1157562558757945448) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 14026940557) (lf 3277175) (lf 137449960325156) (lf 14026940557)) (node (lf 12416622745) (lf 7895990176750040891422) (lf 12416622745) (lf 12416622745)) (node (lf 64327672045589) (lf 1144050653250683000) (lf 64327672045589) (lf 64327672045589)) (node (lf 1675407238955171892) (lf 7305658327697637818380) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 51131384569877) (lf 7600815242275805528080) (lf 8707908148962381332554) (lf 51131384569877)) (node (lf 1056817) (lf 9371783751342576058408) (lf 1056817) (lf 1056817)) (node (lf 1794139) (lf 115459526115348) (lf 1794139) (lf 1794139)) (node (lf 13946306041455445885018) (lf 7453223274187839537166) (lf 13946306041455445885018) (lf 13946306041455445885018))) (node (node (lf 1035923583082487942) (lf 7600842268271616311320) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 13490512069) (lf 7896107279136445759534) (lf 13490512069) (lf 13490512069)) (node (lf 14967038111) (lf 11141390374) (lf 14967038111) (lf 14967038111)) (node (lf 3457297) (lf 882795691481792532) (lf 3457297) (lf 3457297)))) (node (node (node (lf 5167751181) (lf 3342667) (lf 7305658335394219212826) (lf 5167751181)) (node (lf 16308986039) (lf 9371783744745506291740) (lf 16308986039) (lf 16308986039)) (node (lf 999913480378695822) (lf 8855355999663247949896) (lf 999913480378695822) (lf 999913480378695822)) (node (lf 68727060930605) (lf 1157562559697469558) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 100615985504407) (lf 3416479) (lf 129753513033766) (lf 100615985504407)) (node (lf 138001528610971) (lf 7600896314765679738910) (lf 138001528610971) (lf 138001528610971)) (node (lf 65426915254355) (lf 882794047046451212) (lf 65426915254355) (lf 65426915254355)) (node (lf 136905775538391) (lf 108861046964236) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 52231030431771) (lf 7822239221555506102288) (lf 9224435013918372233320) (lf 52231030431771)) (node (lf 2105505) (lf 954855488301465640) (lf 2105505) (lf 2105505)) (node (lf 121510733373595) (lf 1157552657650221078) (lf 121510733373595) (lf 121510733373595)) (node (lf 68727732019261) (lf 8707754993589701623822) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 11879653541) (lf 7896134288639582126104) (lf 11879653541) (lf 11879653541)) (node (lf 1486246157188956235) (lf 8855401021365870575662) (lf 1486246157188956235) (lf 1486246157188956235)) (node (lf 1827025) (lf 1062957275004371012) (lf 1827025) (lf 1827025)) (node (lf 3326235) (lf 891820483057057812) (lf 3326235) (lf 3326235)))) (node (node (node (lf 1171471) (lf 3359063) (lf 111061009776666) (lf 1171471)) (node (lf 1098981675520925860) (lf 8043744272225569259548) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 14027448465) (lf 1117004866096398412) (lf 14027448465) (lf 14027448465)) (node (lf 1974385) (lf 891789696731086860) (lf 1974385) (lf 1974385))) (node (node (lf 10330573028833030774806) (lf 927848737299611694) (lf 8707809066472044118084) (lf 10330573028833030774806)) (node (lf 12685058221) (lf 7896161313535881281566) (lf 12685058221) (lf 12685058221)) (node (lf 122609976631447) (lf 88520215658510) (lf 122609976631447) (lf 122609976631447)) (node (lf 9372063017957968232630) (lf 9224434963340837355532) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 8191210140627843072142) (lf 9371900831738748370960) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 116561924366530) (lf 7527109346167288709164) (lf 116561924366530) (lf 116561924366530)) (node (lf 6241869901) (lf 1157554856941944858) (lf 6241869901) (lf 6241869901)) (node (lf 140204578889919) (lf 127552879132686) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 97318390243469) (lf 6862900449926877265948) (lf 97318390243469) (lf 97318390243469)) (node (lf 59928551710789) (lf 9371864822732938641460) (lf 59928551710789) (lf 59928551710789)) (node (lf 1892547) (lf 13288611910) (lf 1892547) (lf 1892547)) (node (lf 3326247) (lf 1044946171204288532) (lf 3326247) (lf 3326247)))))))
set_option maxRecDepth 524288 in
private def p36528 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x17cc2f4835d06a6083433b867d0bf6180432a863b08660ddc3618c1f0d624a22949ccf303ea3672948cd51001233e2947c5ef06be0d6400b8104a51b17a41af835302a14a2e0a88a50a51333e43ca835d06a6369c10681f516f947c635491f0a50f1aac1708266a37b1a848de5285809604b2091c123000d4a0e1708124a503461c43551f18f2a1d2c2b8879a8fff1ffc8f8838aa4ff140c1d0527d8096001a93dc1f122e949e63ca85c10bed0476190811d02f949de31a872685d349dc17682e9145949de51382f514b949d63c8851b0b3e17621d0c365074149ce5678085156d49c62f0845ea4df0d2c2f0817ca4db011c03c526b860249a60c6814ca4cb17649328776a4cf17649049265a46e221a931c18d05fa0c741b05261894615da92fc0850106267a92ec69d0c0d496e1218210a4b314cc26c524986c611ec2da9253249217dc1f1853306fd338666f8ce106c1495e2f085e306c149561bb859708651a663cc8698a4a716442c9837ea4a3269404089bea49f20bc1a051758bf245d40f5524d8436069a924c47b249217da251c4a3094a1aa42bd524b86c60df291cd239068149261dd8458a48f0d941c980068e07196430346ff8dfe17f43815245808e01d2921c7ad112549063d388c4963b17643f188df111115f659c83191639130e2be859f098506be0d78222a47f06342cd8073029d130e28c848f0bb2130c444923d91be21d2447c7ab111e176291dc2f50b16198c0fe840f103221964488864a47320b491bc8eb11d148d61f185768f8b23443e2523391be207a3ecc8bd0fb148c6329867aa45f0b7414b922d8d56099a915c6390e4d48a6329867899af336466b8360a44f092c17f81990419489632b8430a4471a8c303522185fe092c1b04177831605da90fc6530c0d34be3d588349a5b34b46978360901f009c00347db8fb6229c407521d8ca207aa90dc3f900f9486632883dd237746ec0f652178c26181a90ac29706c1484e0e68360a423192c0f7520f83160c840bb520d86c6181a905c80d10d5235e44288d68f6b022c42088bd0f691dee3c685a90ef5139627284e10bb1209e475882687330d941cc52098f1a1dea903c78f0b1e0d040a2882f240b237c3f15203868222bc4588832a4031e3c3c98666a347237c455518b917a234a62ec6a70c0d21fe475887e96ef22a4433c8eb10cd228e46788a29133086c8d181ea912f46ec1ef47fba39e069a3e3c8970bf11cf63fd88a70f8d1ce65bb8bc68e6f0d741a582248e6717cc1af835d00e20302398c7950e621ccc39c873d196d1cc63ca873718a21cc462e47378e6e1cac6274845910a21123cec8990f3a462a3d1c7ff09321e8c43851ff843607ba8fec015013947ee3fa87f690271e8c40951f98ca247de1f091bb03dd47d63d187fea3e71ffc1c691f18f46211a8f7c017007d47b6281802501ed21662208858a3d71e643cb863b0c7a0e8c0e28389034e211444287fca3d31a74361483f907e234443448598c9245fa406c8bd10b11e6e3ca880d0f361aac3a551e789b2307a3cfc4b523b91e6e3cf85e90bc21e6c2bb8367101a475635586068f3f1e6c3cf8e28a39b1e648e6489b86ce106c1bf479f901a17f42f485e10f3615dc3cf91bd10db36940078d4c8f3f14fc72891e1092e21b43cf889b23aa17e28f2c1310221478e00b8006a3c312e46a651df910a21ba8edd1db0bf147762fc849723b7226c8ecc8a710d9475e1de863aa3ab47543258e40a3ab1e6433a91d3883247462108de7001a33da8e7c5f90ff2234444b51cd883219d23cdc80d0f2a1aa42b6879b0e99472e0e381a8a393226c2fc47f5919e1fd28e1c649234945ce8b988588f370b2429f81a30f320d741a582251c2619448e186751c821e6c8e3c1f1238b45dc0f651a7816a00543d0c045013d1e6e32885e906be0d4c3cd81ed10221e8442e83df080a2ddc67b821b1a3a01140a6807a8f3719442f4835f06a607ec0fb8cf71b4a06740e2814d00f6011468e821b0f36469a8e1ce13238319448dfc3f923492fd63698bf4a37b1e5c13d86c4a2ff45fc1f04b79a3720f825bbc79916f22dda8ddc8112373221442e51b587fe0f7a8d2d17f07bd468e405879b8f361fe40d3517fa30a2162406c7950c02194c32b91a50e9e3904709853f03460d2c1ae82250c8a180c30085fb2346225c44c879b0f3a1fe4406885907be10148da821b235245fc67b8d1d008a46de0108006a36b2de40f551b387c246c61c691afa31a215a8d6c7970f2a140437d517f83460d2c1ae82250f321e5c2f985e106a6115c8bf821b1a3a06a40e2863d1c6e071c6d28015033a08448d5c045016a027a8bfd17f234d46a61408266a34f202c42b81eb07be2de63cc86610cc62fba5bbcb790cba2dda8d2c6530592191472085f911321e7440681ef03da086c0fd8d1d233a33da8d1c6450bf1468614381a8a33f0074003519d8c06466e0229199802a001a8cbc1f71b4946560228006a3270a048b851918bf20e348c7c897231b234441f518b901a07b28c4c5f922ea07ba8c3c8bd101946163ce9183913217e28c0c79717522f443598bd2a2ff1e6c3fc81aaa2fb07ec2028b8aa2f71bec150850ca2f3180c3008503095145de2fc9175901a45ce45e8898a2e306ac8b7c80b22db23443fc516b88e608fc30e8688a2d317cc2f7838f07ad) (ReplayFast.packedGroup 6 0x30ac3c5835f0d621484948c719118623143d287a70fc61ef44458143015e1764083815d00fe49bc56c40698f2a1e64614879718564aac30d8b39185a1e2c9588039006e274c4b1818708ee01a4607865d2522014c957c0b30f821eac4598686a5231e543cc8c29185a197440b8cf300ae4ada034c7950f3230a43cb8c2b2556186c59c803712c600e44e9803125724ac440b85f30bd201a421b8377255e4a445be8055256f4a3452852b5809e001a948c7950f3230a43cb8c2b0c362ce440b835d06a6084c94881990d914abe3ca8c2d0f2e30ac60f86b1102e1e64614835d06a633cc67c865f0d922df40cc821280d31e543cc8c2908ee1e5c6158529030e240402980b30f761ef43df87a50f4e1ea43f187d11066223407f816514a201a4003416581a21e54616878b0bc20d7c1a5858f05ee17640a1834102ca041c0bd8ad8a557205c3ca879718561e646148c2d120217cc2f785e906be0d6495a865f0cba2df460792bd256e4abc21884370092014c038807312c629440c482410b1e0bdc61087bb0f4a1f8c0a18145255614a44e991e302094af63ca8797257230aa95dc06b000d4ade3ca87971856307c2908c2d0d621e2c38c88c90f52200c46287a70f7a1e6461492b50cba303c32f8b7d102e17cc2f4835d06a64ac4610843704260f440c98e3903961b240cc8b389843014c03889630312308295ac8170f2a1e5c6158799185230b43c58e33078e0f4495892b5115a1e9c46292b9256e307c35885210e314ade3ca87971856205c95c8e33078e0f443cc8c2925624ad445687a71002378495b852913a600e459c801303954ae615882b3167200e44e952b7902e38cc1e383d10f2a1e6461492b1256a22b43d388c50f2e30ac3c585ef0bd21c6435784daa56b205c3ca879918521e2c2f985e90bc21a2c237846908ee303c60b8963086e4ace05a845ea56308fc1208b39006e258a957c8170f2a1e646148c2d06ee303c32e83d11c654aae08388170f2a1e5c6158799185230b43c585f30bde17a41af835309b605343578a510e324a2409888c50cbe19743d38b7d181e1ef421b807112c638ae1208c2188ee02ca40bc8170f2a1e5c61587990bde17a433a8c211c5614842928c1f18160ddc26b52a78aa6382a945c24108ee1a2a8f3c2f10ed538ae6108799102e19d433b87950bd20d7c1a991e71c56294403981509c5738ac32d87950f2e30ac3cc8c29185a1e2c2c782f70ed64a2446e833905620acc3d28b3913a622ac345803908e6302a8f3c7950f2e30ac61685ef0bd21abc35891e6a5130bdc2c787190ed6230c8fdc8df11b930863cc88170cea19dc715865b0f2a1e5c6158c29185a1e2c2f4835f06a647ec59c82b1047e4aac6108719118623143d287a711ba22b434585cf08ee1dac4b182f700e24a2a610d2a703261e6440b86750cee1e543cb8c2b120217cc2f7835f06b2146c29085250a52308460f8c0b13a60ddc082928f0a06001c1eb806b25114a9e95587950f3230a48fd8b39047e1e5c61582b11c56196c3c592a70e32174434588ad255b1e9c40081caa55747ec40b87990cee07c433a8e2b0f2a1e5c6158c2d0bde17a435786b1183e136c20c83770d5a099c32182c91c1a19448e252a78f2a1e64614823f0f2e30ac1588e2b11921ea440181caa3f71e6440b867703e238ac3ca89010f2e0d741ac835306960714953869f0d8a181c1348199255618346d2800f1a5a065c8fd81a8a557366c0078d42907b221441e52a78f2a1e6440b867706b20d4c95392a9a54a2fe2953c7950f2e30ac61692978d663942715ce2b0f2a1e64614879718561864605861b1672205c48086ad04c61e6433b86750062001c03592269c571e543cc8c290f2e30ac30c8c0b102e4a5c33b86751c5610b41bb92918f2a30b43cb8c2b183e1ac49484e2b8f2a1e6461487971856186c59c835906a638ac952c19904fd4a863d687d69c571e543cb8c2b185a2fe43598e2b0bde17a426a8de9183e12dc6a852978f2a1e64614879718561864605861b1672185c40b89010be617bc33b929707ae1a843cb835d06b2181c3628613253f06640f352978f32205c33a879518521e5c615861918160ddc35086c2902f1e543cb8c2b0f3230a41ae8359069617ec40b9297253e185c30d86191672302c0f3803103864674114529fa52e1e5c30086530bf61e6471b863d0c761e5448083530696099c1718047253300c400352978f2e18043298817252e1b0c32a879518561e6461485f30bd217841ae8353041a4a2433e843324aa133c60585750c32309471f8e0d0a9a387a40bc7950f2e30ac616929f102e1abc3589299183e4a8c71b8795185a1e5c61588170d62307c3579299253e19543cc8c290be6186c30c8b392542302a6a9cd530e12350a951c6550bf61e643cb85f30c7a18ec950c19924aa19f240bd2a10326196c3ca8799185230b43c5805304122df411d82f503fa205440b87a50f5222ac471876b0b9e1a1a950d1bd25214a7e30087950f2e30ac6168bf90d8a1acc94c9290a53b043494dc7351b154a6630080530cb61e543cb8c2b0f3230a4616878b0bde17a494b819304122df433e823b05ea07f4216881709b61ea460f88e30d62161c3b5529786b20d4c13f8262a52b176444687a9115e1a1a41dc5f91076233c44a52898f2a1e5c6158c2d0f32)) (q (ReplayFast.packedGroup 6 0xf441bd4c738f321e5c30681dd0c79319624d812c97ff205461d87990f2a31f4641835306ba084c5c9865f25252d3e3d687c295ef055468b4815a37a20521c2c385120b463c2fc4815920a1e5c3ca8c810f3231f440a8b4f0c3638da4eec74d0f3b17e4164879c920b1e543cb8c81190639443588c730f321e5c40a86430bde17a49604815a466014c0c987950f2e3204641879918fa1e2c4828c650a4a11cc30c8815172606645ff86b305e20ab438c92a3118525ce3cb85ef0bd21b14364869f09ad205611d865f05ea07f434591a310292416919805303261e54641879918fa00dc4b98189048211dc05987bb0f4a20544828bff03322e4c32f82f503f924163ca803913ba00dc4b987971902320c359890494d7011c0a649058f2a48cc2f4835f06a62bdc0628a6b029a011c48252a38f4a207c13749058f2a241494c4af78f2e1e546408529055a320c178879918fa11dc12081892466014c0c9878b0bc20d7c1a58271103e1e943dd87cf105e02bc07e834100fe03440b0817f15ed48ce0c987970f2a3204641879918fa17a41af83532546186430d8c65169e00dc4b992af03124ae40cc8bff05e2054453582ad0072277429480c5020209c491987cea5731e543cb8c810f3231f4951861918ca186c5a7803712e630ec64185e906be0d4c5c9865f19e6015495c52af8f2a1e5c640879918fa4a8c30c8c650c362d3c01b89731876320c2f4835f06a61acc5ff81991726303c95c52a3a55e4a8a95cc15114d54a8e95f92a30f2a1e5c6408c830f3217bc2f4864325721ac463992c187a2136a95cd2a30f321e5c3ca8c81169e0ac4321819325714afe951879503261e5c64087990d5e4abc5a7864305624ae63ca92b912e61e643ca8c7d08ee08fc3c581cb10021e9c95ec8ad0d114ae63cc879518fa08fc3cb8c810f1600d40e589dd100614a43d488c90e314abe0f292a399de00246a14895912a17e28b9c51b0e31369e2fc917307b930ee3cc835d06a619f461d8da7252f46f41064da798761e6433e835d06a6369c10687950f2e320464186b118e64a5c61d87990cfa31f40cc8b4f0cea186c9518e369b4f4a5c61d87990cfa1e543cb8c8118fa369c0cc8b4f0cea186c2fd863d1c714a5e3ca87971902320c5ff92af252d369e67c800b1b4d4abe3cc87970d8a180433a4c3b80a61e6433e82092572196c3ca8c7d0f1619d43298655187629ac03689730312090423b92aea5731e5c3ca8c8119060d641a986af0d6609fc5ff4c798fc6237c3e74c3b8f2a320c3c585e90bc20d4c1a581850b1e0bdc3b588e50f561f9c0a1810705c615ec61d810d18f14aa63d488aea36f0d641a98c2b8d5e09fa612c35906a609fa610c35d06a6083a607c12f03e2197c02a807d19e5302e3cc87971c72369c0f2864297f31c641db88c91162213a5bec2090ced2ce6015800682cb46dc2894069803e001a017c7990f2e1e543c585ef0bd230b46148c2b00d2302c23985250c324aa4017816516fa08ec32f868b115a1e9c426890192020eda40bc19304fd05963ca802f0f3230a43cb8c2b00d2302c30c8817185a0d641a98c250d662fe40b28c0f0cba38cc13f89638f321e5c0cc864292030dac26d41658f2a1e5c615890113a60acc0c38069181614943cc8c2908e62ce4029807300e229444b1824118421eec3de87bf0f4a1e9c3d487e30fa220cc446816501fd2ce63ca8797185630b461286b317f224044e982b30f3230a40348c0b0c32149423988170be617a41ae8353086e084c1b5819303320edc59c8853047e072c948c7ad100d30963ca8797185624044e982b3005e1e646148069181618642928473102e30b43c585f30bd2390c38c865d1192303c3d4884f076e4a441b584369203309401792a900d2205c3ca89010bde17a41ae835309b64aac1bd806b0421309601787950f3230a43cb8c2b00d2302c30c8817185a0d641a98b7d0cbe38cc72186b317f209fc08cc1e5033900be3ca879918521e5c6158069181618642928473185a24043c585ef0bd20d7c1ac83530d5e00bc5be823b0cbe0bd434588ab115a1e943d388dd118a1dac38c858f0b020acc5288c2513a60534082811923c500be01787970f3201a431d85fd0d8a190c40b835d06a64ade0cc820ea523014c3ca879918521e5c61580691816186429284730f160acc38c88c50f4e4a440c387bd14a201b44b1824101654a4602987950f3230a43cb8c2b00d2302c30c8525185a1e2c94492910cba258c0388c0ea5574a3c003402f8f2a1e646148c2d102e1e5c615806918161864719865d181e197c5be86af0a4a2404955805300e201cc035896314a200bc94852ab8f2a1e646148797185601a46058619185a205c719865f16fa0d741a98210a5531e54034890106fa1e5461687971856307c3588799185201a46058619102e17cc2f4835906a64adc607843700a64af495c8e430cbe2df4038807312c6294495582b1055a4aa459c52bd8bd217cc40b8795185a1e64614806918164adc607843700a610c40248797185618644808e330cbe2df4038807312c62944955802f85620acc59c89d3005e001a95cc7990f2e1b0c2fe863aa56f19741b68de0a5630ddc26d52918f2a30b417b858f0f3230a423b824103121e5c615878b06be4a42955c795185a0bdc2c78799185211dc12081890f2e) (q (ReplayFast.packedGroup 6 0x230c3dd818512121e2c38c83b3019a4a3c64e8007015205a44c2884b015a02ca425c1af0f321e54238847517fe31bc1bb92dc815b06bc3cc879506ba0d4c1a5823d047208cc5b78ba317e200e4637820d08ea4afc056807f044505a60198035169502a61af83590f2a1e643cb8cbb0f9e1ebc4f985ef076604141568cbd0d661e2c4618715105e1fb417b8185035e17cc1ae8131015632a407080e5162e00bc1898167068201fc054884a815722243f687950f3232f42c78185035e1e5c65d878b0be60d7c1ae86d1005e037c58b85ab0bb205a403f80ab109703044c243b38f2a1e5c3cc8cbb055a32f4359878b11861c5438c87cf0f5e27cc1348b931aa21e5c36485ef0d96222442587950f3232f42c7818519761e2c2f0897306d6133c6a08c7906ee31bc5a58033130a11d42ec83b309c60e042858ca898f31e543cc8909102a0dec02b803513092e4e0d78cd28f5f0ab40c28529018a03f20d7c7950f3232f43cb8cbb00a61ebc4f981870a520acc5c98c031a0631e42f4835f06a605343ca8799035e24249764d0b830e163c06292d29a071e643ca87af13e64bac58b8b93180606bc48485e906be0d4c0038045008e4ba40628d2b02aa34025c9c7950f324bac58b8d0b035e1e5c65d87af13e60acc2948053197a24242f785e90bc20d7c1a992f717261a840038047029a2a4c2c782f72586031c64e8d0301a203540698ca9005e143c24d825919621d3c62b8d5982164a6a681c7950f320d4c2f4835f035e24246858b93000e011c0a68a9300921abc9758b1700a64b84017829d04b235640848c5697271e543cc81af12122e4c00387950f324bac58b85e906be0d4c02280470092347c0a68d8702aa2a4c6bb8d649727342c97b92f30f2a1e649758b17035e1ebc4f98cbd12121e5c65d85ef0bd20d7c1a986b1193a13640039195008e01240a68a931a063624084810b18ae32c412c849b005e2e4c6544d899afa1c246c44d539aa6354297bc7970f2a184414f92f58d4e1bf2979cc731a15200e4588802a587061c96152f18f2e133c977c69f0d854bb602380068fa3231c3e852eba57206bc3ca879925d531e6549858f018a4b4c63c80fc906320c41a052b986be011495c4d0b835e1e643ca8909000e1e643ca835f06ba0d2c02280471a16088c9378bf1162e02044c2806700ca205433e8c2114d636f2975c909000d4ba60a68a929a171e543cc8cbd0bd217841a9834b008a011c0248d0b0f360b8c2bd8d2324e3315c39a8cb09b770f1c31d4a6b8f321e541ae834b00fe29aa0d7c1af002a1e543cb879919760d741a58019005a00ac5a586431a2e36ec535c22304362fc20d7c015003617cc9388a6b0f2a1e644c28c93035e2fc4973c0851a3906be1ae834b035d29ae3ca8799130a2dbc11e87af13e600043cb8cbb056614a40c38053197a1e2c2f985ef0bd217841af83530696005400b801b0032010c0bf8b1725ce02cc3de87a70fa2231407f8a6b01aa034c3658ca9005e1c5c38a850d0c2e1ac435983d7193a300c1bb849b04b201dc096814ca5cf1e543cc85f30bc211ac22f8c92a5cb061c08080b325c71f4446387bc94d71e643ca85ef0bc20d641a58513054632a406b802e90f71eac43d47afa51e1eba412c7ad10491ebe96f80d100a61e643ca89090f2e17a42f0835f000e0114023804914d649bc5498b171a0635dc970802f01ca32a42d587af021604246588c570aee096435686c48f5f1e543cc8cbd05ee163c0c2878b06a60d2c0a187e10fce1ebc3d587eb11ca05ac3b3830d0e520b8c62b52e18f2a1e6465e82f70b1e06143c585e90bc20c4c97081430fc21f9c3d787ab0fd623940b587670b4a1ca42bd8cb0a5c30c4c3ca87970f3232ec1548cbd05ee163c3c585e90bc2042c658857b0e521e6c3b3828911b6208647588209aef1e543cc8cbd05ee163c1af926f162e03443cb8cbb0f1617a42f08d871a3e042c0ad8cb10af61ca43cd87671b8a236c14e87af005e208415482889a071e543cc835f24de2c5c65e89090f2e32ec2f785e90bc21abc35886b3193a300c26c86ad1a0603dc254829d04b215ec62b879b021235ba681c7950f320d7c9378b170be6178424d8503196211640858c931a0635e42208d7694d717a41af835314d54b7e1af83590bde041258ecb1d02854b763cc87950be617a41af835d06a610cc1f4804d009e0f9465880c1029e49bc649898515262c5c041810b1a054b6e46592d991221f5296bc2350d154b5670083a91c6d01a60268068a5a70bdc0a252d18f321e5423784651925479e35991e6a54718ec018863c96971e643ca8b4b0c324a8a5a5c7990f2a2d2c63752cf8f321e5c31d85fb0ced4b369628886a5971764964c7d1118e222a3d4c7a90f7d4b1e45492c591d61faa961c10118f2051245dc8d111754b0614086daa57f07440cf52b9808e49ba957c065000d31f66fc8e2109ce391a610c7990f2a308463e8cbca547187c5b752339bd60ffc70d4b4b8c362d2a8d1c7970f2a32fc3688caa874f1e542f0834b06be05fc58c8797197e1e2c2f985ef07ae345c6ee8df51abe31c40b183a70bb21c64920888a98fb19845d34c3b8f320d741a9820d0cf930863cc87950cba198c5d14b9381a61b446b34815902a30ec3ca879918fa320c8d1865f18422e4a8d1cc3b102a36740078d469903) (ReplayFast.packedGroup 6 0x24c06887950f3232f417b858f0f2e32ec3c585ef0bd217841af835906961ac4290811f020e05ec58b810b196215ec2bb8729091a1d9c47087a710ee13140638166823f1e543cb8799197632f404980d105ee163c2f7835f06b2059c29081850566031c08f40a981521e643ca812f196215bc027809301a21e643ca89090bde17841af83590696001c00a801b02fe143458b8ca901aa059a097c53f0152013c097812b0a7e02a402781070126034409787990f2a24242f785e106be0d641a5812702fe04141d989f3018a300c12c825d005e035c65481650815146e106867682cb1e5c3ca85ef0bc217ec37e81648817178404980d106960d7c054804f025e049c0bf87990f2a24241fb8099000d101e154831106810ece04980d10f321e542f7835f06b204141d989f28153024c06887990f2a17841af834b02f62c5c0548cb1021609c44f980d3005e0ecc0628c03080e362c32b82590ea1101e3ca8799197a1cd412c8c5687671e543cb879919760acc2948cbd05ee163c137c185023f05043f187a50f9e0402054c09301a21e543cc85ef06be0d640b3811f0f2a1e641a585e1012603441af817b162e17bc2f480d501a632a401780a904de327424d85790a1e195c378874c81531e543cc811f015602a464e826f818e34aa08fc7950f320d2c2f0809301a20d7c0bd8b1706a605640848c5704de327413889f3018e047c39482e284e3024c06892de84df1e543cc834b0bc2024c068835f02f62c5c0848c57015617bc1ac81698152059e08289f281531e543cc834b0bc2024c068835f02f62c5c48485ef01aa034c654802f0936143c37c80a8823f1e543cc8cbd05ee163c0c281af0f2e32ec3c586b10a421d9c46e88e111ca1e943d387ab0f9e222443b87e70bb2131c969840717fe0f8c649846b08ce26146378037006a2dbc4f982b1020104761a9835d041a1e6440a867d18424a4a055c3530696195c17140a98de2181a049c7950f3232f417b858f0f2e32ec3c5835906a6024c3d288dd015202ac32d91e70ed630ac60140ab815206bc3cc879506ba0d641a9834b04262e8c08e80ab03ee335a055c11d0f2a1e640d7835306ba02a410980aa823b1e543cc80a901261e9446e8cbd05ee163c3cb8cbb0f16479c3b591b7180502a604987a511ba21843ca8799197a0bdc2c781af12121e5c65d878b0be617bc2f485e106be0d74054811d0cb61dac3b486af0d621ca464e811f102a19d432a84db06d60efc22b8c9325a2102c20783db00ae32c44c2857b018200b493e411f8f321e5465e879719760bdc04987a511ba163c3c5811d0cb61dac3588c9d0d5e02a42f785e92561047605480930f4a21d43ca8799197a163c0d78797197617cc2f4835d06a6047421b836b06ee32743588521098e031c4f980390422067208ec815035e0d741a9811f023a33ca08fc1af0f321e541ae835300c2047a08ec211184102a604987a511ba21d43ca8799197a0bdc2c781af12121e5c65d878b0be617a4637852501523274358876b0cb60df421b881506da30846f484c70d92066408e40ad8cb617cc2f4835d06a6013c108843518422052054c19301261e9440f87950f3232f417b8797197602a408e80ad18061acc156826e823f08445d1411d835e1e643ca89090f2e32ec2f9835f06ba2d2c3218d5f19de005c098803f1afa49f406040ad81261e9446e87950f3206640e88ba3023a46f43cc8795121217bc2f484db06f602b48cc411d8f2a1e640d785f306be0d74060898500aa33745358cce815b1e543cc8cbd05ee163c0d7878b0be617a42f083530696012c02684350cb619dc3b486530af60b8c93840a98f2a1e643cb8cbb01521abc05681e50f2e1e542f785e91a4e13646a9850505421bfa056c7990f2e2d2c3218d4281531e543cc8cbd01261e943cb8cbb05ee207c0c980a9180602b44b181991696350a056c7950f3232f417b80930f4a23742c7878b0ed606143f192d3015707ec5d140a98d660ab413840938f2a1e640c2879719761f3c04989f30a520acc07f40938bde0d7c1ac8105118606bc3ca87970f3232ec3c580ad1952146c049898502d200cc01a8b6f0c860ac46778d430e2e04c405540938f2a1e5c3cc8cbb015a32a40548c030766024c158811f16dd024e3ca87990152300c0568ca9105e06143ca8799197a0bdc3c583b30682222408f928f014e1e543cc8909007e4aac3ca87970f3232ec28d8cbd0b1e06140d7878b0be617840498b170b560c5c2ec8bf108e211ac5ff8c9325ba025c1f283bf08b1024e3cc87950bc20d7c06f802f06120c4462b8bf10126047208fc35f251e1e543cb87991976146c44487bb197a163c0c289090f1600e463784750bb249d405885ab196201fc58b926f023e001a056c7950f3220bc65e82f7030a1e5c65d878b01c2039458b802f05520c4c1a087950f3202a460187ed030a06bc3cb8cbb0be60d7c1ae80ad0766261401980c102d2190c03f8d4319de04c40b343b3835e1e643ca823d04722dbc9138ba2815b1e643ca80350072261411e8b6e815320bc3f687cf0f2a1e6465e82f7030a06bc3cb8cbb0f1617cc1af835d055a1ebc4f980a90b92146c2928ca918de4b7c07080e5162e00bc189834102da01fc06089850f321e5411e803916dd02a63ca87990f2e32ec3e787af13e60ab465e86b304d2)))) (q (q (ReplayFast.packedGroup 6 0x31c65084d70a06001c95c80f0827b1a6c37d40df827a0d4c2f4835f01be05440a680470f2a2434003413d86a617a41af80df02a2053402386af0f2a1e5c65f80930f1617841a5928f13ea061c159801b002e00540bf8b19027a31c423986191212350c6af836b01aa034c4b983a70e2232ac61684bd19420964632413d802e006c3ca8797197e024c2f985ef0bc20f5c01892f116e2143430d88c281bf1e543cb8cbf01be4a3c4fa82b300022a5c35780930f160d7c2f0834b0036005c00a817f163204f463886191212350c6af8d1706d6031c06a81550e2232846558d7d0936049a09ec5f30bde13941eb40df81be1e5454b81850d5e1e5c65f890d01261e2c2f985ef06b20d2c3f582b30a5204f430c861b18e22dc41eb803702ce2624029824108ee02cc3dc87c10f7e23ac44888b11036232c3e9871501fe1b2c068800725722c6406a80d3195630b48b482a3035a32540d18bf701060c5c10e413d8f2a1e5c65f87eb0a520acc54b81850d5e24343c58719119622443ea80ff027a001c3ca92b9008e011458c8af71af904f63ca8797197e1fac29482b3152e0614357878b0e32232c44887d501fe034406f8ddd1a8624342f985ef02ce101c67783d71bea04f463883a5074e212602591988fd7037c3ca8a97030a1abc3cb8cbf01261e2c1af85f30bde0d644fa81050fd60f5c01a803902ce26245b88053048211dc30d82b101661c443e08503112232ac46591728fd71e5406f8797197e024c63886190e27350c0088ddc8e231e542f785e909ae237465040df8f2a2a5c0c286af0f2e32fc049878b06be17bc1ac836b25e21c4c63884730c3214946a18e1f12120edc198833905520ac4159884910a221346168b7113ea23ac44888c7006604143f588cb0f7a262406880e501be1c440598cab163204c4271816a8e271e5454b84e58f2a1e5c65f84e509db0ac41598b71007227d2272c3bf25e21abc3ca8797197e024c3c585ef0bc21c4c4fa852909ca186c5b880371312090423b89630e2a1b2c2858cab09da320c1bb8ca1018e35044a78d3a89db06142c6805701661f0c3df88391162224c3e985d909da03fa4b1c09308ee09043ca8797197e14a40c288c51196231c44887bd0faa02cc0808057018e320c1bb8ca089cb1e543cb8cbf0e2627d429483bf25e2061435780930f1617bc2f08d431c3e1c6406388c511963284463889106ee222c3ea8c8301fe11bc2c680d109ca14346554713877e4bc40c286af0f2a1e5c65f80930f1600d401c898916e2090423b861b1c3e37d44a78e3b0e261a6c46286c3118e0ddc3de8c8300ae02ca4a7c7950bde178436584e70a1632aa484c4730c3214945fc48dd9a86377425b8e1e918737d470f8d5f09d232aa3d3c7a7185921d630486068c6318c430348618be6178422e484b83ee366a3f1c58f25a61f8c3b5482f8a0603c208fc799023e205240fc1d103391fce1b283bf06f51e9e3ca91a30f4e32aa3f6c187056614a407e92db0e311f9e2c782f70ed605043f1c8e50f5f22443f347ad8d36181a3d5c3bf00811e9e06b8d668f4b184c6e043b387662a3452f810f14250ece1d98aed02163142203ccef1afa04c46a1416782ce0d9400343eb8f2a1a743a743e586ee10da0b3c35d06a64a5c0b3412f8f2a04ba137c7950bd217842bd85770ca61aa43a641af8f5a1fca0b3c26f009a01fc2f4835306be059c0a786af06ca1e643cb87950be617841a583e50bf6180436183eb0cb619f4329843324aa15ec17192f1073a0e7c0478095012e06bc3d287a7080e33a466a8ced03d2153c62847a78f2a2e9c55a8b9f1ab22e12203c185012608d43cb87950f1617bc1af8359007a0414072802f0f4e11dc02a80b1174e2e943e082f71a5e101a3d3c0930f2e1e543c58987131225bc15486190a4a4a221f5c04d06ca17cc2f48435102a05a4610808f1c1e33cc1ce8401077e37821f2c04d0bd217cc1f28435102a308472043e58f3219da137c5e906a60d7c0b3814f0f3217cc1ae834b018209bc028816907d20f941f582290f4e19dc72047a78bd20d4c1af814f01261e543d38a970cbe28ba3d3c35f24de17cc1ae80c101261e543d3865f13122fdc64a8055010a333a3d3c795156a2e7c0858d8482d31e6440a867d184205a23d2c0930f2e1e543c58a95152e24b45178a5f14260ba40c484770482197c18687a7144a1eac46e87a5105e22ac1a0868b056618644cd803914cd1eae3ca8a970f1617a42f0876b0eca1604394857b15191e9e30d82b10de3480c34546c9877e00fa205c0930f2e1e5462d861b167d0ece0868109162109c60e881be84df0d4c1ae9296835f1e540d78a3e84bb0b440f641af8f2a2fdc5f5929d1775059e2f985e906be0d741a980ad009603040a88167102a05a48de8c3a82d31e541ae835319e608440b4892d00c2253a0b4c05700b228ba0b3c3530bd2013c2f9835d00961e6421a816724aa05a494b867682d30d942f985e10bf611741ce41678bd217cc219816586ca0efc1be40938f321e542f4835f06a606bc0498151152504be3298750823f19f46108cf281271e543cc811f193a09c44f98cbd0b1e0bdc0498797197614a415980c304dd02a66bc840519a9024e054809301a21e643ca85ef0bd217841af83590696041c0bd8b170212042c62b8cb10af61d240b4411f8152) (ReplayFast.packedGroup 6 0x186c5b88037131212ec0e884be8977014c04987950f2e32fc08e861918e2186c5b8803913ea185c1ae835903ce0bbc221c0df0f2a1e5c65f92f71aa50bbe06f879506be17a41ac835302a209fc54b80c5180904763ca8797197e110c276844309ca04741e887d70f2a0bbc4c4884f116a20e440388af116223243cb8cbf0f161f545b8803903ca27d429484bb0e31213e049878b0d111f560e481a3097d0bbe221811d07a2139406f87950f2e32fc1af85f306ba030401b803500a62dc44fa82b1030e14a442788ad1942230c5d3806d152e031c3f5810105de1f546028891184a20140c981ca91871e5464180df01261e640f886610cfa390c6f086b51a8d22b606f85ef0bd2136a427c7950f2e32fc294805301be17bc2f4807100de2e9c54b82f3115a1fae063858925851f5e06f87950f2e32fc049835f0be617bc2f4835d0ba2173c23b846f1312320c0608037006a01c4037805316e227d45d38a9705620bcc96180c71159047622184e501261e543c5835f0be617bc2f0835d07ae0474344847708d211bc4c48c951906030420d8458823b110c06f8e3909ca1e543cb8cbf06b20d4c45788b5116220e4403811d13ea00e45b882b10396064c136cd4304fe09b4602411d8fa623246628df50f2a1e5c65f878b0bde178415985290e2e03fc36584ef01a20472272c0930f2a08fc1208b71006e2622221c0df0f2a1e5c65f80930f1631c42398525088627d42728e391a861ad41db8851112222cc344916b04822dc401989888d6b037c3ca85ef0bd20dac26088ac89cb1e5422189f50f2e1e6432181dd0066262425fc5f30bc20d741a584e4888712fc06887950f2e32fc6388525012611cc3cc878b030e0acc07f87d50fae224441c88cb10a61c641db836b0886190c0f284bb81be1e543cb8cbf0bde17a41ac835304fe136c60286b51941110e3ca8797197e1e2c1598c710a4a12fc068818701fe1f5444888cb0e2e1b2c04984730fae20e442983b5112624341af85f30bc20d2c68b84bb0bb21fac2218b19192a05f422c804f23c51fae68b87950be617bc2f085af0b5616940ae8c95195632dc6be84590ade142a25dc0930f2a31c42398797197e14940688187056603fc3eb883910a60edc1b5878b0faa2244465871901be17bc2f484bb115912fe3ca8c7101be0d7c2f0834b02fe2c6496f89f50fd638e468b84bf1abd1fae3ca92df13ea31c43cc87970c86079442787950f2e32fc15980df01261e2c2f785e906b20d4c13f8c050fd624246a8836b019622b2427c79525be27d42f0834b06be05fc58c8c7101be302c6ad84bf1a0d1fae3ca85e106960d7c0bf8b1904da349c68084bf82c612fa1c9ce431b3a09b46a3402981be1e543cb8cbf01260d7c2f985e106960e4c63886190036005c0bf8b190fd638e468b8d5f02c612fc4fa80291312020c22f8c94897f060c3ca8797197e1494049861908e6037c3c585ef0bd2178415980d51956144c3658717118a232446588c711622244445884f0faa17641db8101097e0dac456c4db19411fae3ca85e10696006400d85f306ba1e9c4c484e588be1faa1c9c3930f2a00b44c4835d0696139401187eb84561e5464a92e717ed13963ca8c95005a26241af85e1069605fc58c80831a390e9645980f991221f0206fc7950f2e32fc049878b0d5e037c30b80f9251e27d40c382b30a521c6446288c70f7a0e9402987a709c90e4e2f985e10726117a3d3c7990f2e00b40158642874f090423b80ae874b1e5407c83a5074e2622388c17f02c62c621d3c09304821e2c3ca8797197e1abc07c928f13ea0acc06f86170a521c6446288c708ee1ef40c3835f0be617841ae834b0036006400b8015016205fc22f822b163232540438bf6874b0d7c2f9835d002a030207cc0df0c2e1abc3ca8797197e1e643c5835f0bde17a42f0835906a60d2c63980f9078e0e9c0a88a97030a1c444fa82b30a521c6446288cb118e22443de88ad0faa03fc06883a5006e18f4304851305461e9a1d2c1850c2e024c3ca878b06ba0d4c4c4803b048211dc94581e5074a02ca388c79506a617a41af83a702a22a5c0c280df01f20f4430b8797197e0d7401a803913122dc4158871100aa4a5c5d34711812611dc120878b0be617a41ae835301661f0444888051166072c94581930cb6084c21b811e874f037c07c86170f2a024c3c58053074e27d401a89890312090423b80b30f8222444598688874f014c06f86170d5e1e543cb8cbf01261e2c0c382b30a521c6446288c70f7a0e9c272ce2b13110e9e3ca8797197e14a415981870d5e037c30b878b0e32232c44887d501fe034407c83c70f320d7c2f785e1069602d401b817f0c7a2c6430480d5023b144c65540f981be31cc30b86af0f2a1e5c65f80930f321e2c1ae834b18e2190c239852501f204744fa803d056602d438c822b118a2fdc4638235257904763ca890d06ba0d2c9558033257201144c4822316322fdc0408d1c81f30d4c06f87990f2e190c0f2879506be17a41ae8151152e03e44fa8033131208343ca8ba7259e015467981f719b103e606f87990f2e190c0f2863b0bfa1b143ca8c710d5e32fc48680930f160d7c2f985e906ba03e4159803d121203041b58007009a489c219811d174d0e9602a865b04262e9a0b3c79513ea24341af85ef0bd20d4c976814d152e)) (q (ReplayFast.packedGroup 6 0x19442fe85fb0f321e5408e879b0e9a1d2c164853f02d20f8442e8885102207b40f886771c82370430988591c0105a62208dc10c26380208ec35d00fe0d2c11483d90bd217841a982e30af6242408e890d187904761ec85e90bc215ec1af807f24de24345728087176d02a621c85fb0f3217cc2f083d910c20114025808f012a025c22b811d0cee02a43cd87a4823b19441ec85fb0f320d741a981f1042219d41fc83dd10ba221440881ed0592047448440a987b217a41a9835f029e05a42f984350f3217841a582e30af625bc4b189530152259452a8c37181e30e2054c3d90152154c49b49538f32254a4b1c96f0be60f642f4843503d226145e3872f12c525be1ec85e90bc215ec4b780a9126e154c4a7496f87b217a42f0857b0be610d44b78962930b0f6405482d1126d25c61fc8da6912f225c68e804d1c25225e2fe85fb0f321e5432888970cee347402289710e9a1d2c164853f130a0f7c42e8885102207b44c3ccf703f639024c2c5fb0f3219dc4b9ccf7080a39024b8c5e906a6011402585fb0f3219dc2f983d9086a17841a582e30af625c44868909186925c61ec85e90bc215ec1a9835f029e24dc05482d10aa6295c5c0806119ed25be5bf873b1715258e1ec85e90bc215ec2f9843519fa362c725917d03f62dfc0878aae92a7312c52b8c4f181e25a2054c0a91afd253e5c0872f173924de67e84051c95225e44b80451a39225e0f886510bfa17ec3cc879506ba0d4c108867507f2347449b874d0e960b2429f889703d924de02583530f3217ec1ae82110cea0fe40f88651126e2174442881103da253c0048cd505a233f24a7cd2b05a2355a49bc65107be24366c285531cb124266c282d11cb123a64a98971010e24da46ec1d11b8123262a988c58c9a4692461c5f9231e0e22457c42d0ce922b63c687cd11d623a43bc4853830a031c1578100909f1e4c11f861d0d15201e12680c08fff16dc3c447d78b7a142a3eacbb117ea2f823e1c4810b2617da344c7930d111f0624480c08f7f08d43434151831a0542388c24d04211ad61b082730419163600b80f68a371a9c25444ed85ee1da2272c5c5065a1e243c386a30c12487a25fc0e5057204ba25ec5db0bbe10d2237c52d0b7611ec2fb444386da11b42074407803a026a177c5d9259a05b20a0c18505d604340a041458312015c2c6814484df061417980550289059e159852902c7176496480fc825f14c4082411f802a02e40ef803e8053047c014804502c5047e2f485f3025e047c2198029009a058a08fc79506ba0d4c641816704222e9c08f8061251a2a5a0b3c0930f2a320c2378797197e1e641ae83530cb619f410686750bf61954137898902ce00dc0f28c710c3238da0b3c12f0f2a1e5c65f80930f322dc431e861b02cd09be014807f0f2a1e5c65f80930f160d7c2f483530312090405887c10f7e224445888b30fa64a2c30c861b18e22dc401c922713ea30141598529020203140a88a9682cf38346ee840119dd04be0148795121a1e643cb85f30bd20d741a9812f02ce0114026826e82d317cc2f4835d06a6084421a816884df0f44321837b0c76079421a85fb0a3509b63ff81a8825f04bc0b3c02902c71e544869198825f00a403f87950f2e32fc049835f0bd20d4c022804b029e2a5c0c2812f0c32186c6388b71006e139401c898913ea11dc159852901621efc45887d30202031c06282ef194230141bb819902d104be3ca85e9005201141a9835f0096053c2038a96823b09bc09740df8f321e5c30591d6819b0834219867c8053047406683c7019a00a408e80df0f2a1e5c65f80930bde17a41ae835906a609fc0b18c050c362dc40f383bf0072110c26d89f501963282066c0290f2a1e5c65f809318e21864066816381be38e46cd879506b20d4c13640cd8f2e04743cc8166815b0ac40e540298326047401480df0f2a1e5c65f890d01261e641af85f306ba02b44c480c1019a31c430c8c0b02c612fc0b3c60b0c75058e1bd8067000d033606f87950f2e32fc04983bf078e00dc25f8b710c3638e2056c11d01be1e543cb8cbf01260d7c2f785e906a6058c0a88a97015a0efc1e384db097e328471c8d5119f2033430d8055180a2dc40cc8ba6815b1e541a985e906be058c0a88a97012611dc053811d070200a43cb8cbf121a1e2c638803f0c3214940f28407076a21440038891015a22cc9454163812611dc1208189023a0e043ca8797197e014c05987c30f7e20e4458889310a61f4c0b18c710c3214941da4163823a00a406f87950f2e32fc049878b06be17bc2f485e106960efc1e384db194214840b184bf1a3e38e46f4861b097a2dc42ec803913ea059c159871101fd12fe3ca8797197e037c2f785e909b632840b184b90d6a376c6ee87091bd612ee356860f2359058e6a88d371aa612d43078d410d4a46b20b0c41b029b012403b413f8f8620e4429411d80521e543cb8cbf121a024c1af85f30bde17a41a9811d0c2e186430d8c7116e213941eb8039006e27d44c48187056614a423b84bb01664b943e087c30f7e224441c88b1106a224c3e980ff027e0584976814c82c3037c3ca835906a62a5c06380c5194230141bb827f033201f209fc7950bc20d2c1af80d102fe2c643c585e906a6333c0a8816102c62a5c1a0813f0bb112ee3ca80930f2e32fc08e861918e2) (q (ReplayFast.packedGroup 6 0x11405a807888c305bc942445b80962a32116c4610bbe116a113c227068e08b2475c69f0c0d206e45488eb103529ae2749190815300bc3cb87950bde178405449718016369246bc0231739217646b885c928f46bc1f0486f8c9a384a3fcc0131bcd1f563ca89468f6f191c7204491802e4bb21afc3a906e908ae01791ea836b22143db40cb89de0e32054c6a722f61bf2017c35f015217fc01781b5000d00be05485ff177e00bc3ea807f015217fc2fd85f30bc2117c0658b291b822f8461c8b250ff22cfa065c7d5184217842f9807f08be0d2c1ae822b005e0d7c05485ff0bf6124461c886f01964a64368486f8bfa17ec3ca87ed85c21d32248c7d5184217842f9807f08be0d2c1ae822b17a61e545ea85fb0f320d4c43782e317661fb4397867716ea124472547ed8bfa0d4c1a587d5184221bc17182650bc217cc03f845f06be1fb430b80cb0332303a437c02f0bfa17ec3ca874d0e9647c45f089708fdb1f5403f834b06ba08ac1af80a90bfe0d640f391bd033246040038e3900621b421afcbbd06be1fb43058e368fdb0d7c01787d500fe02a42ff85fd0bf61e542f985e108be21bc61c80cb0ae21d2a065c5e10be61f5403f845f06ba0d2c1118c21165238dc30480cb1c3628bc72f40cb8bc217cc3ea807f08be1e5c5e8802f0bfa1e2c1ac834b0d9630dc6158bcd054629ac5e580d104b203943628b8923022ea44df849b0fda032c5e4486f869617f41a9886f17c20b8c13387f985021f546108dc103561fe4468880b1cb20d4c1a582e3121230841ae834b00fe088c3ca8bb917761cac0f74a6b8f2a2f545e98bb3179a1cbc6e68a6b1c0d21be3ea8c21005e17f42fd8795165221bc3a6874b23e225c6164853f23f236ca437c7d5184225c21afc35d06961f5403f8223015217fc1af8c2110dd0d7e017835d06961f5403f8223015217fc2fd85f30bc20d7c22f8c2118762c821afc61706ba0d2c3ea807f044617cc2f0845f18420d7c5908be1165121be605886e952b1c2436c435f86be21bc71b435f8bc217cc3ea807f08be0d7c93785ef07ae2a545618b21157635f40aa8d5e958700bc97887d50bf62ca48e6835f00fe49bc72c8d851ac6394472081550eae2b0a61dcb29187315bc1fb4c37975630ae3cb879517aa1b3c5e84c258d8a136a605c397000d3016012800697c300bc2fe85fb0f2a15b43a548bf914e22fa5efc0131b59235645388d496431e643cb8b2117a2186c5e74bcd8f2e1e545ea86cd17a100be01780a90bfe2efe00d8006805f00bc5dec0a90bfe2e1600c800690df1e5c4374959838a1fea017c5ef0bc22e143ea802f184201fc1a5835d045617842f9845f0c121e5c3ca835f0dfe0a840bf8959177a38025c4c5e10be61f5403f845f015217fc2fd879507ee2ca45ea8bd3179a46043968e5c964b0d4c1a5879b05c525663cc879717962f7c5f08abf010638dc4ac8b250c3200dc5df4b29980a3802017c02f1ca92c9e8bb91fe90df2c9c5c48b290c322c7a017c5ef0bc2142c3ea807f06ba0d2c1118c21181600ba248c799179e197c5e9402f805e0a042f085f30faa01fc22f80a90bfe17f42fd879717962f8c5f08dc11c0238a40d584410ffa384c44283f710de14fc24884ab0d621b0c7284c2184363702607c5fb0f320d741a9820f041a108433a4c0b9c02139c7144c058882384a601cc4d0c362cea5ffcbff254e35ea5ffc5510a9a35e25b5c7970f2a024c65a861b16d52fe63cc8093195e1cbc6254bf58a7e12625e3c43923212f0e6d2800b19ed2ef671484e91ac52ede6be8e0d176319342a983e08e871d0c469d18511a52ebe2a88ab4964f1e643cb8b26969700745a54ba79caa13bc6b14ba389ae1b0a5cec29d01ed2e4e170879a971721141c64b258f321e5c5924b898c3618745e14b2797da2c9c30f8bc0970b2a542864b7f89de46425a5c16f01ed2c965f08b250c362f7a59fc5fd04cd2bde2738ab5a3b61262557d1cf03512a5605485ff23c528be328879517aa2f4c397872d23ed1f565178d1c805f1e5c3ca802e8da31e643cb8bd1179e18645de402f8faa00bc36786cd175d00be3ca87970faa00bc3688be4951b00740b780a494d747cc0d54a679cb638bc9788dea913f227c2fc4a5f8f321e5c331866119722db430f8c6c945f02a42ff9198930b1cec39a8028928f251c647872f191925c67098651121246224b7d27b0ced25961fc83de92c717fc1bd49478f2a30f4620872d187d225e3288da690c319444b847a5902a30e43968c348e630ffc6b940a98f3217ec3ca85fd01521d2c3d283e90cea01243a682c91c82261c0b4c64b238902a60548169009e384a0b4c8970bf61e640b486770f4a0d4c1af804900fe0d2c171926f0e620fa42f4835306be053c6c28909130e289c556810b17011cc61a9835f00fe0d742f980c106960b8c2f4835306be053c4848cf7130e2dfc5138057128d05a60b481f106a60d2c1718e5912121cc48e247a58152384a0b4c5fb0f3217a42f0835d06a615ec1f480490cea0842054c5fb0f3202a43d2804710c21e9402386510bf61e641ae8353042219d41fc8da703e2225c328816912a7086c8ba48618cee21844c389378be60f642f4843512e62e22430c7a5008e17cc1ec85e90bf61e6433b843506ba225c03f834b045205a44b9898704362dca3d2c8970152) (ReplayFast.packedGroup 6 0x356c1bf43eb8c2622544469183230e17e48dc87c71126137427583a108720f742028d891aa607b46c583eb1e02237c82943eb89d6184c26e83a108720f746a981ed03d60e7c10a81bf1b1607341fc837f07760ee426983ea9b170b241f0854f19aa40926a9c1f11b1607140ce43eb88720f8429f836507b207b416483eb1aa611742fb8c411ac1354e21c83e10a7e0b241f585e31aa5362e1fc866106f60e8c3114d8987f20dfc1bd84ab0746188266ec7090d7931466288cdd224d361e62b85f899bb139c66e4d7d888246c41ee4d7b864a0d826bbc37b06fe0e8c255838b1ae720fc24a4cdd8f8e17e48c691df092a12ac66e9105096e404a628c2e70c2635dc6b98c51211135ce71a8e371ae6354a6bbc6ab1c6a38dc26e84eb209a0a7466a80f5245e070413182d7057e484a6b9c1cd037e359e121819c9acb441400890129abf07c440f4d5b895612526acc2d704c935462a791a485b30b646a8427d84fa073c0cf4d578872369a6a9d28718b60a3c14b827706c1354616f83609a930b240f64d4388560dfa341c32702fd0b9e00c8d430f8e17e48c691df05ce1a0c85684e7092a3f2425584b7214a33769258cd387460e2a463c0c901b51a0e17385f923be46e41b286130d0607ec75c8cd317a2231a669c36509ba0e8421c83e10a9e231e976905a8d07184c1738da11b4a460c8c385f923be1f1c45d81eb042a070c0df8281056e1a0c5e886d920b61c2485d8c5b052e09e40ea83608d0713ac14e902a85cf22543fa9183113a461c2fc91df23721f1c45d88930e5207dc90081ed03d60b2410a830b05ce1a0c66985fb0bfa231c14081bb038a065c134826099a7070c14086db0db21c243858013001e12546a484988d07085416484e709d640f466e85fd19a50b9e30981c3037e0a040e281970026003c17386830db61b6424a84990e121c2c6a4c5450a82131c3bc923710e51a0e26e84df09c60e7c1d083a30872189431183e10e1a1a0c34085411a9220da6a1cd07216d350627384eb205134ee36d86d90f1a0c3c38682d3104e20a441688ed0b961de269bc0111f8134be3b692c09a570a049434d2797a20f8426e8d1f88720e8268bc54f073a0e7c21c84dd07c2482c5e84d07801e404a681c54f17a234069058bb299fb08d44184cf988720e72676c69d0ea5337614e81c299ab1aac669c29d04cd333e14e9286998b011c65dc363000d32de60590de99631c24637c7c711761b62456c8ad0201302e86d85f92372477c6378c0b20ca153c1ef849707f20ffc255837f218d32a617d821098f31a0c0f9866898171f1c45d810718f2302c62d828104f61b6438490e0992700247ec4c8f911e23ca646c2810db1320e22d8461042a0b240f74c8184f6316a63cd183230e17e48dc84dd09ce13ac867902f004a237c76381fb080a07b45d983dd059214fc21c83a10bf617f43a94c7183f6101433546218e121ae432e862098df22f484d4c6588720f7262dc6ab05c2099262bd1df092931468ed8bd09883012c8cf4c3f870e30ee1ee83a318730fe41bd4c2ba4160f7a46fc36511bd303e1df801b0079302e943906497c3003c7e84bd18a9e126246fc02525d92346220838c919f4aa444548c78db612643b6853f0ea922f60078fd8915b16b445646b585fe1ad20b3c18702cd1f8e0c287e291731e3c94444a386d2128a45bc185240d1fae29187ea89cb1e5427247e7830a1f9a458d25f24a1214e0278c388f7f148c42945858f261efa221c585088513b63c784ec914f1e448f348a58f264b5a448c18525a522163cb927690a30af491048398f2e48aa38cc7910e311c5e3c88716828706140a147778f1a1dda3bcc78d0ef11dce3c687728eeb1e343ba47158f221c523b2c78f0ec902ce0c480b2815f062405746858f261a12345c7930d1504060c3810081fb061c07e40fb830e03ea07fc18701fd1d9e3c787668ed71e3c3b547638f1e1d8a3b4c78f0ed11a1e3c98686903b20e440e47e990721fa2415c89110a11fc644887f08fbf20ac3ef47cb90561f2a3eec8850fb91f2644287c88f6722143d948639162218a440c8c7110121de4638876909b231c4264823918e208a414c8df1051228645388b8913b22f445247b1917a1ec2449c8d11141223646788b68bf322742fc45d991261762445c88d0bb1222644585d8910f22242ec4835910e17621a0c835068120ce4198340979b0d8c8ca416b830605aa058c189016105b60c1816c909f11cc42747ff8f2a1ffa403c191100d1f060c887c08a370da428d412f831e04ba1d3c189074d05062c18140977b1e4c9454bbb804a49fa5dcc36324a50dee1b1837a81830644060414b831a052a0a7c18d029d0fce1b383f282ff062c0bf417b831605ea34bc7990d2d1a563cc86948d271e64349437f86c60dfa252c369094912861b484a0976719441ef437986c60de21cfc365073d0e6e1b2839a873b0d941ce44a786d2129a254c36909510fbe1b383ee87ef0d9c1fb4105831e04121f8c36707e10fd61b383f4975319548e647278f2e1c9a3c4c7950f111c963cb87248e471e5c3914179831605e20bec18b02f91e1e3ca87868f0b1e543c247838f2a1e0a5cec363190112fe0c784be97130c0c91f4801918e200241bc3410bb2490c41b4b7587460e22416c82d06812cfe1a08839106d2b0e01083a0951b))))) (q (q (q (ReplayFast.packedGroup 6 0x22ec8dc918707be07ac0f6853f042a0b240e18d2f01b546b68b480c905ce183401391aca2d303241738de309ba139c16990ac9bc707dc06482e72306461c0f582151b9f006469dc60d03ba06fa0ebc1d7037d347e093818d029217da46fc4b9092922b60da8810904f0f44925414181920b9c1fc840502820fe41b184dd09ce13ac1698edf207a008c1bf92ed095641ec2a791dc85a7009c40d40c981920b4c1ed47c58c161d461e3839e87b742941eac0111f910e1e14380dc85a70e1c064872903ee1f1c2fc9183117646e48c3889d03d607b49008219042e0b241ea83df0cd614fc2a782ed01b61db41ed86db05060b4c41380131bc620b21edc3870bf246e41ea83dd230622740fb866908d20f7c2a08439230e07b416481eb0436480406484dd09ce004c6e790e907b6182c1d043d583ee0e1c8c1918703d6086c10a85f92372032432d83f9080a0ffc7698f51008a005405a809f013601e403b843906060f84107854f06aa092c83783db007e00ec0b783d502090e1e84d80c9070d1d3e0078fce870f004c86340c981920e1a271c81303d50b2e1dc839c846f182c1de839c81b71d44300874e819345a43948237215a139c2fc91df0932139c3e3918d071a11047a085f923be2f4482d84392306461c45d916d0f8a14fc641902b050e036c0d586db0db206a424a85230192086415888ac846f08dc8b487c70bf245b48ef8bd10596008401284df9e8247cc81542cb8bf246e4901905b230622748c387c711761ca485b9287198a0a0475c81fb080a31c40f68c791a7508de8b48d9f1b46137426f84eb09c640ac01286ab0f8e17e48c1916d2372461c68f8eb911be2f3482d8f410a9e086c8ff8bb30ff606ac0f582cb08060fec11b90689a3f10146e683dd0bf6347a8b4c5f923be481c1ed83d122d1481e0fb92072306461c0f5821b042a17e48dc84e709d63d8481e9221173a0fe41ee83df0872153c22d907aa443460c8c388950fea1f1c8b691270d5645aa903c01b0bf246e41ed92038c16475e1de8d5b873a10e4683cc3907b90f6e8c19187112a1fd43e3916d0d5645ac6834387870e426c00d8d5b0bf2477c0fb9183230e07b40f5830b113a46e43e3918d07b5302e25591d909290e1e1c3909a9037182c8eb438783ee206c3e385f9230646348dc91df230e22740f681eb0616302c30b83871ab7139c867481b903617ec9018d5aa35b0ef48d6481ba40e206c2fe85f9230646e48c392211919206e90381f724561f1c2fc9183231a46e48ef9187113a07b40f5830b07b7302c30b8387a19e12641c383dd0cd235f421d82350d12206c10e438798720f6c1d18386828305046c3522ba40e356e2fc8c0b077a0e7421c8d5aa44317e48ef8d8aa40f139c90385fd0bf2460c8dc9187191a433c909c3f90fe532360fb8c8ca40f139c5f0920389ba47e61df839e9b9f139c26f84eb09c6373c01080251e493ef60088fbca3ef004c86051f384360a1c0d551f19afa0fe46bb51eb8fe20d028d9c4392365479e10d81aaa2e345c40f55069850a0a0c41b4dcf9e92373c818883510ce111c1f0853f0a9e118483451d7877a0e7a8e6c7c70bf246348e5d1df092a0dc41c551b7920a334c92584ab1b0d46c6482838aa35f0ffc6d351ad873a46a621c8d5b0bf1468e925837b0a56165c2fb51918a5e1c8a6add1b923be0f741fc8d5b06f1463e0058ebea30b12ac9255181a0ae00447d3517d8c3e06a28bdc2c923fd45ce16491a8a2d7071c0fb91cb032e07b41408269059209828b4cd5b249537360fd8405191b38ec29f83de9053086c0f5427d820e460c44e91870f8e22ec449918d0e5209f46e687090daa1db441485fb0bfa1d2a414c82919193736896910b1b370ea41c5482983f21b6436a8281062a1de40e188ed042a20a416981ee991b07ac3348dcd042a186464681c284fb460c08391870e521a7413e8d9b0bf600bc71d81f103f606740e6916905b21d4a8b4c18d0322491467a50298db21b543c68315191e1de272dc3ff21d212641ed838c9c9b02d401f4e3989ce43a40088ff483670b9c62883eb0bf2477c8dc87c7117646346fa81b320f6139c61f843f0f660f7c29f85411c9a423471c87090bf617f472d4e4da0f6139c72647b387f20f6c1bf84ab092506ce1738c510bf237d41b183eb230622748c391df23721ecc0318d8b07be14fc2a285411c9a38e42fd85fd1c7607c40ce81b3250d396e36a876d0e9538e66af9183113a461c3e388930cd2373430c861d1c7139368c191870e521a746cd85fb1abe38ee0f682c90ea538e61b185f923be1f1c44986251c5f0e8c6ad837c80c7139c26f84eb09c6018c81e4df5a3be46e42a78bb3092e1a061fc814189560dfa031cdfb1bfe4bb46208edf1ec207ec20281eb03da19a41ef83dd010a1a042a0800900c6221c902814087d717e48ef91b90c260fac6ee8bd11bea38ae83780111f6937d630985f923721ca48ef83eb1bba37ac5e88d9b9abe366a6f5c365080a0ffc9768ed29bbb137427583a108720f841ee854f080a0ffc8378ed311be40d26e6cc79240207ac0f686690cd60854185868105da06fc0e286250e121c2c3868e4d106d0fae2fc91df07d6362c2fc8613237236b61ee84391b3b0efc1ce4d9ba306227463c91870f8e22ec0f581ed042a070c140866b1a770bb469d4d8b87f2) (ReplayFast.packedGroup 6 0x460c2fc880d23be0f7424a843909ba0e6a67cd183230e20346e68cf8a40f0d9493e4c8384360854641920724160ffc8d79183087220345d9854f1e6e0034910d1ab1d4d482e83791830bf220348ef8ddd17a1481e9098daca35b09ec13151a99e6e414e6fa85f89a77153c8c185f9101a477c6934c838436085469d8c83235e10e4008800d1e36012c04f80b51d11320e10a86cb1ea2012c8c185f9230e20348ef8ddd1bd612641ee853f0872320c1ce83a1014a14b48294d3b9a7636b68c1880d1b59414e2df850e9a770fe41bf84ab04360d942fc87c7112a477c449888d1a7645f4620849509d6414c6c4904ca2fb3dfc6c48f8e9a770fe41bd83b907760dfc20283651b16134c26e84eb074233e462084551ac635842fb4cf9a5da39b2310c485100d138e0f283c70c7d1286271885e83b7003c7f940c989421884064801f004e008c7a090ad205611045bf40c98c42076c85680c90d5234ec8528cf90bf6460c2fc9187101a21146e68c391d722f347a04d3b86d246bc2208f41001a001c0228eb899f318840ed90ad019212848c185f9101a211461c8f41179a3ae40fd840507ab34bc8d48bb283b7188406484a107aa42943098da51b421aa436581db216e460c3e38895101a22ec4468cf90956133426484cf22fa42ec1dc8709073e1af426e82690db20a041314cf98d52129c69d853f077233e41f042d38a062eec1cf847b2359076e16983bd09e60e7490384cd099e45f423e863f0c76076c39152079a7611e41bc51ad873e45a41e184c29a771aa425384a509e6130a310c4a10c4200640fb9183230e07ac10a8d3aa2fb130c2fb84fb22d118862508019019212840098621191b003c7f44621a306461c44a888d0f8e224c40686a922fa17ec64683f906fe0dec1d1800f099e188480c517d83ee460c8c381eb042a07b416488950fea1aa40df81c5032e09a413250a38b7a1e226d1c7530e9a0ca43ff4d9f85761c8a064c0c91ab731c48594d43a146341e0088fc498e3003c80644df8882137a61dc013001e3f8a26fcc3b0711128625083d509bd31963549169094e137425586d922fa0dd226fc4a11a0e42942fc884509be128463290ad187200547a04c6598ca128426f90ad1b3e368c3e388bb0bf221148c1889d101a461c61c8f41179a3ae40fd840518e207b40f583dd07be160417682c9042e10ec21f853f01b645a43b684dd0daa0e2c36d852520d1341e2508d4289bf12841ea84a118ca341c01280210f8e45b426f4d079a861aa48c19187101a42946d08da51ab617ec6e68eb91a0e0efc4b1924b073610ac21284c909f617da683c4390722341a8b5c4cd06fd350e06490b298cb128484d47c5899a350a250c01303ee1b2c25087c522d622f48c19187101a22740f5821b18ca00547a8516b917a07dc8c1918703d6086c44a87f50f8e45b4354801522d6003c78b4c39888221648d4838c8f8b12840fb80c92306461c0f590d5043600547ba44a1819212843e28c3903ee1b2c45e91830bf2461c406889d108a07ac10a821b001631947698f5121d246ac21c838d07c246a626e853f22d131960fb86a9173a0fe41ef8669191a14fc33f85fb094e0ddc26484cf0c7e18ec1628722987344040fb9183230e07ac10a880d21aa086c7ba800b07a23bc461c8c6523551f168d686a9117a460c3e38895230e20348b687f52352481c29f857117661e6c1fc87c4a40f07dc8c1918703da0b243e388bb2407036c8b4876d09ba1b6c8f9c281245921560078ff48f8b0dec1bf85330796130c0c7835b03220d5c0f3803a898715642b285f68943130c25085fb0bfa182c1ca91830f8e22548c3880d22da1fd46468c392351128626184a103ee03248f987c50d5213cc2818855218e40d41e3828723061f1c1ce9187101a22ec21c81ed03d60f841ee86db0592086c29f84050eda3d44769919d0ea9215636583bd073a10e461c83dd10aa1fd445186690cfe18fc31d81c5058a065c3918269099e1b1a3e2d101077a0e748c184390f8948061de837aa3e746b48c19187112a1fd43e3916d2306203435491a91ab70efc6ad51ada3061f1c44a86ab230e45b43fa91aca3e3228c44a47c5901a341a261c4c30bf617f430591830f8e22548c3880d22da1fd464692132351130e1cf83c7074210e48c187c7112a461c406916d0fea0f8429f91690d5646b2250c4dd0f8a13748c19187101a12841ee8439074217ec2fe8c8c894313748c19187112a1fd43e3916d101a12842fe91ad09860e6c1df91a9a18e45ac88244c38bfa10e41f0853f0951128626e9183101a0e841cf9187112a22343fa87c7112645b444e843907c214fc1d183fb03ee480426e80c92352003c26186a90942188625586212025130e8a98e23098618828d4c43907c214fc06491a9095246b606490d522d6454a8d4c6a90d3a456a8b4c6a90951378e1e3839c819303240088de31f9134066808498819303246f190a4971711045c54e4d89061a52173c47d0d29050690584968193378c06482e7235245a40a0801f215a47c47a04141a2d203246f182e7235a07ec8d48141215a3ae46be8f4103ba0f4472651a98c1a009c1de82d3073a13748d451ad8192378c8b491ad23e6007c90183f9215a35f47a05203a2d20dec1d191b1235a378c85651f3a2d20324173860d028234be3e385f92306)) (q (ReplayFast.packedGroup 6 0x9c21d7c5fb075e17ec3548369230617e48c3880d108a373477c8007008a3dfc8ff8c3921b6184c89343af85921aa4138cda304cd07e66a48d2f235e460c40683ff07be168421c889d18f217e43e388bb22da461c03180c90a8607bc0f6821503f607e4138883d075d150e1ff80630192357c8d79183101a0ffc1ef85a10872227463c87c7117645b42fc883d00c61b540fd81f9075f14fc35484a709560dd41d183a9075e0ec46a8839d1bf6150c6ff90cf20d2319236ac2c9230620341ff83df0a7e1f1c45d85f9107a227433480db0eda1b526a8c3a307520e7476f8c5120f534be8c1918700c60da40648d5903de07b410a81f103f635446f28de71da634bc00390c7008a086c7a84d519a9222544469183101a018c35480c91aa206840ce83df04d214fc0e884a70956133c66e90e11e02086c5e68f8e9ab3352444a888d0f8e22ec8c1918700c61aa406482c91ab2188c1328267221609a414087090db21af46b2c4dd095612926accd511ab1357e6af83d5a30620341ea4d59a30620341ef853f05921f1c45d920300c535466a48895111a1f1c4499183230e018c06483f9080a354c6c4837f03d6133c10a8f011ca2393c6978bcd21c2086c8be4d499a923592697c1bf0386073c6974d499a9245dc0648e351c6e018c35481eb03de07c4164819d03420af41338d2f0e1a436a6a4c0c91c6a38dc10a9183230e35240f681f103f606740d08ef9057a2f347bf821b21b635440e14d49842a460c8c380c91c6a38dc03186a906d20b246a48267000e09cc8098d5121b6086c7bf804500123be26a8c1bf1a5f073467c4d2b86fe12ac35f4cf98366485236ac6a922d2129c26e84ab0daa18641ba4cd38ae245a236bc6a90eda1b5c36a828109ba099c3a39168996f1aa43a54c5186d24bb23e4c36924f91ec617f824306c1018e3d880630192460c8c381eb03e231443e490d498a303240319183230e357c0f548c780223f523d8c0630f62032462888c692b30bfc6f290c707d60704121895898a3460c8c381eb187f07c408c4c0b9bfa3804867860d03a60fac0ce819f0382090c17f8959856a35ea463c65b196e460c8c381eb03e203240ce81d1019121a60f581f10f9325640ce46bb8e121aea386c9590e191ec64ac80c90e1b49ec0ce43ad8bd617d40c68191086201da172c4b51fb506ce35582771ab1018e064821500c60fac0d990d504363dd4172870c870f14dc08242e5819206cc031821507d6435410d83868563093c34a4219a30617e4406884509bd06ce064821500c60fac17281b309ce0eb43d88219042e1ecc15885f923be2f4471546db83ca067a158c61701921ec427381930e5217e43e3884522da22ec1c6843f1a5606a436d86d905621de495688ee8f67139c8db47b189ce0fac7a387b1239a431a3d8c4e707d61ec443490648f630d8c93e43ad843611046be91af07f235dc86341b3842a433c10d87b123060eb440681b28f630d8c3d8927d1ec11ec6829907a87d718341f5462384f635222a2d05d0a8300447d4406385ca08540318541224644048d784390882188c7ba454185ca018c89191830bf2203442284df070f3dd45e6827d9de20024806415383e207b2031c063230617e40a9880d108a477c0d984e717a242246cd906e836741ec66990e882a7018c10a865b0bf221143e481b304fa32dc10d83ad07160e3421c85410096116c0528153070e40d41d4904c8a833dfc1d48f50875b17e43e490e91ec246bc025843908b6029481e8153070d09f62fc91df108a460c40680c918a2396c5d9853f0a8a150413e43ab9ea2004478d41b39c72018e10a865b0e5206cc65b821b00c646a48c185f90f8e203444e884523be37d445d907b21123604273838b07560eb461f84390f6610fc8d58bb31d4e15040fd90290c3219a2031c65b036632dc1b191830bf221148ef80631816477c3e48f61188240f47fa8495050e231a031c89d101a461c3d884e700c6449a669c54f2369320e0088f1090d3340c5e883f910d20dec8c68cd2981738bc1c5438789d60e1a385c4e707150b9610a80c905ca182c1f5870b1c4a38a486a821b1eea1c3411b881b077a113422a91a28e171c2c172485b88fa0e72385c70b0c16460c2fc880d23be3774605885b07b9302e5e883ff1bd641ba42dc4391bc51c2e30583651036475c1de84dd10b6302c1be43eb83a606fa172c21507d60b9486a821b1eea1c2c386d101235e10e4311c00d0c451c2e1f582e521aa086c7ba9183101a461c10a921307ba10e46d685fb0bfa3734311d1ab1de10b961f58e2722a6388c10a80c90c2606fc0e181c5039a073c31183ff05ca4402311c613042a070c14081bf038a1f1c45d889323062274406872917660f7463c85a108720e741d083a309ba189469786db0e1a07e418c83fba4721de2172c895111a1f1c4499183230e38a47138e231c4a0fe420183fb1b12354c1bf837b22b607b429984d307460ee418585f70c4a188c2ce870d0e1608d441b82e5052e495a1f5c365042a196c1f58cb70436320c2fd85fd19f248ac91f8d512306461c4068bb307ba37342a792209aa3354479b523f880a0ffc7a891951da548ae8d49213245535260d0826503e23522915d1830bf2461c4068df507ba3734910c43924410fae06483eb18a133e62fe85fb04360d949038cf8a417) (q (ReplayFast.packedGroup 6 0x19f40f8921924fa2422066c0df006200bc3ea8027037e04740e880cc823b1ca470987f91a3a0474018802f0faa009c1d08031004e00bc311829d25ee17bc2f08c510a1d1fe6018802f0faa009c1d088dd07391f5648680df1bce384c6108d1d0faa302c61f47d58f32037c4868c211a3a1f5433e81f11b82384c4378729006217a42f08359069620543fc853f0af615d41ef845b0976217c6b182a31caa204c1438c0d0e5e07b23fcc0df121a308468e87d500620084394836506a60d2c3fc927d05c51fe601880210e521e943fc8908921b384c43789330f3217e444f91b910262ecc48681ea926726148c4490d83e232ea457c0210f9121861b285f306ba03040238bbe8ff3481c018475ba3f6221a342cb7910210a168dc91df1b160f7206fc02f0506037c018862306ca181c32986451c2639646e0889f050a204c21c83bf073a0084133917b1a39037e0188365050600bc30386530c8a1e5c3ca80df09761bec26e86848e67153424c46859c263964714854d1569037e140803106ca0a0c01786070ca6191406f83590696384c71b8e591caa16147288709050a472421c88bf0db213741d08025004e0a8a2c2d1bd10d90a162fc91b9113e204c3cc8da707c20fe44c281530cf90a0e3cc86010cea0a0c8e98e1285073324018865b005e1e5c3ca878b0bd217841ec87330502188c6e086a70d561a8472a8e591ca20a0c32686ad0aea38a42a682850b0a024c0148beb196a08d43ad8709167e22d4342458585061b3c18a87990f2e1e2c5f38cb3195a069411a875b167e22d42c2868508e623c2399c6a707b21e643008675006200bc2f985e90bc2218422e8733004e1fe2399c7990c0219d433b88610e6634742f983d90bc2117472a803106b20d2c457802502fe0a8c48692730106020461b490d92a225740438932915f1e6430086750be60f642f0845d006200bc2f487f9873a1fe41df84328ff31e64300867704121fe46d2486187b222bc21c87990c02218433a47f980620efc3fc48f18f8e224c31248dd8c4606fc01b85e10696027c051804b01d605ea457c031004200bc1ce87990c0219d41df87d58be617a48d3843280631e5c3cc802f006218ec44e88af113a00c470087d51b82237468e85f30bc2115c8d348dd96522372457c3d1115d2376610822a915f1e5c3cc802f0c7a079406647d598e600c20a7c7970f3200bc0f2863c807307c40f54031913a384c71b8c3906c617cc2f0889d08ae00bc018800100723474594814f25da1f5445d8c2116411f5667b889d165217cc2f084570faa39645178c2103a225c23eac6510f320d741a986530cee08341d788dc829f1e6408e80510ca622ba01cc031000238dc7008c390be6178444e84570f2e1e2c2f4835300fe2f340258cf7029e36144788c03006e00e45e188dd0f362c9472c890d121215ec3ea8a57189a313c4ea8969087e10ec2c781310a521db2601c02f0f321e5c2f485e1117637043cd8b25121a24242bd8c03189532ee1fc867c91e3227401788f11b8222ec0e88bc291e31e643cb85e90bc21e6c592890d121215ec6258c4d0c3230ba018ccbb002a00c2368d2a911e100c671b85f30bc2227422b8d1d1652006461086d100622c8265dccbb1871343e0e888ba99f31cb48bf496f8f32194c4b74ce58ca6497265bce0d1be20ea46eb4c798bd210cc33a4c659c0e37b41d48e3e987f469c0664c399bce00446a64c0b8f320fe4200867d041233da066c7990be617a41ae835301992ea61ae835906a60d2c6778ce5075233824acc655009210841f948bb803206fa44ecba90caa1e648e88674910719541f9481b85761c923b6c189111622243d487d101620ce4080470d8002030412880408daf16442bd46d5809a001a334c3030421188e01381c2873314cc295839889c7343468785f689bf1aa42b884a687ab182c271437d853a06ea173c5c108ad08de8fd924e83f313ac24a406383f20b9c305860d0bf6032403186a92306461c4068dcd06fa0ebc11b862307be14fc61f8e3a86fb17e4422836918160df476342e785ce03240fc9183230e30fc0f6437d800e30e40228f4685cf0b2406481f900c608dc8c187c7101a227445d82e7075e188c1ef853f03ca06740f886690cfe036c31e87070dad0b9e1738237059203240fc806318160df41ff91af088200340f2819d03e20f5426f8f4685cf03240fc865b05cd188e1b4923e89bf1aa41b48007008a33d467b8ec704ca09cc13381d307d6359c67c42e783ca0f1c271819d073a093c17343af84361c3211bc0c903f2185c031865b07b208dc8c1880d09be0eba2aac0850161137e5ce83f907be14fc354836907b2001c25384cd06ee137c5e6843503ca02ec01f44df820e0f64028806703ca00fa1d7c5f9108a460c406848d0e520ebc2aa907b1d4e137c5e68f368aab1f246288554875f2274406918703f610141ee83af07bd15567368c391dbd150e0fd91c4875f16840f5866b0cd2160411a84690aaa1a24954888286fb379c86381d3033a25640cf423786d208dc40d83bd0b760df41bd84cd08f210d45e6845c83f307e436580c900c60ebc8c191870bf61aa440686d503da07c40d082690c460f7c29f854322d232dc16e90a28c47225444687c71126460c8c383ff1aa6198c31186bb22151b560fc80630bf60b242a1c6a90d96) (ReplayFast.packedGroup 6 0x454705411781ca08ec1d18617005e17cc2f0811707f2198c1bd82830886127c24e8dd70812472467491d900360e7c1ce84dd022a382c3548607233a117224fccb7093b0ffc6f344438f2a180c30289dc850738741ff8dec847719247094117a34a045a0b5c01b0739045e0728e1d0c320e8c01885f30bd2045c218924b095605ac70b92f123922374705416b895600bc3cb87950e121acc70d86a30dfa1bec26e816b1c16476c249416b8f321e5424d844301b5045e0728e1d0c320e8c30b802f0f321e5c63b91c906f6476465b8dd700360e7c26e81151c161aa425d849b0d86257470d41158f2e124c14184ab23d2385a072c3a300621e643cb85f30bd21784394823b01260ec432380e50e5e1cb43ae875f0eae045408b816b086231dc2ba849d234a4bbc70b449d8f3217cc2f480310862178463b8575012600bc3cb8795093a20ec37d8c750d9a469470d416ba496127c0b591c923b212ac1b592f10afe137424991a51c1515fe049802f0f321e5c3ca8ca30d9a04f424b8a66893f1ca42f485e10aea4bc40b5d1a51c2d045e04980310f321e5c2f985e90bc232b46298c7b0af6046c09084350862041c5478b1300a63314925831b0b62050c41d87e1251e329496289ef01aa05aa08ac3b101ca1d5c11d83a30f321e5c1fc8663022a2e841bd803106ba0d4c10791bd12150456072823b01261cb439485e90bc20d4c1a58115020e15ec1718bf8822b0e8c11d83f901ca0ec41bd8647012604542d68117012633e46eb41178762185c1d1823b07f203941bd8093022a1dbc91987570f2e17bc2f483ff196e385c25d869b174504561d883a307f203941bd82a9055a1494236875d0f16221c08a9205022d0ab666083ff19850aa63988d78822f17a439485e1074608ec1d8809301ca1cb43ae875f022e15d43ab8617005e1e5c15483ff196e385c34f86c3003620ec1cf42a98bd217842ba8093005e1e643cb87951bae37a4202869f0d86050c41d86fb15021b34919411787f21e64543837b028610242028dd6822b0ec4072875d0a4a1e2c2368835258a223c1fc87570476024c396872907461e642f785e90bc20aa408b857517f20dec08a923316161dc4366816b19460344287411781ca0ec41fc823b01261cb41d187990bde17841ac834b06d20ab408b811502362c2c18d816b06f6034491986cf0d9a308c65182a3101e144a156c3f9076203943ab823b01261cb4397872907461e643cb8bf906f648cc3668c49093e20ec3618c4506da37a2154c8cb0e5200c401785e90bc21b2c38a82a9055a15fc2ba83690e0515fe3cc8bf91846110e12c8c0081cb0ec4323823b01261ca41d187990f2e1e2c2f485e1197214942218575195e26142d18bff112a315408388a30cca199c1fc846d0afe0dec07286cb120e2a4408a886516292c7635386fa920f06141798061163921963c581830636499a072c7990bd21ca42f08575195e15fc5ff81070126168c3cb8cb90f1617bc91987710d9e1b346138ca70a1e034407280eb13e22c540c3816b035e1762221c7970f3208ec65c890707460ec4323802f08862194303869f112a228c33283f906f648cc384890b9c2e0ffc6f448658c021e6411d8907005e181c39480310cb111ce00a87c888871e644838b68876300c4720423b847600c41d88e4087fb0e8c01883a916f10ec630c865f0eae19741d8872d1ca21ca401887970be617a42f0835d06a646f41078b9b171e10c49788574876300c43cb879506ba0d4c5d2820f237a394211dce130c321ca41d180310f2e17cc2f485e1164a08ec3308c7f0862492c1d885751966153471443b1895617cc2f480310f2e31fc218864d25e2225444686b91ca108ee3cb86191216384c32683a3006200bc3ca8b3d16d608ec72384bb0d4a37e430386fb075213746f0837b233a0fe46be8d1884770e8c30c8e1316d6014c59e8b2504761e5c3ca8cbf0c9a11cc01885f30bd21dbc8e48687114222cc1d88c7f0862492c97884ab0d72390a1d8c8650062331c3c584430d72390c9788de107620ff44474b6b80621e5c2f985e9086a33cc5b58c7e96f30dec6f04b2580622c947204b6b86f610046f04b698e5200c401787038d4a1c0a59ec72900621e5c2f485e11c4215d42a68cb2964b1934592866ba3e219aa592c3f907fe2c861bd8de6945f223444a49719b8a1e6c72e496f805e3672499c7970f3200bc6dd48dda3b2125a44ec1ad044920ee2f485e1093615d23fcc83b06e9128632884a080631fe472c889d00620854328896e913b22744b887f911ba3872486c28104d2098a46ec89d1bae194c46e890d126525c644e87f91c3a0d8c3298965805e4752250c4a107b925763848e1688172574205898516d525763cc879712ba26143968c5518b2186c59e495d97f2257430d8b690e5e2cea4aec79719661cbc62649338026365a486c79916f9237644e87990be631e2437c9850f2a30cc3968c308ff32274709864f0bf2227c8dc88130c9e00c410a879903d607bc0f8898512ca19f23eac3a9118503360aa808a8063033432a8030850712d424940df80360e7a018c28300620d940178606819b0334141803106ca00bc90f8e58819b17cc2f080cd08ba037c018811d80420d948ca40df806217cc2f080cd08ba008421c80df1bce384c39483650f3217a467b84330802)))) (q (q (ReplayFast.packedGroup 6 0x18ea115c2851c2617cc2f084590a4a1cc40d1835d0696088c018879908da08ac5e78bd31bf2197c381473196523472142c52518e61e5c3cc802f0c7a07943cc802f0f2e18ec6c783d117bd069e5528b530106250208bc01b034e007400c80a9005e1e643cb8e370c7a18ec0e283a3022e38020d3c019050a07c47098651005e1e643cb846d03d6202c8b685250c7a07140d34703894219745e74525815238da142c703050a00bc3cc8797003602a495185248e07006c0ce80a903ca38da367c81303d9045e6e08d630d9e09b41408287022e3952367c4dd0d9e2e9a0d3c1a71b810a1600a801b0be6178422c80a90002384c0188d1d1c8238dc59487a7126e0a1403c4039842a00e2367c02f0f2e1e5458e46c9989e042454546678eae234c3a04665a5da0b8a330c50309510d661ae835906a60d2c330840519c20ffc330c0311bc210046794625853a03ba311c54f092d180e92088888aff1e643cb8de71ca238dc25a87571936327c30d8b5e8a4b00c44258e328a1f024c32e802889c713ac55a44bb809e15bc1fa408b82aa07bc456808a893f2b8c56580d713410ff63968aec8727012400343858092106c1f9436d841e01d2142c3f9047719246d3413d9caa12ec71441158882230a054c1150152384c01885f30bd204f421a8e0106ba0d4c01882110c921e5c3c58cf712e633246d381fb102a10ec21f8b91050a2e3a09ec13d1c2602a404b823a850b1d5c3b087090e1e323c3b9423b9c0208ec22083fc847719244614115822a394209ece130152045404b8e510be617a401884310bde185c1eb849d00621e643cb835d06a6317c6318c6106da1acc30d8b8704762ff2054c1151c26025c0188e430ca200bc3cb8795027a137405486ad0df6391c38484a50f8e472425588931142189435e81c504d2067c1c940a9806202a463e413d806219448d88df8822b384c01881151bf20a149788385093e00c401787970f2a137409e8c7c893f00c49788e210f2e35dc1fc83771a021b0c2a6869d1c950e1608a828525e2384c328924b095600c471080a90bf231f462b4285806204546f080111a8d045604b861700621e642f985ef0bd2045414292f108620f5c1b686610cc631b21b6c79918be197c63142858152384c08a86a10f2e1b0c25581f70c9246f46c98da91b320a0e2738d86822b1a8408a92f1187104563cb86c30956384c32480971c52460c2fc9187107a477c0f682c9022a379c1ff8374822b1e5c36184ab006200bc3ca83630c0e196408a849684774adc5a040e58d9a0e1204bc5f3012e178422b80e50746185c01885e91c024b547208e131bce19241bd83f9086a08ec72a8da700c62ca400a8d1c847700c47208649005e1e5c3ca835d06961a8c37d86fd09ba35f468e8015234e02d411281ad007d03960728e58812f0e8c0728097047600c47258e1d0c92355c1b6423b8062392c1fc837b0505045e01787970f2a4bd204bc4e31c52384c1d8823b012e0e8c0178117004e0e7421c839f09ba17e48d782851bcd045e1ae834b044a045c24f8da7235e0fe459044e3876208ec1d884e31c26006c03144e38976395224fc02f08720e74010802708db308468e41178f321e5c5f98bed0cba197c1b684390941045629f80da812f03940188795022a14fc04b81171c9636f45c980da822f11b404b8117022a03941d1823b09c63874017801b093e355c1ce44e38a7e1e5406d84e30a1e12ec170879b1ade153c6db450f8a1e1e6c6e491bd0e1225c2287c02f0be617bc2f0852506da006c22e839f0f92143a292c365005e17cc2f08025073a310422e44e3972636ca24fc3f90fe60a0a236c117074600bc0b58619012e185c1ae835903ce187c3cc83530062083c58d8443022e0e8c2f985e90bc211740108e4114be2d3421880b50d91025e04b83a3022e0d94013802f073a17cc2f0803d08da02d422e446d86ba17cc060808f000d07ce3658776812f0e8c08b8365004e00bc1ce81f30c46025c0034443a52607dc0fd8cd883e70e8c08b8027005e12fc1cf40978be6178404b845c822f38040f98795022a14fc08b86a30e9600bc3cb86fb09ba19141d183a91c262c8401885f30bd20fe421a84311afa0ff668e82ad802a2f320f9c1170c2e03941d18031005e1e5c3ca85f30bd2392c70e8c651c0e08ec1b1924b09560dec1fc843503e61a9430386fb09ba35f48ce8d2283e7381c71891c91b4e47641c18494822f186404980e50746185c01881171c96319472f823b24961c2436684ab239239748ec92f1092a38c208bc6ab022a14fc3ca80310e96191472a8709022e37e47018df1237a032208bce550c8a0ea430c80930d9a17cc2f08457022a14fc3ca80db05920e8c30b85ef0bd2227c3e38813231a045c1fe81f311a207b40f7837b03f6085427191a7175107ce1d1837b196d045e01885f30bd210d470988d103de08548d38d1c822b00c408a8e0f0746194408b85f923720f8421c836c822f00c46fc91c107f9045630c80930a4a03941d187990f1617cc2f785e90bc20d741ac8353069608ec08b91c9112a17e48ec88a32372199433383f908da0dec156828303e607ec08a83ff080633841f084390b5a17645a7836d1ba6216405984e3016a260a1b6c02f02d5045630b83a307f20dec3cc8caf005e32dc6eb836d1936006c1cf84dd0936) (ReplayFast.packedGroup 6 0x1b1a429c36710a615bc30084a89653099415a8266964b106c1f84b218cae1d2a3afc31d03421d7c0cf466588f21aa420586a922d219942534b1d8992492a58dc4b7092d2c4e16e829b04cd2bb6304920c95632dd41bd4aad8316063c4d280d715f52a3e0c8818b23f928b65168df294cf06440c5802108a2027252fc3a3007928b62b78d74905f062c0c7882e8cd71d5c33549fd976619448dd49ef8fa220c24eec2f70ecd263e2f885e30c22184c28949878322063c0e28042930b1aac16b874c92e70af415a81c0814708240d040a1814200040514971809605bc230896f824a16540a8416b878e05aa4b2c03b00821224403495d856a067a4a6c041007614b424480309293090423b8688926f0d941b3847d08ad24ce159852901fe145697180b08a2314542ee85109217020418b816c92130acc38a4907908a472a46ec5c502fd236635688d904ce234e907832102fa13fc46948d98d5a0c9c3ae817d11a716e425448cb8aa2125a462c41b12c5230e0e181c104c6099c18f8245057a09e401748a38a6614ac1cf4207840e0804017420583fe08140174893865216f437b87889113013422883f290b7202442d86969107202434b848b007d1256274849490df09340ce486d88fe21962da845e90c31084104807887d7074400c860d07d6067c40f81c1064a0ad40144859865a17140be485183a60b040cf484b8b6e1d1c3c247738b661dca41dc75b0ecd20e62cd8150906b16640a8481583c6067a407c52b0a251b3e01386ce9013121c34b47f983a21f860ce82ff033d142628480f48f87074c0ce47b7804e0e823d8c47908b91e9e37e87050a5e1c9a3d2c5c10f0d1e6e17e80748f3317043c44797858603ba3cac01903b206ea3c5c56d22d11dce29683528ee3164c219476f85fa046c934475f856e1ce23aec32701d616fc0bf473984960bec017473783a6183432047318322063c00c87308c4b062c0c786248e63074401d47138d5a1292381c47d04921a5a367c61307391ad62fd867b0cee120c34b41798b7e05e2332c52b0cc716ec01845f78ada0fd22f9c6ab04c917be35582628bd30c0c93445e18a5e1c922c2c2ff05f609922bfc5050d4a1292162c2c51071050e2c791fb240a1da416881428a4b1064441450f8a7a0412261c4c30c0e18a434b44c38cde1a52237c42d06f5102e2c98597094d00a601487b085a700a416944098052468a1b0c0291a3d0d7601484c285b300a416c435380521f0a142c02908dd07b601486b483d300a492440938052214201bc02924c500c601485f6805f0d84014c0370052195c1b389648053024c350802f0052396401881e91c8100be04986a703da396401887b70126180401b802f0f321e5c72a83530d42394414287090a7e154471b8d850c76013c1d183f7087203949238e0086a7024c1a986a11ca10d4e0188e4103da39643db8757112a22348f086b8850b1b3455a41ed81261ab471441e98eae39420d8c6c9161d02ae0858a5c812700c47208e5901261d5c2c28e508127024c01b8367005e181c72c864700620d741a981b1041e465c2928037170602ac0278e590c8e07a41f8853f0e821b3c46c41e9972200dc02783670bd20d4c00381e9129a49b467b805702a228b20f4c5f30bc20244430845e8363024c72c8647238e00dc01881b107f219ac4c3841b187106c68de8e51006206c467b8987172207b420488091bce22341bf81a1095609a435f41b1806e0d9c024807916720672049c03706ce00bc3038e5900621e643cb85ef0bd20d741a982c91212099404981b1041e08440cc91bd0c7a38dc205856f1c52136444d857e83630b2401b8367005e181c4848267009e39644c28285232e07a40ce800703621cdc5f483e70e710a1601480371cb217bc2f4894f0ade38a443691bd1ca213646a684b9172d024e4c2803700621e541ae83530eae1cbc7288093050a46f4287452587f219aa287c20f0cbe0f9c5cf43b188362e7209ec45107ed025e25c91dc806f384c1d8809707fe0fe401b87f31bcd045e2d8831b24c9025e04b8037027a143c26e8117005e0e8421c8e1304760ec2287c5f30bd200c42878431086a045c7098e291a0633146c2450f806e1fcc61c4097812e3962275ca0901a6265224ec9fd01aa263a236ca6915ea042461a40638c92018a09ec48d0279110e4fc8ab1021a2ab209ece130762192401b811700c604f21acc0b500790d2e2758d8685531ea43f242858a1e205204bc0371266025a054c3ff0ff1025e0548285012e1ca401b82a906b20d2c1df886e86b300c42f985e9086a1fcc01b42a9850a384c01885f30bd20d741a9843105520d6410888150e5a261c5c842a98be617a40188431050a14fc4c28e130aa61534394811706961e942218c51055235fa221c0311c420ffc6ed434b806e0d9408b835306961992142ce130c9a46947098285093a0ec2142c03724262314709422ba316461c0f686630e8102a605484390e26045c4b78036815300c47198e130c9a045c05483dd07c22edc202854d19de314470f40a9901a384c3269182806f02a401b8e36829f0b440f740378456053c1a9835d0062083c0548e13005e1e643cb85f30bd201fc14285250c7600dc1e88431151a0d642218b7312922e3411a84770d120e940584285850a068c39b4037805e1e643cb863d006e)) (q (ReplayFast.packedGroup 6 0x62c57280e50be20d5c0c0835106b60d04927883101f2174c8fd8801185e1d9c59d83090e4e1b2430b86330b1e13b40e58c4b032611dc32f80b31702014c1094767815a1f4c3c2828b01ca1d9a3e9c18b15ca063418d8313076629846034785831a02b452b818b15ca0bdc3644767831e27540c68a57032225a40c58ae50be206041a0924f23f6174c61783090589174e96c80f90a4e1d82184c6af0d92163c3b3428b832225a411e824116762e9c62540ad81ca06440c58181031a1b34145810905d624ec05685c90ba61734291851d0a4e14a45808b0515de2c34184861907661c5438c8b3f047a0904553878516151c662f8818b055e0aac5538ac90d820b1238ac5f106ae062c47a88e70eee1b2c39186af119918662f183490dca1e22184c18b031a0c241878ad3061729841d940ad83160a2c084819112760bac3668357030206341a8830b154e08f4157861907661bdc585879308ee14841848ad314c22c3430d871525ca02cc06287bd159249044008719015a1abc40b4715855e08f40c5818d06a20d6c02980550262110c08082130fa6064c40180ac8a430abc11e83410a4203e438a46198d9a0abc0c8818b021224ec11e82eb030217d41ad878d061e14841a0813101f202cc23b89088617062c1458109032224ec36680e50302063430c830b06620a9c1598ad3161a2e9c585847714c20ecc4a486cb0dda2c142d4877711e61cac4474949831604240c8893b05d617c41ab87251b3e1cac58786170d5e1d9c47192a9129129862f18349105b1b9c3c4430b851604240c5882d06160c245608ad3035a27be1ad8349044920b614581090322062c49d85f506b620b412089098d2a2c2a416c28b021218640c8818b12760bac36680e50be2060459f88310682239c3e880f90ec22bbc4168b0d058a1abc39588cd8ece2c3a416c28b0212062c36681911276060430c82eb10621f441a080f90ec22bbc3c28b0b167e239c14582eb021203940c5818d06a20d6c3958b0f09da1d9c359865f15924adc22147858bea0d6c31b86988ec311d438bc1010e2b04c4059461983161e4c3c88b0b174e2c32145c18d05162a2a290c23d13de040226ac05301650a2e0c5818d14160c340c889270d9a17d4176828b15120acc29484d50c32185c29080db0a520acc3c785e303020d2459f88cd0e291866159852909aa036c3c7818d0322249c2f181810bea0d6c1a48699150e090459f8341119a03e496c86190e2b1c5438b461991ce06341ad85f50d322a1c06d80e5031617ac30c8a610ec21d943b487090d62162c7228a7908da1a8c1bb92250ea51d860c6835b0bea1a6454388cd0322249c23b852905661e3c0c58a0b03021d842ec815d02b20e9c00480fc8ec314a42f183490ec2242438ac6cb0f1113563c7818d0322249c0c58a0b01ca178c0c085f506b60d2472484d50f0a0ecc2d887150c2e1a64543824107f51c560c5818d141616c43c78191124e060437b8a87048211dc59f8837119a1d8438c46f78bea0d6c34a44d58f1e06340c88927030217d436584d50c2e1c5c4668b3f0a4308e41208a2b05622a1a26ac6cb01ca39243c7818d0322249c2f8818b030217d42f5835b0d3238f454382410c32197459f8a6108da23d446687750e2a14841d986af14f20ddc26a851b8d4e099c37b851a85170bb43c7818b031a282c1868191124e1b3407285f106ae06042fa835b0516036c1d9882d0d321c943938a870d961abc120877511da23d48fd8b3f0ece0aac2c38a43179f1b0453c482d81ca06340c58a0b0322063c4168bcf0c7200ea5e7c191031e00f2416c015002e34840aa8d688517178c1a4878905da1e3c0c5818d14160c340c889270d9a06042fa835b0d961b9c52580d3054e1a545438241105a208414540e58bc60d24394878701c92f0e0c8818b126a09045734bb783160634574810b14b502ae0c5818d015526460c5818d031e264408589a097530e9c09880fc929f2a240848b0c8e5704242c78b0e8d9b062c0c6818f135604244cb46038f220acc29486030e2d03960c8818b031a17d41d98ba1173e25a407282390482253c1588c4a81cb063452b8c4f0b1e0bdc0c58ae50b620c6c0c789d5032225a43c681810bea0d6c5d48341167e23d446692090d962edc62586990c2e03946268633185e11d4293883681cb063452b8c4f0b1e1cac0c58ae50b62063c4ea819112d21e340c086cd0a52311c447871908ea11ac3ab8c2f01ca30f41c78df6976f060459f88b5031e27540c889690be20d5c23b8949106e185c294872518992ea60c58ae50b620c6c0c789d5032225a43c685f106ae060415782a705660aac59d8c07189a2fec5d38c4b08ee2ea439284d30d961bb46219209188e14646474ba98c2e18e43448c2f1166149c4474ba78bea0d6c31a8698974b02c43d488329747034c15391eb02d92e860c5818d0e761cbc0d84b9f8316063439680ab81562baa5cdc2b505452e5e27388de86db0d6c1a8818d03220db25c9c59319d92e462ca92688bd316542f44b8f85aa09925c6c5ff10912e1e2d9850c97070ea48d845218a421ac438a40eb81d616fc0bd4b7d80e620e2269c2c10d821c9a268c4d109a600c25bcc41907e92dd61cf847b07412dae1fa847907ed2da63298cec969b07ec20289fc968311f434b40df877e037a59ec27b0d42) (q (ReplayFast.packedGroup 6 0x1036357819112d205145c08239026e312c3c78817031e275407285f106ae060439387d3110a18cc59d8c2f055e174c1a041678d5e06444b48145170208e409b8c4b0be20d5c61a81670d921c9c4428633130e2cea0b3c19112d211c40a28b8100aa08e435785f106ae0d442f586b30d622fec621827f09b6064c1b5923a828b1abc0c889690be20d5c1a881b1028a08f41208b3b1896221436486b3254a2fea0a2c1b10b1e06444b4818b15ca02b432d85e30bea04dc6258673186a11c402b81450f52218c057840d00fe020c4184145832225a405681b1026e312c3398c35102e063c4ea89030be217d42f5835b0fca05140638c4309b613641bd86ad098504de2c7878f102e06444b4818f13aa062c57280e5015a196c2f88357030206340b384770d921c9c3e98617177a22cc45a92a901f22cfc09b82a716761adc1628a61185e0ecc29385b1111520c61ec845d1879205e17b8c4e900b1dac238875a8de3090423b86f0900711dc4678bbc8e2f03943c280ad16d21abc32d818b031a0ff41d9818b031a27fc18d85a5032224842f88357031e02ac5cf85810ec6236c471923725521ddc36587250c2e2ef438b8a588f0b02b45b486af01ca196c2f883570322062c0c6818f021a043c48d83fd07661cec2d1830f14220bb43b288db11c648dc95487770d961c9430b8bbd0e2e28323b3c18b031a2a1c0848b0a8ec31bcc39a4137855e02cc09b8b3e8e6b17c41ab87250322063c38bc6350def18cc02146f38bea0d6c38d86968d9303943648c4c836303940c5818d03611b260c5818d129d1ade072818b031a301c565810b14891a6644a888d0d7d19fe02483f48cd710b43f9465f815a197632987528c37184430346038d4a140425445a18bea0d6c1a486970c1a08922a4c2410d0d151e12084772529135632a804908420fd21fec5e306921e1a1f2c5f50bd60d9c1b18430874f06340c881610be217d40c78a67002a0d6401d81e507ad0aa615480b282bf06440c6815e86131c6c31d42f19ad6003c694428b8a9a4692109c6470cd5057e0248074826704cc39a872f162104ce1fe8ae481cb062c0c681291b0502b60c5818d0252360c072815f031a02b4099810f031604342f58a1105da1604109819112361bdc506847704821e4c07285e3030217d41a487890f0e0a2c3518753110e222c32b91fb0f521da432e8a0309aa10d2145c18d0316063c4c5851d0a52282430c8a0e842702b4099810f031a062c08688f70bc60d242cf85a30a92151c2d08a0907660a2c50241338322062c2fa835b026624d410984770d2a2b9a109c5f506b61a54056899104262edc29481810316063409989ff0b060bc418483b30b460f92184c0ad1322084c5db852905660bc40c5818d026627fc2c18191126a06042fa835b0612176434a83a687cb17641598191126a0e9e5e18333a5422d3c38b4309815a062c099859f0a92151c2d08ae315be062c47d85e306920a2e3c487870de61bbc14586570c0d0a2e2f185f508ae1404704421385e2062c09980ad031a0c2414582130b3e168c571861907650bc60c581330f1e2baa145c18b026606344ff80ad132217c41ab85230a3a149c5708ae315b618641d9828b17860ccc1d3872509a61bb45638acb01560bc406282ab062a22da1d3c28b1786062c5738309032224d430b80b301f222cc34443338316064449a818d13fe17d42f5805300ae0f9456e428b8bea0d6c14543098316064449a85f506b611dc23a8ae715b60a2e3198698842702b40c5818d026627fc2c18191126a26440c085f506b6223c44385d911ca20149028b4f2542084c5738699174e18cc54e8adb047a0abc3b04213815a062c0c6813313fe160c0c88935132203942f883570bea17ac33f824105161abc39387230156185c30484ed0cba197c56e844306122b841098ac70556342c3b0805307ca2b6a109c18b032224d426a83510bea17ac1ad8213086e06641bb863e8613062c0c689ff06a20d6c06386b711222b1c02982130326066454e82af03950a2e0c5818d13fe27745754133826603940afc0db1cad04ce0c680ad021617d41ad81330d2a2962099c0ad0216178c0c683490f121b2c0af8bb70266160452e4133815a264429482b303220634085892108ee09043c981330b4a06041a8835b0c0620dc30d8a1701560ba417892b71481057e0c6810b1322062c0c78a610c32291407980d31ac104ce0c8818d015a042c490899103160ccc18d815b02ae0c4c1d98a450dee298452c8bb708ee24ca056c0ad0bea0d6c184818f015a27541458c4d0a520acc3b3818d14ae06444b4818b15ca0604120847702be04d4099813725c9057e0c789d5032225a40c58ae50273056c0ab8932826b057c23b8241106e0d0409a813901f24b641d3815501f9057e120815e82cf090429482b305ee059c0afc15f02ba05641a080f925b22ea20b3c2f70b1e11dc1208529056620dc2ec815b02ae2d3c1d3813102cd0a2e3b380ad031e27540c68a57032225a40c58ae501ca17c41ab81810f0a0a2c15782a705562cec6038bfb174e298462583b308ee16c44018723058a1b243658c2f0b1e149c08b4803831e27540c68a5703162b940c086af0d82310c36485890a4620ea3b3c0ad0bea0d6c3c983098d2a312a145c0ad0fa61e14145818f13aa063452b819112d2) (ReplayFast.packedGroup 6 0x4ce3c6818b03020d6c1a48b3f0632227455c40c58212039407d810b03160434574818f1342160c056865b031a2a7409986af16d20ff41d980ab173e0bdc3b588e10fa21efc57086c1158e03146aa413381ca042407d810d031e062c0858191126a08f457488fb015a196c2f88357031a1c8c3938609026e04e4059805500ae110c56e86710c0e02ac36e86e10dbe1a8c099849f01e635a209cc18b032224d41ab85f10e4e04dc30b818f134208f42f587bd01f21f4442688b30f7e1a2c5708ae70c662b6c2938900826f11dc23a8ae70c662b6a07dc10901ca02b432d85f106ae06440c681390e2e1c9c09b81591322248407d815b08ee11d452c863314a5056e0c8818d1242285c11e81ad016103ee0c8818d1242285c11e82af031627fc1ab85f10e4e185c32d818106a205540ad81b114b21e4c5de86f1116622d496c929101f6072c0c9826b04fe29020d8c191031e1bda0d6c191031a248450b823d06ae17c43938617031e03e4459868b0dee29620acc3570be2042438b87270c2e03940c8818b031a063c08789f702b21bdc50641598316063c0c680e50212043c4c58191123608f415780ad0cb611dc5de88b3116a03e494880b30016072a09bc0e5021204e41ab85f10e2e1c9c30b80ad0cb604dc16281ad032206344c8892114b2056452941ad86ae17c408487170e4e185c07280ad0cb606440c5818d031e043c48d898b141a28040acc24108ee2ef429388b301f220ac059800d076d04e60c5818d176e043c5074137821217c41ab818d026e296c38b8884826f042407285f106ae062c0c6810f141e1e14442410981ca17c41ab8191031a042452b8927027208f41208a210ece04dc36488850c6a1bcc3924137815a042409c80e5031a295c0c8892704821d9c0d88239145619cc534858b08e219bc11e8a21046628e419c833f0316282c0c7899711f2196c1ab8181069214a409b80ff01a2034c06a8159149629fc44781ad11ca0a8c4538a4304b61be43034137821204e40d8818d0322249c11c8a2b015a039452b82410ece19cc534858b066e196c3e791fb026e1da20aec15502ba4b2c07f41678fa203fa0a2c6e30c0d04e609c818d0212295c072818b14160c340c88927028a171c09b816707660aac05887b9059a48dc0f942cd826e06340848a5703620bb43c7818b14160c340c78997015a196c2f8835703021eec07c91fb06821d9415986af0e461b22155c16701b6062c0c680e5028a04dc08481b10b0e29e42c5846d1416064449380ad0be2178c2fa85eb00fe05540418d6914e2117c22e8025105e106426b4167831a04242f1834902ce29c43cc87870d46197a0b3c18d021206c40a2818b0b8e295c176878f0272282c186818f132e0644493818101062e8c5258a610d920acc5d241458362051409bc7290bc60d240c5818d01ca06c4084813714ad05160c6810914ae0bb43c781390316282c186818f132e0394056865b0be20d5c0c0876911b623944739237167e0a9c15982ab14961b245218a61076616c43bb888f0d96148c5e78722827306340848a570316282c186818f132e064449380e5015a196c0c0835b0baa173c238847708d611b43b38a710ce606c417481390ed2239c59f82af056628843648635168104e607285e3031606341a48729026f1cbc09ac7870765042607281350272042416681368213062c072813502121e3c58741398322062c0728135021224ec05685e3031a0d2411c824108861d9c33781390f0e1e240a1c6a30ea504e60c8818b01ca04d4084893b04821d9c056818d0472110c3398af500ae1cac0d8866f04662b0447e86cd0cb60d5c1a880db026613b467d88e504121ebc2d08d0b0c0e2b24350827e826f062c072813502120bac3668181031a04dc2e485cd0a3a148c2948527160a2c043648aef0c321c641d98b3f17421c5209bc18b01ca04d408486cd015a196c0c68137054e0acc56986c914c20ecc0d8872b174213b447288db246e04e42d48b050dda1cd44a48766827306440c580e5026a042449d8181111e11dc3bb87670d961cd209bc1910316039409a810912760bac36681811066493c1a092a90ba604dc29080e5026a04240c58aa715de02b432d85f506b61a1c3b386370d2d04de0c8818b01ca04d4084893b05d602b432d818d08e211dc23687670ce606c42218055028504d60c789d502ce1b242948791026e205c0c8896903162b940728181028a312c1208477027204d20fec6a3243d05160c789d502ce1b242948137028a02b42fa835b03fa130e30b8696881b163c3b541fd8cb622e46274167826e051440b819112d2063c07280ad0cb617c41ab81810fa6059c66587270c2e1bc462588850ded059e07287d3026e051440b819112d2063c4ea818b15ca02b432d8181031a2da41fe83b30f1a1d846258241026a2cfc2e688e70ed6313a09bc145102e06444b4818f13aa062c57280e5015a196c0c0818d06760a9c15982ab0d6e1b245fd8a61076616c409b86c10362310c2c78523018e1dac3f188e500aa015c4478b8108da11dc3398c4a826f063c4ea82b30d920abc59d83390be20d5c4428c4b026e06c20a2cc4f081a1b243588c430d662fec0c789d50566059c0c88969028a2e0402a82390d5e205c07280ad0cb617c41ab83510bd609fc26d819306ee07f461785d31031)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x197e4b9827e8283153c0a08bb28cbb06340c880748c6b228435f462b8a56136a30cc7570c8e1a62269c65109a517de3ab87408bb3071c78b45d5864a06022e9c2a1250d173e2f685128b9b0c740174477882a11da2d2c3c10079168e1fb8b6b0cc50a5601182950f2e07022d0c5db0bba136a2cfc5e70bda136a2c5c0190381160e00c8c508b033d943848f5c85730ae4082454b894a12a42c884da8a9311642da85bb0661082e1058203005d151e2a783de8a530a7c1314521853a098a1e1c025078613e41cf450f801e3c6a276c5910b2e0fd2269c64b1ed5130e21c8bf507ed05761d4815c85db15b4176866507ed127e00d8750876f13a45c143758c920ffc2fc883d06ea0edc1c1890688ff153432691dc88ef107c01844718ee60fda236c64f0c963e32221c01302850ff625a84b71e390fae32883ae8457192c1154133804604ca09ac52302690f763c98802879b06242a341178306045a1dbc649235d0b4e30582d286c3011c1b040c98c9203221d9c2f70fc5043e23c810e815f090405743a5846a1a221a0c2b712b90ce63c787e6866f11dc2a443098c120c22199c65516f10cc635684a8861f0f3458e430d80922c92185c04910c10c0e3528b1285db195c2fb42eb8ca20f72174c01b0f550b362c784ec818b0c8c06240eb864e03aa162c30316f90ace29a84d285570094417426b809a299a119c6130f6d07f62e0893682d7182c0b541f3865a23720e5c73107d506c6163850e835b0c8c42541818d5a099a0b3c6ad04c9057625a870b09ce35ca0adc53f09ba12a20acc2c30209055e23f80c082870044785413786ca485a099c29d026625cc1314133853a098c13382f904fd043e23d837a815f11dc05783a50a910436277838a8217090c11141098412067207dc1a501fe0a3441087cc81cb17ec208837b08f60fca062c7470b6e1e1a056c5e3069204da055c5e3031606341a480ad01ca02ac1d987870f12194c0a140ab818a039408480ab021a062c0c7818d021e262c15985290322246c3c880ad0cb6060439d85a3061e28442c082ed0ed22394473888f167e11c423b82391406283433984428157042407281330216062c0c680ad01f62da41fe83b30b46160c35780c513220acc29487910cb617d41ad81570156130c45c41578316064449a818115ce2f0c0ac4135818e0404263923d0f9d04ce0c5818d01ca02b407d8b6907fa0ecc08489ff0b4a064449086af018a264415985290f22196c0c08133026a29640ab83370472289c3398a55100a02aa0abc18d030226440c88921031627fc2d2813514b20c6c0ae8b9f02b504d6120847702b904ce07281b1021103ee06280e50212264415985290f2206440c0818d02661694085892101f6296412084770362057207dc18d02120394099810b0b4a03144c885290f2202b42f1818b03020d240d88157142e03ec2ec888f169e23940e58a27035a29540b381350155072e0d8818d0cb60d5c1a880ab114e4a9452041ad83220634490823900b202ca0b3c1b10cb6063433982e90ed202aa07dc10901ca04cc085818d02ae285c0c8892108ea294c31b80fa82af02b40728109031a03144c882b30a521e442f1818b069202ac0ab81358e521cb409a4157821606340c88921030226442d281b1035a11c452a80ab0ce60ba411e865b02b61da40ab816711c106c62c080aa835b08f40aec15d0bb22d3c058415b83220634490865b0302173c2388a550ce60ba40558b3f11ce1da2099c0c501ca04244c882b3015a17c40c8818b031a17ac49a89ff02660ecc0e58b9f08e211dc56e8ae70ce6110c06d82f300aa33ec3f5842d09b62b82099c18b02662a740c88935018a042407280ad0bc60d240ad847108ee2b7457387890f0e19b40a1415b9322062c0c88935047a06344ff8583056614a43c8865b03020ccc47385d90a9606c209bc6090f1104ce0c588fb032224d407280ad031a17d41ad8133178608e4221867315ba11c40e581ad0d2d04ce084818b031a27fc2c18191126a03140728991056614a43c880ad0cb6060409983b30b4604dc56d815b173e072c238847708d62b745738adf0ce61c0c22180ab15720bcc3b48319046d072e0728109031606341d98b9f0b4627fc2c180c5132214a43c880ad0cb6060444788e5036313b4055415b8316064449a81810c2e18dc0d8413788ea04da099c109031606344ff858311f6064449a80c501ca264415985290f2202b432d81810266056c30b81ad0363200c57341ad8bc60d24315878903fa1e1a0adc18b031a27fc0c889350bea0d6c0ad869715cd056e0c0815988ee04de19985d88267062c08480ad0bc60d242cf8ae30f121e1c377865c81f717d41ad8696818b042407280ad0cb617c41ab8191031606040c6818f01f6042c2c1810d126a268457480c502660b14393888515b6185c09b8ae71786149c3c98bbd1166174c44782a70b460c2c35b4133818a042407280fb0216062c0868ae90bea0d6c0998bc3027318d434b41338d5e03ec0728109021a042c0c58ae901560bdc2c180ad0cb61dac47192a911b648dc0c68b6907fa0ecc5cf85a3018a064449a85f106ae04cc19887770d961c9430b8635026e1a2c57341338d5e03ec0728109021a042c0c580ab05ee160c056865b0ed6239c0c68b6907fa0ecc3c680c503022cfc09983150d6d) (ReplayFast.packedGroup 6 0x178c0c583510bea0d241b04b7d86ae0d441ad83491a8a33fc696864b10512de63988b2487cf17c42f1818b06a217d41a483e70cae2df2592cb7906a20d6c107842116492e062f885e303160d442fa85eb06921aac356857516fb02ac1b0c36105c52de62f585f506d60f64219843104122dae0098da08943346c22084a11677086c6df4b2580263652284c0250a112c7635382628dab005436a4b1386460b8a588c6a1235904be161812e961f165c26c4b0d839e09cc0cf4b0b83be21bc02147978d5a0c843cb4b058a62041257ac5b706612bbe1988a8b0a5616ec2894aeb8a26152a574c04d014909160e0824503852b9e3c487ff0b7a0cc2564c2bf14cd14c62988537094924de0118ac88da3066436346338c66202207ac17b02fa007407a4689802e03ba2f9c2d70be5175e2eb9075126e445a2ebc5cb224a154c83b45cb8a9e153483e43b586ce4ad219ec38307690cd62eb833d066a172c34486d10ef12b962fd86748d9b0c943664ae1890a10ca56fc24d04192b7618e82a294af122c52b4adb83be0672334c24b0cd12b4e180815095970c0441a45cd856a1732461c6a10bfe000c4614ac98a420a742fe81c0958f182c3034ac39e6a3da42a98f7a95832b04561854f0aa243f2561d1030aa643c2560d07320da15348354ab59a8213a48574aa78d5a12a43158a8a953b0a5c0dd4a8b8d5a129a525c4ed14950f8e2c983e30af52a26139829314cd2a1e13d819a94e3141447ac2a10b190a561478023052a29c447a4a7f83022e6c0b34a7985ca431486484b91f9d0b9653c82e51fa929e626084b721ad29c614882bf01dd29a60928797864e099a04fc09b0f2e027a533c6ad04c5298600f81ba94bb122c34b4a5b8d4e099a47ac5fd04c5209641288f494b31664934437d80460df240ec81d11e9295e12a80c08ebf1a8413d82630ebe099252ac69d0d8e1b0c29c82c10e4919be337819c94a717f42fd83f5094e12a42cb8a4b8a56168a338c591093619c2522c5910a5616cc0184a43a44e18fa3b9c77324952906243867494732dac93c83f68ee70dfc3b984a6945716d40184a2788360dea510c21b21a9285e158863e81330264096455f809e157a09ac58902690f760c483dc879b1e4c1e641178f1a045a169c02505a5283e3289144910b0d9c4424471803211c22d2c01b0b490bb632b82ec874f01241d343b38f1e0eca12ec64f04b9237632588dc91ef192c47b4767801a1d9a0a7c64f029d14a63528528874b11a41d24819809e206237bc04f0ded0f0e30583c2893f182c24f462580461892501c36700421b5247dc02711f528060088e7a93ff1944325911893ef17742bb49dd890e0ac22c5c60d03ba162a4eac4b7096a4012135c04d08a20084135406986ce01a24d0c4511585265e328911a9323192c80a48198cae206237bc6570ded1c1e30492228db31b641d187070c81261e0cf81a1039e08124b4c209103d2526241894892bb0e8c359494f8c822526129869486e321148ef86b306e21252401c55110051a6e30884708c8f1a6c38d86c28bef191c2fb461b8d36186a4a3c6550d290dce32883729277193c328912086e7153c1b991dc926f1544890437386e6469249ac5bd0f05157e32a855e90e3153c438885f1a4d24ce3279054924f17f45b4874d0d6a24861a387fe921309ec051490784363dd2481c25103cd24063288d3a907720ec5b448fd878a0e6a47dc61308e123e632786512279044e0aa811291ef193c8b048dd8c9e19448a348cfa03a1934801455f8892113c018841d0abe0fd2466c64d0a9a1e7a45cc64f209122de82a864d2085229e3289042913b1e243a547878b7a1e1a430c28101e509ae1ce826b07411e963d286fa88e31cc443041afa41205b40d788f484d709ac2288471111122460089002910b195c8ea48618ff2343c0e8881f0382067c121832512e600ba426d0b1019242f2425c973005120fe0068ec290771d2c41bc3230f1120ce36386c30bc30b042f0414b85fa052a336c4270cd920c60fb81ea88ab11542268030905f473c8f348198ae60fd240bc00d1cc11e9638083290f4920163248804892f12e424b479180221e42402c3ff0f7d200e2748ab485770aec39347eb801e3e723f3c441128e23423f2c4dd11a11f8e32891da8fa710e4052448f89d22f421bac3ff0bf24694483848f06e91f3e1d486b28f7f153c61587bb896a188a3dcc013001a3aca3dbc011001a3a023dac0130e691ebe0088fc28f5700447414799801e3a0a3cbc5c302f51e1600587848f233abc3b3c00b0ecd1e160078e7c8d93004c364476b896a12523b4c6b3107e12522a1c64b0a851d9e0048fbe8ecb1d9400680091f391d9674980111ce91d863b0800d00123f9a3b0ced10ea30044743473b8e7600340048fee8e773b640088e8e8ccf191c3334735801a004473c472f896e12d480b472b8972125238cc1c9252222d238bd057001e3eaa1acc5330a6e0d6238ac7b507111c0e0098fbc8def15cc1fb46f3801e3f9a378c6470bf11bbe32591068ddb15a422f41db83b642a2370c4c122b105660ac803e8dbf176c2f384568dbb1a1c01d46cd848e00ba364c0111f311ade25c8d868d6713a41c546b182863cf2221c4431e7a003c7874687820a14ec01f46718a56135a03ac07500f2166c934466d885e00c2331c5b50dad)) (q (ReplayFast.packedGroup 6 0x6442f5835b12aa00ec0f383c707a218e42858c251515015e02b822506ae06441ad818f002e255401d83d10c4a079a02bc22500ae34140098d0c80af063c0c580ad002e03c41ad83490c4a088c2f585f500a610cc10785e300ae11641c78954871b142c155c369000d09b63288441043647fc1c6880a844b02b410781a101da02ac0c5818f002e096407740ad815a000407680ab06920d440c5818d024e0b8c32b80250bea08941fb85e308bd02b607680ab06920d44155804f05c6195c05683ef0872062c0c780ef0092097c14080f109ba24c431283670be2178c0c885f512aa00ec1d1838f0c62142c1eb8a8b099e09b44308d3884db09b41c48dc71b72370c42188bf152902b607680ab06920d44155804f05c6062c0c780ef0092097c078893106ce17c42f185f5015a25541cb850b07ae0ddc5454397832217d42f5818f072e303c90f843687c32cac5ab8087155502b632b83670c0e02b459042ab86ce001a112c19103160d6c1a4804d080e189411240ed8322062c1ad83490c4a0f84076804d044a101a076c01701da1524200862507c21234155856d0d5a15bc1a4835105c6099c1408945092503b62a484010c4a0f842b686ad0ade0d241a882e304ce059c1ad822306ce34246b68dcb05a215d407691e30322063c02483e907da00ec66d922700ad15d60c8818b176a2b8c04089668a93062c0c78a8e892728b46888e0505a2124a200c18f03162a3c20044939c0a193c5d34401831e062c20082810d1110060c5818f08020a84344446f8322062c237440187c20d9c200804923c5100620083e106a20d6c10886550be2178c0c5818f002e03c41da850b0af20e5c4aa440186b60d24312822307c20d9c2008d0919b6124c1f691e289270d9c02b83e923c510061ad83490c4a088c1f083670a7e005c00383e907da346c02b87a319d5015e0c8818b031a015c474840116e6015451844018102021457943e18c4a14fc2f1818b031a17ac1ad8349031e083c2a485770aea4a0c94380010096011c14080f1044613744f78401095621ac255853f07c21f8c24943e187c23452435c35b0692088c6da8d0919b61944249886b101a27e2200c53f15f636d466d8d0107f210041bf8daa95f70d6c1a482230a7e0f8468a8ccd1a020fe4200837f1a190f8629f865123ce1ff48dc91df17660f8421c8057093233aa4fccbb307c210e402b49ef9c1236c468987a38f46479a2a4c6250316063c15585491bde36c44f7801d15f527be0c58625055615246f78db1031e344c4f784dd002e03bc14091e70ffa21141c583a312a927be0c5818f13f11526155820f0a9227bc5d58ba919c52eae15589ef001234e24f7c18b031e152400e80f109ba1944312853f032227bc8d980a09753011432e45498ca20aac0c5820f0c4a14fc2fa835b0692063c2a4822317522eac6d78a8f0fcd2eae32882ab0a7e06440c6821b1756217c5d983f900ae01f4671485f90ae217c8b6881323ce47fc14082c903012eae29f844107c20e3442b4ba9841e0aac68886251a12062c0c78cff0012333432e800115f52e9e6d78b6b96d647fa035c191031a19740358076974b07d48e24ba3841e01f25d0c65107c12e7e67f800f1a092e6e69e800f1b292df6000803c967710641bd4afb8d1203c414084dd128925560c8818f12a92a3e26e89f9802e03c24a8c3bd2495252e10781a08e931d2492e49458322063c136803a9263062c0c7895080c310140fd821280b3086c3fd40578322062c4a5805700b201844988087128901660c8818b031a247c043891a80af062c0c680590106015c4fc494b9296015c547494b832206344a58061124525de27484ef1c5912862f185f508b206440c5835b069208a45bc8afb12ee02045e541bd83a618340de420f841e1cc42504ab98452070a52fc0010316063c5cb872b1c3235744a8c2a101dd09b60c8818f038a297c13644a1894225440f88ab90ca2384255ccab916f237f459d80010322063c0f5880b231a297c1c44b799bfa1104708482990522dae8b791e6957306440c585e30bea115c1ad8349044a028468d48618012338a1c6c18b031e46348b6838d035613744304a8f8316063451980811409255600b803c8943083c55c82090bc617d44a88457151e0d6c1a4822503e206440c68e11094237f46df8d1b19ea110410d8a3300ae2552250c4a11bf92ae61a8835b042206440c6807707f2178c2fa895108ae2a3c0f88dfd0942384255bcdd5002234f24a8c191031e352c0088c0f1bc911be5d5895101062ada1cbc18b031e0e541cb80f0841f0d441ad820f041a2ae423786d4955b05540c58aad159d11be0c8818d00ee0d8c0238b250ca62e04303846f0bea0d6c1e8869715c91a1634281ea8dab2dac36a4b258bc617ac2bd836095730eb41ad8351041e083421686d59b22003c699457986ce178c2f58607110a1ab42bc43e58c1e31721d6c06b02150dc61b386d4821700440068cd080d70dac0f8834900d62c9410483ad07ca0f9c5bc83a702162e6c1b8836b075a15bc2b683a7000e0d241a882e3002e00441ab818b06a20d6c1a48cff1a5a35546928d2904360b440aa8ab886e30dac1d683a7000e005c00d8b9f00222df46928d3906e220425cdc36b04120eb41d38b9a973f004469f4b9b87ee178c2fa80070036117a1b0c0ab0be2) (q (ReplayFast.packedGroup 6 0xb322f1c2530c6e20222e6c72100610bbe2d782ee8b470c840bf45798a7a0b1c39145758aea15e44da80d9136515e606980d5166515d6552899d01ae2a6a2afc79319f915762ae90ab03f63ac22aec1f703ea3b722a4c3150eed149635284fd095114265108f4487130be418f802e864b0c941c443338a4a0ccc0c68b3a89a3132401844cf920a1c2a0d5c1ab22de487223dc47b0061128e1aa869689434b1c0b644938aba0fd223bc8110fba0442237c47708de1cbc3704477a1fe442425c8fe688df3f9c397900a8467184c1198b750b6a00c222cca710a0a042c09083308787182c0128bbb0cc2140c11283c30b6a0fb45ba855b006111562dc85bf066110260d5873d01b907660ea81d9005d101e23c840187920dea1f6c4a50cc612a21f4c69f099e0e321f3c3690d52487a1e3c01b06ca04640f292af075b0f1c00d803e874f15348bf426b8cae09aa1c6c38d09490e5e17c802e80af015c3af439180ae230a1c6c0570ee50e2602b884a86ef015c366436d80ae292a1b0c05714710d7602b85a286b7015c529435780ae29121a9c0570b990d4602b89868693015c33642f180ae157a176c05708a90bae02b82ec85b3015c23b420b80ae082a169c05709a1081602b8204840f015c103428580ae2532136c0570cc9097e02b87388053015c014422580ae0b4a111c0570811083e02b835c83db015c16c41e980ae0d4a0c8c0570509063e02b81ec831b015c0f4418b80ae49e2049c057012500c602b8030805f015c017415f877210441bd414d80ae0084026839b148a0fda085c2a114b503be0ce819f06f6492c339863f0c86182429a86c105821c8a076c20104a60672061c057077e140c1cd839f0bfa030c9258661081611e42648a2a81870e441bd40ab89d62922045c64b141d01ae20c86550ce9015e06180ab011601ac0c6819102c2101c216826d00ae17c42f1818f06da2e04000804501da0a7c5cf8c0f007a144c1bb84a5094225dc6fe40ed811602ac035818d03220584203842d06da042c0228001170203bc13680570be2178c2fa818f01da2e7c607803d08b20ddc253850d16f22ab2085c0ab011601ac0c6819102c2101c216804706d903be061808b00d606340c88161080e0d8c02b85f10bc617ac1ad8349031e15dc3568c0f2336006401e8377094a144c4c7829f157103b605582f0818702ac045806b031a06440b08407085a0db400080ab00d60d5c0c8835b031e00ec07681e68157022c035818d03220584107865d008a346c05587311b7d02ae03580ab011606440c68161041e19749228045000209b42f1818b0bea0d6c1a4818f0346088c077845d0436042c5bc8abb137e28cc0aa80c31a51042e035860f0a0247e2077c35b0692022c035818d03220584107865d008a068c111826d00ae178c1ab85f50546117410d846f050e394a055c06b031a06440458161041e197412f85eb0be209ec26c924b01560e8c20383f901de37f41c48841108620348ec82eb1a7a382452f8e1481df01ac0c6819101160584107865d008a097c2f585f104f6136492580ab16f2346a055c3bf00d5022e6a5800919e901ae035810b01160eb42fa85eb0156057c21b40ab80d6042c210838c80d717d42f881910bd6042c219818f011601ac000803d008e2e041d6835108622c9432980ef07ae178c36a8909243e136c1ca84a30bd617d40858433008e022c1fc8011156e34a46a78d3f0ca21efa045c10b0bea17ac0458433041e19741f6804508023432045c3e9029a14fc05582c9021609b40c5818d009210841b083e71bbe0db41fb864b08724a0c6b88731074e36ac686821b011505361cb8cdf029a37640c8818d0a9234342848d71044a124a2a4c39719be011432e820f1a66003c1d38d908a1309b40aa84019a6601fc0c5818d06b60d240c7800f1b221cc41118dab043627ec061899e829b0e5c66f814d0a12100410783ed84da06440c692450cba35c402283ec8a1317ac0a68cdf091a178c2bb8191031a124e107924488031234200414d829a337a200c18d0316282c0c789ab0be217ac69984d7018e2c020a6c367029a466c686414d809219740f8810b0842377c0a6836d0c9606440c78731007636ac0e28898829b01fc024865d03e2042c2108ddf091a09b402b85f10bc6062c1ad8349031e0db43258731003636ac1118dd10a1a086c2748829157e034c4e1410b8322063408584010926053466f449382160e5a200c10b080e0fa2085c4010216101e0c8818d174510060068191031a05340088cd087db055468643e9872e337a1c6c38d001a0e5e0048d32871f195433d438d8216337a1a8c0050cb909b602b8d60844b062c0c6822484bf06340c88161129508962b7804f024d03be0c8818f007a18c401d40ed8322063c1e8803c815b071c0cb4057844a02b45cd8625044a0d5c1a8835b0692015c6c6800f1a59015e112825f01da02ac0c5818f000203bc02b8045173e0a04164865116d5015e02b822506ae0d441ad834919ae003c668425f8c4a015c056820f01da02ac164818f04be0a844988509003a19746668ce319b609b4673425f8c4a015c056820f01da02ac16485f10bc6062c0c7825f0cba338c66d8ce704da333400e838d01e1097e1b28c0480af03b405580570c4a062c0c7801d01de097c12c893101e208942f885e306ae) (ReplayFast.packedGroup 6 0x48dc3f488e50ec60bcc17a84a304de2a5c2a48a4e894726242a4896085eb2dec06c8ab285e72e644c0826f1505051634e86c30a7214f407a86530e9a19dc42e82dd118209d207ad2310ca619dc241869d0d8621740a285930b6e00c4390871d01e9051691886530cee120c160869d16d20be4191802f0d1e06b40a2883a81ab194c34e80d50c0d06b62ee84a281eb248434b40d58ca619dc34e86c30c4e03543a9874d0dc606b206ac85d05f21a7436186530cee189c17984dd2462120c160865b0e5226c42c987470ede1c4c12c82e105ba00bc129824904aa142407a80f30f520284275904b09ba15d406a80d901ae1c944cf861b05e913ae26e80f50e261a74361865b0e5213ac24e80d50062167480685170ef6272c48989c913a21e3423585190bd5145e063895481ab145c29c80d48f53164c2da92348a1314f40d8858d0b7200c2275c71301ea03cc82540d581aa036406b89a51346262c18c89ae81ab127427585ab01aa1dec4e389c913a21e3423385ea89d72b3c5668ad70633169c233878f0bd50bce91886530cee120c34e86c310ba0b0432d89b10b260bcc397820f006216dc2dc85b30e9a1dbc67286270e4a1b2c30d869702721bac117824904aa0284394858d020a08dc8068509018e2a1451b8a6f1492282418c84eb035d14264e189cd136a0bd60d2850885e7217434e86c30ca619dc4d886070d3a1b0c38e852f0a7214f439085172462164c32986770906196c3578729035a1d343b78697045e094c1248255046e249c17a8b9913d62d944c08a83055e015417980c725850bd63c7876311c2238c47388770f5213144a589951452287c51b818705ea0abc59f83191509252e06389d7137a246402a8475016508de64b894b19322e545ad8bd713ca29dc3c782f5055e0c6411b82cc93630b04329869d10a62da419182f9005e1a3c30386e30e4a177441d423998d62e644f59269006a2a0c11c898087f70a941fd49278b12161c54141ad8ca606b4493499d8ca61a744ce85b7135709643a6499d84b22da24c7c3cf249614dc01e47878542042c28280c5818a263a294c529053e18443c3498f94ce1ab419887130dfe1c1430482b28af716cc28985e50af509d613a8279005d146e2b882e1250e036c194851b15cd03d62dc80f4889f195c2b683ee8893113c22480310a6a1a7a23bc25d05a211da4c3cb9d104e0f4408c86db03ca01c44bfc04312ef0afc1c349678092042459c830a8e9f00bc10281df03351c0e381874f21251226244837a81df07941e880ee92bf15bc02784bb07e218042278449094e12a4332852b0b3200c2203c3bd080d1dee4e980d913610a363698315054e035c3bd882505191dee369877a92ab035406b8ad0929b291c53b86d314f9252e0c481851249128e3be84a30e49251612a8a5c92731e349334931862e06ba2aac2310aa92416482810c87f71e341fd45a98b4e16a45ac491784a61a5a163c53d058e1c92484c8f1008515f62be831506222cb2478d1ef036123a64bf8939122e257c18c80d3035d230e00990349183094c12a804281fb031c07e477b862a1dea10ec1a5043922ee18d8776912f008c356829d10d71e1c131450d8bbe17b4286486183220dea226c44d00420ee41cd4411882200c242ec69d0d8d1bfe0c080c50dfd214e34e86530e951e1e0e181808e030ea408642458e021bf41918786838709140e1897307110bae02682ea909f13ec425c4cd00610aa65178cdc847308e415445e980ee17a403c484395ce1d2a169d24b0612120c1694407873e0e74203870a8d671acc1d1918509290e9e32683a6803b00745e6481d890a1fca3e5c64d08820e9a108c7e104210706131826505920a045b540dd952a03743e588c0836f17f40e0819f037e06dc0ce480d976621742fb480b88420e3a3f1c205005e07340ce47dd8872225a3dfc02f040a1ef60f0819c8f473d3c7aa80631e951dce0048fde8edb09cc014433f83ba0cfa09ec04d02791d7e30785010eb712a425283a187422dd42da8591114600c239ec6a50a02152a29dc53b0a6e17b42f28739a49610ca07ec2a701ae03f2398c2070d690d4e17c83528e5f16d423c80308e3314e4391470b8b76088a24fc49f104e1fcc0b5852b0b2e16ec20380308dc30d94563431d80920baa12fc31d0342067c15b825e8dab106c3f9433f8c1a22ec00c836307a22e7401f8485170a0234033833e8d9b087c0dd46c1960a14dc15c8ac88d7b10b45ce469f8d4a129c252855709ea00c22e1c56f0836104420b804f099200c417e85bf8b7e170c42942fd825a049c17e88388ce713544ac85b508422cec087837f0a662ee4018466d8e1223c212dc25904b6368a192c041070e492a0dbc1b703720c92332c1270b4604aa11dc4410475198e51786bc8cbb19345c146378ada129a318c30d083610e4558436d86620db454542a984de0154154413984a604e2249c6570925187607386828b630a940d2828c82c7061c2c480c702c51286427861d0e3106be2d88087035d0876904881d04390e961d28087062e1282223c469074a2ddc223462585ba1d54194826680f7000403d4527862616bc0b64515854e149c07f433f848e030219dc5b508b904063b6833b067e145408045f58f7a1ea43e8888b067603fa206c2f7081917c62d68467111d17ae0c2858f0eb6)))) (q (q (ReplayFast.packedGroup 6 0xc841a98307000a186c365865b0d5e1ca4055818501e601c40609227086601fc2ba836b01a604d410e81e7046b26bc4d689a508d20cb210ec9ed13d227344e182350439079e06c8519139227444e7813988d2066209ac9cb13ca03644d340d3855e04d44aa8aff01a63062079c05510ba0bfc34e86c3058200bc329874d05be2e2419083530156214c2c9872f07121abc07981390da204242ba843306d608e209cc20d03ce10b409c804281e7217434e86c30582194c3a6838900aa0bfc017832105be2e24429853f06a60fe405080f3059207c407e839713fa3c4a121c413083a00c42b4877d10a5024e02a8243049a092c10082030d3a1b0c38e80050ca6186c365867510ba1abc049836b0852108c018877d0e9a214c2b5872f013a16e45c480a104b2163428483971f4615d405582391e1a17647854239846e08e41578134872f02841d98f2b046e08e41eb80c7072e0f4a1d9c0a101560ecc217cf37026239b21ebc2370472031c040ca051246020451943d393f6020c48f43b3846e031c11c4397846e08e40438085018e246a049c69d0d86194c00280930e9a1b8c672432d8a320662049c00519ca1a7436186530cea1ba404942f58a3e17aa137c00519c9024e170809283fb161c3b141998f1e161c0cc409380aa080c002869d0d86194c3898c5d035a1b8c429400580aa1a74361865306ce0d941b18369000a024c09c81fd04dd0bce2f285ed086509d6160869d005e0d4c19188530e0a1c942f289f684df194c3a9874d0b6e15dc2f385930cea094e1278696827304e42408a4083fb024c34e885d0d860b0402a80050006194c07e922703fa19d4127888283fb0b0407e922706d2000c1b1836705fe06b44298323040e2b7c01f41ad8b2615dc2ef843281fb0b7410540938d3a217436182c100aa0bfc049824f005e0b7407e4199910e47ec3b140fd8d3a191c3298270814b146407e40938d3a217436182c100aa0d8c1b385ff0ca619d404986d1040e042431f84810866164c5c9832310a5024e32986750d3a1b0c323836306ce17fc02a885d0582024c31f83d3014a082c21980f58bb6164c41d40a58d3a1b0c329867506d20d9442e82c100aa1c842ff80930c7e0f4c052800305fe0d1c106842f00e20d2401d80d50f021d341a985088127015432986750d3a1b0c390836900060d9442e82c10c72092c913842f084e01c41a480a5007a03544ce850880e703641d2406f854a06941888288800b217402a82ff0d3a1b0c160865300de19d407a81ad000a0bfc049819900e504961958028800b1a74361885d0582015417f865300de19d407a81ad000a0d8c1b38073041610cc1708b92800b0014103810910720c8c196812480e700141a38323065a08340398124835b0d8c1b386530d3a1d3442982df0b26082c21940f58ca61a74361885d0582015417f806f0fda194c33a8481084e17b42ff82c101ea024c31f87250dce4a1a0a2c2a5034a128207ac2c10efe290c392406f8ca61a7412781ed005e1d4c3a687810efe158403785ed0d1a1c92037c5cd0d2d015634e86c30ca648c433b848300aa0d9c1b4806f01ae171419680f50ea62e4c018871d0ffd03d6037923100aa0d9c1b480d7065a194c33b869d0d86120c1b2800306c6217416082f9005e1a3c1298255027200fa06bc6530d3a1d3442985930b7204842bb406f8d3a1b0c91886530cee120c02a836506d20294001885d01ae01bc12c87530e9a16dc194882c81af194c34e80f713560ca4373899d0f110296297809d10a61b943eb409d8b2616cc018406f90ba1a7436182c12462194c33b805500de03d406b406f86ca0d9c24186530d3a0514037874d013a16d422b409d80060014052809d048e0e22037c48306ce0d8c2c9843306d2000c00281fd0b6e1d1c04e857700de04920a2c003000a214c5b481fd05f20c8c052809d048e00ba07ac36906ca14442978b870dca214a06bd2310ca619dc241869d0d86035c07a86470e4220ec2c9803081eb051434e86c32462194c33b848300aa0d941b18139000603d20a2d2310ca619dc2418916827314e41eb40f5807e010452b853d0691035e02a85ff2462194c33b84830d3a1b0c42e82c101ae1a3c06a85b70e9a0b7413a40d78bba06b4382872481ab214c5b48781072d015632986770d3a1b0c02a862719c9015691880f510a6164c42e86530d3a1d3417c80d50cee120c36182c10cb61abc3948ce5028a1c9439780310d961a5c09c860f0dd61ba42ce856b0b7208bc124825501422cf43b785090b1a015406b8f2b046e08e40c384af0966031c0d7878f0ec6236c47088e5246e1f44447826f123622ec496426f88d603fc1578a1a847308e41378af901022f22137c083010a2af211cc97511d2255a11bc8b1122a243c043891081af08dc25784b30156031c11c89ed13d6277c48c878d01ad08e63bd878d0472036408b891308d6272211cc90f135e269406bc46b0bd502ae055849d01b2035c4c54055890600c42ce82c10e4a1b2c3948fa3046e015405584e909c23f04009826e80ab0b0439286cb09061ca42c482f30ba2146428f8523047226f448c805507650bce018859d05e60dac1374237846e25544d380d913950bce1eb8042835f29d454b8a11147a293c18a81ae84df09bc49385890b0e284406c8a4e84df131c439887d10f6) (ReplayFast.packedGroup 6 0x31b44c18ca719362fbc28f8467047a021419e813f016102be34e885d0ca61b0c0438647000a181c306825b0c5a1b8433a872101ea024c07b80730c2e196c0c1924b015d046e08d818b810a3c6a0c1c96d130225844ad8383034a433a057c23f022e22cc41588a910ce11a4057811b97b62f8c5e28519067902be2348085088a02bc1ec811a82c71d4c2db874c822f11a434540f78c5e3392049c4790e5e062c42940738d3a1b0c04387210c8e185c3298675000a217402a82ff0582196c357872900e6181c370862d04b603d407b874d10a6069c07d809d0b66118c242851301a2024c0708321005e08bc08b818316be2dc45a48b37144626e43c6851f054e2d5c2d68162830707f42068a1c822f238447187d125521a2c5a389b70a2a2cd207bc6170cb61ca427281250b7a1f5c018851309be118c24280d11712024e04985c701ee22ac8fd876316ae16bc55540f781ee16bc49f8bbd16a903de55488a51531024e0498a1b168624fc5aa8b5116ae163c28f83dc812703dc0498b6d16560e9455540f795462c8c1d28b5c812704d40fe819911b6147c9628a9f163e242c49e4073810e001434e86c30ca601cc316860680e71a7436180870e42191c3298675000a217412d80f500e6104c04980310ad2214c1fb84e5000203dc0d840738d3a217432986c30582021c323825b0c2e19d402a865b0d5e1ca406b81e708c6121408b8125026a01cc5a98aa5168a2d6c5b285af043901ce03985a70b562a82039c073065a2d5c5b68b4916560f841c1844680e72cc45518b2316a201cc5ae413583060624497411783ce118c0d7808701ae1a7442e86530d860b04323825b0c2e19d402a865b0d5e1ca43a681a701f615f411a85a9026a08043c781170da6285459782f51661045e08b8b60846b2d4c5b38b4516b62d945b183350b5a087628f819883cf021c0f381af0ca619d432380f50d3a217436182c10e42015401885b70e9a03f4219420196e21b4c59b41e7904e021a0d7c0870ca619d432380f50d3a217436182c100aa214c5b4883b0646177c1058827086503d6329869d01e9035e04386530cea001434e84e5094a035a0d3c31f0051046e02984328127021c34e86c30e42191c3298675000a217402a82c10cb61abc394806b0826107437b8031171215a442980d507ee13940928201049a000402680f104b615d40498f2300263c92049c237034e147408d408790ba1a7436182c10126021c39285dd106e194c33a805510ba1a7459e86c3010e178416087250bba179452a82c705fe1d4c0d78421244e2b7c021418793b6031c634411b83ce061c49e8b49168a2d1c5a1858f0235061e10e818708ea1e3c20685eb11c64aa419b8b630b4e2d5210ec941127e0c644a141e79436286448e8a1d143e288c2d38467031206620d7c7130ca615dc12d9286830f2d7c5b28b5716da162408d416d9252031c4bd4139859a031c64d411b8b4e0f3207dc11b1711024e34e86c3010e295416380550126092c12680428127194c34e874d10ba015417f86c305820b7401740878ca619d4002885d00aa0bfc34e86c30582186c38e8243012600bc3bf874d10a60b7c2c9929f010e15dc0f480310afe1214079c1b10085021e42e869d0d860b0402a80050ca6186c33a871d0486024c94f82ff005e1dfc3a682df1712214c2c9872f06420e241a983070d96196c35787290b3a16cc0798135030e079c07d81390a3206bc0c28589043a05b458c8bf7197a021c3c9846905dd05b63c6877711de23cc44087f1111e13c421e846902da2c5210ecc15192a2f4c3bb88250b6103ee28c81fd11b648dc962882110fe1ddc10e80fb030603640b6819909e216c421e8bd481f71e3c5098b1701f62bf210ec78f182e294407d8c2883cf0bfc160802f060e1abc0d880d103ce07f446d9237258a1ddc6458b0917ca021c0b641e797c62c1c6558931191105161208144830f0bfc160802f060e04e40c382a503ce1ddc53e8bdd1942327417b85b1104606142af41e791da23bc8fd88230b6228d41668bda830f307c5688bad1262304209cc0d1036104d609a8b5b16622a8c06c80fe826b045c3bb88ed11e647ec3f881fd16ca2cdc55583e116ae0364293411796ce2dc45ac8b6f144a14643c780fb88d217aa079c85d0d3a1b0c02a82ff0582194c33a871d0486024c017877f10a61d3416f85b30b3a001430d929f1712164c397832107120d4c18386cb0cb61abc39480f301f603fc052877716ce26ec5b88b5916de14740c38138814b23b447791fb0fa207f45b281af1372029459b40ff96c22a8c591893116a103ee3658729022e0abc09a81e701fe1f3491b877715b203ec56241e78a3a148c57f4135855e04d40f388bb11de1f4407f851d0a4632120f3c2af19162f5460b851d01f504d6157813503ce021c0b687ef0fa2208c07f85b10a3a148c60c41e7947e2fdc5ee8bf10f1e148c2348162826b22ec49888ef0fa203fc28e852317ad045e08b898b131a264c498899a822f087408b89c113ce24c44d34117830a162409a81e7022e14644f68931138508760c289e113c626fc4e482f704620fea0f3c46913e624c44e241178332045c4fa4135846a26a2079c85d0d3a1b0c02a82ff0582194c33a871d0486024c017877f10a615943a682df0b6609d4307859d0bbe0e245c485930e5e)) (q (ReplayFast.packedGroup 6 0x1aa431b40c38036030a069c5b507c5031e00c869a816710b410480b1833a0dec2f1867c815f1aac312889c8157182c20340a586f6182416983090e36177c4a740938a1a0d5a043c00f0f210216328868481071cd4852407f87960dea039c06321a501be1e5842306f501561079168800b1a743618055000a01bc127807319ca189c5a0407390ba0154037824f0d3a1b0c160800505fe00bc0428353064201fc039848b04de189c34b407f80aa1a74361806f049e18ca039c69d0ca6217402a82ff0d860b04037824f005e01fc0398087000a02141918853060e196c35787290d2e020c2f384630d96186c94f81350c0e1ba43b788f10aea03fc052877516ce2dc42d4832c810f217402a82ff0d3a1b0c160806f049e00bc00280850646214c3138748810b194c34e874d0efe020c313860681071a5c2f6872480ff0cac18f874c80e7071434e89090d8501be34e885d0ca61b0c16080870c8e0014303867501ea1c84037874d00aa0bfc049812501b218b407b890880df1a7442e86530d860b040438647000a181c12d862d0cea1c8407a809300aa03dc17f81a701b202c403784e50b1a03ca037c0b110ba1a7436182c100aa01bc07e86530cea0bfc0438721000a191c07a8093034e0364303825b0c5a03dc03986170d5e214c478807f08c600c42b4873880ff4a1c394865b0582069c16280af047e021403f80b3046e03f406385df0ad210cc041836b01a602aa063c03108264982057c0af047a08c40b68910816716e4190812102f902be05980af01aa28ea057c2a5034a02bc5408a93051a2662057c0af11c220040e440b3939e306c0638a4c8163217434e86c30582015403780fd0ca619d416282ff010e1c84002864701ea024c0d380d90c0e096c31686e101ee01cc30b865b0d5e1ca40408853013a16cc23184130a16144c26f80d101c600bc117808301c2234c03f8085016202bc46d882101aa02cc4e780c7183502ce15280b3034a0a2206acbd9018e2712059c311062a2fc2058ca7315222a4c531892914f628ec4cc85870b5a147c0c485f50aa902be09c840d13e102163c980b101ae061445988ab23f610340578183030e062c06385890be227d2041c0d5030a02142c48101015e020c3c98117115222cc45a882101f2046c07d82a5030a0a240d28b3f12b604ec059411b981230b428f85f0820306143c782f7059a236c47188e7246e4aa406b8101167e0a9461481751825040607d8c2906362b5207dc31106260c5456240e381a2069c39483210142014400380e301aa03ec042c183059a236c47192c52552035c04240d581aa046c532892b152228f40a28a4e81f702840638237085d02062de883680df1a7404386470ca6020403788530b7a20ea037c0810d3a1b0c42e82c100aa0bfc3298675010e1c84002864701ea024c0d380d90c0e096c31686e101ee01cc30b865b0d5e1ca404e85b30e8e03ec231850b0a26123426f80d1020201bc05781830b1204fc070818b098a21f443c8b4f2552035c4c1855517dd062e291851f13b504fe050813e830731a464d8c1d12fa05145ed413f830a1abc2c48083047e045c459887b098a147c5e2818b12d9020e58a8c6d13062fbc65e83170106147c3c682ee80df034432d858f059a236c47088e3258a208443b92a900de035c04284c50b92147c4b58bc112162bc2042cc871606306c042897a80df034432d80e1064200bc117868b027e2f640378c1a827f1314291851f13b1040606886af027e038419088d3005e01fc11780b114e62a445498a63125229ec4cc85ad0a3e161c08040b18d1622a445988ab246e03e48fd80b103fa060c05740b1816224920c1ca97149e0c540bac5ad0ef104fe35780a101aa046c057892b031628f208dc76303fa171c53d8a6d146a0e9450340d591b6238c96292a901aa035e11f868a81ab29cc5268a0d12520216041852681031a74361885d0582015417f86530cea021c39080050c8e03d404981a701b2096c30b865b0d5e1ca404280d508c6177c209883b0e8e03ec04080d7129a07f447192a924c207b4117868b152629343698a8081af194c33a869d0d86021c39080050c8e03d4049885d0582015417f81a701b2035420985df1076021432d86af0235020632986750d3a1b0c0438721000a191c07a809310ba0b0402a82ff01b2035c41d86e10cb61abc040811b8672041c9304081a25e02848a58f910882020206ac0550ca619d406a8005010e191c07a869d0d861c8401885690ad6083c42e82c10c0e18b407e924b0359035632986750d3a1b0c0438721000a191c07a885d0582015401886070c5a0354101873910a6194c33a869d0d86021c39080050c8e03d4049885d0582015417f81a701b2181c31680f706c2000401f40d9890a093403880c1006200bc413843302ea0054574408590ba1a7436182c100aa069c32980870c8e0014303825b0c5a19d439080f5012603dc039865b015e0364018859d0109036632d86530cea1a7436180870e42001432380f50126217402a80f700e6181c31682c10c1a096c0d380af0dc2185c23185df082620ec06b87470142046c6538bef184e2c5465e80d90da624c208dc23f03061a2c459882b023502be6338c1517a625e40a28c90810b021c34e86c3000a194c303862d0cea1c8432380f5012603dc0398617015e) (q (ReplayFast.packedGroup 6 0x12f432b81ed213d10468c18411113d13b600884bd020e3f020f6c1ed11090bd632581fb12a508e611c889f22da0bd2268c4d11d6913ae083820089a300247e442378ffa204411b44c78092106c1c2867f098e2f32249c657083619fc2b4804909261342083c4e50092195c08384eb08360e1433f85e909da02445e644ed89ca195c0c684eb801e004c7f444e58016003c74444d98d56195c2b684d889c316f459044d981e6210a26bc19512a503d610d80f489a30c5451344c7812217a20c6c41b070a19fc0c6837a8487002c12140e581ca07b6462841b070a063433f40e58092231444d838501ca07b2190c40b0641131676f80091fe90c5e2b68331151614ac32b8419062e0caa25ec01b043912ee3c586a90ada195c3018080896b002c3cc44b3802e0872257c46704cd128e8dc8ba0893b127479a44a18036030c0b283bf099203f40ac82e9045e240a24ed19b1d45122e3918d9f0582098a20ec023053d06be00f8bcc82af0aa483c412f971617e201ec897004e107407181af06c60efc00382b90d9e00f40208251011e04bc0ab44899f723ec46588fb683af007c10f81d689031534271447b8d56487a23cc0190a51070e3558023053a070c66a4475817e1692234c46923b911ae2a6847f08d312ac8df837e88cf0a04557446380163a9a1cfc39f11a1114e01080aa889f1c7c153410387a2040a122c6a7048a099a225d05b001e3ed21d0c5010d4a180c252801b074110ce28284328893004c38b444781f61a0423f40df8036037a222c363243d10f616682e3068a09fa1cfc53f08790e76010839d073d10f626e833087ab2c341038a86853f1a9c14f8134844712d4141421384261d5c1fc8d2a8203183c1df801b0201040e1af8103054d04061cf81010a0e088a1e3c5ed0869025600b83bf02ca1fcc15384f9131e14dc1c58067161603c404a8156875b07940b583c707aa0eb40478a56874b1b6c413897703ca2e741e880ef130e12f41d28485008504e6356827b02722c42062c331018a0602219c787066110be586842b83a2006440f81a7037506f60de81a70f8510a613f834506aa1e54046822887ef0b340c086fd0e8a2c4a1cec3f707391076356886a882f168436b425f94ce097c0b34411a30e47d411b43cf8c92472218ac3cf062910360048fa681af3e9c0048ea080ff01fc1ab408d803e2f3406b81d9170a00bc53082bf0119070e0e18262881314dc299803c83ab02f400c81d5007505660ac803c880f143c7a04401801e407a082c5ed02090fee4b7812c87ef13cc17643ef878200c215dc6fb05761c121f1c5d50ed90f861bc8451009a126c1f843dd8d4a1a7c2b184a68713012426683e107ba0e2424485e887bb13341ee43e18ade0f7619888610619079e22581e68673013c2b784bb07e245e419c40e38d5a038a1ebc5330a5a1c4a1e9c5db0bba13621e6c4cd027600c418b84a886f30de444443bba08e41043849044876700941cf85fd067619821d2c59709a10e5e19887130ace13421c9c02107350e2e00d839a8713132409d4383827a0de62fd89a0826304c423b43618c1e1a9422487a486bf005c02043578a56212a1a9d13122521d5c89642f189f613cc178835307720dea1a9c4fb09e60bc4427837e867b092c654433988a2257a19bc52d0a56492a0c3c015079602ec01e412f89e6140c27d83bf030e00c405f812f181d0cd6212837a830f13340c3432d83ee2262040c74b01021d4a195c2f1099a113c23d837a8643117c227431f850e0a92178c41708210276027809d0caa013c17883f282270b440a787db0225027632a841d082602741ae431b8c160f9a18cc2b91592041218bc5b30b760fba18ac3cb00610c4e214916a8613108c200430789821a6217cc6a90062083c27f84a881c7184c25280e309510bde8fa82f5902608da177c04f0ade0d6a16fc59709ad0b4e1688b26859b099c17c82628277158c09d42cb80123fb2163c01120e10b161628009001a3f8a162c7ab1d9d0ade3de802e855f07340e7802e854f492c587837a854b055410d8408851b0d5413f419783ee065a145c5350e25038e01380e2851311e421942758c9a227a137c5630aae13443894247804249f202cc1c700b1090e0078e7e848314c42a5408d8002010401d808d048e1f0211fc6ab04ce224c06d423d86860b5c57380da8473192c3e34237a3fe45cc8f3423589ce2eba06bc1d501ad08ce5458167159604aa118c01f038502a632480a8826b04d4131403380661a22038c0710c4108be15b82bd14cd08761b38392840717cc2f7828f005d08067e480091d7107f60048eb483db13b429981e788a600c20e4c0111f9506c632a8606835f0eec279839e835b0b4433341a5a30e097480440cd843603d445680cc8333003c7e9418b801e401a0c4c3bf1a2d061e2158378830b055482141838c9e194487e417d80123af20bac54f092d05b60078fec829b003c7f741458c82252431d413f9ea2086c863413b8aae00c209cc6c50d8e14d440d41358386099a092c5950edd038e2c888a301c5046e132825f1639045e013861301bf037c1df81010e160e72080c10f059503fe1d4835f1aca0e2a07ec6ad0d8103ee326828a81f311440a640f781a22ad207ac64b106103ce355862481c7009c11940e185b629a206cc36712cd035e00f86cc81ab) (ReplayFast.packedGroup 6 0x1c4a0ead03500223e8a0e4c3ab0ca207242a2906f00223ee414384888393070c18f910d0022406a0e1cfd90022431a071c01b0d5a184c0718135161a07446878297097e08140cd803b04ee0dda0b6c0af00363144224844b02da072432881c30e060a1c22183db16d6004c00782d11fdd070e00d86ad0c26038c09a84f3052e0a3c15c81d5005e161423a86ad01c613ec27980310816006c3098135052e02bc1ec82291b9e216c33e8408815f006c62884490386094411281b300ae0eb4113823d15160cc42cf85a1015e08fc32982dd04be1a4c139802f040a077c05e825684a31c0c04283da847b006c1ec823d0bda13cc1eb833b073508f618c82508387006c22486ad0c26038c09a81c3245e13cc14782b903aa00bc11e825188ea083a0acc0c300360efc0b284c902b2207406180c106aa09441c382e88a1b00247f442cb85963b5a0bec17d1f9d0726364850c82db05b400981c88a1b1fac813450ba126002c75e4087810e1ed43b38e7c8a13142473280091e1d142600888168a0f432c0068ec88a0b0034500416d82da429a26dc00b1dad089611288d90d52140c01280c30cc203c438985590272121629884da80cf0d9400d83bf0fe6303c003848500ce1c321d9c6ad0a060094389854b0b3e14cc1d9839a89f30e6439e44f1833e19a40d043a18c1e0e82120c6ad0a06009412080f084eb0bdc13a44ed8c9a42fa275c25b0405135e08480a304ee0aba268cf5519623d4a263cfeb19623fb2254c6ad0ae2334c170928711261d52251c3f911910d061a082a2875b0d9400d83ad000d0cae264832a879b13241e643b38a060eca1e2c5db0789046e353811a87c70f8c0b344a18992213a101d22f0405113637f833088931a943af429f8c220a7a1c7c419071d10b61b488ea81cf194c33b40938936024a04cc09901cd1076308841c810b064c042440d906609fa1e2c55b078a2a2a204c659026d0f162cc86648787011c2ed81490ab61992196c409011e0e6a18dc6ab0e990c0608e8e8c831b004c005800f03190a96022919e81eb1aa433085590a06113407a42398ca2414a05ac0b50db9065e0258196838f0b8462d804b02de25c41809282832f0d8c8cc419589ce13a481b4085801e002c0098085031b3a241568fe881ef02e401d40a587a20292066c00b1dcd02b610d8194810b143c06b80850896316c943828104d2003c005801301ee071c0d487f70fea02b40f8821b032e063406680d720023a042169230831b03347f040f781ae0214225818d250e0a0407b418da50e0a04007800b00263ffc0c6821b2002192c0fb9170831b43dc35e8ee682d70d8c8f140f78ca220ba042c0850a1d03d626482f881bb003c78940ab89de0a1c06e4085815603d406b800f0d52400c042818d0a7e21143f284a88157215406b80f50156068c250800f0026035c7f280f71fc1033632887fa8157006c35480ab07860c6c0b58439001e004c7ce80cd1fcd03d607a850e82832e7441383f90956050207ac0f518e1065626b87fa81eb03d40ca854f010b110410d8084832b035c0c4c00f200502160428ba1032a215c8b6924c820f128c0c640f581ea08e207bc65100b103d607a80d701ee041c04582a5065a183c0c4432da2520f1489341078ca20a940838059224d0a960098059220903de196801321ee041c88d40f58016004c20680f7054a19242a78013043603d40fb8811010a46e421c854707f205ac5ce90e8881b035c88d849f070b004c87b41898036062211cc6ab0472153c1c280130ca206348dc8bb307f2016489387f322090e16005801301ee0a9410d81f7010a10e4064816b225d0a96883849f225103de07b8edf0d7a43a211cc0d704720a94196c08b070a0cb40e39140870b016489f42a58016004c88d8ee70cd643da11cc6ab0016004c1528385011608e21c2d119093e43d2152c0f71db61af48734075817a01d2136c365177d06363288236820f1a8c307844481ef0d941c240d781ae0c74083820081af063408380d701ee026482c418d81ae041c1368657031a350a136c0d709a2041e06b81070dee20642b9826d0892041c2b986f7103209b406b84b4820f0a9417582a5020e035c32b801320da002c2638ea2854b103418e82a4881b035c08382a5081a2064224c41b1875103632b8013031a41b21e2c1c706590a96073810708c5035e06b809901ce035a0a1c3670921035e06b83672336035c32b818d054a460406b8657078a131c06b8143078b0a9422440d7881a02641e282a501ad10361e282a5081a039c750440d81ce0f14152840c878b0f1427580998ae61bdc026836705c2026493e43c589d6039e02785730dee195c07383c489d70a9423143c58d560b841e285c10ea90f1694382e10d0604b2073c57306ce4a1c170800701ce04b21c2c60b08f50a9624680f683d30f140f441ed9d6e00247e341438cae0632087c4dd071503de1b881070cae13ac07b81ed020e050a07bc4ed09d603dc08383810cae429420d83850cfe043c37640f781ee13b42758107216612cc08386ab043613c42748155054a0a0413382c9216e0ea43e78715108210e48c38959242242e2278c107205503de27581070cae0634358865709d6063408390a509da13ac0838d070966195c083836707021c1c81590bd01ee0c7a0f6c1ed1e7913b6275810709da))))) (q (q (q (ReplayFast.packedGroup 6 0xb2a0f6c6ad048207b482d9183230e09740fd8eb882a3013c177856f03ce095c44b8a8b066208cc1e285c305aa05441f885bb0cc9061e0c390b085e3132402a4187830e426c06b82ed8c9e42fa11bc551012d03fe2fc8845107a03fa055c1550155061e85882372136035c0c390ad20b642fc17680d7217e0b440268b271e810bb61b391e3100640aa165cfcd00123aea11bd09b030e42dc8568237214a0ea45c183b72306133c26e902b230e42f408582a105922d2c8ff8f40846f013c1b8816b06663d0481590b909d20bd46c38eb90956226a0c3d0b1030e426c85990ad0ade0cc426e82cb05da42dc35682f1214a08dc6cd42f197063cf2176c04f0ade0cc426e8a8b0b860b4e5e383f08597079c1b4919b010d079e2b78a8b066214ac02784cd0b86079a0c3c18721610aae356841084af106c1c4889a830f42cc0c3909a8483195420c806f079a0dfa0c3c0d7030e3d0482d82d3217d08fe30a8606846f211411b4187830e1ab400a822988223d020f3c1e707e1061e02682aa82fb002475341738ca20efc00d837b249612ac1fc920a82730fac739411f896e11fa07bc0111fb103d641f90c4813b027476640f19dda002480440c39dd2002480240a98c9e453a04ec0091fc100f63249156806b03d401e850306621c4c05480350186047404e86d702e603c412040f5807a140c01a802108a20e0c178837881e3015c04340bb8026003475640a9815200d401e85030d52129407a802106ca03dc00340a9806a00f428186a9094a45a42ac802109960be417683c1073500f601a8021089200d4010803d02ca0efc26684c901fa0bb40c384a1073500f601a802106ca465401e82cb002200341804041823a136a01ec0f1034602a401a802106ca00f48ca83ad008222bc02b8a03017613743db803500420d948ca86ad0ca2047c0068e9b1cea3a7c12b84c1121a0aa208fc287001a00447428cb11d1503c6054803d11f600d40108365232a1412054c03d075a02a205dc03506621c4c112855707c2167c0788436815302a40be81a3006a00f402088af00ae280c05d90f9206643cc0bf84dd045102ee09c822481530f640be81a3006a00841b2803d232a22bc02b8041044a13740548651207240847498f9d0aa60b448c187d923c902a60108365232a19440d180a91da5010601a80210556015c356804104be09cc58280bb0e2603de2a583d7065902ee12f82730bf606cc01a8021055613cc1ca811f16fa00bc05d80f3841e03ca020c035004206cc356875b008213cc2ac8319047e0b741a0826304e600bc0ef80f6860f154c1688b4c82fb00f447d803500420d948ca817c84df46248bf82150fa5095e74d8cb11d3d03c6078803482ff193c88740f1809a1954078413b89da42c2078c0350042114407841138ca2193c8a840f187e604f420980f0808300d4010804081e304ec27988fc81bb194406e404180821d6a04ec8af0069010627d84f3006a0fbc1ce403d806a04740434035807a00d4356826f02fe0cec0788041006a09bc71580350ade02741984041867600d40bf826f0d5a00f402080f18a06009418f866101e21c4c09c85570909010601a826f075600d425e80411d3a00247d14041806a09bc19c833b008200f425e873b00ae089c12b817f0d5a055432782d10386086c0e08b6b158a044c13482870e5a443480d830722cd0cee19c803504de00f430785010c061c4c02b855706c213e219cc4bb00690c7e1d6803c85e30e6c2b181e882ef21640bb83270e09027601a804f067215bc01e84f309f6027416c86650b360d7430084a7159613c201ac03d006a030c356825f071a25dc03342e98012400a0e4cee5001240020cccec100123f4a0c5c4c10d7100d601a889121ed0376327914c808323ec01ec04104de00d401e80dd1e7d00f6020826f006a42c4020826f007a0e8401a818a807b00d4020803d0186410c0428287039100f6020803504de066401e9096833301040cc826f82be0bc41378330833300d40cc8041007b184c01e42b980163b1a0bfc6ad11b21e5c2df856f0cc205fa020c04100360a1610e808684af24d457a878284a315bc027836c83934534327882e82db1c6431e415980163c12091c21d0e69010601a8041006a0e12020c7af214100d6020803502b102a6004800d1fca3f3c1658287098d01060b680570d5a0f640e4804106621c4c2a585670b3e0f5c22e838a808300d41ec816d04a20e8447d81c900361cec326805707661d9428486ad09e613ec18c81230062102c2ad8a8b0956166409482c905b60b541a0826304e600bc0ef803b12ca01041d182550cfa1d8412b8b6b04ae0a1c05482ca84af02a40be41298252099a091c3d902da015c01a8251076613cc18c84fb06ca072400d873b0c9a23ec35685e70b3e0a1454581c5024612bc0e1425182da00d40d981c909be15c466982e1250e20d4094c75d025107261ec803500360144155416d806a021a071c43d04c502be1dc8334806b00d4061816501fa019a01ac01b18a2236435683d9015e038c2818661048247b407888d70e260fb429f805705021c0c2c8838b0ca2110c01a885f105207041ef81f124d6486a071c0af00363144224816d075a015c07181c8847b3d547a18f4d050e1342114c287196107562a981ac83930f6411284dd03920752112c331082e) (ReplayFast.packedGroup 6 0x153424b42df85e60b7a1aec64f07050d660ce87e10e2200ea185c3790ca2024445c4113822602448b242cf888243a211ec3ff101907f611e8f2480ab07f402a4091859e08744ac809106150cfe00a8062822b11046d3836f02290bde17b8f4a864b0ebc7b4431b840a067217ec4050a8d0bbe103819c859f2564185886d09a906560ca849882a7054c0ce42b7840e0ada165c6410af2010a10cc21903b63cba159cf5f23363b7214ac26315ba0992142c3af1eb5090e79482871f0508d60f283d1002a0c92114cf7120a63cea081c1e5020508060e2819f033a09a40f88212816b005405a41218242299a0f7c035045105e632986748153194405440bb8176142a0bbc4e5040105ce01a8aee82e300541ac4137a132009e0138082811b0d8c04641338de246e43ab864f0bee470c5d0873f059e100c21f8938825f12e423f4041825e0104859412f828a42b409790b107b61b54100412f82e60f6a096c2e10635048e0bc8176819f1c2435d80cf0d71041e326812e81bb194422086ad020d020e091808301ba04dc859412381ba0512041c48d0105045e2a68096810703740a290ad022e048c1b2801925da0374041412381ba42cc3098019022e037482d8123120242c2091c0dd0246429208bc0dd028a045c85640dd81ba143a090c7130566113206ec35d067e04b40998171112e0a7409082ef0302137406e82db053a060416486ad059a08d44688841230e090c0f74235863e45048d883a9046a43da0b8c33f0266146c096835d059624cc3568285006a15bc027822915de115417e83f082430a740c083310242235a099c2cb067e2364096835d0d5a04cc225817106ba04cc19f88d9025a1ab41b6831f053a148446b8295059a0e1424d840c870b225c2fd88d70d5a02021b6c6ad114e0a16097904282670cfc09684d90266008c11a828482671ab482a902505a204cc8278241118505c61b688d709ba08d400990f7221e19340b8436da08622dc097412d867e11e409641718aa61f9a096c35d025a0cfc00786ad0656400a096c01301a20cfc01a836d04a2013c2b78655151608a457783f108aa170c09682c902e10db619f84d906da41bc12b846286db0db40bf910f05a22e941968ed286db095c272435d867e00d442a4147808e051c94181f313090cfe0098c8d06da0cfc007835d1e350e0e3288eec867f003c806836d001e002c1c1833f02b50e0e1c1841d1322076c7d14383803208741a087b31e050dfe30f8c6e86f3193c325905081bb037466788a686db0db442a437788d63fea1b6c11719190d76007835d06c31944801435d8432400a1a5c64f0c963bfa1a0c64b1df50bf6027832d05f90cae328812e807b00f43259138853f194432590f484df15b43c584e1065508ee202823a84d7192c327908a83eb192c327916282b701bc0fa412f888204bc0ad917e81cb17ec072425386c62e120c6c60d085904de01a90ac819b466c066410da2a244848a1870120910326140810c808300d408f4027804e010432981370319010600f829f00820634129826f0026002c08e8ed080830634129826f04d6009c0648013008109ae1298027031a184c135838504df045c0c64253831a009c309826b109a42e20c4c6510311090e10a81d906f906360c6811e83ef003c80a41db89d217e46c3884503b507d61c7825300d5076e255895d249505c609986f282d3090c08f413383ee05a2098c8cb2502097208fc1452159009e6ad811f1406009c2258131003e184c06e8d3b200504c60078130804f009c08f4131823e184c00f82ed217e3f2450190b10a9a009c22582d110e21f7c8f2811d1d71047e1ae81f503b601a40fa90ad02e204cc22585d71fea04c488d811f1dbe06bc874413382e201a40fa893b215a04cc1378ff91fe212047cf426f927609bc2a6834109c6047c0cb90ec8683047c81881af068109be88f903b069612dc87381af00163b6a0b8c06903ea24ec856801f22423fec89a83610bae025c89986a109c640fc14e8267059a0b24171800b02e209bc7704361a26a04cc81f834b096e065c877435d803e0a7a0fac18d028904ce00f829d24fa2e343028391026504c60fa81308683002c74a433b89d2472453591d90985043627786d90219075e30681d682db05b431f4037825a00dc093433994b22a2a199c0670a6e0a9a09bc6ab026d009e0139206865b006410e426f808a09ba07cc3bf01be05940af85fb01f1041e17b8107108e0e7a091c01902450c7e3068896863318341f342299516203c1984155803e14a20a2c3db06320514858865106c60e04114902b065a112c18f909b0402466c1168f4111b2089c220815504362aea18fd02b06c60c7c2208f4123360802196c6ad0ca211cc7a08441063e104484d431f803214a45bf90bc84530c640a282352162426c356865106c608048cd8228863342cc0a290b10ca20c64829905a8633065c7a083018ca2086217ac4fd072d08d61f486ad06c6148414e82cd085107f627e803083db183423d418789d21ada0a8c01f0f91038e0718266828b05140a8864b217219cc100414587020f640c383b10401029630483d1173a0294227814482a3054417a81ed0f6642d47e28657110a03940fe41ed85ea07b40a890b3046a416a17ad0bd0597006414f41ed86ce013c5c2415184ae05440f6847909b2)) (q (ReplayFast.packedGroup 6 0xb691d87408057015c3568033043a012412b802b0ade2a9c12f841f029209cc03d80e1040900ae019803501220c7402b8369233612cc016802b00da010c0c082810556029a021c03500ae00cc18e809104ae12cc016802b00860872036c30b0c9e192c0fa846d04d6044c89580ab22bd010e0f78125059214fc1b4919b00a61ab401a88f700da07c403d83f90086460c208918b014e090c07f8f67056617dc7b1406d91ee4712021c1a3077100ae0248a89005606040b3829b04ee081403a802e80572a24016825700920c7402b802b008608143cd82e2808701241a1804306720f7420a807680572a2401682570092087418e8057017e00ac1ee8043040a0b8c13b819a80871ab414d832302421e9c338835a805b12cc1b4919b04ae012402b86ad006a1b6c0f2811904e607fc582802d03de158c13a85ed07ae010c038806d08be0fca036c5fb00d900b636d827706fe0ce408c81ff03ca0da412b8049043a015c356860910ea0a6c1fb871f0a9613f416c8077017e00b4036c9470c7d00ce02b86ad006a0da403f919b0066011c976849107862a9c29f85710ace022413a83d70a6201b405e8109014608240e281df03c600ac13b802f00f20b6c1fc8181050206a43fe91f5108a46e45d9816b021a193c44f416b83062aba05ec6ad0066015c03f83690922466c1e18aa70ace022413a83d70a6201b401a85ed0ae2068c46e8431017a29fc16a812507be09cc53381c10502029a05ec8dd0d5a00d416d818105021044053c3c11ec101b602386db03ca04641398043040a01b4070408980ae0da4248919b07862a9c544807d040a02240b382770789022616a8125005e02f4922407d8d5a0a6c1d8403386d201fc02b86ad006a068c10780890212028c10481e503be078c13b802f067200cc30a921e80670da48cd88d9044a0cd427f84f7053200cc1a4807c81130da48cd86ad006a07f404489ff0822320a044c16b03660224122825e811308f406e907f043605ac0d98339041e01fc02b86ad05ba060414082990652479c0f7874d0ffa15642b28645036a09d441485ed03e210c403e80a7030a022211ec07f00ae083c0b581b306720da48cd86ad03460f34148823d09ba1c4c198854b0b3e15641eb853108620f7c117835f053d0a460c08a7f05220f1211ec3cd02d606cc11e83e1052209643a743e1836617bc122c273078908f61e683692336134c03f820f02d608f40d9833900ae1ab40f785590aca09d42f6843107be09cc533828104890f7e102802f017a01f21e6c3692336134c03f820f02d608f402b82dd03020a0414c83c1848a0a7e79584ef1f2109167c88f8f19623dfa11ec05703661ab40f2811906fe0b740c08da3053217ec0f7856504ea17b41eb8a1683fb05ac1078369233601fc02b86ad006a0a7c11e81fd08223d220fec29f03460aac7a58f4f1eaa018c00b8f2509de07f211ec1b306d2466c03f81a302320dfc0f8813f05ba07ac8c9818082d70da48cd807f00ae1ab401a822511ba13740b583c107c210447b38f3305a208f20b5c05700fe083c19a88dd0d5a1b6c08c827303e2081414c816a841f01fc02b8a8908660f34112820f09ea13f408480a304120d240f28277078a0ce4122807d0bf6251433b43cd95120f32107c3df0d5a2a241b4919b00ae00d446e820f07da0f1413b816703820b2411e43ed91ba1ab401a829b04ce0b24208823d9ece3d7c7998f631eb2154c11e420f80fe015c10788dd07be0da48cd822509ba0f8615580111e423c5c32e8f12841f23743568a89023207c4107820487bf2a241b4919b00fe0f041e6c1b306060f121e0c29f0d5a104414f8f571e963d3c798918305a2154c11588c8877304fc8c4437f84be09cc3df433997220ce20a9c89f155e204c0e28152866b07bc01a857b044907be54585a103dd09d601a8aea848b089401a834504ea15ec14d84f5048909d61a28a8b0b4214ac13a81ee847f196411f4275853609163938244841f0a6c0b5c79d04cd01fe356838d04be132413b827300fe036e1e282dd03020ca406d87c50aca083c18a833480ff0da41dc825f04ee09cc1e28369233609d405988dd0d5a0e3402b807f07821f1c1d783cd1f0245b47c9804702d63cb448291a1050e13bc1bf43cd80ae23741e085f923060ebc79c8f951f1246e47b7855305a208ac1ef43c191ba097c13486ad071a12ac44a83af111a1afc1e087571efa0aa47c543c19f2e0aa47c242758166237412f827304ee1ab41c683690782466c13a83c500ff0a6c09084fd00fe10941ab43c5805e081456d427584be09a4356838d0956015c01a83c52266447413a8f62878b0ebc2c0866287830da41dcc119173a0e941dbc01725750ece3ab8635079d0ec616d826687430e8476a80111d150e8600680091fd50e5677a8009202108460048ef083d307a473f80111d9507a60068772827b07941088118821f195c228813d111214fc2b481e9021e1262077c0ef07290e7e0f281190db61f841ac8711057e1a1a1cec1e502321b6c1e88b9d104e01c44bf409b802a012c04d816f0db90ba61748ee6870b0e14734439583ca04641e887e10e2200fa052c0ef01490e460048f04871f233c004835c827304e4776438986de3c4a1c2cc411d310e0e801837986e23c6a137c6a904de03521b7c3eb1e350db61f58f1c85e7) (q (ReplayFast.packedGroup 6 0xcc021804f815e006c1df8165054e0f4c0b8852b08ba0e6a021c03300860d8c015805b009e006c06f83bf0fe605941538597095617b429d898f086a2c2c060824720fe1ad40f8813101e1013e305804e80b700cc01583bf0fe6059415383f90a561f741c5404f88a60ef44a89201054e0f4c3d883988067010c0198363005624ec0278ff1223a0ebc04b8f591092175a027c37708d644cc04b83af0b96065c7b3404380ae016c0158061006600ac02188f9009e02f47d78ff32022154c8df87f2809f00ac0cb8285077e0ccc0b24043805623e4030802b008600ac1d7804f0012065c73440439d064044021900e809f01d4027403380ae01dc01980b311ba0d8c03c809300fa453c35b84e9075e41241528f7081270d8c1d781db1e260a947d0407d86c601f41528363092241fc2a883af012e3dba03ec1db208501e6235836307d601e424882a5045101e61b1919b043101de02b803300b702cc46e802b00b60ab4192405b80b60fac05983630056014c24e919b15863ddc7bd81ad1ee5016e01583eb01660d8c02d919b1ef5016e1f583630056016c8cd84911e4d016e1f583630056016c0e2819d033e07c4134919b1eee3dcc1e788a10425016e1b1802b23362abc14082871ef21a9c08d806b04ce09cc16d83c48067015c1b1802b0066018403b801524fa41fc06180791d024024467855105a2460c05187d900b6044203cc00906ba08dc7764077806601dc74088cf015501de019800906ba024a030c0791dc500ce019807700fa018432890530ca211ac7dd406181c219448ed806080fb01dc0cb836f07d61944004807d027101de328836300560fac03b90111e2a005493e80a71f5d01de1b18077002a49f401580bd8012194477a80a71d4501de01583eb1ee901860ba82f3212100ce01588dd0066018483f80770012028c0fd90008163040c07780150739028e8c18009034901e60048ffc80ef3b8c7768ee9046e3a02030c07900ea018482980091f650186829806100123eda030c06100123eea03ac07500ee0e5203cc04f20a63aa40588ea480672374015819700660c9405581db00f100ce01583eb0066028c0048f1c8147028c0048f1881470184051403380f2034401940b1879e414c8ec8e7705e63aaa055c3af00123c4a051c0091e4101e603c8093875e399a03cc07907d604e4730807d822e39ba03cc36307d60e1203bc3070012402a03ad087210a0184841404f9dea3bcc77781d51d45010e030900a806739a47308e63030e39ba015c6ad005600cc03580430d5a0b8426f857119a608cc41a80748087010c01a802b03d21ab4019806b00560e3441a80770ade079c02783b5066204a4093845501d2168a03bc25f04e61ab4019806b00560e3441a84cd00f201da021c0330d5a010c1c684cd00fa15bc02785c306620dec0c883f080fb010c12f82730d5a00cc035802b071a20d4266807d00f301bc1cb8093014601e203ec04300ef1ab4019802b006a0da40d1807d00ee08fa051c2db00d9024e1b48c4104be09cc356838d0992133424d84ff025200c416d8423040e02c203ec6ad071a116407e86ad00d6097c139807d005e0e342668b0b07960bd418a40798d5a00d4049823300eb012c094404380ea1ab401986af00f200ac1c7804280ff1d5c0674043806600ac3568473008501e6128856f009e19141988aa709ba102c169406b84ee2e3a019c033005600d42624033806600ac0be8fb48067015c01990190056015c0704033806601ac3568035034601e4222807b0c2a015612f827304ee1ab41c684c9099a0c0c017820701da48a4211805480f7194c12f827304ee1ab41c684c9061203cc15b4079806601ac03c807b04de400c01586ad071a12ac12f826900f609bc1b0827304ee03748098f1b0552406c1818433005e2c140554079805600cc03c806a80f7002403d802b04de028c03f8ee68157077c00a835880ff00ac12f827304ee09a4356838d0956037477c8e6d05520054781830300fd028e328864b039101ee015807984de01da035c057005602ac03c80ab0d5a00cc02b807b00d600ac05e8e8b0146405a05ec0ab0d5a00cc02b807b00d600ac004834b08220dc473740ab8d5a00cc03d806b017a02aa035c3690caa01ac59d860701da18a440440bd8d5a00cc1c684ab04be09a430c807b202a1ab41c684ab04be09a430c802b00120d2c1b884111cd502a600b839c80f7015c015807b00f200ac019805700f6030c05480a7017903860048f00817b015c05e8009060e405a05ec5530056015c77e82d1230608ac8d2407b80f602ae0558009203901fe219807e815700ac782407f960a00bc0ef835880f71ab403f800900f6233c208838280f7193403d8033014f460c464918707f20974044c1f1016101fe0158ee70c9e154c019836b03260b448c188c922fe46248c3918b087600b610b802d04b901ee03d803304be09a4356838d095600ac46e807f0012022480080a385a2150a044c6ad00660e34255825f04d200ac03f80090766405203fc89f0bf2225433188132372223435f87590eae072477b8cf10aa62ec4154870f05a2054c0a78743087e10ec188893880f700ac03b803280f3407c0048f0680ef03bc00b83a480eb00ac02b83a080db00bc1038ada806700ac019800d00223a22021c4110a1100ce286802b1da5) (ReplayFast.packedGroup 6 0x1bbc0088990807300044c8807c806f00cc000802906ce004400486ef21d2442c76986b7009213a48f19034806700ac0148011220100a6000802d07b2124c0148991202a3a240fd8953070500a60148001005a124c0048341005600b4249803906ce3b7c03c81db009a478c74e402980560004016849304f9000601b8047006600dc04583ad000200a42fc91df229645248018b97223500a6015803700c2013c01686db04ee00041d6808b006600a400b80a3078a07a43b0806306ea4432014c02b006e0184027802d0db609dc00080430bf6022c3558029078a0b7402dc74d065248b2027c10300b5000601b811903e2022c000879d0215000601680010056029430486db04ee01840f286ab034600a405a83c5044e048c16e829b0efe0cba014c39f002a024a000c6db04ee018408c81e5250e0b842e9803d078a00a41cf8711013600041fd861d0bb616e4569812a80971aac1384033806e00cc023c27b0db500ce015913b006e00cc03080430bfe04640f886db04ee00ac02380b10589011e030802d0056466c1e2807505ba47ca021c11903ca010c0b6813d0562277405f82ca808707840ce824f02d900ce016803d006e00cc08c403d85ba0a6c916403780ae00b4355803700c206840cf808b038a010c10282dd0079010e19e8264807b119c130403380c208140194037805a09a413b8273007a010c1e280910116028c01b914b2292400c2fc91df0972198c0fc83ba806f00b413b827300860f140458037012200f4134802d014600ac02383eb0bf2477c025801b009e0174031846f0c463eca02ec11d1e3d012e2fc91df00ee3ee47fc848f1f49011e016802b0096006c02785f923be011c031846f0c4607e48114047808e0b1a025c5f9013a477c025908d1bea153c02e409d813a17e2051c2dd053248b2025cb97009502768ef908f1bea011e2a781751636444201bc02d04e609dc02183c5068e00f4943804705320c9c194826d006e04b429f8645233a02741d78f6c813b02741f58388813b0044234809c80ef028c7d680770f763fda051c4e717a23ed2025c4b902ea055a021c043011600f4174804b0bf246e47da901505fa3a22025c0091e0217e425c91df0c463a9a021c08b007a09cc13b8269005a1aac0d1928705c202ac02184111eda071c02582a3064e0fea021c02d250e0a0401580430146406c7fa87c722da139c26781a918de187c8094043a50e0a041b2801b0086091c05e8063105e3df40578f88817b1aac20887a3001a39c2051c0bd0146002476f40bd80123c0a055c2e1250e1aac2e9829b005e077c56d925b0e22026c36e800107f61d740f9861d025a17742fd82ba81471ecc14184b9074100f6139802d04ee00cc1e28091005600f489d802b005a0ebc05580a2815f11bc15440aba2ae0cfc7ba40a380564572048c2dd0d560a6c3bf87a70bf61d3203bc5f923be414c5e88fdf09ce3fb203ac9070355016e11a839c80870efc3f98165054e165c1e3402d80ae00b402184bd00ed010e016805b00ee010c02483670122478c47b80a3233601d405391c9075e476478883fd0929029e1d78f0e81470044016805b00ee010c0bf8367233601248f1809da3920ebc8ec8f251ea61cac7a4404381ca037c021407780ae00ac016807700721cec016807706e200ac01c809c80ef01dc39d8077005a0dc404ec64f01270ebc284407780ee407403b802d0c9e01f61d7837880ef016c016839100ee00243278079875e39b203bc64f06ce01348cf85f9108a477c00484c50d663a7203ac3af1e11017e1b381b080bb2c6c24b819521d5016e02b805b00560044806405b805a00ac019805b0daa440202dc033005a00ac88080438056226c51383d324b2179c5dc8599061a4acc0b040398036057c1df80f902ca0a9c4c7853716160302019c02b201a00ac108402d80ae00e4021811d005a00cc46783af1e2500ce008802d008600e402d8033030643e40158fe1012e2b04029c04704d900b6021803900b600b408e801106da004408e8651119a0ebc790402d808600e402d803300ba3fbc2a6865100a60d940c9918301f60e9c8c3918b08ca006c9768fab05a200b40a7405da21619441b2802b00364bb456080968087010c3db804300660272021c05b0066010c008805f0741010e02d803300ea3fa201cc05b0066017401c804313aa01dc7f890052012233c8e491d90ed6232c7d0907f239a0a0c26e9007075e0a845a58f1280ef0044021c03300b6017401c90e7006643e47f0802b0972060c04b889f0506361c56090fb09ba13a4353903300860bda01cc03900224064466901c807300e47ef8d351a623fbc7f5805300ee12b4258854d0ca217e48e480fb074e477c46a8465087e1ccc44584e710c604cc207407788fe3fba01cc07721d6444c328889f01f60e9c3e5881307f210e47a98a8d0072469a03bc4b900ee11fc8774077897200ac328812f050647746c391151582137427486a7207210441508b4b1ead017602d803300ba1edc019805b013a017602e801100be0034745405f919a0034747405d80ea3f7c73e8fef0ca2460c2fc87cb01f60e9c8c391df1e1e10e42a6865100ba017c399847703d613a47d5821508b63e7203ac3a1097211fc39d405b806600ac02d900c80c309cc40a405b802200ac880404382de23d2019c0570056)))) (q (q (ReplayFast.packedGroup 6 0x20c18c8079069e027c0ec8044813f0bac3548945049a02dc914840b15c10116002922f010601e410f837d027a0bac06f8035013e011405081730dbe16d422b847d051205e203cc3e701060c6432986a909d60b3435a80dd041900ee0e88019036e0da45c2881f00ca00ec03c8b0482a3087c110802e80bb00d402e414f810a10020a6c32b218e3d1c006814b81ba3b1a07fc3ff01fd007e00f9194829312ac08141478002141209fc0350036430209ec45502f504ee00d8702827300d40b4413381ba02c201fc263091600fa08bc29704cd00ce019900281b7121c34a40d581b6074c306816d13ba035415840db822e21444ee87368177037405d409581b63b1a033c44721c900960b2806700c20e1a003c365004a001c02b8094826308e482f412f87d2070a00bc017073904b606e8ec88257104c3468674822f073c3068116814b026c0524097862e025a094c001205d03be00090d081230da404840ad81ba02b2054c0ef002a02a2093c03517c103ee10a80fa824b004c0a2412381863f7208ec11d0243006c7ec411d8012046600d8ec681e712ac07940e7826e00d484a40df803e020a06dc0090231029e0a88082813300348604097814e036c86840058242194c2548c5b250e0ad404c86ab05c2025c091874d0652037c07382ff031e093c13f817905be0012073c67b0cee120c3b840dfa50e194c17086ab18b61d34194825b0ca6037c1b283e481bf0b840858c5b250e0ad410586530952025c01380990d56037c01780dd028d037e08f8085056a194c1a7827f2462039c3a6811d084e092412a82e70f5a000c3d080de812f06cc62d9287056a025c917806d840e01b204bcc810002194c254812321c214fc7ec809721a9048e32986ab05c21d4a090cc5b250e194c17086ab088a047612d86f50e99046e16e802b00c20b5c1e2814a81e313a40784119801a3f3a025cfd9006a003c004811f00963b1a08bc8510c7902261fc808882230b4408841158462020a06dc3011e8d012e355838d099206cc03080da808f012c0234039809600e2089c04b238900ce02580328223012c5d2410f8096088a086c04b067504260258af6820b012c48240ff809603fa081c04b055103f6025866c81f7012c8c440f980961e7a04bc04b012d03ce02591dc81e3012c6c340e980964722072c04b2305038602581da817b02f446f40dda3360374000836901220d8c0e140df8082004c113836506ce08b47a38363218604fc16788fe81bb037400dc04b003503761b4809106c61c0a06bc04b022902462ff809081ab17b4391873681a32c3414b886f005d026e00c81d1036e2c3414e809b126d033e58881d1052e0f52066c215009645d2063c04b0f8d030e02587b28183012c44a40bf809617e205ec04b23b502d68c8828b0e4502c602580b100363d1a058c08304be09dc58680b1053a0a5c157831b014902c6041825f085e0602057c057010502ae12f8b0d014a207c0e8837d034e0f8a052cb0d03a20064052881e80c709a412f4051815602bc7c880ab01060eac02880b11cda02cc7c3801900c502c60048f1a815b072c041405180a248bc05540518156020c0e880ad1e2602b405580830a362c340088f4b0636014412940af818e020a056c0ab09b209bc32b8611085a1aa401a856d01aa1e2c292859f064218aa055cf47014f0004042804081172c340f6808b05dd024e17c84f700ed01e615f82c3033d01b6157819c8097012c036800101ae021432890b080db012c0368001031204ea036c8f700960004020864f00da01e4339815880f3193c0a6406d8002029a025c09311ee01b403c80830c8a074458680c70096067c12c842a80f301e4034806c812701e40368093004e020c1758079012601c40bf80a780260bb2052c6dd12ca0414403409380da2c34049847100fa17f40cf809d852e026e215826681270744036408b839a1cc203cc651011601b403c8997006a184c048c471004d01f65868207103d01e603c81d102120ba203cc381004e020c08f8369019901de35482f1094901d60048fd680db01d403690c680eb192c86f865121a201c620c8b9d02b501b632590df0ca24344009800d008203647634043810a010a02ecebf00b300247e8404d8026010201bc64f003500861fa886507e5006e02e8013008e017400d8037191a00841df80df0daa258c1fc8085015a003c79080fb1e2500860108bcc8037011c02e8085006a01b4026910100360d949768035077e127c06f86d5210245544b184a3226d0136036801b06ca4bb404280352336241c44f805910260132036c035096901760008040809f000485d40478072004c01c8047000234da026cf35029e3dea023c0390026010e00081448073000401c8041015a000420340398086323401c804386c6466c01b403f857a190a01cc001007100f632a82508073051484f4037800205da019c7d508823c6a00bc3d103ca04645ce801700e200fa016c369130e04641db8b9c800300b400080610d56194c0d9802900da0b74138402b80c201b410382d704ee0c12014c061036600f4036400180ae00a4021802b005200cc000802d0d5600dc01c8371097a104440b4039a39247640168001021e029a01bc02b006600a4000802d0346004444f91c910264764087813f10d100ce01b8038805700ac019900c8087) (ReplayFast.packedGroup 6 0x1ab430c8667095614fc253402fa1ca0c741378094805700d402340238036008c00f802b117a0512015c02f001e02a4015402f801e00b4015c001004600ac8634023801e008423c80230106075c0178203006200cc0c6402f88f20a3c14b800f0046020c0eb802f04f200c623c828f016a003c011808303ae183401081dd0061007e00f8479001e007c0108035004602b46e7855d019900ce0348658806305b406d86408047003c01081d300ae03540ce4013822a09cc0de400f806a003c00d90cf001e004c1f480350062008c8964031806a003c89340238026008c01a800f04be09a423c86ad071a12ac081912e8047006c01a800f0026008c5f08038804700d4007801300aa05a2009c0330046003c010803508f200dc893912f00260304446805d00ae44b41a98ff50e12062a009c0350062004c08f4037801e00d48744033801e00d40f44023801e007e01a801b219d003e00f83e90046003c870804f006e053a007c021003e008c060888d0066003c0a2800121b6018c01d90e30d4a0e3425586190096439201dc1490002492c1c683a30d5203f410090e4801f008c00781208067437c00081f70289008e00f802307d200cc356847904be0e3413484ab0012404c80c8103203500ce00f80230d5a097c1c68269095600cc77c81af04ae3dfc1809140806711e41f48033035e095c05883012292040c8a540339e06040c7804023803e051402a84e4803f007c88280230066051404180dd0f0900ce0118479221a008488380e91142143476980570062442c887807f1fd1008e00d90c6803f007c00d90db024a026c01185830046015c1b5847900620cb419a4031961a48bc0d987e28047003477c801f8d5a003400f8023006203fc00d819908f23bac1d481051d2e026c3dc4031801a008c1b8801b1d8e02ac0414023824a00ac06e8031004608740088032806300ec015c00101ed007e0068021024a000486f802106d200ac058801f0ea100ae35680211df60cac19691448043008401580cf00620fa40434031804200ac06e80ae805700841f480570275008600d86ad0056008423c80510062434401e80d9008a038c14d820b101500c602880310d5a016a028c02108f2006c7638021003611e46494045868a0d341718b28804300840288045004205da028c11d0043014400d80310d5a0084059805521a2016e195813280ab06bc04140218042006c863802100a201540588369003d015601886ad065643da028c021003601c4028805500d6431a02ac0711da5014601080090d5a09047f44021804200c402880450249014602d80218042185c356803500a2185402f806c80a325a402e402180aa0084036831f06d600c403c807700160514028806e80f30084056806c80ef031c8c680e9117e00c402a802100da183418f8e9d1e06162c0ee80c880db006c01886ad005643948688107001a052c05840218d5a0da432a86070c1a008402dc00d0231008632a80350092108409580dd0041015602a800d00b63be4035c0d900b9016e0068055003600c486e8ec5017e256442284390966032c8164055a282006c01886ad0056003402a90e51d8a041c0994055806204941b586ad008a135c104834700aa01bc35a8896808b01f405581d10032088454e4031803600c402d804500bb0374041404580ba016c06c804480bb00c402d84790d5a0f6402e80cf09ae02cc10480550f8601bc036889680bb0da401880df00b64654041405b8062017402d813902ce00ac533829705c60bec0d0405d806211e4356836900ba18343038139161a033c0e9866f02d9017601a805d04ee05a202ec031006a01741f481e880bb016c23c802b00d6489c03b808315be083402e821f068e093c1be813d15ca0284069817280ef1ab4586809d040d01ae40f806a80df00ac19a406d8bf61ad4076867680d701ac06f865e80d70a3435a405d81be020c0df897302a1016e05380518d5a014402ac2db022d0146356806b161a01b2022c035223500c601a8fd1091a00c400780e6806300d47e8805d0166004409f402b808a00ac18986a9088a0fa4028805b00aa01dc14980c509fa13d4037803080ef011402086a9005611141f4804500a2016c02a807706aa080c042807b012e037415c403986d600d4246803901cd01de03c80770d5200ac22283e9008a014402d8055058208bc01a861507a2190a03cc6a9005611141f4804500a2016c02a82b5011a020a03bc6a9005611141f4804500a2016c02a82b516520b24117807701f6022a03bc6a9005611141898653006a1854346809300ee01e42b280808117037c0dd407b810a049a02dc65305ae0b340b1874d0dea1e2202ac02b07d2011402880050d52111413f802f14ce016c37c80eb00aa020c29081b900f216ec05c80a080f300d403c8357071901e62ef85ce80b71aa4015844500ee108c3488ae480ab00ac1f4804504fe014401783130ca61aa405a82950126108c3488679049601541e4864280ab015401540518d520d0c1a2922f01460c0c13f8294808b011403d802a808b0144015804500ab1aa422280350c29014602a802a808b1aa4015844506d20142015c005008a06cc19c86530d52046c02d802a80a348bc045404d8002431a022c76700820214022804d1d7a0c74868803521821aa405d832b00a101160418155245e)) (q (ReplayFast.packedGroup 5 0x74817400f8202001a005c005000e0404002800f001601041b8801702b5003e0078041000200140068003096604a4513889b074612ac3b490d480170104000800d00063b1c0208001000a003400480e1001607ec03a400b80820004003800d02260b24085902e8013003c0208001001a4352003c0410012000c002800f06c61fcc0b283bf177e001c02b8061070e2c3c0128c0f066e023c1c94009800a05140078001001a4354000800d02460004006838100163d1c061830101de0384004802309663b22006c00f001a009a002c3db000a003604d8b0d00320744048801300422e12002c005009a0f6a002c3db002a001401580ef0002439432b8001001a004473d8049097a12cc001810d025100161ed8015001e0014015800121ca007c1708c8121c229e40168003002200340298e7a805b004407c80d701e214fc7a384611f35007e000801f00223ea44028fd6800b00ac00090e5000a0dcc2a0401587b600ac1ed802f01de000405f91df005a232c0a3804900223ea40a1826d002a3e6a016c00f07b60004016402f801e0004015847f005b015c172402b801e00044634023817e21147488631113614fc079401581e2000e42a80410006000400a80131d7d005600080590006004e00a80a48007004c5868003003207445c2809b00431b74032881e800717fc302800300420a5c09a4021961a0d4413b87e280270004867400b801e006c00980270016425406e918e8017003c00580138042004c00d8371002a434401180dd017e00ac28381971bea419a015c05721c202fc8ef84e702ba2e5c5e88fcf032e3ea2011c37100360054868801301ba008c0cb81308043005401080dd0026006c1b890d10056065c054823920c500ae00d802101ba004c011850709ce015c870810f017a3f3a011c0991d7d0086007801300360dc401390d10042425486691f7032e05042254021801e002e1b8801b004e43440098021032e112c2a78109001e009c84e800b025900860078027003602ea00fc05721c1004e00d8371001e037400980f5002b003c00f80268027003c06e801500261aac01080a9003e185486c90d1088a01ca010c00f004e4352009c00f032e037400980e5230e007c8688ec320c2439418388c904ba0224869401f80c200540e8809b0ff21b740a880d10375004e0078027026e4194761811121c9003e00780230302299c00f860d0025007e015801f0042010c0254021804200bc32c86ad00460b34533800f00560fa45768b9d07a20c3c018827f005a02a2018c3551c9a00fa015c02f0d5a007c015814d21a100be015802121be04bc870802f0046299c13481810592) (q (ReplayFast.packedGroup 2 0x3445e8007000a04040018041000a00340008011001e3d1c0cb800900820014006800b01de08e4009400f801e0104006800b01de000486f823b1d8d004e020800d00024192008c00500120104006800b01de0004003802900cd003e0028011001e000a008c00500820034004800b01de000418080e11e8e) (ReplayFast.packedGroup 0 0x36)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36528 : (runProg 6 (evenMask 217) (s36528,get4 s36528 0) p36528).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H3_R1.H1 := by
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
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
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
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
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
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
  have Z883 := (m.sepC 17 (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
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
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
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
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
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
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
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
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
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
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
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
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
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
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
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
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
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
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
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
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2468 := (m.upC 47 0 [39, 63] (by decide))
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
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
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
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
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
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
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
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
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
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3146 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3164 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3224 := (m.upC 62 0 [60, 58, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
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
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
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
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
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
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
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
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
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
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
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
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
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
  have Z5914 := (m.poolC false [33] [15, 63] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [15, 63] 0 1 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5938 := (m.poolC false [54] [15, 63] 0 1 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 53] [15] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [63] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 12] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6193 := (m.poolC false [9, 33] [15] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6195 := (m.poolC false [9, 33] [63] 0 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [15] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6217 := (m.poolC false [9, 54] [15] 0 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [15] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [63] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [15] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 60] [63] 0 1 (by decide))
  have Z6236 := (m.poolC false [10, 12] [63] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6333 := (m.poolC false [12, 54] [15] 0 0 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6385 := (m.poolC false [17, 54] [15] 0 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [15] 1 0 (by decide))
  have Z6387 := (m.poolC false [17, 54] [63] 0 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [15] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [15] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [15] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6553 := (m.poolC false [33, 54] [15] 0 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [15] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6585 := (m.poolC false [34, 54] [15] 0 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 54] [63] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6637 := (m.poolC false [40, 54] [15] 0 0 (by decide))
  have Z6638 := (m.poolC false [40, 54] [15] 1 0 (by decide))
  have Z6639 := (m.poolC false [40, 54] [63] 0 0 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [15] 1 0 (by decide))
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
  have Z6689 := (m.poolC false [54, 57] [15] 0 0 (by decide))
  have Z6690 := (m.poolC false [54, 57] [15] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [15] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 60] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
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
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 60] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 60] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 60] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 60] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  intro h2 h3 h9 h21 h50 h51 h55 h57 h68 h73 h74 h85 h89 h114 h119 h126
  have u2 := posOk (f:=f) (i:=2) ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mpr h2)
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u5 := (R u2 (R u1 Z4 1) 2)
  have u17 := (R u2 (R u1 Z6 1) 2)
  have u33 := (R u2 (R u1 Z7 1) 2)
  have u66 := (R u2 Z35 2)
  have u4 := (R u68 Z141 68)
  have u25 := (R u89 Z1254 89)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u81 := (R u113 (R u89 (R u65 Z876 65) 89) 113)
  have good : Claims4 f s36528 := ⟨⟨⟨⟨⟨⟨(R u65 Z24 65),Z3510,(R Z7267 u74 74),(R u65 Z24 65)⟩,⟨Z1134,Z5063,Z1134,Z1134⟩,⟨Z1931,Z5643,Z1931,Z1931⟩,⟨(R u113 Z2515 113),(R (R Z6588 u55 55) u119 119),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z308,Z3719,Z7468,Z308⟩,⟨Z1360,Z5179,Z1360,Z1360⟩,⟨(R u112 Z2067 112),Z5815,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z2852,(R Z6909 u74 74),Z2852,Z2852⟩⟩,⟨⟨(R Z591 u4 4),Z4512,(R (R Z7750 u55 55) u119 119),(R Z591 u4 4)⟩,⟨(R u96 Z1557 96),Z5293,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2229,(R Z6104 u74 74),Z2229,Z2229⟩,⟨Z3049,(R (R Z7031 u55 55) u119 119),Z3049,Z3049⟩⟩,⟨⟨Z777,(R Z4892 u126 126),Z777,Z777⟩,⟨Z1765,Z5459,Z1765,Z1765⟩,⟨(R u48 Z2351 48),(R (R Z6333 u55 55) u119 119),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3253,Z7160,Z3253,Z3253⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3572,Z7297,(R u65 Z127 65)⟩,⟨Z1191,Z5083,Z1191,Z1191⟩,⟨Z1960,Z5697,Z1960,Z1960⟩,⟨(R (R Z2649 u50 50) u51 51),Z6636,(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩⟩,⟨⟨Z350,Z3794,Z7523,Z350⟩,⟨(R u89 Z1402 89),Z5200,(R u89 Z1402 89),(R u89 Z1402 89)⟩,⟨Z2130,(R Z5852 u126 126),Z2130,Z2130⟩,⟨(R u113 (R u89 Z2928 89) 113),Z6932,(R u113 (R u89 Z2928 89) 113),(R u113 (R u89 Z2928 89) 113)⟩⟩,⟨⟨Z660,Z4757,Z7775,Z660⟩,⟨(R u96 Z1601 96),Z5332,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2254 48),Z6166,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3092,(R Z7052 u74 74),Z3092,Z3092⟩⟩,⟨⟨(R (R (R Z934 u66 66) u81 81) u114 114),Z4926,(R (R (R Z934 u66 66) u81 81) u114 114),(R (R (R Z934 u66 66) u81 81) u114 114)⟩,⟨Z1817,Z5503,Z1817,Z1817⟩,⟨(R u48 Z2403 48),(R (R Z6386 u55 55) u119 119),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3326,(R Z7180 u74 74),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u68 (R Z191 u66 66) 68),Z3645,Z7371,(R u68 (R Z191 u66 66) 68)⟩,⟨(R u32 Z1221 32),Z5116,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z1990,Z5731,Z1990,Z1990⟩,⟨(R Z2678 u114 114),(R (R Z6676 u55 55) u119 119),(R Z2678 u114 114),(R Z2678 u114 114)⟩⟩,⟨⟨Z403,Z3857,Z7588,Z403⟩,⟨(R u96 Z1452 96),Z5230,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2156,Z5914,Z2156,Z2156⟩,⟨Z2988,Z6963,Z2988,Z2988⟩⟩,⟨⟨Z694,Z4793,(R (R Z7804 u55 55) u119 119),Z694⟩,⟨(R u32 Z1642 32),Z5373,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨Z2300,(R Z6208 u74 74),Z2300,Z2300⟩,⟨(R Z3130 u57 57),(R (R Z7091 u55 55) u119 119),(R Z3130 u57 57),(R Z3130 u57 57)⟩⟩,⟨⟨(R Z986 u81 81),Z4972,(R Z986 u81 81),(R Z986 u81 81)⟩,⟨(R u68 Z1851 68),Z5547,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u112 Z2435 112),(R (R Z6436 u55 55) u119 119),(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3397,(R Z7206 u74 74),Z3397,Z3397⟩⟩⟩,⟨⟨⟨Z267,Z3672,Z7416,Z267⟩,⟨(R u89 (R Z1302 u81 81) 89),Z5152,(R u89 (R Z1302 u81 81) 89),(R u89 (R Z1302 u81 81) 89)⟩,⟨(R Z2029 u119 119),Z5758,(R Z2029 u119 119),(R Z2029 u119 119)⟩,⟨Z2750,(R Z6884 u74 74),Z2750,Z2750⟩⟩,⟨⟨Z545,Z3876,(R (R Z7627 u55 55) u119 119),Z545⟩,⟨(R u89 Z1511 89),Z5261,(R u89 Z1511 89),(R u89 Z1511 89)⟩,⟨Z2193,Z6064,Z2193,Z2193⟩,⟨Z3029,Z7008,Z3029,Z3029⟩⟩,⟨⟨Z741,(R Z4847 u126 126),(R (R Z7845 u55 55) u119 119),Z741⟩,⟨(R u96 Z1658 96),Z5402,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨Z2331,(R (R Z6278 u55 55) u119 119),Z2331,Z2331⟩,⟨Z3175,(R (R Z7141 u55 55) u119 119),Z3175,Z3175⟩⟩,⟨⟨Z1028,(R Z5034 u126 126),Z1028,Z1028⟩,⟨(R (R Z1897 u5 5) u33 33),Z5574,(R (R Z1897 u5 5) u33 33),(R (R Z1897 u5 5) u33 33)⟩,⟨(R u112 Z2475 112),Z6552,(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3451,(R Z7249 u74 74),Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z40 1) 2),Z3517,(R Z7271 u74 74),(R u2 (R u1 Z40 1) 2)⟩,⟨Z1140,Z5067,Z1140,Z1140⟩,⟨Z1943,(R Z5670 u126 126),Z1943,Z1943⟩,⟨(R u113 Z2603 113),Z6602,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R (R Z321 u3 3) u5 5),Z3759,(R (R Z7475 u55 55) u119 119),(R (R Z321 u3 3) u5 5)⟩,⟨(R Z1381 u25 25),Z5184,(R Z1381 u25 25),(R Z1381 u25 25)⟩,⟨(R u112 Z2074 112),(R Z5826 u126 126),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R Z2865 u55 55),(R (R (R Z6913 u55 55) u74 74) u119 119),(R Z2865 u55 55),(R Z2865 u55 55)⟩⟩,⟨⟨Z621,Z4720,Z7760,Z621⟩,⟨(R u32 Z1573 32),Z5302,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2235,Z6118,Z2235,Z2235⟩,⟨Z3054,(R Z7037 u74 74),Z3054,Z3054⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),(R Z4903 u126 126),(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z5473,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R u48 Z2361 48),Z6344,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨(R Z3262 u119 119),Z7164,(R Z3262 u119 119),(R Z3262 u119 119)⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3591,Z7311,(R u68 Z172 68)⟩,⟨(R (R Z1198 u85 85) u119 119),Z5096,(R (R Z1198 u85 85) u119 119),(R (R Z1198 u85 85) u119 119)⟩,⟨Z1967,Z5704,Z1967,Z1967⟩,⟨Z2660,(R (R Z6640 u55 55) u119 119),Z2660,Z2660⟩⟩,⟨⟨Z356,Z3826,Z7532,Z356⟩,⟨(R u32 Z1420 32),Z5204,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R Z2135 u73 73),Z5859,(R Z2135 u73 73),(R Z2135 u73 73)⟩,⟨(R u113 Z2936 113),Z6943,(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨(R Z667 u73 73),Z4764,(R (R Z7787 u55 55) u119 119),(R Z667 u73 73)⟩,⟨(R u96 Z1605 96),Z5337,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u48 Z2261 48),(R Z6174 u74 74),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3105,Z7062,Z3105,Z3105⟩⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z4931,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨Z1821,Z5513,Z1821,Z1821⟩,⟨(R u48 Z2407 48),Z6396,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3335,(R Z7189 u74 74),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3652,Z7376,(R u65 Z227 65)⟩,⟨(R u96 Z1236 96),Z5132,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2004,Z5739,Z2004,Z2004⟩,⟨(R u49 Z2687 49),Z6686,(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨(R u2 Z474 2),Z3862,Z7594,(R u2 Z474 2)⟩,⟨Z1466,Z5242,Z1466,Z1466⟩,⟨Z2164,(R (R Z5938 u55 55) u119 119),Z2164,Z2164⟩,⟨(R (R Z2998 u114 114) u126 126),Z6969,(R (R Z2998 u114 114) u126 126),(R (R Z2998 u114 114) u126 126)⟩⟩,⟨⟨Z706,Z4804,(R (R Z7812 u55 55) u119 119),Z706⟩,⟨(R u96 Z1646 96),(R Z5380 u126 126),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2310,(R (R (R Z6217 u55 55) u74 74) u119 119),Z2310,Z2310⟩,⟨Z3151,Z7128,Z3151,Z3151⟩⟩,⟨⟨(R Z1014 u4 4),Z4994,(R Z1014 u4 4),(R Z1014 u4 4)⟩,⟨Z1856,Z5559,Z1856,Z1856⟩,⟨(R u48 Z2457 48),Z6444,(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3428,(R (R (R Z7211 u55 55) u74 74) u119 119),Z3428,Z3428⟩⟩⟩,⟨⟨⟨Z282,Z3699,Z7444,Z282⟩,⟨Z1307,Z5160,Z1307,Z1307⟩,⟨(R u48 Z2038 48),(R Z5772 u126 126),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R Z2757 u50 50),Z6894,(R Z2757 u50 50),(R Z2757 u50 50)⟩⟩,⟨⟨Z556,Z3880,(R (R Z7737 u55 55) u119 119),Z556⟩,⟨(R u32 Z1521 32),Z5265,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2204,Z6072,Z2204,Z2204⟩,⟨Z3033,Z7013,Z3033,Z3033⟩⟩,⟨⟨Z746,Z4854,Z746,Z746⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5410 u126 126),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2335,Z6290,Z2335,Z2335⟩,⟨Z3182,Z7145,Z3182,Z3182⟩⟩,⟨⟨(R u21 Z1044 21),Z5043,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨Z1906,(R Z5579 u126 126),Z1906,Z1906⟩,⟨(R u112 Z2479 112),Z6560,(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3458,(R (R (R Z7253 u55 55) u74 74) u119 119),Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z44 1) 2),Z3524,(R Z7277 u74 74),(R u2 (R u1 Z44 1) 2)⟩,⟨(R Z1145 u85 85),(R Z5071 u126 126),(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨Z1951,Z5680,Z1951,Z1951⟩,⟨(R u113 Z2616 113),(R (R Z6614 u55 55) u119 119),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z333,Z3763,(R (R Z7485 u55 55) u119 119),Z333⟩,⟨(R u89 Z1389 89),(R Z5188 u126 126),(R u89 Z1389 89),(R u89 Z1389 89)⟩,⟨(R (R Z2104 u33 33) u57 57),(R Z5833 u126 126),(R (R Z2104 u33 33) u57 57),(R (R Z2104 u33 33) u57 57)⟩,⟨Z2882,Z6919,Z2882,Z2882⟩⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z4737,Z7766,(R (R Z643 u5 5) u9 9)⟩,⟨(R u32 Z1577 32),Z5306,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨Z2239,Z6134,Z2239,Z2239⟩,⟨Z3073,(R Z7044 u74 74),Z3073,Z3073⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4910,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1797,(R Z5479 u126 126),Z1797,Z1797⟩,⟨(R u112 Z2375 112),Z6362,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R (R Z7168 u55 55) u119 119),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩⟩,⟨⟨⟨(R u68 Z177 68),Z3616,Z7353,(R u68 Z177 68)⟩,⟨(R u32 Z1206 32),Z5106,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z1971,(R Z5715 u126 126),Z1971,Z1971⟩,⟨Z2664,Z6652,Z2664,Z2664⟩⟩,⟨⟨(R Z378 u4 4),Z3830,(R (R Z7542 u55 55) u119 119),(R Z378 u4 4)⟩,⟨(R u32 Z1431 32),Z5217,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2142,Z5865,Z2142,Z2142⟩,⟨Z2958,Z6950,Z2958,Z2958⟩⟩,⟨⟨Z676,Z4769,(R (R Z7793 u55 55) u119 119),Z676⟩,⟨(R u32 Z1628 32),Z5356,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u112 Z2275 112),(R Z6193 u74 74),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3113,Z7072,Z3113,Z3113⟩⟩,⟨⟨Z970,Z4936,Z970,Z970⟩,⟨Z1832,Z5529,Z1832,Z1832⟩,⟨(R u48 Z2411 48),Z6418,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3375,(R Z7196 u74 74),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R Z244 u85 85),Z3658,Z7391,(R Z244 u85 85)⟩,⟨(R u96 Z1244 96),Z5137,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2016,Z5746,Z2016,Z2016⟩,⟨(R u49 (R u21 Z2700 21) 49),(R (R Z6692 u55 55) u119 119),(R u49 (R u21 Z2700 21) 49),(R u49 (R u21 Z2700 21) 49)⟩⟩,⟨⟨Z512,Z3868,(R (R Z7608 u55 55) u119 119),Z512⟩,⟨(R u21 Z1486 21),Z5251,(R u21 Z1486 21),(R u21 Z1486 21)⟩,⟨Z2176,(R Z6034 u74 74),Z2176,Z2176⟩,⟨Z3009,Z6996,Z3009,Z3009⟩⟩,⟨⟨(R Z723 u74 74),Z4814,Z7817,(R Z723 u74 74)⟩,⟨(R u96 Z1650 96),Z5390,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨Z2314,(R Z6224 u74 74),Z2314,Z2314⟩,⟨(R Z3155 u126 126),(R (R Z7133 u55 55) u119 119),(R Z3155 u126 126),(R Z3155 u126 126)⟩⟩,⟨⟨(R u68 Z1018 68),(R Z5000 u126 126),(R u68 Z1018 68),(R u68 Z1018 68)⟩,⟨(R u68 Z1860 68),Z5563,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u48 Z2465 48),Z6534,(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3434,(R Z7218 u74 74),Z3434,Z3434⟩⟩⟩,⟨⟨⟨Z289,Z3706,Z7451,Z289⟩,⟨Z1333,Z5167,Z1333,Z1333⟩,⟨(R u48 Z2045 48),(R Z5788 u126 126),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2770,Z6899,Z2770,Z2770⟩⟩,⟨⟨(R Z560 u73 73),Z3884,Z7741,(R Z560 u73 73)⟩,⟨(R u32 Z1532 32),Z5273,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2214,Z6081,Z2214,Z2214⟩,⟨Z3041,(R (R Z7018 u55 55) u119 119),Z3041,Z3041⟩⟩,⟨⟨Z767,Z4868,Z767,Z767⟩,⟨(R u2 Z1727 2),(R Z5417 u126 126),(R u2 Z1727 2),(R u2 Z1727 2)⟩,⟨Z2340,Z6310,Z2340,Z2340⟩,⟨Z3224,Z7151,Z3224,Z3224⟩⟩,⟨⟨Z1095,(R Z5052 u126 126),Z1095,Z1095⟩,⟨Z1919,Z5583,Z1919,Z1919⟩,⟨(R u112 Z2483 112),Z6572,(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3465,(R Z7257 u74 74),Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3533,(R (R (R Z7287 u55 55) u74 74) u119 119),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u21 Z1159 21),Z5078,(R u21 Z1159 21),(R u21 Z1159 21)⟩,⟨Z1956,Z5687,Z1956,Z1956⟩,⟨Z2645,Z6622,Z2645,Z2645⟩⟩,⟨⟨Z344,Z3769,Z7494,Z344⟩,⟨(R u89 Z1398 89),Z5194,(R u89 Z1398 89),(R u89 Z1398 89)⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),Z5842,(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨Z2892,Z6925,Z2892,Z2892⟩⟩,⟨⟨Z653,Z4745,Z7771,Z653⟩,⟨(R u32 Z1581 32),(R Z5312 u126 126),(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u48 Z2243 48),Z6152,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3078,(R Z7048 u74 74),Z3078,Z3078⟩⟩,⟨⟨Z920,Z4917,Z920,Z920⟩,⟨Z1812,(R Z5497 u126 126),Z1812,Z1812⟩,⟨(R u112 Z2387 112),Z6376,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨(R u112 (R u96 Z3310 96) 112),(R Z7174 u74 74),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩⟩,⟨⟨⟨(R u68 Z187 68),Z3620,Z7361,(R u68 Z187 68)⟩,⟨(R u32 Z1215 32),Z5110,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z1977,(R Z5723 u126 126),Z1977,Z1977⟩,⟨Z2674,Z6664,Z2674,Z2674⟩⟩,⟨⟨(R u68 Z385 68),Z3847,(R (R Z7557 u55 55) u119 119),(R u68 Z385 68)⟩,⟨(R u96 Z1445 96),Z5224,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2146,(R Z5869 u126 126),Z2146,Z2146⟩,⟨(R (R Z2967 u50 50) u57 57),(R (R Z6955 u55 55) u119 119),(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩⟩,⟨⟨Z680,Z4777,Z7798,Z680⟩,⟨(R u32 Z1636 32),Z5362,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u112 Z2285 112),(R Z6198 u74 74),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3120,Z7079,Z3120,Z3120⟩⟩,⟨⟨Z980,(R Z4950 u126 126),Z980,Z980⟩,⟨Z1845,(R Z5540 u126 126),Z1845,Z1845⟩,⟨(R u112 Z2431 112),Z6426,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3392,(R Z7200 u74 74),Z3392,Z3392⟩⟩⟩,⟨⟨⟨Z263,Z3665,Z7404,Z263⟩,⟨(R u89 Z1281 89),Z5144,(R u89 Z1281 89),(R u89 Z1281 89)⟩,⟨Z2025,(R Z5750 u126 126),Z2025,Z2025⟩,⟨(R (R Z2731 u85 85) u119 119),(R (R Z6700 u55 55) u119 119),(R (R Z2731 u85 85) u119 119),(R (R Z2731 u85 85) u119 119)⟩⟩,⟨⟨Z531,Z3872,Z7616,Z531⟩,⟨Z1502,Z5257,Z1502,Z1502⟩,⟨(R Z2185 u74 74),Z6048,(R Z2185 u74 74),(R Z2185 u74 74)⟩,⟨(R (R Z3023 u51 51) u57 57),Z7000,(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨Z737,Z4820,Z7824,Z737⟩,⟨(R u96 Z1654 96),Z5396,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨Z2327,Z6236,Z2327,Z2327⟩,⟨Z3164,Z7137,Z3164,Z3164⟩⟩,⟨⟨(R u68 Z1023 68),Z5017,(R u68 Z1023 68),(R u68 Z1023 68)⟩,⟨Z1871,Z5568,Z1871,Z1871⟩,⟨(R u48 Z2471 48),Z6542,(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3445,(R (R (R Z7223 u55 55) u74 74) u119 119),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R Z296 u66 66),Z3712,Z7455,(R Z296 u66 66)⟩,⟨(R u89 Z1340 89),Z5173,(R u89 Z1340 89),(R u89 Z1340 89)⟩,⟨(R u112 Z2058 112),Z5810,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R Z2783 u114 114),(R Z6903 u74 74),(R Z2783 u114 114),(R Z2783 u114 114)⟩⟩,⟨⟨Z565,Z4172,Z7745,Z565⟩,⟨(R u96 Z1546 96),Z5285,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2224,Z6092,Z2224,Z2224⟩,⟨Z3045,(R (R Z7023 u55 55) u119 119),Z3045,Z3045⟩⟩,⟨⟨Z772,(R Z4881 u126 126),Z772,Z772⟩,⟨(R Z1759 u114 114),(R Z5429 u126 126),(R Z1759 u114 114),(R Z1759 u114 114)⟩,⟨Z2344,Z6320,Z2344,Z2344⟩,⟨(R Z3235 u55 55),Z7156,(R Z3235 u55 55),(R Z3235 u55 55)⟩⟩,⟨⟨(R u21 Z1104 21),Z5058,(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨Z1924,Z5597,Z1924,Z1924⟩,⟨(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),Z6584,(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57)⟩,⟨Z3500,(R Z7263 u74 74),Z3500,Z3500⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z27 65),Z3512,(R (R (R Z7268 u55 55) u74 74) u119 119),(R u65 Z27 65)⟩,⟨Z1137,Z5064,Z1137,Z1137⟩,⟨Z1932,Z5649,Z1932,Z1932⟩,⟨(R u113 Z2516 113),Z6592,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z309,Z3738,Z7469,Z309⟩,⟨Z1369,(R Z5181 u126 126),Z1369,Z1369⟩,⟨(R u112 Z2070 112),(R Z5816 u126 126),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z2853,(R Z6910 u74 74),Z2853,Z2853⟩⟩,⟨⟨(R u68 Z600 68),Z4536,Z7753,(R u68 Z600 68)⟩,⟨(R u96 Z1559 96),Z5294,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2230,Z6112,Z2230,Z2230⟩,⟨Z3050,(R (R Z7032 u55 55) u119 119),Z3050,Z3050⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),(R Z4899 u126 126),(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1770,(R Z5462 u126 126),Z1770,Z1770⟩,⟨(R u48 Z2352 48),(R (R Z6334 u55 55) u119 119),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨(R Z3258 u119 119),Z7161,(R Z3258 u119 119),(R Z3258 u119 119)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3575,Z7302,(R u65 Z128 65)⟩,⟨(R Z1195 u85 85),(R Z5086 u126 126),(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨Z1962,Z5698,Z1962,Z1962⟩,⟨(R (R Z2651 u50 50) u51 51),(R (R Z6637 u55 55) u119 119),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩⟩,⟨⟨Z351,Z3810,Z7524,Z351⟩,⟨Z1411,Z5201,Z1411,Z1411⟩,⟨(R Z2131 u73 73),Z5853,(R Z2131 u73 73),(R Z2131 u73 73)⟩,⟨(R u113 Z2930 113),Z6939,(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨Z664,Z4760,(R (R Z7778 u55 55) u119 119),Z664⟩,⟨(R u96 Z1602 96),Z5333,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u48 Z2255 48),Z6168,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3101,Z7054,Z3101,Z3101⟩⟩,⟨⟨Z936,Z4927,Z936,Z936⟩,⟨Z1818,Z5505,Z1818,Z1818⟩,⟨(R u48 Z2404 48),(R (R Z6387 u55 55) u119 119),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3328,(R (R (R Z7184 u55 55) u74 74) u119 119),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u68 (R Z193 u66 66) 68),Z3647,(R (R Z7373 u55 55) u119 119),(R u68 (R Z193 u66 66) 68)⟩,⟨(R u96 Z1229 96),Z5122,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z1995,Z5733,Z1995,Z1995⟩,⟨(R Z2680 u114 114),Z6680,(R Z2680 u114 114),(R Z2680 u114 114)⟩⟩,⟨⟨(R u2 Z470 2),Z3859,Z7589,(R u2 Z470 2)⟩,⟨(R u96 Z1456 96),(R Z5233 u126 126),(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2158,Z5922,Z2158,Z2158⟩,⟨(R (R Z2993 u114 114) u126 126),Z6964,(R (R Z2993 u114 114) u126 126),(R (R Z2993 u114 114) u126 126)⟩⟩,⟨⟨Z695,(R Z4797 u126 126),Z7807,Z695⟩,⟨(R u96 Z1643 96),Z5374,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2304,(R Z6212 u74 74),Z2304,Z2304⟩,⟨(R Z3131 u57 57),Z7097,(R Z3131 u57 57),(R Z3131 u57 57)⟩⟩,⟨⟨(R Z988 u81 81),Z4973,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1852,Z5548,Z1852,Z1852⟩,⟨(R u112 Z2436 112),Z6438,(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3399,(R Z7207 u74 74),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R Z271 u5 5),Z3675,Z7417,(R Z271 u5 5)⟩,⟨(R u89 (R (R Z1304 u73 73) u81 81) 89),Z5153,(R u89 (R (R Z1304 u73 73) u81 81) 89),(R u89 (R (R Z1304 u73 73) u81 81) 89)⟩,⟨Z2030,(R Z5759 u126 126),Z2030,Z2030⟩,⟨Z2754,Z6885,Z2754,Z2754⟩⟩,⟨⟨Z547,Z3877,(R (R Z7628 u55 55) u119 119),Z547⟩,⟨(R Z1516 u85 85),Z5262,(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨Z2201,Z6066,Z2201,Z2201⟩,⟨Z3030,Z7009,Z3030,Z3030⟩⟩,⟨⟨Z742,Z4848,Z7847,Z742⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5404,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2332,(R (R Z6280 u55 55) u119 119),Z2332,Z2332⟩,⟨Z3179,Z7142,Z3179,Z3179⟩⟩,⟨⟨(R u68 Z1029 68),Z5035,(R u68 Z1029 68),(R u68 Z1029 68)⟩,⟨Z1899,(R Z5575 u126 126),Z1899,Z1899⟩,⟨(R u112 Z2476 112),(R (R Z6553 u55 55) u119 119),(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3452,(R Z7250 u74 74),Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z41 1) 2),Z3519,(R Z7273 u74 74),(R u2 (R u1 Z41 1) 2)⟩,⟨Z1141,Z5068,Z1141,Z1141⟩,⟨Z1945,Z5671,Z1945,Z1945⟩,⟨(R u113 Z2604 113),Z6604,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R (R Z326 u3 3) u5 5),Z3760,Z7482,(R (R Z326 u3 3) u5 5)⟩,⟨(R Z1383 u25 25),(R Z5185 u126 126),(R Z1383 u25 25),(R Z1383 u25 25)⟩,⟨(R u112 Z2076 112),Z5827,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z2866,(R Z6914 u74 74),Z2866,Z2866⟩⟩,⟨⟨Z622,(R Z4724 u126 126),(R (R Z7763 u55 55) u119 119),Z622⟩,⟨(R u32 Z1574 32),Z5303,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨Z2236,Z6120,Z2236,Z2236⟩,⟨Z3060,(R Z7039 u74 74),Z3060,Z3060⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4904,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z5476,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R u48 Z2362 48),Z6348,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3264,Z7165,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3613,(R (R Z7316 u55 55) u119 119),(R u68 Z173 68)⟩,⟨(R Z1199 u119 119),Z5097,(R Z1199 u119 119),(R Z1199 u119 119)⟩,⟨Z1968,Z5706,Z1968,Z1968⟩,⟨Z2661,Z6644,Z2661,Z2661⟩⟩,⟨⟨Z357,Z3827,Z7534,Z357⟩,⟨(R u32 Z1425 32),(R Z5206 u126 126),(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2136,(R Z5862 u126 126),Z2136,Z2136⟩,⟨(R u113 (R u89 Z2937 89) 113),Z6945,(R u113 (R u89 Z2937 89) 113),(R u113 (R u89 Z2937 89) 113)⟩⟩,⟨⟨(R Z669 u73 73),(R Z4766 u126 126),Z7790,(R Z669 u73 73)⟩,⟨(R u96 Z1607 96),(R Z5338 u126 126),(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2269 112),(R Z6176 u74 74),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3107,(R (R Z7064 u55 55) u119 119),Z3107,Z3107⟩⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z4932,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨Z1824,Z5524,Z1824,Z1824⟩,⟨(R u48 Z2408 48),Z6410,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3337,(R Z7192 u74 74),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3653,(R (R Z7379 u55 55) u119 119),(R u65 Z231 65)⟩,⟨(R u96 Z1238 96),Z5133,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2007,Z5743,Z2007,Z2007⟩,⟨(R u49 (R u21 Z2688 21) 49),Z6688,(R u49 (R u21 Z2688 21) 49),(R u49 (R u21 Z2688 21) 49)⟩⟩,⟨⟨Z475,Z3863,Z7595,Z475⟩,⟨(R u21 Z1474 21),Z5247,(R u21 Z1474 21),(R u21 Z1474 21)⟩,⟨Z2165,Z5943,Z2165,Z2165⟩,⟨Z2999,Z6992,Z2999,Z2999⟩⟩,⟨⟨(R Z718 u74 74),Z4805,(R (R Z7813 u55 55) u119 119),(R Z718 u74 74)⟩,⟨(R u96 Z1647 96),Z5381,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨Z2311,(R (R (R Z6218 u55 55) u74 74) u119 119),Z2311,Z2311⟩,⟨(R Z3152 u126 126),Z7129,(R Z3152 u126 126),(R Z3152 u126 126)⟩⟩,⟨⟨(R Z1015 u4 4),Z4995,(R Z1015 u4 4),(R Z1015 u4 4)⟩,⟨(R u68 Z1857 68),Z5560,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u48 Z2460 48),Z6446,(R u48 Z2460 48),(R u48 Z2460 48)⟩,⟨Z3430,(R Z7213 u74 74),Z3430,Z3430⟩⟩⟩,⟨⟨⟨Z283,Z3701,Z7445,Z283⟩,⟨Z1324,Z5164,Z1324,Z1324⟩,⟨(R u48 Z2039 48),(R Z5777 u126 126),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R Z2759 u50 50),Z6896,(R Z2759 u50 50),(R Z2759 u50 50)⟩⟩,⟨⟨Z557,Z3881,Z7738,Z557⟩,⟨(R u32 Z1522 32),(R Z5266 u126 126),(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2205,Z6074,Z2205,Z2205⟩,⟨Z3034,Z7014,Z3034,Z3034⟩⟩,⟨⟨Z747,Z4864,Z747,Z747⟩,⟨Z1712,Z5411,Z1712,Z1712⟩,⟨Z2337,Z6294,Z2337,Z2337⟩,⟨Z3184,Z7147,Z3184,Z3184⟩⟩,⟨⟨(R u21 (R (R Z1065 u5 5) u17 17) 21),(R Z5045 u126 126),(R u21 (R (R Z1065 u5 5) u17 17) 21),(R u21 (R (R Z1065 u5 5) u17 17) 21)⟩,⟨Z1907,Z5580,Z1907,Z1907⟩,⟨(R u112 Z2480 112),Z6564,(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3460,(R Z7254 u74 74),Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z45 1) 2),Z3525,(R (R (R Z7279 u55 55) u74 74) u119 119),(R u2 (R u1 Z45 1) 2)⟩,⟨Z1147,Z5072,Z1147,Z1147⟩,⟨Z1953,Z5683,Z1953,Z1953⟩,⟨(R u113 Z2617 113),(R (R Z6616 u55 55) u119 119),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z340,Z3764,Z7491,Z340⟩,⟨(R u89 Z1390 89),Z5189,(R u89 Z1390 89),(R u89 Z1390 89)⟩,⟨(R (R Z2105 u9 9) u33 33),Z5834,(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨(R Z2887 u119 119),Z6922,(R Z2887 u119 119),(R Z2887 u119 119)⟩⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z4739,Z7767,(R (R Z644 u5 5) u9 9)⟩,⟨(R u32 Z1578 32),Z5307,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2240,Z6138,Z2240,Z2240⟩,⟨Z3074,(R Z7045 u74 74),Z3074,Z3074⟩⟩,⟨⟨Z883,Z4913,Z883,Z883⟩,⟨Z1798,Z5480,Z1798,Z1798⟩,⟨(R u112 Z2376 112),Z6368,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨(R u48 (R u32 Z3284 32) 48),Z7170,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩⟩,⟨⟨⟨(R u68 Z184 68),Z3617,Z7354,(R u68 Z184 68)⟩,⟨(R u32 Z1209 32),Z5107,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z1972,Z5716,Z1972,Z1972⟩,⟨Z2671,Z6656,Z2671,Z2671⟩⟩,⟨⟨(R Z379 u4 4),Z3831,(R (R Z7548 u55 55) u119 119),(R Z379 u4 4)⟩,⟨(R u32 Z1432 32),(R Z5220 u126 126),(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2143,(R Z5866 u126 126),Z2143,Z2143⟩,⟨Z2959,Z6951,Z2959,Z2959⟩⟩,⟨⟨Z677,Z4772,Z7795,Z677⟩,⟨(R u32 Z1629 32),Z5357,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u112 Z2279 112),(R Z6194 u74 74),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3114,Z7073,Z3114,Z3114⟩⟩,⟨⟨Z971,Z4940,Z971,Z971⟩,⟨(R Z1840 u4 4),Z5534,(R Z1840 u4 4),(R Z1840 u4 4)⟩,⟨(R u112 Z2428 112),Z6420,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3378,(R Z7197 u74 74),Z3378,Z3378⟩⟩⟩,⟨⟨⟨Z247,Z3660,(R (R Z7392 u55 55) u119 119),Z247⟩,⟨(R u96 Z1245 96),Z5138,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2018,Z5747,Z2018,Z2018⟩,⟨(R u113 Z2712 113),(R (R Z6694 u55 55) u119 119),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z518,Z3869,Z7613,Z518⟩,⟨(R Z1489 u25 25),Z5253,(R Z1489 u25 25),(R Z1489 u25 25)⟩,⟨Z2179,(R Z6036 u74 74),Z2179,Z2179⟩,⟨Z3018,(R (R Z6997 u55 55) u119 119),Z3018,Z3018⟩⟩,⟨⟨Z724,Z4817,(R (R Z7819 u55 55) u119 119),Z724⟩,⟨(R u96 Z1651 96),Z5391,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨Z2315,(R Z6228 u74 74),Z2315,Z2315⟩,⟨(R Z3156 u126 126),Z7134,(R Z3156 u126 126),(R Z3156 u126 126)⟩⟩,⟨⟨Z1019,Z5001,Z1019,Z1019⟩,⟨(R u68 Z1863 68),(R Z5564 u126 126),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u48 Z2466 48),Z6536,(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3436,(R Z7219 u74 74),Z3436,Z3436⟩⟩⟩,⟨⟨⟨Z293,Z3707,Z7452,Z293⟩,⟨(R u89 Z1335 89),Z5168,(R u89 Z1335 89),(R u89 Z1335 89)⟩,⟨(R u48 Z2047 48),Z5801,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2776,Z6900,Z2776,Z2776⟩⟩,⟨⟨(R Z561 u73 73),Z3885,Z7742,(R Z561 u73 73)⟩,⟨(R u32 Z1533 32),Z5277,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2217,Z6084,Z2217,Z2217⟩,⟨Z3042,Z7019,Z3042,Z3042⟩⟩,⟨⟨Z768,Z4875,Z768,Z768⟩,⟨(R u2 Z1730 2),Z5422,(R u2 Z1730 2),(R u2 Z1730 2)⟩,⟨Z2341,Z6312,Z2341,Z2341⟩,⟨(R Z3232 u55 55),Z7153,(R Z3232 u55 55),(R Z3232 u55 55)⟩⟩,⟨⟨(R u21 Z1099 21),Z5053,(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨Z1920,(R Z5584 u126 126),Z1920,Z1920⟩,⟨(R u112 Z2484 112),Z6574,(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3467,(R Z7258 u74 74),Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3536,(R (R (R Z7288 u55 55) u74 74) u119 119),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u21 Z1160 21),Z5080,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨Z1957,Z5689,Z1957,Z1957⟩,⟨Z2646,Z6624,Z2646,Z2646⟩⟩,⟨⟨Z347,Z3771,(R (R Z7497 u55 55) u119 119),Z347⟩,⟨(R u89 Z1399 89),Z5196,(R u89 Z1399 89),(R u89 Z1399 89)⟩,⟨Z2110,(R Z5848 u126 126),Z2110,Z2110⟩,⟨(R u113 Z2921 113),Z6926,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z654,Z4751,(R (R Z7772 u55 55) u119 119),Z654⟩,⟨(R u32 Z1582 32),Z5323,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2248 48),(R (R Z6154 u55 55) u119 119),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3080,(R (R (R Z7049 u55 55) u74 74) u119 119),Z3080,Z3080⟩⟩,⟨⟨(R (R Z931 u81 81) u114 114),Z4920,(R (R Z931 u81 81) u114 114),(R (R Z931 u81 81) u114 114)⟩,⟨Z1813,Z5500,Z1813,Z1813⟩,⟨(R u112 Z2389 112),Z6380,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3320,(R Z7175 u74 74),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u68 (R Z188 u66 66) 68),Z3632,Z7362,(R u68 (R Z188 u66 66) 68)⟩,⟨(R u32 Z1216 32),Z5111,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z1978,Z5724,Z1978,Z1978⟩,⟨(R Z2675 u114 114),Z6668,(R Z2675 u114 114),(R Z2675 u114 114)⟩⟩,⟨⟨(R u68 Z386 68),Z3852,(R (R Z7561 u55 55) u119 119),(R u68 Z386 68)⟩,⟨(R u96 Z1446 96),Z5227,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2153,Z5870,Z2153,Z2153⟩,⟨(R (R Z2968 u50 50) u57 57),Z6958,(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩⟩,⟨⟨Z688,Z4779,(R (R Z7799 u55 55) u119 119),Z688⟩,⟨(R u32 Z1638 32),Z5368,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u112 Z2286 112),(R Z6200 u74 74),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3121,Z7081,Z3121,Z3121⟩⟩,⟨⟨(R Z983 u81 81),Z4951,(R Z983 u81 81),(R Z983 u81 81)⟩,⟨Z1846,Z5541,Z1846,Z1846⟩,⟨(R u112 Z2432 112),Z6428,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3393,(R Z7201 u74 74),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u2 Z264 2),Z3666,(R (R Z7407 u55 55) u119 119),(R u2 Z264 2)⟩,⟨(R u89 Z1284 89),Z5145,(R u89 Z1284 89),(R u89 Z1284 89)⟩,⟨(R Z2026 u119 119),Z5751,(R Z2026 u119 119),(R Z2026 u119 119)⟩,⟨Z2734,Z6704,Z2734,Z2734⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z3873,(R (R Z7619 u55 55) u119 119),(R (R Z536 u3 3) u9 9)⟩,⟨(R u89 Z1504 89),Z5258,(R u89 Z1504 89),(R u89 Z1504 89)⟩,⟨(R Z2188 u74 74),Z6050,(R Z2188 u74 74),(R Z2188 u74 74)⟩,⟨(R (R Z3025 u51 51) u57 57),Z7001,(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨Z738,(R Z4824 u126 126),(R (R Z7827 u55 55) u119 119),Z738⟩,⟨(R u96 Z1655 96),Z5397,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨Z2328,Z6240,Z2328,Z2328⟩,⟨Z3165,Z7138,Z3165,Z3165⟩⟩,⟨⟨Z1024,(R Z5019 u126 126),Z1024,Z1024⟩,⟨Z1873,(R Z5570 u126 126),Z1873,Z1873⟩,⟨(R u112 Z2472 112),Z6544,(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3446,(R Z7224 u74 74),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R Z298 u66 66),Z3713,(R (R Z7457 u55 55) u119 119),(R Z298 u66 66)⟩,⟨(R u89 Z1342 89),Z5174,(R u89 Z1342 89),(R u89 Z1342 89)⟩,⟨(R u112 Z2061 112),Z5811,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R (R Z2785 u114 114) u126 126),(R Z6904 u74 74),(R (R Z2785 u114 114) u126 126),(R (R Z2785 u114 114) u126 126)⟩⟩,⟨⟨(R Z586 u4 4),Z4212,Z7746,(R Z586 u4 4)⟩,⟨(R u96 Z1547 96),Z5286,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2226,Z6098,Z2226,Z2226⟩,⟨Z3046,(R (R Z7027 u55 55) u119 119),Z3046,Z3046⟩⟩,⟨⟨Z773,Z4885,Z773,Z773⟩,⟨(R (R Z1761 u66 66) u114 114),(R Z5452 u126 126),(R (R Z1761 u66 66) u114 114),(R (R Z1761 u66 66) u114 114)⟩,⟨Z2345,Z6324,Z2345,Z2345⟩,⟨(R Z3236 u55 55),Z7157,(R Z3236 u55 55),(R Z3236 u55 55)⟩⟩,⟨⟨(R u21 Z1105 21),Z5059,(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨Z1927,Z5603,Z1927,Z1927⟩,⟨(R u113 Z2511 113),(R (R Z6585 u55 55) u119 119),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3503,(R Z7264 u74 74),Z3503,Z3503⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z30 65),Z3514,(R Z7269 u74 74),(R u65 Z30 65)⟩,⟨Z1138,Z5065,Z1138,Z1138⟩,⟨Z1934,(R Z5652 u126 126),Z1934,Z1934⟩,⟨(R u113 Z2518 113),Z6598,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z310,Z3756,Z7471,Z310⟩,⟨Z1378,Z5182,Z1378,Z1378⟩,⟨(R u112 Z2071 112),Z5817,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R Z2862 u55 55),(R Z6911 u74 74),(R Z2862 u55 55),(R Z2862 u55 55)⟩⟩,⟨⟨(R Z614 u74 74),Z4620,(R (R Z7755 u55 55) u119 119),(R Z614 u74 74)⟩,⟨(R Z1570 u126 126),Z5298,(R Z1570 u126 126),(R Z1570 u126 126)⟩,⟨Z2231,Z6114,Z2231,Z2231⟩,⟨Z3051,(R (R Z7033 u55 55) u119 119),Z3051,Z3051⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4900,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R (R Z1786 u33 33) u51 51),Z5463,(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨(R u48 Z2359 48),(R (R Z6336 u55 55) u119 119),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3260,Z7162,Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3579,(R (R Z7303 u55 55) u119 119),(R u65 Z129 65)⟩,⟨(R (R Z1196 u85 85) u119 119),Z5087,(R (R Z1196 u85 85) u119 119),(R (R Z1196 u85 85) u119 119)⟩,⟨Z1963,Z5701,Z1963,Z1963⟩,⟨(R (R Z2652 u50 50) u51 51),(R (R Z6638 u55 55) u119 119),(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩⟩,⟨⟨Z352,Z3813,(R (R Z7527 u55 55) u119 119),Z352⟩,⟨(R u32 Z1418 32),Z5202,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R Z2133 u73 73),Z5857,(R Z2133 u73 73),(R Z2133 u73 73)⟩,⟨(R u113 Z2933 113),Z6941,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R Z665 u73 73),Z4761,Z7781,(R Z665 u73 73)⟩,⟨(R u96 Z1603 96),Z5334,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2259 48),(R Z6170 u74 74),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3103,Z7058,Z3103,Z3103⟩⟩,⟨⟨Z941,Z4929,Z941,Z941⟩,⟨Z1819,Z5507,Z1819,Z1819⟩,⟨(R u48 Z2405 48),(R (R Z6388 u55 55) u119 119),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3331,(R Z7186 u74 74),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3649,Z7374,(R u65 Z221 65)⟩,⟨(R u96 Z1232 96),Z5127,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R Z2001 u55 55),Z5734,(R Z2001 u55 55),(R Z2001 u55 55)⟩,⟨Z2681,Z6682,Z2681,Z2681⟩⟩,⟨⟨Z471,Z3860,Z7590,Z471⟩,⟨(R u96 Z1457 96),Z5234,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2159,Z5930,Z2159,Z2159⟩,⟨(R (R Z2994 u114 114) u126 126),Z6965,(R (R Z2994 u114 114) u126 126),(R (R Z2994 u114 114) u126 126)⟩⟩,⟨⟨Z697,Z4799,(R (R Z7808 u55 55) u119 119),Z697⟩,⟨(R u96 Z1644 96),Z5376,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2306,(R Z6214 u74 74),Z2306,Z2306⟩,⟨Z3146,Z7100,Z3146,Z3146⟩⟩,⟨⟨Z989,Z4975,Z989,Z989⟩,⟨(R u68 Z1853 68),(R Z5549 u126 126),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u112 Z2437 112),Z6440,(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3424,(R Z7208 u74 74),Z3424,Z3424⟩⟩⟩,⟨⟨⟨Z276,Z3677,(R (R Z7419 u55 55) u119 119),Z276⟩,⟨(R u89 (R (R Z1305 u73 73) u81 81) 89),(R Z5155 u126 126),(R u89 (R (R Z1305 u73 73) u81 81) 89),(R u89 (R (R Z1305 u73 73) u81 81) 89)⟩,⟨(R u48 Z2032 48),Z5760,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R Z2755 u50 50),Z6891,(R Z2755 u50 50),(R Z2755 u50 50)⟩⟩,⟨⟨Z548,Z3878,(R (R Z7629 u55 55) u119 119),Z548⟩,⟨Z1519,Z5263,Z1519,Z1519⟩,⟨Z2202,Z6068,Z2202,Z2202⟩,⟨Z3031,Z7011,Z3031,Z3031⟩⟩,⟨⟨Z743,Z4850,Z7848,Z743⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5406 u126 126),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2333,Z6284,Z2333,Z2333⟩,⟨Z3180,Z7143,Z3180,Z3180⟩⟩,⟨⟨(R u68 Z1031 68),Z5036,(R u68 Z1031 68),(R u68 Z1031 68)⟩,⟨Z1901,Z5576,Z1901,Z1901⟩,⟨(R u112 Z2477 112),(R (R Z6554 u55 55) u119 119),(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3455,(R Z7251 u74 74),Z3455,Z3455⟩⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z42 1) 2),Z3521,(R (R (R Z7274 u55 55) u74 74) u119 119),(R u2 (R u1 Z42 1) 2)⟩,⟨(R Z1142 u85 85),Z5069,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨Z1948,(R Z5678 u126 126),Z1948,Z1948⟩,⟨(R u113 Z2605 113),Z6608,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z329,Z3761,(R (R Z7483 u55 55) u119 119),Z329⟩,⟨Z1385,Z5186,Z1385,Z1385⟩,⟨Z2083,(R Z5830 u126 126),Z2083,Z2083⟩,⟨Z2878,(R Z6915 u74 74),Z2878,Z2878⟩⟩,⟨⟨Z628,(R Z4732 u126 126),(R (R Z7764 u55 55) u119 119),Z628⟩,⟨(R u32 Z1575 32),Z5304,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2237,Z6130,Z2237,Z2237⟩,⟨Z3061,(R Z7040 u74 74),Z3061,Z3061⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4907,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z5477,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R u48 Z2363 48),Z6350,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨(R u48 (R u32 Z3274 32) 48),Z7166,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3614,Z7326,(R u68 Z174 68)⟩,⟨(R (R Z1200 u85 85) u119 119),(R Z5100 u126 126),(R (R Z1200 u85 85) u119 119),(R (R Z1200 u85 85) u119 119)⟩,⟨Z1969,(R Z5707 u126 126),Z1969,Z1969⟩,⟨Z2662,Z6646,Z2662,Z2662⟩⟩,⟨⟨(R Z375 u4 4),Z3828,(R (R Z7535 u55 55) u119 119),(R Z375 u4 4)⟩,⟨(R u32 Z1426 32),Z5211,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2139,Z5863,Z2139,Z2139⟩,⟨(R u113 (R u89 Z2939 89) 113),Z6946,(R u113 (R u89 Z2939 89) 113),(R u113 (R u89 Z2939 89) 113)⟩⟩,⟨⟨(R Z670 u73 73),Z4767,(R (R Z7791 u55 55) u119 119),(R Z670 u73 73)⟩,⟨(R u96 Z1608 96),Z5339,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2273 112),(R Z6182 u74 74),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3108,Z7065,Z3108,Z3108⟩⟩,⟨⟨Z967,Z4933,Z967,Z967⟩,⟨Z1826,Z5525,Z1826,Z1826⟩,⟨(R u48 Z2409 48),Z6412,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3339,(R Z7193 u74 74),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3654,(R (R Z7384 u55 55) u119 119),(R u65 Z233 65)⟩,⟨(R u96 Z1241 96),Z5134,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2010,Z5744,Z2010,Z2010⟩,⟨(R u49 Z2698 49),(R (R Z6689 u55 55) u119 119),(R u49 Z2698 49),(R u49 Z2698 49)⟩⟩,⟨⟨Z478,Z3864,Z7599,Z478⟩,⟨(R u21 Z1480 21),Z5248,(R u21 Z1480 21),(R u21 Z1480 21)⟩,⟨Z2167,Z6030,Z2167,Z2167⟩,⟨Z3005,Z6993,Z3005,Z3005⟩⟩,⟨⟨(R Z720 u74 74),(R Z4811 u126 126),(R (R Z7814 u55 55) u119 119),(R Z720 u74 74)⟩,⟨(R u96 Z1648 96),Z5386,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨Z2312,(R (R (R Z6220 u55 55) u74 74) u119 119),Z2312,Z2312⟩,⟨(R Z3153 u126 126),Z7131,(R Z3153 u126 126),(R Z3153 u126 126)⟩⟩,⟨⟨Z1016,Z4996,Z1016,Z1016⟩,⟨Z1858,Z5561,Z1858,Z1858⟩,⟨(R u48 Z2461 48),Z6448,(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3432,(R Z7214 u74 74),Z3432,Z3432⟩⟩⟩,⟨⟨⟨Z287,Z3703,Z7446,Z287⟩,⟨Z1327,Z5165,Z1327,Z1327⟩,⟨(R u48 Z2041 48),(R Z5784 u126 126),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z2763,(R (R Z6897 u55 55) u119 119),Z2763,Z2763⟩⟩,⟨⟨Z558,Z3882,Z7739,Z558⟩,⟨(R u32 Z1523 32),Z5267,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2208,Z6076,Z2208,Z2208⟩,⟨Z3035,Z7015,Z3035,Z3035⟩⟩,⟨⟨Z749,(R Z4866 u126 126),Z749,Z749⟩,⟨Z1723,(R Z5413 u126 126),Z1723,Z1723⟩,⟨Z2338,Z6298,Z2338,Z2338⟩,⟨Z3211,(R (R Z7148 u55 55) u119 119),Z3211,Z3211⟩⟩,⟨⟨(R u21 (R (R Z1067 u5 5) u17 17) 21),Z5046,(R u21 (R (R Z1067 u5 5) u17 17) 21),(R u21 (R (R Z1067 u5 5) u17 17) 21)⟩,⟨Z1912,Z5581,Z1912,Z1912⟩,⟨(R u112 Z2481 112),Z6568,(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3462,(R Z7255 u74 74),Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3528,(R (R (R Z7283 u55 55) u74 74) u119 119),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1148,Z5076,Z1148,Z1148⟩,⟨Z1954,(R Z5685 u126 126),Z1954,Z1954⟩,⟨(R Z2626 u119 119),Z6618,(R Z2626 u119 119),(R Z2626 u119 119)⟩⟩,⟨⟨Z341,Z3765,Z7492,Z341⟩,⟨Z1394,Z5191,Z1394,Z1394⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),(R Z5837 u126 126),(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨(R Z2890 u119 119),Z6923,(R Z2890 u119 119),(R Z2890 u119 119)⟩⟩,⟨⟨Z647,Z4743,Z7768,Z647⟩,⟨(R u32 Z1579 32),(R Z5308 u126 126),(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨Z2241,Z6142,Z2241,Z2241⟩,⟨Z3075,(R Z7046 u74 74),Z3075,Z3075⟩⟩,⟨⟨(R u2 Z895 2),Z4915,(R u2 Z895 2),(R u2 Z895 2)⟩,⟨Z1799,Z5488,Z1799,Z1799⟩,⟨(R u112 Z2378 112),Z6370,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨(R u112 (R u96 Z3300 96) 112),Z7171,(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩⟩,⟨⟨⟨(R u68 Z185 68),Z3618,(R (R Z7358 u55 55) u119 119),(R u68 Z185 68)⟩,⟨(R u32 Z1210 32),Z5108,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z1974,Z5720,Z1974,Z1974⟩,⟨Z2672,(R (R Z6658 u55 55) u119 119),Z2672,Z2672⟩⟩,⟨⟨(R u68 Z380 68),Z3832,Z7551,(R u68 Z380 68)⟩,⟨(R u96 Z1440 96),Z5221,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2144,Z5867,Z2144,Z2144⟩,⟨Z2962,Z6952,Z2962,Z2962⟩⟩,⟨⟨Z678,Z4773,Z7796,Z678⟩,⟨(R u32 Z1630 32),Z5359,(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨(R u112 Z2280 112),(R Z6195 u74 74),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3115,Z7075,Z3115,Z3115⟩⟩,⟨⟨Z972,Z4946,Z972,Z972⟩,⟨(R Z1843 u4 4),Z5536,(R Z1843 u4 4),(R Z1843 u4 4)⟩,⟨(R u112 Z2429 112),Z6422,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3385,(R (R (R Z7198 u55 55) u74 74) u119 119),Z3385,Z3385⟩⟩⟩,⟨⟨⟨Z261,Z3661,(R (R Z7394 u55 55) u119 119),Z261⟩,⟨(R u96 Z1247 96),Z5139,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2021,(R Z5748 u126 126),Z2021,Z2021⟩,⟨(R u113 Z2713 113),(R (R Z6696 u55 55) u119 119),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z519,Z3870,(R (R Z7614 u55 55) u119 119),Z519⟩,⟨(R u89 Z1498 89),Z5254,(R u89 Z1498 89),(R u89 Z1498 89)⟩,⟨Z2183,Z6044,Z2183,Z2183⟩,⟨(R (R Z3020 u51 51) u57 57),Z6998,(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩⟩,⟨⟨Z735,Z4818,Z7822,Z735⟩,⟨(R u96 Z1652 96),Z5393,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨Z2318,(R Z6230 u74 74),Z2318,Z2318⟩,⟨Z3157,Z7135,Z3157,Z3157⟩⟩,⟨⟨(R u68 Z1021 68),Z5007,(R u68 Z1021 68),(R u68 Z1021 68)⟩,⟨(R u68 Z1864 68),Z5565,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u48 Z2468 48),Z6538,(R u48 Z2468 48),(R u48 Z2468 48)⟩,⟨Z3437,(R Z7220 u74 74),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R Z294 u66 66),Z3708,Z7453,(R Z294 u66 66)⟩,⟨(R u89 Z1337 89),(R Z5170 u126 126),(R u89 Z1337 89),(R u89 Z1337 89)⟩,⟨(R u48 Z2048 48),Z5803,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R (R Z2781 u114 114) u126 126),(R Z6901 u74 74),(R (R Z2781 u114 114) u126 126),(R (R Z2781 u114 114) u126 126)⟩⟩,⟨⟨(R Z562 u73 73),Z3886,Z7743,(R Z562 u73 73)⟩,⟨(R u32 Z1534 32),Z5280,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2218,(R (R Z6086 u55 55) u119 119),Z2218,Z2218⟩,⟨Z3043,Z7021,Z3043,Z3043⟩⟩,⟨⟨Z770,Z4876,Z770,Z770⟩,⟨(R (R Z1733 u33 33) u50 50),Z5423,(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨Z2342,Z6314,Z2342,Z2342⟩,⟨(R Z3233 u55 55),(R (R Z7154 u55 55) u119 119),(R Z3233 u55 55),(R Z3233 u55 55)⟩⟩,⟨⟨(R u21 Z1101 21),(R Z5056 u126 126),(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨Z1922,Z5585,Z1922,Z1922⟩,⟨(R u112 Z2485 112),Z6580,(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3488,(R (R (R Z7261 u55 55) u74 74) u119 119),Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z125 65),Z3543,(R (R (R Z7289 u55 55) u74 74) u119 119),(R u65 Z125 65)⟩,⟨(R Z1173 u55 55),Z5081,(R Z1173 u55 55),(R Z1173 u55 55)⟩,⟨Z1958,(R Z5691 u126 126),Z1958,Z1958⟩,⟨Z2647,Z6628,Z2647,Z2647⟩⟩,⟨⟨Z348,Z3773,Z7499,Z348⟩,⟨(R u89 Z1400 89),Z5197,(R u89 Z1400 89),(R u89 Z1400 89)⟩,⟨Z2115,Z5849,Z2115,Z2115⟩,⟨(R u113 Z2924 113),(R (R Z6928 u55 55) u119 119),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z658,Z4752,Z7773,Z658⟩,⟨(R u96 Z1599 96),Z5328,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2249 48),(R (R Z6156 u55 55) u119 119),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3081,(R Z7050 u74 74),Z3081,Z3081⟩⟩,⟨⟨(R (R (R Z932 u66 66) u81 81) u114 114),Z4921,(R (R (R Z932 u66 66) u81 81) u114 114),(R (R (R Z932 u66 66) u81 81) u114 114)⟩,⟨Z1814,(R Z5501 u126 126),Z1814,Z1814⟩,⟨Z2401,Z6384,Z2401,Z2401⟩,⟨Z3322,(R Z7178 u74 74),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u68 (R Z189 u66 66) 68),Z3639,(R (R Z7366 u55 55) u119 119),(R u68 (R Z189 u66 66) 68)⟩,⟨(R u32 Z1218 32),(R Z5113 u126 126),(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z1984,Z5727,Z1984,Z1984⟩,⟨(R Z2676 u114 114),Z6670,(R Z2676 u114 114),(R Z2676 u114 114)⟩⟩,⟨⟨(R u68 Z391 68),Z3854,(R (R Z7562 u55 55) u119 119),(R u68 Z391 68)⟩,⟨(R u96 Z1450 96),Z5228,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2154,(R Z5871 u126 126),Z2154,Z2154⟩,⟨(R (R Z2970 u50 50) u57 57),Z6961,(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨Z689,Z4789,Z7802,Z689⟩,⟨(R u32 Z1639 32),(R Z5371 u126 126),(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨(R u112 Z2287 112),(R Z6202 u74 74),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3125,Z7085,Z3125,Z3125⟩⟩,⟨⟨(R Z984 u81 81),Z4960,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨Z1847,Z5543,Z1847,Z1847⟩,⟨(R u112 Z2433 112),Z6432,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3394,(R Z7202 u74 74),Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u2 Z265 2),Z3668,Z7413,(R u2 Z265 2)⟩,⟨(R u89 Z1287 89),(R Z5146 u126 126),(R u89 Z1287 89),(R u89 Z1287 89)⟩,⟨(R Z2027 u119 119),(R Z5752 u126 126),(R Z2027 u119 119),(R Z2027 u119 119)⟩,⟨Z2748,Z6708,Z2748,Z2748⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z3874,Z7621,(R (R Z538 u3 3) u9 9)⟩,⟨(R u89 Z1505 89),Z5259,(R u89 Z1505 89),(R u89 Z1505 89)⟩,⟨Z2189,Z6052,Z2189,Z2189⟩,⟨Z3026,Z7004,Z3026,Z3026⟩⟩,⟨⟨Z739,Z4841,(R (R Z7828 u55 55) u119 119),Z739⟩,⟨(R u96 Z1656 96),Z5399,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨Z2329,Z6262,Z2329,Z2329⟩,⟨Z3166,Z7139,Z3166,Z3166⟩⟩,⟨⟨(R u68 Z1025 68),Z5028,(R u68 Z1025 68),(R u68 Z1025 68)⟩,⟨(R (R Z1894 u5 5) u33 33),Z5571,(R (R Z1894 u5 5) u33 33),(R (R Z1894 u5 5) u33 33)⟩,⟨(R u112 Z2473 112),Z6548,(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3447,(R Z7225 u74 74),Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R Z299 u66 66),Z3715,Z7460,(R Z299 u66 66)⟩,⟨Z1348,Z5177,Z1348,Z1348⟩,⟨(R u112 Z2064 112),Z5813,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R (R Z2786 u114 114) u126 126),(R Z6907 u74 74),(R (R Z2786 u114 114) u126 126),(R (R Z2786 u114 114) u126 126)⟩⟩,⟨⟨Z588,Z4236,Z7747,Z588⟩,⟨(R u96 Z1548 96),Z5291,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2227,Z6100,Z2227,Z2227⟩,⟨Z3047,Z7028,Z3047,Z3047⟩⟩,⟨⟨Z774,(R Z4887 u126 126),Z774,Z774⟩,⟨(R (R Z1762 u66 66) u114 114),Z5453,(R (R Z1762 u66 66) u114 114),(R (R Z1762 u66 66) u114 114)⟩,⟨(R u48 Z2349 48),Z6328,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3249,Z7158,Z3249,Z3249⟩⟩,⟨⟨Z1121,Z5061,Z1121,Z1121⟩,⟨Z1929,Z5608,Z1929,Z1929⟩,⟨(R u113 Z2512 113),(R (R Z6586 u55 55) u119 119),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3505,(R Z7265 u74 74),Z3505,Z3505⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u73 73) u81 81),Z3515,(R Z7270 u74 74),(R (R (R (R u65 Z34 65) u66 66) u73 73) u81 81)⟩,⟨Z1139,Z5066,Z1139,Z1139⟩,⟨Z1937,Z5658,Z1937,Z1937⟩,⟨(R (R u113 (R Z2521 u81 81) 113) u114 114),Z6600,(R (R u113 (R Z2521 u81 81) 113) u114 114),(R (R u113 (R Z2521 u81 81) 113) u114 114)⟩⟩,⟨⟨Z320,Z3758,Z7473,Z320⟩,⟨Z1380,Z5183,Z1380,Z1380⟩,⟨(R u112 Z2073 112),Z5819,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R Z2864 u55 55),(R Z6912 u74 74),(R Z2864 u55 55),(R Z2864 u55 55)⟩⟩,⟨⟨Z618,(R Z4716 u126 126),(R (R Z7759 u55 55) u119 119),Z618⟩,⟨Z1572,(R Z5301 u126 126),Z1572,Z1572⟩,⟨Z2232,Z6116,Z2232,Z2232⟩,⟨Z3052,Z7035,Z3052,Z3052⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4902,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R (R Z1787 u3 3) u33 33),Z5464,(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,⟨(R u48 Z2360 48),Z6340,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨(R Z3261 u119 119),(R (R Z7163 u55 55) u119 119),(R Z3261 u119 119),(R Z3261 u119 119)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3589,Z7310,(R u65 Z130 65)⟩,⟨(R (R Z1197 u85 85) u119 119),Z5091,(R (R Z1197 u85 85) u119 119),(R (R Z1197 u85 85) u119 119)⟩,⟨Z1966,(R Z5703 u126 126),Z1966,Z1966⟩,⟨Z2659,(R (R Z6639 u55 55) u119 119),Z2659,Z2659⟩⟩,⟨⟨Z353,Z3823,Z7529,Z353⟩,⟨(R u32 Z1419 32),Z5203,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R Z2134 u73 73),(R Z5858 u126 126),(R Z2134 u73 73),(R Z2134 u73 73)⟩,⟨(R u113 (R u89 Z2934 89) 113),(R (R Z6942 u55 55) u119 119),(R u113 (R u89 Z2934 89) 113),(R u113 (R u89 Z2934 89) 113)⟩⟩,⟨⟨(R Z666 u73 73),Z4763,(R (R Z7783 u55 55) u119 119),(R Z666 u73 73)⟩,⟨(R u96 Z1604 96),Z5336,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2260 48),(R Z6172 u74 74),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3104,Z7061,Z3104,Z3104⟩⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z4930,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨Z1820,(R Z5508 u126 126),Z1820,Z1820⟩,⟨(R u48 Z2406 48),Z6392,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3333,(R Z7188 u74 74),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3651,Z7375,(R u65 Z225 65)⟩,⟨(R u96 Z1235 96),Z5131,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R Z2002 u55 55),Z5738,(R Z2002 u55 55),(R Z2002 u55 55)⟩,⟨(R u49 Z2686 49),Z6684,(R u49 Z2686 49),(R u49 Z2686 49)⟩⟩,⟨⟨Z472,Z3861,(R (R Z7593 u55 55) u119 119),Z472⟩,⟨(R u96 Z1458 96),Z5236,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2162,Z5934,Z2162,Z2162⟩,⟨(R (R Z2997 u114 114) u126 126),(R (R Z6967 u55 55) u119 119),(R (R Z2997 u114 114) u126 126),(R (R Z2997 u114 114) u126 126)⟩⟩,⟨⟨Z705,Z4802,Z7811,Z705⟩,⟨(R u96 Z1645 96),Z5378,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨Z2308,(R Z6216 u74 74),Z2308,Z2308⟩,⟨Z3147,(R (R Z7103 u55 55) u119 119),Z3147,Z3147⟩⟩,⟨⟨Z993,Z4992,Z993,Z993⟩,⟨(R u68 Z1854 68),(R Z5557 u126 126),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u48 Z2456 48),Z6442,(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3427,(R Z7210 u74 74),Z3427,Z3427⟩⟩⟩,⟨⟨⟨Z277,Z3680,Z7421,Z277⟩,⟨(R u89 (R (R Z1306 u73 73) u81 81) 89),Z5156,(R u89 (R (R Z1306 u73 73) u81 81) 89),(R u89 (R (R Z1306 u73 73) u81 81) 89)⟩,⟨(R u48 Z2035 48),(R Z5766 u126 126),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R Z2756 u50 50),Z6893,(R Z2756 u50 50),(R Z2756 u50 50)⟩⟩,⟨⟨Z555,Z3879,Z7733,Z555⟩,⟨(R u32 Z1520 32),Z5264,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2203,Z6070,Z2203,Z2203⟩,⟨Z3032,(R (R Z7012 u55 55) u119 119),Z3032,Z3032⟩⟩,⟨⟨Z745,Z4853,(R (R Z7849 u55 55) u119 119),Z745⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5407,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2334,Z6288,Z2334,Z2334⟩,⟨Z3181,Z7144,Z3181,Z3181⟩⟩,⟨⟨Z1037,Z5041,Z1037,Z1037⟩,⟨Z1905,Z5578,Z1905,Z1905⟩,⟨(R u112 Z2478 112),(R (R Z6556 u55 55) u119 119),(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3456,(R Z7252 u74 74),Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z43 1) 2),Z3522,(R Z7275 u74 74),(R u2 (R u1 Z43 1) 2)⟩,⟨(R Z1143 u85 85),Z5070,(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨Z1950,Z5679,Z1950,Z1950⟩,⟨(R u113 Z2615 113),Z6612,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z330,Z3762,(R (R Z7484 u55 55) u119 119),Z330⟩,⟨(R u89 Z1388 89),Z5187,(R u89 Z1388 89),(R u89 Z1388 89)⟩,⟨Z2084,Z5831,Z2084,Z2084⟩,⟨Z2879,(R Z6916 u74 74),Z2879,Z2879⟩⟩,⟨⟨Z634,Z4734,(R (R Z7765 u55 55) u119 119),Z634⟩,⟨(R u32 Z1576 32),(R Z5305 u126 126),(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2238,Z6132,Z2238,Z2238⟩,⟨Z3066,(R Z7043 u74 74),Z3066,Z3066⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4909,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1796,Z5478,Z1796,Z1796⟩,⟨(R u48 Z2364 48),Z6352,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R (R Z7167 u55 55) u119 119),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩⟩,⟨⟨⟨(R u68 Z175 68),Z3615,(R (R Z7328 u55 55) u119 119),(R u68 Z175 68)⟩,⟨Z1201,Z5101,Z1201,Z1201⟩,⟨Z1970,Z5712,Z1970,Z1970⟩,⟨Z2663,Z6648,Z2663,Z2663⟩⟩,⟨⟨Z377,Z3829,Z7537,Z377⟩,⟨(R u32 Z1430 32),Z5213,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2140,(R Z5864 u126 126),Z2140,Z2140⟩,⟨Z2946,Z6949,Z2946,Z2946⟩⟩,⟨⟨Z671,Z4768,(R (R Z7792 u55 55) u119 119),Z671⟩,⟨Z1624,Z5353,Z1624,Z1624⟩,⟨(R u112 Z2274 112),(R Z6184 u74 74),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3109,Z7067,Z3109,Z3109⟩⟩,⟨⟨Z968,(R Z4935 u126 126),Z968,Z968⟩,⟨Z1830,Z5526,Z1830,Z1830⟩,⟨(R u48 Z2410 48),Z6414,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3341,(R Z7195 u74 74),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3656,(R (R Z7388 u55 55) u119 119),(R u65 Z238 65)⟩,⟨(R u96 Z1242 96),(R Z5136 u126 126),(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2014,(R Z5745 u126 126),Z2014,Z2014⟩,⟨(R u49 (R u21 Z2699 21) 49),(R (R Z6690 u55 55) u119 119),(R u49 (R u21 Z2699 21) 49),(R u49 (R u21 Z2699 21) 49)⟩⟩,⟨⟨(R u2 Z479 2),Z3866,(R (R Z7601 u55 55) u119 119),(R u2 Z479 2)⟩,⟨(R u21 Z1481 21),Z5250,(R u21 Z1481 21),(R u21 Z1481 21)⟩,⟨Z2170,Z6032,Z2170,Z2170⟩,⟨Z3006,Z6994,Z3006,Z3006⟩⟩,⟨⟨Z721,Z4812,Z7816,Z721⟩,⟨(R u96 Z1649 96),Z5389,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2313,(R Z6222 u74 74),Z2313,Z2313⟩,⟨(R Z3154 u126 126),Z7132,(R Z3154 u126 126),(R Z3154 u126 126)⟩⟩,⟨⟨Z1017,Z4998,Z1017,Z1017⟩,⟨(R u68 Z1859 68),Z5562,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u48 Z2462 48),Z6533,(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3433,(R Z7217 u74 74),Z3433,Z3433⟩⟩⟩,⟨⟨⟨Z288,Z3704,(R (R Z7449 u55 55) u119 119),Z288⟩,⟨(R Z1329 u25 25),Z5166,(R Z1329 u25 25),(R Z1329 u25 25)⟩,⟨(R u48 Z2044 48),Z5785,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z2764,Z6898,Z2764,Z2764⟩⟩,⟨⟨(R Z559 u73 73),Z3883,Z7740,(R Z559 u73 73)⟩,⟨(R u32 Z1531 32),Z5272,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2209,Z6080,Z2209,Z2209⟩,⟨Z3037,Z7017,Z3037,Z3037⟩⟩,⟨⟨Z761,Z4867,Z761,Z761⟩,⟨(R u2 Z1725 2),Z5414,(R u2 Z1725 2),(R u2 Z1725 2)⟩,⟨Z2339,Z6300,Z2339,Z2339⟩,⟨Z3223,Z7149,Z3223,Z3223⟩⟩,⟨⟨(R u21 (R (R Z1068 u5 5) u17 17) 21),Z5051,(R u21 (R (R Z1068 u5 5) u17 17) 21),(R u21 (R (R Z1068 u5 5) u17 17) 21)⟩,⟨Z1918,(R Z5582 u126 126),Z1918,Z1918⟩,⟨(R u112 Z2482 112),Z6570,(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3463,(R Z7256 u74 74),Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3531,(R Z7284 u74 74),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u21 Z1149 21),Z5077,(R u21 Z1149 21),(R u21 Z1149 21)⟩,⟨Z1955,Z5686,Z1955,Z1955⟩,⟨Z2628,Z6620,Z2628,Z2628⟩⟩,⟨⟨Z342,Z3767,Z7493,Z342⟩,⟨(R u89 Z1397 89),(R Z5192 u126 126),(R u89 Z1397 89),(R u89 Z1397 89)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),(R Z5841 u126 126),(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨(R Z2891 u119 119),Z6924,(R Z2891 u119 119),(R Z2891 u119 119)⟩⟩,⟨⟨Z652,Z4744,Z7769,Z652⟩,⟨(R u32 Z1580 32),Z5309,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨Z2242,Z6148,Z2242,Z2242⟩,⟨Z3077,(R Z7047 u74 74),Z3077,Z3077⟩⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z4916,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨Z1801,(R Z5492 u126 126),Z1801,Z1801⟩,⟨(R u112 Z2385 112),Z6372,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨(R u112 (R u96 Z3309 96) 112),Z7172,(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩⟩,⟨⟨⟨(R u68 Z186 68),Z3619,Z7360,(R u68 Z186 68)⟩,⟨(R u32 Z1212 32),Z5109,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z1976,Z5721,Z1976,Z1976⟩,⟨Z2673,(R (R Z6660 u55 55) u119 119),Z2673,Z2673⟩⟩,⟨⟨Z382,Z3842,(R (R Z7553 u55 55) u119 119),Z382⟩,⟨(R u96 Z1444 96),Z5223,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2145,(R Z5868 u126 126),Z2145,Z2145⟩,⟨Z2965,Z6954,Z2965,Z2965⟩⟩,⟨⟨Z679,Z4775,Z7797,Z679⟩,⟨(R u32 Z1633 32),(R Z5361 u126 126),(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u112 Z2281 112),(R Z6196 u74 74),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3119,(R (R Z7078 u55 55) u119 119),Z3119,Z3119⟩⟩,⟨⟨Z979,Z4948,Z979,Z979⟩,⟨(R Z1844 u4 4),Z5537,(R Z1844 u4 4),(R Z1844 u4 4)⟩,⟨(R u112 Z2430 112),Z6424,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3388,(R Z7199 u74 74),Z3388,Z3388⟩⟩⟩,⟨⟨⟨Z262,Z3663,Z7401,Z262⟩,⟨Z1250,Z5143,Z1250,Z1250⟩,⟨(R Z2024 u119 119),Z5749,(R Z2024 u119 119),(R Z2024 u119 119)⟩,⟨(R u113 Z2724 113),(R (R Z6698 u55 55) u119 119),(R u113 Z2724 113),(R u113 Z2724 113)⟩⟩,⟨⟨Z522,Z3871,Z7615,Z522⟩,⟨(R u89 Z1499 89),(R Z5256 u126 126),(R u89 Z1499 89),(R u89 Z1499 89)⟩,⟨(R Z2184 u74 74),Z6046,(R Z2184 u74 74),(R Z2184 u74 74)⟩,⟨(R (R Z3021 u51 51) u57 57),Z6999,(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩⟩,⟨⟨Z736,Z4819,(R (R Z7823 u55 55) u119 119),Z736⟩,⟨(R u96 Z1653 96),(R Z5395 u126 126),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨Z2326,(R Z6232 u74 74),Z2326,Z2326⟩,⟨Z3163,Z7136,Z3163,Z3163⟩⟩,⟨⟨Z1022,Z5015,Z1022,Z1022⟩,⟨Z1865,Z5566,Z1865,Z1865⟩,⟨(R u48 Z2469 48),Z6540,(R u48 Z2469 48),(R u48 Z2469 48)⟩,⟨Z3439,(R Z7222 u74 74),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R Z295 u66 66),Z3710,Z7454,(R Z295 u66 66)⟩,⟨(R u89 Z1338 89),Z5172,(R u89 Z1338 89),(R u89 Z1338 89)⟩,⟨(R u48 Z2050 48),Z5807,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R (R Z2782 u114 114) u126 126),(R Z6902 u74 74),(R (R Z2782 u114 114) u126 126),(R (R Z2782 u114 114) u126 126)⟩⟩,⟨⟨(R Z564 u73 73),Z4124,(R (R Z7744 u55 55) u119 119),(R Z564 u73 73)⟩,⟨(R u32 Z1535 32),Z5284,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2219,(R (R Z6088 u55 55) u119 119),Z2219,Z2219⟩,⟨Z3044,Z7022,Z3044,Z3044⟩⟩,⟨⟨Z771,Z4877,Z771,Z771⟩,⟨Z1749,Z5427,Z1749,Z1749⟩,⟨Z2343,Z6316,Z2343,Z2343⟩,⟨Z3234,Z7155,Z3234,Z3234⟩⟩,⟨⟨(R u21 Z1102 21),Z5057,(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨Z1923,(R Z5586 u126 126),Z1923,Z1923⟩,⟨(R u112 Z2487 112),Z6582,(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3498,(R Z7262 u74 74),Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z126 65),Z3564,(R Z7291 u74 74),(R u65 Z126 65)⟩,⟨Z1180,Z5082,Z1180,Z1180⟩,⟨Z1959,Z5692,Z1959,Z1959⟩,⟨Z2648,Z6632,Z2648,Z2648⟩⟩,⟨⟨Z349,Z3774,Z7522,Z349⟩,⟨(R u89 Z1401 89),Z5198,(R u89 Z1401 89),(R u89 Z1401 89)⟩,⟨Z2121,(R Z5850 u126 126),Z2121,Z2121⟩,⟨(R u113 Z2927 113),Z6929,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z659,Z4754,Z7774,Z659⟩,⟨(R u96 Z1600 96),Z5330,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2253 48),Z6160,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3086,(R Z7051 u74 74),Z3086,Z3086⟩⟩,⟨⟨(R (R (R Z933 u66 66) u81 81) u114 114),Z4923,(R (R (R Z933 u66 66) u81 81) u114 114),(R (R (R Z933 u66 66) u81 81) u114 114)⟩,⟨Z1815,Z5502,Z1815,Z1815⟩,⟨(R u48 Z2402 48),(R (R Z6385 u55 55) u119 119),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3324,(R Z7179 u74 74),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u68 (R Z190 u66 66) 68),Z3644,Z7369,(R u68 (R Z190 u66 66) 68)⟩,⟨(R u32 Z1219 32),Z5114,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z1988,(R Z5730 u126 126),Z1988,Z1988⟩,⟨(R Z2677 u114 114),Z6672,(R Z2677 u114 114),(R Z2677 u114 114)⟩⟩,⟨⟨(R u68 Z392 68),Z3855,(R (R Z7563 u55 55) u119 119),(R u68 Z392 68)⟩,⟨(R u96 Z1451 96),Z5229,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2155,(R Z5872 u126 126),Z2155,Z2155⟩,⟨(R (R Z2971 u50 50) u57 57),Z6962,(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨Z690,Z4791,Z7803,Z690⟩,⟨(R u32 Z1640 32),Z5372,(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨Z2295,(R Z6206 u74 74),Z2295,Z2295⟩,⟨(R Z3126 u57 57),Z7087,(R Z3126 u57 57),(R Z3126 u57 57)⟩⟩,⟨⟨(R Z985 u81 81),Z4971,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨(R u68 Z1848 68),Z5545,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u112 Z2434 112),(R (R Z6434 u55 55) u119 119),(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3395,(R Z7205 u74 74),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u2 Z266 2),Z3670,Z7414,(R u2 Z266 2)⟩,⟨(R u89 Z1293 89),Z5147,(R u89 Z1293 89),(R u89 Z1293 89)⟩,⟨(R Z2028 u119 119),Z5757,(R Z2028 u119 119),(R Z2028 u119 119)⟩,⟨Z2749,Z6712,Z2749,Z2749⟩⟩,⟨⟨Z544,Z3875,(R (R Z7623 u55 55) u119 119),Z544⟩,⟨Z1508,Z5260,Z1508,Z1508⟩,⟨Z2192,Z6062,Z2192,Z2192⟩,⟨Z3028,(R (R Z7005 u55 55) u119 119),Z3028,Z3028⟩⟩,⟨⟨Z740,Z4842,Z7836,Z740⟩,⟨(R u96 Z1657 96),(R Z5401 u126 126),(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨Z2330,Z6272,Z2330,Z2330⟩,⟨Z3167,Z7140,Z3167,Z3167⟩⟩,⟨⟨(R u68 Z1027 68),Z5030,(R u68 Z1027 68),(R u68 Z1027 68)⟩,⟨(R (R Z1896 u5 5) u33 33),Z5573,(R (R Z1896 u5 5) u33 33),(R (R Z1896 u5 5) u33 33)⟩,⟨(R u112 Z2474 112),Z6550,(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3449,(R Z7248 u74 74),Z3449,Z3449⟩⟩⟩,⟨⟨⟨Z300,Z3716,(R (R Z7464 u55 55) u119 119),Z300⟩,⟨(R Z1359 u74 74),Z5178,(R Z1359 u74 74),(R Z1359 u74 74)⟩,⟨(R u112 Z2065 112),(R Z5814 u126 126),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2840,(R Z6908 u74 74),Z2840,Z2840⟩⟩,⟨⟨(R Z590 u4 4),Z4392,Z7749,(R Z590 u4 4)⟩,⟨(R u96 Z1556 96),Z5292,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2228,(R Z6102 u74 74),Z2228,Z2228⟩,⟨Z3048,Z7030,Z3048,Z3048⟩⟩,⟨⟨Z775,Z4888,Z775,Z775⟩,⟨(R (R Z1763 u66 66) u114 114),Z5455,(R (R Z1763 u66 66) u114 114),(R (R Z1763 u66 66) u114 114)⟩,⟨(R u48 Z2350 48),Z6332,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3250,(R (R Z7159 u55 55) u119 119),Z3250,Z3250⟩⟩,⟨⟨Z1133,Z5062,Z1133,Z1133⟩,⟨Z1930,Z5624,Z1930,Z1930⟩,⟨(R u113 Z2513 113),(R (R Z6587 u55 55) u119 119),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3506,(R Z7266 u74 74),Z3506,Z3506⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36528 ok36528)
