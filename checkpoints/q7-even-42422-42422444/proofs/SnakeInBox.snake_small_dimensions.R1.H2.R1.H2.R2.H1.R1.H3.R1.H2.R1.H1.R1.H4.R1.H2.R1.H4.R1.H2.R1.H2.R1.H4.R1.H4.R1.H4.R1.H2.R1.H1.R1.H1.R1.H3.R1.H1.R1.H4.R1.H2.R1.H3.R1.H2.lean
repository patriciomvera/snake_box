import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1_H3_R1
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
private def s39818 : Store4 := (node (node (node (node (node (node (lf 1138821) (lf 3522841) (lf 9002902905366661087258) (lf 1138821)) (node (lf 100617059377319) (lf 9297933719155262193694) (lf 100617059377319) (lf 100617059377319)) (node (lf 57729796874311) (lf 9298276022413756923988) (lf 57729796874311) (lf 57729796874311)) (node (lf 106390194915959185433296928) (lf 1125976880844029964) (lf 106390194915959185433296928) (lf 106390194915959185433296928))) (node (node (lf 7527046286980775231620) (lf 3416479) (lf 8781596026274342125606) (lf 7527046286980775231620)) (node (lf 131404458745999) (lf 9150503887250951602216) (lf 131404458745999) (lf 131404458745999)) (node (lf 131405666967695) (lf 747675612126429198) (lf 131405666967695) (lf 131405666967695)) (node (lf 69826572574767) (lf 747675606019391502) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 117108525670533) (lf 8855148803294062952464) (lf 117108525670533) (lf 117108525670533)) (node (lf 65424633159703) (lf 8043618181331607306286) (lf 65424633159703) (lf 65424633159703)) (node (lf 134705007206611) (lf 1157516374034399258) (lf 134705007206611) (lf 134705007206611)) (node (lf 139104664461493) (lf 1071938082556788756) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 86322065875085) (lf 8043492070646436053020) (lf 86322065875085) (lf 86322065875085)) (node (lf 16980091037) (lf 9298086856935755857978) (lf 16980091037) (lf 16980091037)) (node (lf 121510733439179) (lf 1157560357452955718) (lf 121510733439179) (lf 121510733439179)) (node (lf 9372081034555501134010) (lf 909817289648668694) (lf 9372081034555501134010) (lf 9372081034555501134010)))) (node (node (node (lf 319511) (lf 3391797) (lf 9076897047244492931098) (lf 319511)) (node (lf 12416524455) (lf 9371765731446508404766) (lf 12416524455) (lf 12416524455)) (node (lf 6040420427) (lf 9372081028500401651824) (lf 6040420427) (lf 6040420427)) (node (lf 1925349) (lf 7305658327697637818380) (lf 1925349) (lf 1925349))) (node (node (lf 113811198697611) (lf 963877532842246168) (lf 9076707920249398837318) (lf 113811198697611)) (node (lf 11879702697) (lf 6862972516317008347180) (lf 11879702697) (lf 11879702697)) (node (lf 8781650092016033906830) (lf 1157562552718147598) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 140203773255855) (lf 9076491716680959082510) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 5838725143) (lf 9371783738148436525072) (lf 5838725143) (lf 5838725143)) (node (lf 3825541145) (lf 9298140893534214635566) (lf 3825541145) (lf 3825541145)) (node (lf 103367511432038939215052822) (lf 1157560354500165658) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 65978684325942) (lf 7453223277486374420500) (lf 65978684325942) (lf 65978684325942))) (node (node (lf 52228882915343) (lf 8043564128240474112028) (lf 52228882915343) (lf 52228882915343)) (node (lf 12819292319) (lf 7896125307828606435400) (lf 12819292319) (lf 12819292319)) (node (lf 9224371956382669815962) (lf 1157560358258262098) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1153060609204125884) (lf 945864778902454294) (lf 1153060609204125884) (lf 1153060609204125884)))) (node (node (node (lf 109962438312080) (lf 3539273) (lf 9224263839749136498724) (lf 109962438312080)) (node (lf 401453) (lf 8043708244528061857822) (lf 401453) (lf 401453)) (node (lf 5436448843) (lf 725164211797442572) (lf 5436448843) (lf 5436448843)) (node (lf 65978214719560) (lf 8560199054298754662412) (lf 65978214719560) (lf 65978214719560))) (node (node (lf 97316511015053) (lf 963877534855512118) (lf 8560235117180634153034) (lf 97316511015053)) (node (lf 16308953235) (lf 8855274919476792344620) (lf 16308953235) (lf 16308953235)) (node (lf 16174948557) (lf 1157555956050935828) (lf 16174948557) (lf 16174948557)) (node (lf 1153054011731804336) (lf 9076545759876487626766) (lf 1153054011731804336) (lf 1153054011731804336))) (node (node (lf 50031738740763) (lf 9372080975723843518480) (lf 50031738740763) (lf 50031738740763)) (node (lf 4228341787) (lf 8855364995867386429492) (lf 4228341787) (lf 4228341787)) (node (lf 5973401625) (lf 1157559255659610148) (lf 5973401625) (lf 5973401625)) (node (lf 66528440393817) (lf 8560181044298291658772) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 999903581619609742) (lf 9150422815860589019164) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 1548465) (lf 9298276015816687157320) (lf 1548465) (lf 1548465)) (node (lf 14832803997) (lf 1157562559697469558) (lf 14832803997) (lf 14832803997)) (node (lf 140204578824383) (lf 1126015363751493654) (lf 140204578824383) (lf 140204578824383)))) (node (node (node (lf 95117487743115) (lf 3514795) (lf 9224443983734231646244) (lf 95117487743115)) (node (lf 1433647) (lf 8855256902879259574312) (lf 1433647) (lf 1433647)) (node (lf 120960038027404) (lf 1157555955514064908) (lf 120960038027404) (lf 120960038027404)) (node (lf 1117020815994978472) (lf 9076897039547911536652) (lf 1117020815994978472) (lf 1117020815994978472))) (node (node (lf 46732801155093) (lf 7600743184681767469072) (lf 9076897078030818508882) (lf 46732801155093)) (node (lf 12685058197) (lf 9298113870836938735660) (lf 12685058197) (lf 12685058197)) (node (lf 8929206032956583854226) (lf 141301337702422) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 68727597867061) (lf 8781596013080202592270) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 120409073868939) (lf 9298077831044803428376) (lf 120409073868939) (lf 120409073868939)) (node (lf 8389107771) (lf 9371909859828724056118) (lf 8389107771) (lf 8389107771)) (node (lf 1794139) (lf 1157559255793827878) (lf 1794139) (lf 1794139)) (node (lf 2056315) (lf 9076843000750429503508) (lf 2056315) (lf 2056315))) (node (node (lf 125905692598437) (lf 9150566931048665137180) (lf 125905692598437) (lf 125905692598437)) (node (lf 688200) (lf 9372026965513663807564) (lf 688200) (lf 688200)) (node (lf 17114587355) (lf 7305577262904345001996) (lf 17114587355) (lf 17114587355)) (node (lf 3416479) (lf 8781388854094412939290) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 1597579) (lf 3490077) (lf 8560199061995336056858) (lf 1597579)) (node (lf 1384489) (lf 7822203200455068467230) (lf 1384489) (lf 1384489)) (node (lf 128107132035271) (lf 9298239994716249522262) (lf 128107132035271) (lf 128107132035271)) (node (lf 2105567) (lf 7748326142271943819276) (lf 2105567) (lf 2105567))) (node (node (lf 3154255887) (lf 3539325) (lf 8781695105466144456742) (lf 3154255887)) (node (lf 1071961176731410574) (lf 9150512894450206359592) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 131406606491851) (lf 909815644944941070) (lf 131406606491851) (lf 131406606491851)) (node (lf 69276749652014) (lf 1044913185855029262) (lf 69276749652014) (lf 69276749652014))) (node (node (lf 7822122132367603810436) (lf 7527046280379342618640) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 16577405111) (lf 7600977388355065577518) (lf 16577405111) (lf 16577405111)) (node (lf 990910679573217428) (lf 1157533966220705818) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 9298276040563618513076) (lf 6051225691885624573972) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 103914386137229) (lf 9371657643955939688476) (lf 103914386137229) (lf 103914386137229)) (node (lf 8523341883) (lf 8043744288718243676218) (lf 8523341883) (lf 8523341883)) (node (lf 122610245066955) (lf 1157540566511796298) (lf 122610245066955) (lf 122610245066955)) (node (lf 9372076526007534436538) (lf 1098968476816801814) (lf 9372076526007534436538) (lf 9372076526007534436538)))) (node (node (node (lf 13490069637) (lf 3506491) (lf 7748380198661611896868) (lf 13490069637)) (node (lf 128104984289445) (lf 7822257243650597011486) (lf 128104984289445) (lf 128104984289445)) (node (lf 113813212455051) (lf 88521021857818) (lf 113813212455051) (lf 113813212455051)) (node (lf 1925315) (lf 8781397853597086302220) (lf 1925315) (lf 1925315))) (node (node (lf 927837190414786698) (lf 878297595452440606) (lf 9002956972751445442630) (lf 927837190414786698)) (node (lf 11879686289) (lf 8855220876281263800364) (lf 11879686289) (lf 11879686289)) (node (lf 5436465169) (lf 1157509776561881108) (lf 5436465169) (lf 5436465169)) (node (lf 1144046262788145326) (lf 7453223274187839537166) (lf 1144046262788145326) (lf 1144046262788145326))) (node (node (lf 48929945346069) (lf 9298077826646756917264) (lf 48929945346069) (lf 48929945346069)) (node (lf 12416639145) (lf 9372026949020989390894) (lf 12416639145) (lf 12416639145)) (node (lf 122609976631495) (lf 747687706754334756) (lf 122609976631495) (lf 122609976631495)) (node (lf 140204444672183) (lf 9002749779680795328532) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 52231030431767) (lf 7527082315773431414812) (lf 52231030431767) (lf 52231030431767)) (node (lf 17114325151) (lf 9371864833728054919240) (lf 17114325151) (lf 17114325151)) (node (lf 6241869853) (lf 1157560359734657128) (lf 6241869853) (lf 6241869853)) (node (lf 69827243663455) (lf 1107994367903711254) (lf 69827243663455) (lf 69827243663455)))) (node (node (node (lf 10403045515) (lf 3424597) (lf 9002920925262728740900) (lf 10403045515)) (node (lf 368653) (lf 8043735266125826129950) (lf 368653) (lf 368653)) (node (lf 5167996941) (lf 1157515273583230988) (lf 5167996941) (lf 5167996941)) (node (lf 132506789388489) (lf 9224281840953506480140) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 14026940557) (lf 963880284506996808) (lf 9224317903835385970762) (lf 14026940557)) (node (lf 133053390684306) (lf 7896107278036934131756) (lf 133053390684306) (lf 133053390684306)) (node (lf 1728595) (lf 1157562553120800788) (lf 1728595) (lf 1728595)) (node (lf 16577896691) (lf 8560181040999756775438) (lf 16577896691) (lf 16577896691))) (node (node (lf 87421711769747) (lf 7822122132363240767512) (lf 87421711769747) (lf 87421711769747)) (node (lf 11585104751533025091610) (lf 9298239976024551850036) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 5973286937) (lf 891803990382395425) (lf 5973286937) (lf 5973286937)) (node (lf 113643749955258445950812216) (lf 9224263830953043476500) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 270361) (lf 7822338307344378200092) (lf 270361) (lf 270361)) (node (lf 1515681) (lf 9298086866831360507980) (lf 1515681) (lf 1515681)) (node (lf 6376087639) (lf 6051171644292049518604) (lf 6376087639) (lf 6376087639)) (node (lf 9445881521099733975230) (lf 1126027458379579414) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 112711552835723) (lf 3482023) (lf 8560181054193896308774) (lf 112711552835723)) (node (lf 7449468967) (lf 8043618178033072422952) (lf 7449468967) (lf 7449468967)) (node (lf 61028331806795) (lf 666610812391161870) (lf 61028331806795) (lf 61028331806795)) (node (lf 16846250187) (lf 6051198666989325418510) (lf 16846250187) (lf 16846250187))) (node (node (lf 86321931657363) (lf 6346382602065745772560) (lf 86321931657363) (lf 86321931657363)) (node (lf 16443154581) (lf 9298122878036193493036) (lf 16443154581) (lf 16443154581)) (node (lf 6241820755) (lf 141303216979990) (lf 6241820755) (lf 6241820755)) (node (lf 68177774944308) (lf 9003056021156922195982) (lf 68177774944308) (lf 68177774944308))) (node (node (lf 8043618172539944263818) (lf 9372080980121890029592) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 4094009373) (lf 9372026953419035902006) (lf 4094009373) (lf 4094009373)) (node (lf 67626206978123) (lf 909835981346619425) (lf 67626206978123) (lf 67626206978123)) (node (lf 69827243499579) (lf 738675003700232214) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 125906229502117) (lf 9372026939125384740892) (lf 125906229502117) (lf 125906229502117)) (node (lf 5839069255) (lf 8855419053356566134862) (lf 5839069255) (lf 5839069255)) (node (lf 14967038111) (lf 9002677717688710758412) (lf 14967038111) (lf 14967038111)) (node (lf 3547567) (lf 7305658335394219212826) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1220741) (lf 3473695) (lf 9224281848650087874586) (lf 1220741)) (node (lf 10920940896786848227366) (lf 9371729702649489375262) (lf 10920940896786848227366) (lf 10920940896786848227366)) (node (lf 15638012103) (lf 9150666044325327929434) (lf 15638012103) (lf 15638012103)) (node (lf 2105565) (lf 6125057699778824273932) (lf 2105565) (lf 2105565))) (node (node (lf 43433863553039) (lf 3441023) (lf 9076870032243798425638) (lf 43433863553039)) (node (lf 3288719377) (lf 8855419032465845207080) (lf 3288719377) (lf 3288719377)) (node (lf 122609439662223) (lf 1157552657113350158) (lf 122609439662223) (lf 122609439662223)) (node (lf 132507192090831) (lf 1125977980355657742) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 7822230220957885309060) (lf 9297933711458680799248) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 1107989974287311014) (lf 8043708253324154880046) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 1098999269854716052) (lf 1157540563290570778) (lf 1098999269854716052) (lf 1098999269854716052)) (node (lf 9298276040562678857908) (lf 7748326146669990330388) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 8117414157133615939732) (lf 7527046286976412385308) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 4228243487) (lf 9298140900131284402234) (lf 4228243487) (lf 4228243487)) (node (lf 120410684874907) (lf 1157559258209747018) (lf 120410684874907) (lf 120410684874907)) (node (lf 8389615709) (lf 909818389160312854) (lf 8389615709) (lf 8389615709)))) (node (node (node (lf 11342651537) (lf 3440961) (lf 9076545771971115532324) (lf 11342651537)) (node (lf 15637815465) (lf 9150422816960100646942) (lf 15637815465) (lf 15637815465)) (node (lf 120410416439435) (lf 141303753916449) (lf 120410416439435) (lf 120410416439435)) (node (lf 15638241445) (lf 7453376395475658784780) (lf 15638241445) (lf 15638241445))) (node (node (lf 26939175854093) (lf 981891931754414110) (lf 9003056051943247773766) (lf 26939175854093)) (node (lf 16174686353) (lf 7527082324569524437036) (lf 16174686353) (lf 16174686353)) (node (lf 7583965257) (lf 909808493555621908) (lf 7583965257) (lf 7583965257)) (node (lf 7584211025) (lf 9076536752677232869390) (lf 7584211025) (lf 7584211025))) (node (node (lf 10330573028833030774804) (lf 9298113855443775946768) (lf 10330573028833030774804) (lf 10330573028833030774804)) (node (lf 12416622745) (lf 9371765743541136310324) (lf 12416622745) (lf 12416622745)) (node (lf 999917878962176198) (lf 909817295487451172) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 140204310192311) (lf 7453232284685629177876) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 86441664369572614550765582) (lf 8043600157037493141532) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 466993) (lf 8855392028460266979400) (lf 466993) (lf 466993)) (node (lf 6241755165) (lf 1099009159620100206) (lf 6241755165) (lf 6241755165)) (node (lf 115457138711704186634747966) (lf 1071967769371164694) (lf 115457138711704186634747966) (lf 115457138711704186634747966)))) (node (node (node (lf 1155085) (lf 3359067) (lf 8781596025174830497828) (lf 1155085)) (node (lf 97318390243469) (lf 9298140884738121613342) (lf 97318390243469) (lf 97318390243469)) (node (lf 6241755149) (lf 891801246301208588) (lf 6241755149) (lf 6241755149)) (node (lf 128108474212521) (lf 9076743917160580661260) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 1220755) (lf 963886881576763476) (lf 9076870052035007725642) (lf 1220755)) (node (lf 64325524299797) (lf 8855355984270085161004) (lf 64325524299797) (lf 64325524299797)) (node (lf 6040485971) (lf 141298250317846) (lf 6040485971) (lf 6040485971)) (node (lf 16846348531) (lf 9224263827654508593166) (lf 16846348531) (lf 16846348531))) (node (node (lf 120407060603027) (lf 8043492068447412797464) (lf 120407060603027) (lf 120407060603027)) (node (lf 12819325083) (lf 8855337975369133785142) (lf 12819325083) (lf 12819325083)) (node (lf 16711885015) (lf 909818394999078950) (lf 16711885015) (lf 16711885015)) (node (lf 136905775554777) (lf 9002920916466635718676) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 1319065) (lf 9298077833243826683932) (lf 1319065) (lf 1319065)) (node (lf 2105505) (lf 9298113888429124780108) (lf 2105505) (lf 2105505)) (node (lf 8523604055) (lf 7748272099076415275020) (lf 8523604055) (lf 8523604055)) (node (lf 1056895) (lf 1108019656671526934) (lf 1056895) (lf 1056895)))) (node (node (node (lf 95118293049477) (lf 3408249) (lf 9224263840848648126502) (lf 95118293049477)) (node (lf 61026049777679) (lf 9371783751342576058408) (lf 61026049777679) (lf 61026049777679)) (node (lf 61029271330891) (lf 88520215674894) (lf 61029271330891) (lf 61029271330891)) (node (lf 7583932461) (lf 7748299121773691174926) (lf 7583932461) (lf 7583932461))) (node (node (lf 117108525670547) (lf 7600761199080276983824) (lf 117108525670547) (lf 117108525670547)) (node (lf 103915996881045) (lf 9150666019036560490540) (lf 103915996881045) (lf 103915996881045)) (node (lf 5973385237) (lf 137449758998550) (lf 5973385237) (lf 5973385237)) (node (lf 139104664576181) (lf 9224470993237368012814) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 15944730714125) (lf 6641539521041959993372) (lf 15944730714125) (lf 15944730714125)) (node (lf 12685107373) (lf 8855337977568157040698) (lf 12685107373) (lf 12685107373)) (node (lf 52232909840411) (lf 945864784204152902) (lf 52232909840411) (lf 52232909840411)) (node (lf 69277487677498) (lf 945840589646282774) (lf 69277487677498) (lf 69277487677498))) (node (node (lf 1026915284316102788) (lf 6420241643651337650206) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 963883583378350274) (lf 9298239990318203011150) (lf 963883583378350274) (lf 963883583378350274)) (node (lf 778329) (lf 747674506507763724) (lf 778329) (lf 778329)) (node (lf 3440913) (lf 8781397861293667696666) (lf 3440913) (lf 3440913))))) (node (node (node (node (lf 11074183301) (lf 3457321) (lf 8781695098869074690074) (lf 11074183301)) (node (lf 11342766245) (lf 8855247890182446678046) (lf 11342766245) (lf 11342766245)) (node (lf 1663051) (lf 9372063002007264231514) (lf 1663051) (lf 1663051)) (node (lf 1777825) (lf 8560027917512914272268) (lf 1777825) (lf 1777825))) (node (node (lf 113809185431691) (lf 878288798419763216) (lf 7748542346939895201862) (lf 113809185431691)) (node (lf 3288670225) (lf 9372026945722454507560) (lf 3288670225) (lf 3288670225)) (node (lf 8191291231262545068174) (lf 1157559254183215118) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 132507191861423) (lf 7748326143371455447054) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 3691192343) (lf 7527109330774125920272) (lf 3691192343) (lf 3691192343)) (node (lf 8120639543) (lf 9371873826633658515502) (lf 8120639543) (lf 8120639543)) (node (lf 47834326425623) (lf 1157555956453589018) (lf 47834326425623) (lf 47834326425623)) (node (lf 66528440148023) (lf 9076491719979493965844) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 17044242358287) (lf 9371720694350722990108) (lf 17044242358287) (lf 17044242358287)) (node (lf 12819325103) (lf 9372026955618059157562) (lf 12819325103) (lf 12819325103)) (node (lf 8191345281055680184474) (lf 1157552661676752978) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 114852675792889672658288700) (lf 1098969576328445974) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 92369178460292) (lf 3547567) (lf 8560181053094384680996) (lf 92369178460292)) (node (lf 376876) (lf 8043699237328807100446) (lf 376876) (lf 376876)) (node (lf 8634004080183119200394) (lf 1157503178955145228) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 66528037642313) (lf 9002902897670079692812) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 82209907429036952849072140) (lf 918841537910636588) (lf 9076870049835984470086) (lf 82209907429036952849072140)) (node (lf 12550840467) (lf 9371765739143089799212) (lf 12550840467) (lf 12550840467)) (node (lf 14027448521) (lf 1157540562887917588) (lf 14027448521) (lf 14027448521)) (node (lf 111225898279995991730552880) (lf 7748380186566983991310) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 1269787) (lf 9371927853336512643088) (lf 1269787) (lf 1269787)) (node (lf 16711622809) (lf 7822338320538517733428) (lf 16711622809) (lf 16711622809)) (node (lf 1108007568553951430) (lf 1157552658589745188) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 1144050661371592886) (lf 9002758786880050085908) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 855771900802187406) (lf 7822257242551085383708) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 1564849) (lf 9150548940839411433544) (lf 1564849) (lf 1564849)) (node (lf 16980353243) (lf 1157562559160598638) (lf 16980353243) (lf 16980353243)) (node (lf 140204578889967) (lf 1044950569250865174) (lf 140204578889967) (lf 140204578889967)))) (node (node (node (lf 42334217805837) (lf 3408225) (lf 8781695104366632828964) (lf 42334217805837)) (node (lf 96768634421388) (lf 9298275992726942973982) (lf 96768634421388) (lf 96768634421388)) (node (lf 120960239378634) (lf 945844441829752844) (lf 120960239378634) (lf 120960239378634)) (node (lf 136904835670185) (lf 9076842996352382992396) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 1728659) (lf 1135039060579942512) (lf 9003056058540317540434) (lf 1728659)) (node (lf 12416622757) (lf 8855364991469339918380) (lf 12416622757) (lf 12416622757)) (node (lf 120410819158163) (lf 141300532297750) (lf 120410819158163) (lf 120410819158163)) (node (lf 2056435) (lf 9002920913168100835342) (lf 2056435) (lf 2056435))) (node (node (lf 102815008776339) (lf 8855211858086892765208) (lf 102815008776339) (lf 102815008776339)) (node (lf 1126004373065261210) (lf 9298077847537477845046) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 14564368537) (lf 1157552658723962918) (lf 14564368537) (lf 14564368537)) (node (lf 9445854497302812360888) (lf 9076743921558627172372) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 2953117733) (lf 8043735265026314502172) (lf 2953117733) (lf 2953117733)) (node (lf 1728707) (lf 9150566957436944203852) (lf 1728707) (lf 1728707)) (node (lf 8523603999) (lf 9076437672385918910476) (lf 8523603999) (lf 8523603999)) (node (lf 2105599) (lf 7305649328194964455450) (lf 2105599) (lf 2105599)))) (node (node (node (lf 6346382602072256233604) (lf 3506553) (lf 9002920926362240368678) (lf 6346382602072256233604)) (node (lf 131403519221903) (lf 7896107275837910876200) (lf 131403519221903) (lf 131403519221903)) (node (lf 100949364644900102929432590) (lf 738678859104550926) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 7516815404) (lf 9076464695083194810382) (lf 7516815404) (lf 7516815404))) (node (node (lf 117108525703317) (lf 9371648630159615164432) (lf 117108525703317) (lf 117108525703317)) (node (lf 1499191) (lf 7600869301964008489006) (lf 1499191) (lf 1499191)) (node (lf 7852433429) (lf 738675009941438490) (lf 7852433429) (lf 7852433429)) (node (lf 136905641205973) (lf 891794094777614356) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 51129237069837) (lf 7526983236581629083676) (lf 51129237069837) (lf 51129237069837)) (node (lf 12685058205) (lf 9298077849736501100602) (lf 12685058205) (lf 12685058205)) (node (lf 67626072694811) (lf 1071965573770756166) (lf 67626072694811) (lf 67626072694811)) (node (lf 140204578791611) (lf 1107970178647539734) (lf 140204578791611) (lf 140204578791611))) (node (node (lf 30239724216359) (lf 7600833264370896437278) (lf 30239724216359) (lf 30239724216359)) (node (lf 1646665) (lf 9298140914424935563348) (lf 1646665) (lf 1646665)) (node (lf 761937) (lf 1044912086343401484) (lf 761937) (lf 761937)) (node (lf 3408153) (lf 7453376403172240179226) (lf 3408153) (lf 3408153)))))) (node (node (node (node (node (lf 1204357) (lf 3375389) (lf 9076689881661633511450) (lf 1204357)) (node (lf 11678318759) (lf 9371720695450234617886) (lf 11678318759) (lf 11678318759)) (node (lf 7047094345) (lf 9372081013107238862932) (lf 7047094345) (lf 7047094345)) (node (lf 1827037) (lf 6051225687487578062860) (lf 1827037) (lf 1827037))) (node (node (lf 7527046286980976582788) (lf 3441021) (lf 9002956955159259398182) (lf 7527046286980976582788)) (node (lf 855780697969049742) (lf 9298077839840896450600) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 122609439695047) (lf 1157516373229092878) (lf 122609439695047) (lf 122609439695047)) (node (lf 62129856700463) (lf 891790796242731022) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 117110136348821) (lf 9297870661063897497616) (lf 117110136348821) (lf 117110136348821)) (node (lf 11437260579666835849238) (lf 8855274920576303972398) (lf 11437260579666835849238) (lf 11437260579666835849238)) (node (lf 121510330785941) (lf 891797393312587802) (lf 121510330785941) (lf 121510330785941)) (node (lf 139104664330421) (lf 1098959680723664916) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 103914386186381) (lf 8855148809891132719132) (lf 103914386186381) (lf 103914386186381)) (node (lf 4228341815) (lf 9371873833230728282170) (lf 4228341815) (lf 4228341815)) (node (lf 138003542139091) (lf 1126008769299300422) (lf 138003542139091) (lf 138003542139091)) (node (lf 9372081034555501002938) (lf 945846087204503574) (lf 9372081034555501002938) (lf 9372081034555501002938)))) (node (node (node (lf 581655) (lf 3359031) (lf 9224480007033692536858) (lf 581655)) (node (lf 128105521160359) (lf 7379535385880762466334) (lf 128105521160359) (lf 128105521160359)) (node (lf 6040436811) (lf 9372081032898448162936) (lf 6040436811) (lf 6040436811)) (node (lf 1990885) (lf 7453232280287582666764) (lf 1990885) (lf 1990885))) (node (node (lf 113811198828687) (lf 878288799225069596) (lf 9224281872839343685702) (lf 113811198828687)) (node (lf 11879702673) (lf 7527055302971760164908) (lf 11879702673) (lf 11879702673)) (node (lf 5436465229) (lf 88520618328084) (lf 5436465229) (lf 5436465229)) (node (lf 1144046262788374734) (lf 9224065669270903930894) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 47832447049751) (lf 7822338300747308433424) (lf 47832447049751) (lf 47832447049751)) (node (lf 8120639529) (lf 9371927869829187059758) (lf 8120639529) (lf 8120639529)) (node (lf 119311441748167) (lf 1125988427864424474) (lf 119311441748167) (lf 119311441748167)) (node (lf 69277219209270) (lf 7748371182666264117268) (lf 69277219209270) (lf 69277219209270))) (node (node (lf 52231030431771) (lf 8855220867485170778140) (lf 52231030431771) (lf 52231030431771)) (node (lf 17114325175) (lf 8855355999663247949896) (lf 17114325175) (lf 17114325175)) (node (lf 6241869909) (lf 1157562557281550418) (lf 6241869909) (lf 6241869909)) (node (lf 2089087) (lf 1044943972181000214) (lf 2089087) (lf 2089087)))) (node (node (node (lf 9597722763) (lf 3490127) (lf 7748542328248197529636) (lf 9597722763)) (node (lf 3020201997) (lf 8855364983772758523934) (lf 3020201997) (lf 3020201997)) (node (lf 6241755211) (lf 1157509776025010188) (lf 6241755211) (lf 6241755211)) (node (lf 65978214719528) (lf 8781559983183671934988) (lf 65978214719528) (lf 65978214719528))) (node (node (lf 11879456911) (lf 1144021519950659638) (lf 8781596046065551425610) (lf 11879456911)) (node (lf 102266796671122) (lf 9297996777246626889772) (lf 102266796671122) (lf 102266796671122)) (node (lf 16174948553) (lf 1098966829697499156) (lf 16174948553) (lf 16174948553)) (node (lf 1153054011731607728) (lf 9224119712466432475150) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 31887850700827) (lf 5829873772398985314328) (lf 31887850700827) (lf 31887850700827)) (node (lf 8254906427) (lf 8855392017465150701620) (lf 8254906427) (lf 8254906427)) (node (lf 8120901717) (lf 1157560355171254308) (lf 8120901717) (lf 8120901717)) (node (lf 66528440393785) (lf 8781541973183208931348) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 1318945) (lf 9297996768450533867548) (lf 1318945) (lf 1318945)) (node (lf 1548449) (lf 9372062992111659581512) (lf 1548449) (lf 1548449)) (node (lf 16980353229) (lf 5460875833932270125068) (lf 16980353229) (lf 16980353229)) (node (lf 140204310388959) (lf 1071984262045827094) (lf 140204310388959) (lf 140204310388959)))) (node (node (node (lf 112709673787531) (lf 3539297) (lf 9224480012531250675748) (lf 112709673787531)) (node (lf 3288719375) (lf 9150404808059149271080) (lf 3288719375) (lf 3288719375)) (node (lf 120960239378572) (lf 1157559254048997388) (lf 120960239378572) (lf 120960239378572)) (node (lf 1117024664621220008) (lf 9224470992137856385036) (lf 1117024664621220008) (lf 1117024664621220008))) (node (node (lf 46732801187861) (lf 7822104113566684741648) (lf 9224471030620763357266) (lf 46732801187861)) (node (lf 16443220149) (lf 8043744281021662281772) (lf 16443220149) (lf 16443220149)) (node (lf 8929206034056095482002) (lf 127554154201110) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 66528305913909) (lf 9002956941965119864846) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 6862900449933387776138) (lf 9371864807339775852568) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 4094074925) (lf 8855419040162426601526) (lf 4094074925) (lf 4094074925)) (node (lf 51133398278219) (lf 1157560355305472038) (lf 51133398278219) (lf 51133398278219)) (node (lf 69827377979483) (lf 9224416953340374351892) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 125906229469349) (lf 9298140883638609985564) (lf 125906229469349) (lf 125906229469349)) (node (lf 688204) (lf 9298276018015710412876) (lf 688204) (lf 688204)) (node (lf 14967070879) (lf 7453151215494289850380) (lf 14967070879) (lf 14967070879)) (node (lf 3449251) (lf 9002749782979330211866) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 1597587) (lf 3522845) (lf 8781559990880253329434) (lf 1597587)) (node (lf 57727112241189) (lf 8043564129339985739806) (lf 57727112241189) (lf 57727112241189)) (node (lf 14027399367) (lf 9372026971011221946454) (lf 14027399367) (lf 14027399367)) (node (lf 1826977) (lf 8559982881516640485388) (lf 1826977) (lf 1826977))) (node (node (lf 5301739535) (lf 3359103) (lf 9003056034351061729318) (lf 5301739535)) (node (lf 8781505959783715618958) (lf 9298113868637915480104) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 122609439694991) (lf 1157536164438687758) (lf 122609439694991) (lf 122609439694991)) (node (lf 61580100878382) (lf 1071934784021905422) (lf 61580100878382) (lf 61580100878382))) (node (node (lf 7822230220957885309074) (lf 7895981161854204739600) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 12819292327) (lf 8855355985369596788782) (lf 12819292327) (lf 12819292327)) (node (lf 9003002018649834406036) (lf 909815645750247450) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 9298276040563618382004) (lf 6125012668180596998164) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 121506572181645) (lf 6862945485923151052828) (lf 121506572181645) (lf 121506572181645)) (node (lf 4228309039) (lf 8855401027962940342330) (lf 4228309039) (lf 4228309039)) (node (lf 138003676356819) (lf 1044946175029739594) (lf 138003676356819) (lf 138003676356819)) (node (lf 2072701) (lf 1107975676205760534) (lf 2072701) (lf 2072701)))) (node (node (node (lf 11342651525) (lf 3522875) (lf 8560036937906308562980) (lf 11342651525)) (node (lf 12416524453) (lf 7896044219945569435678) (lf 12416524453) (lf 12416524453)) (node (lf 129207314784459) (lf 141300800765985) (lf 129207314784459) (lf 129207314784459)) (node (lf 1990851) (lf 9002758782482003574796) (lf 1990851) (lf 1990851))) (node (node (lf 927837191354318991) (lf 878304192522305566) (lf 9076743949046417866822) (lf 927837191354318991)) (node (lf 16174686381) (lf 9150368781461153497132) (lf 16174686381) (lf 16174686381)) (node (lf 5436448841) (lf 738671705165406228) (lf 5436448841) (lf 5436448841)) (node (lf 1144045712696787118) (lf 7748371179367729233934) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 48932092846101) (lf 9371864802941729341456) (lf 48932092846101) (lf 48932092846101)) (node (lf 12416639129) (lf 9298276001523035996206) (lf 12416639129) (lf 12416639129)) (node (lf 135804116164807) (lf 1157516374705487908) (lf 135804116164807) (lf 135804116164807)) (node (lf 136905775308983) (lf 9076536755975767752724) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 86440483642843358226989070) (lf 8043591149838238384156) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 516153) (lf 8855365006862502707272) (lf 516153) (lf 516153)) (node (lf 6241820749) (lf 1126027460996972648) (lf 6241820749) (lf 6241820749)) (node (lf 69827243663423) (lf 1126008766681628694) (lf 69827243663423) (lf 69827243663423)))) (node (node (node (lf 13624270987) (lf 3359063) (lf 9076707901557701165092) (lf 13624270987)) (node (lf 4094009381) (lf 8043744273325080887326) (lf 4094009381) (lf 4094009381)) (node (lf 663629) (lf 747674506507853836) (lf 663629) (lf 663629)) (node (lf 132506789388457) (lf 8560235083095773691916) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 14027202705) (lf 963882483530252364) (lf 8781695125257353756746) (lf 14027202705)) (node (lf 133053390700690) (lf 7600977387255553949740) (lf 133053390700690) (lf 133053390700690)) (node (lf 50033618231379) (lf 88521021014038) (lf 50033618231379) (lf 50033618231379)) (node (lf 16846332147) (lf 8781541969884674048014) (lf 16846332147) (lf 16846332147))) (node (node (lf 102815008792731) (lf 8043483061248158040088) (lf 102815008792731) (lf 102815008792731)) (node (lf 12685107355) (lf 9372026952319524274228) (lf 12685107355) (lf 12685107355)) (node (lf 8120901657) (lf 891803996489564198) (lf 8120901657) (lf 8120901657)) (node (lf 113643749955258445145505848) (lf 7748542319452104507412) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 270353) (lf 7896125283639350624284) (lf 270353) (lf 270353)) (node (lf 2105529) (lf 8043735291414593568844) (lf 2105529) (lf 2105529)) (node (lf 6376087631) (lf 6124958620587021942796) (lf 6376087631) (lf 6376087631)) (node (lf 9445881521099197104318) (lf 1099009158747635734) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 95118293082253) (lf 3506545) (lf 8781541983078813581350) (lf 95118293082253)) (node (lf 4228243471) (lf 8855274917277769089064) (lf 4228243471) (lf 4228243471)) (node (lf 44535523139599) (lf 725160913396727822) (lf 44535523139599) (lf 44535523139599)) (node (lf 137454927306954) (lf 6124985643284297842702) (lf 137454927306954) (lf 137454927306954))) (node (node (lf 99516071190675) (lf 6641530507245635469328) (lf 99516071190675) (lf 99516071190675)) (node (lf 101716973625493) (lf 8855419034664868462636) (lf 101716973625493) (lf 101716973625493)) (node (lf 7852433491) (lf 134151224066070) (lf 7852433491) (lf 7852433491)) (node (lf 65978550091828) (lf 9224416950041839468558) (lf 65978550091828) (lf 65978550091828))) (node (node (lf 8043618171440365453450) (lf 6198817663272125448220) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 8389107757) (lf 9372062982216054931510) (lf 8389107757) (lf 8389107757)) (node (lf 67626206978075) (lf 909835985037639750) (lf 67626206978075) (lf 67626206978075)) (node (lf 69277555056730) (lf 747682203089190934) (lf 69277555056730) (lf 69277555056730))) (node (node (lf 125906229436549) (lf 9372080982320913285148) (lf 125906229436549) (lf 125906229436549)) (node (lf 5839118407) (lf 9298140911126400680014) (lf 5839118407) (lf 5839118407)) (node (lf 17114587343) (lf 9076464693983683182604) (lf 17114587343) (lf 17114587343)) (node (lf 3383707) (lf 7453232287984164061210) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 1351813) (lf 3490079) (lf 8781596019677272358938) (lf 1351813)) (node (lf 10920940896786848227364) (lf 6862999530218191224862) (lf 10920940896786848227364) (lf 10920940896786848227364)) (node (lf 15638077641) (lf 9298239996915272777818) (lf 15638077641) (lf 15638077641)) (node (lf 1810593) (lf 7305649320498383061004) (lf 1810593) (lf 1810593))) (node (node (lf 3154370575) (lf 3473791) (lf 9076897053841562697766) (lf 3154370575)) (node (lf 3288703017) (lf 9298140890235679752232) (lf 3288703017) (lf 3288703017)) (node (lf 131405532684431) (lf 1071945231530573838) (lf 131405532684431) (lf 131405532684431)) (node (lf 132507192090799) (lf 6051225688587089690638) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 2080579607) (lf 9371720687753653223440) (lf 2080579607) (lf 2080579607)) (node (lf 1515577) (lf 8855364992568851546158) (lf 1515577) (lf 1515577)) (node (lf 1761367) (lf 1044923634571608090) (lf 1761367) (lf 1761367)) (node (lf 2023543) (lf 8559982885914686996500) (lf 2023543) (lf 2023543))) (node (node (lf 8117414157133615939724) (lf 8043555121041219354652) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 8523341871) (lf 9371927876426256826426) (lf 8523341871) (lf 8523341871)) (node (lf 138003407855771) (lf 1157560357721391178) (lf 138003407855771) (lf 138003407855771)) (node (lf 8389615677) (lf 945847186716147734) (lf 8389615677) (lf 8389615677)))) (node (node (node (lf 13490135185) (lf 3473729) (lf 9224119724561060380708) (lf 13490135185)) (node (lf 8560118009301034123428) (lf 9297996769550045495326) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 129207314768011) (lf 141304022384673) (lf 129207314768011) (lf 129207314768011)) (node (lf 16443547813) (lf 7748524300655548481548) (lf 16443547813) (lf 16443547813))) (node (node (lf 44531361898509) (lf 1080971123556745246) (lf 9076843028238220197958) (lf 44531361898509)) (node (lf 12550856885) (lf 8855247897879028072492) (lf 12550856885) (lf 12550856885)) (node (lf 5436416017) (lf 909815645347594260) (lf 5436416017) (lf 5436416017)) (node (lf 7584210993) (lf 9224110705267177717774) (lf 7584210993) (lf 7584210993))) (node (node (lf 14563877013) (lf 8043744265628499492880) (lf 14563877013) (lf 14563877013)) (node (lf 16711622837) (lf 8043618184630142189620) (lf 16711622837) (lf 16711622837)) (node (lf 1108007568621101266) (lf 909817293339967524) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 1144050661371822294) (lf 7748380189865518874644) (lf 1144050661371822294) (lf 1144050661371822294))) (node (node (lf 105014032031887) (lf 9371765730346996776988) (lf 105014032031887) (lf 105014032031887)) (node (lf 96718788214909369626001440) (lf 9150539933640156676168) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 8389369885) (lf 1157559260625666158) (lf 8389369885) (lf 8389369885)) (node (lf 115457138711704186634616894) (lf 1098989367538040854) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 24740957921293) (lf 3391835) (lf 9002956954059747770404) (lf 24740957921293)) (node (lf 103915460010125) (lf 9371927861033094037534) (lf 103915460010125) (lf 103915460010125)) (node (lf 630797) (lf 1157533965281181708) (lf 630797) (lf 630797)) (node (lf 136905372803273) (lf 9224317869750525509644) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 14161191059) (lf 1117009268907638868) (lf 9224471026222716846154) (lf 14161191059)) (node (lf 64324987297813) (lf 9150503889449974857772) (lf 64324987297813) (lf 64324987297813)) (node (lf 6040502355) (lf 91270269943830) (lf 6040502355) (lf 6040502355)) (node (lf 16577880275) (lf 7748542316153569624078) (lf 16577880275) (lf 16577880275))) (node (node (lf 102814874558603) (lf 8855148807692109463576) (lf 102814874558603) (lf 102814874558603)) (node (lf 16845889723) (lf 9150485880549023481910) (lf 16845889723) (lf 16845889723)) (node (lf 14564384921) (lf 1157536166049300518) (lf 14564384921) (lf 14564384921)) (node (lf 136905775456473) (lf 9076707892761608142868) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 1319057) (lf 9371864809538799108124) (lf 1319057) (lf 1319057)) (node (lf 9445588753034933305504) (lf 8855401037858544992332) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 6376054815) (lf 8559928838321111941132) (lf 6376054815) (lf 6376054815)) (node (lf 1056893) (lf 1126034055449444374) (lf 1056893) (lf 1056893)))) (node (node (node (lf 112710479093893) (lf 3424633) (lf 7748542329347709157414) (lf 112710479093893)) (node (lf 91277957943850287122137102) (lf 7527172394363048755240) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 52232104534031) (lf 141296773808142) (lf 52232104534031) (lf 52232104534031)) (node (lf 8389238829) (lf 8559955861018387841038) (lf 8389238829) (lf 8389238829))) (node (node (lf 117110136283283) (lf 7822122127965194256400) (lf 117110136283283) (lf 117110136283283)) (node (lf 134702859460773) (lf 9298239971626505338924) (lf 134702859460773) (lf 134702859460773)) (node (lf 7852499029) (lf 141304022384662) (lf 7852499029) (lf 7852499029)) (node (lf 139104933028069) (lf 693635708220522516) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 33537051025429) (lf 6715326497336932417564) (lf 33537051025429) (lf 33537051025429)) (node (lf 12685107357) (lf 8043699252721969889338) (lf 12685107357) (lf 12685107357)) (node (lf 67626341195803) (lf 945864782056669254) (lf 67626341195803) (lf 67626341195803)) (node (lf 140204713140459) (lf 1044919782924828694) (lf 140204713140459) (lf 140204713140459))) (node (node (lf 1026919682362613892) (lf 6862963501421172195358) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 113263121064130) (lf 9298276019115222040654) (lf 113263121064130) (lf 113263121064130)) (node (lf 778321) (lf 891789696731103244) (lf 778321) (lf 778321)) (node (lf 3457297) (lf 9002758790178584969242) (lf 3457297) (lf 3457297))))) (node (node (node (node (lf 188431) (lf 3506473) (lf 9003056027753991962650) (lf 188431)) (node (lf 128104447402149) (lf 6863008537417445982238) (lf 128104447402149) (lf 128104447402149)) (node (lf 50033081294923) (lf 9372081016405773746266) (lf 50033081294923) (lf 50033081294923)) (node (lf 2105553) (lf 8781388846397831544844) (lf 2105553) (lf 2105553))) (node (node (lf 113810124972175) (lf 963877532305375248) (lf 8560199086184591867974) (lf 113810124972175)) (node (lf 7583703081) (lf 9298275998224501112872) (lf 7583703081) (lf 7583703081)) (node (lf 8781587041621250719886) (lf 1107974028549603342) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 140203773485263) (lf 8559982882616152113166) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 5838675991) (lf 7600896307069098344464) (lf 5838675991) (lf 5838675991)) (node (lf 3825639465) (lf 9150539919346505515054) (lf 3825639465) (lf 3825639465)) (node (lf 65426781003799) (lf 1098966830100152346) (lf 65426781003799) (lf 65426781003799)) (node (lf 69826975031351) (lf 9224065672569438814228) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 34636696870935) (lf 6715398554930970476572) (lf 34636696870935) (lf 34636696870935)) (node (lf 12819325087) (lf 9298276008120105762874) (lf 12819325087) (lf 12819325087)) (node (lf 9224371956933029675162) (lf 1157555960211685458) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 139105067245757) (lf 1107976775717404694) (lf 139105067245757) (lf 139105067245757)))) (node (node (node (lf 109961364504708) (lf 3424585) (lf 8781541981979301953572) (lf 109961364504708)) (node (lf 475180) (lf 8855355976573503766558) (lf 475180) (lf 475180)) (node (lf 8634058123378647646346) (lf 1157506477490077708) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 66528037642281) (lf 9076689873965052117004) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 10035389090458612408334) (lf 954870334929666092) (lf 9224444002425929318470) (lf 10035389090458612408334)) (node (lf 16308986037) (lf 7527109346167288709164) (lf 16308986037) (lf 16308986037)) (node (lf 16174948559) (lf 1044923634168954900) (lf 16174948559) (lf 16174948559)) (node (lf 132507192074449) (lf 8560036925811680657422) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 32437673631771) (lf 9298239956233342550032) (lf 32437673631771) (lf 32437673631771)) (node (lf 1531963) (lf 8855355988668131672116) (lf 1531963) (lf 1531963)) (node (lf 5973401685) (lf 1071946882073083940) (lf 5973401685) (lf 5973401685)) (node (lf 1144050111280234678) (lf 9224119715764967358484) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 999887088878043278) (lf 7896044218846057807900) (lf 999887088878043278) (lf 999887088878043278)) (node (lf 1564833) (lf 8855419050058031251528) (lf 1564833) (lf 1564833)) (node (lf 14832853149) (lf 1157560360539963508) (lf 14832853149) (lf 14832853149)) (node (lf 140204578889951) (lf 1071972167417741334) (lf 140204578889951) (lf 140204578889951)))) (node (node (node (lf 41784394776589) (lf 3440993) (lf 9076843009546522525732) (lf 41784394776589)) (node (lf 103365905588364) (lf 9372080983420424912926) (lf 103365905588364) (lf 103365905588364)) (node (lf 990906280989769868) (lf 1157540562351046668) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 1117024664621449416) (lf 9224416948942327840780) (lf 1117024664621449416) (lf 1117024664621449416))) (node (node (lf 1220629) (lf 1144046259834699888) (lf 9224416987425234813010) (lf 1220629)) (node (lf 12416622741) (lf 9298086849239174463532) (lf 12416622741) (lf 12416622741)) (node (lf 120410953375891) (lf 111061479538710) (lf 120410953375891) (lf 120410953375891)) (node (lf 1990867) (lf 9076707889463073259534) (lf 1990867) (lf 1990867))) (node (node (lf 120407194820755) (lf 9371765728147973521432) (lf 120407194820755) (lf 120407194820755)) (node (lf 4094124085) (lf 9371864823832450269238) (lf 4094124085) (lf 4094124085)) (node (lf 16711885001) (lf 1071947978161569825) (lf 16711885001) (lf 16711885001)) (node (lf 9445854497302812229816) (lf 9224317874148572020756) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 3489988645) (lf 8855392004271011168284) (lf 3489988645) (lf 3489988645)) (node (lf 5704884297) (lf 9298140910026889052236) (lf 5704884297) (lf 5704884297)) (node (lf 4649007398023202455582) (lf 9224011624975863758860) (lf 4649007398023202455582) (lf 4649007398023202455582)) (node (lf 2105597) (lf 7453223280784909303834) (lf 2105597) (lf 2105597)))) (node (node (node (lf 7526974222789667537028) (lf 3539321) (lf 9076707902657212792870) (lf 7526974222789667537028)) (node (lf 105015105872015) (lf 9298059825442386935848) (lf 105015105872015) (lf 105015105872015)) (node (lf 114912858300615) (lf 1157515273717448718) (lf 114912858300615) (lf 114912858300615)) (node (lf 8322121772) (lf 9224038647673139658766) (lf 8322121772) (lf 8322121772))) (node (node (lf 99516071190661) (lf 6346391609265000529936) (lf 99516071190661) (lf 99516071190661)) (node (lf 65424767508519) (lf 7822230230848925761582) (lf 65424767508519) (lf 65424767508519)) (node (lf 102762974726248130400632852) (lf 1157515274522755098) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 136905641205941) (lf 909808493555531796) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 85837127663781805736280084) (lf 7600770212876601507868) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 16980091061) (lf 9371864826031473524794) (lf 16980091061) (lf 16980091061)) (node (lf 67626072629275) (lf 1157555959406379078) (lf 67626072629275) (lf 67626072629275)) (node (lf 140204578660539) (lf 1125984577425457174) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 3154452519) (lf 8043555122140730982430) (lf 3154452519) (lf 3154452519)) (node (lf 5436416071) (lf 9150666041026793046100) (lf 5436416071) (lf 5436416071)) (node (lf 729169) (lf 1071933684510277644) (lf 729169) (lf 729169)) (node (lf 3424537) (lf 7748524308352129875994) (lf 3424537) (lf 3424537)))))) (node (node (node (node (node (lf 1597573) (lf 3391773) (lf 9224263834251578359834) (lf 1597573)) (node (lf 12215189671) (lf 6862972508620426952734) (lf 12215189671) (lf 12215189671)) (node (lf 7047159881) (lf 8855419057754612645974) (lf 7047159881) (lf 7047159881)) (node (lf 1827033) (lf 6125012663782550487052) (lf 1827033) (lf 1827033))) (node (node (lf 1171471) (lf 3473789) (lf 9076743931454231822374) (lf 1171471)) (node (lf 1071961176731410598) (lf 9371864816135868874792) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 131405532717255) (lf 891801246435426318) (lf 131405532717255) (lf 131405532717255)) (node (lf 69826438094895) (lf 909805195020648462) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 117110136283269) (lf 9371657637358869921808) (lf 117110136283269) (lf 117110136283269)) (node (lf 11437512784544570728470) (lf 9297996778346138517550) (lf 11437512784544570728470) (lf 11437512784544570728470)) (node (lf 134704470319253) (lf 891801247240732698) (lf 134704470319253) (lf 134704470319253)) (node (lf 134705544077493) (lf 1107966880112623636) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 121506572230797) (lf 9150296715071022415900) (lf 121506572230797) (lf 121506572230797)) (node (lf 4228341807) (lf 8043735281518988918842) (lf 4228341807) (lf 4228341807)) (node (lf 121510733439131) (lf 1157562556476244038) (lf 121510733439131) (lf 121510733439131)) (node (lf 9372081034554964132026) (lf 1044925280483049494) (lf 9372081034554964132026) (lf 9372081034554964132026)))) (node (node (node (lf 581671) (lf 3359035) (lf 7305658340891777351716) (lf 581671)) (node (lf 15637749927) (lf 7527109338470707314718) (lf 15637749927) (lf 15637749927)) (node (lf 120410416455883) (lf 88520216551438) (lf 120410416455883) (lf 120410416455883)) (node (lf 1876163) (lf 7748380185467472363532) (lf 1876163) (lf 1876163))) (node (node (lf 783713206245908618) (lf 878304192388087836) (lf 8560235114981610897478) (lf 783713206245908618)) (node (lf 16174686383) (lf 7600842279266732589100) (lf 16174686383) (lf 16174686383)) (node (lf 5436465225) (lf 141297176461332) (lf 5436465225) (lf 5436465225)) (node (lf 1144046262788374702) (lf 6125057700878335901710) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 5838921751) (lf 8043699229632225706000) (lf 5838921751) (lf 5838921751)) (node (lf 8120639513) (lf 9150666020136072118318) (lf 8120639513) (lf 8120639513)) (node (lf 135804250415315) (lf 1157562553523453978) (lf 135804250415315) (lf 135804250415315)) (node (lf 136905775538391) (lf 8560027921910960783380) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 34636696838159) (lf 9371729701549977747484) (lf 34636696838159) (lf 34636696838159)) (node (lf 12819226783) (lf 9150503904843137646664) (lf 12819226783) (lf 12819226783)) (node (lf 6241869901) (lf 1157555961688080488) (lf 6241869901) (lf 6241869901)) (node (lf 69827243729007) (lf 1071965570347876374) (lf 69827243729007) (lf 69827243729007)))) (node (node (node (lf 10403029131) (lf 3539279) (lf 8560199067492894195748) (lf 10403029131)) (node (lf 368677) (lf 9298086841542593069086) (lf 368677) (lf 368677)) (node (lf 630859) (lf 738667307118895116) (lf 630859) (lf 630859)) (node (lf 61579698176040) (lf 9002920912068589207564) (lf 61579698176040) (lf 61579698176040))) (node (node (lf 14026940559) (lf 954870335869190202) (lf 9002956974950468698186) (lf 14026940559)) (node (lf 133053390700724) (lf 9371783753541599313964) (lf 133053390700724) (lf 133053390700724)) (node (lf 14027399313) (lf 1157559254585868308) (lf 14027399313) (lf 14027399313)) (node (lf 9445818464106941382832) (lf 7453376396575170412558) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 49481915793435) (lf 6346382606463792283672) (lf 49481915793435) (lf 49481915793435)) (node (lf 67624193450011) (lf 8855419039062914973748) (lf 67624193450011) (lf 67624193450011)) (node (lf 5973385241) (lf 1125990077601628196) (lf 5973385241) (lf 5973385241)) (node (lf 66528440295513) (lf 9002902902068126203924) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 270367) (lf 9371783744745506291740) (lf 270367) (lf 270367)) (node (lf 2105533) (lf 9372081006510169096264) (lf 2105533) (lf 2105533)) (node (lf 14832738461) (lf 639588114377064460) (lf 14832738461) (lf 14832738461)) (node (lf 9445881521099734106334) (lf 1099005860212703254) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 95118293049483) (lf 3408241) (lf 7453376409769309945894) (lf 95118293049483)) (node (lf 7449485359) (lf 9371765736944066543656) (lf 7449485359) (lf 7449485359)) (node (lf 1695823) (lf 1157560353560641548) (lf 1695823) (lf 1695823)) (node (lf 16846282987) (lf 666610811652964366) (lf 16846282987) (lf 16846282987))) (node (node (lf 46181367611413) (lf 9297843639466133225488) (lf 9003083092232709718120) (lf 46181367611413)) (node (lf 12148056213) (lf 8855401020266358947884) (lf 12148056213) (lf 12148056213)) (node (lf 1744981) (lf 141302814277654) (lf 1744981) (lf 1744981)) (node (lf 68727329169461) (lf 9076743918260092289038) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 8043492070650799079562) (lf 9371927857734559154200) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 4094074909) (lf 9150666024534118629430) (lf 4094074909) (lf 4094074909)) (node (lf 67626206978131) (lf 1125991177113255974) (lf 67626206978131) (lf 67626206978131)) (node (lf 69827377979451) (lf 9003083046053221351444) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 125905424130181) (lf 9371927859933582409756) (lf 125905424130181) (lf 125905424130181)) (node (lf 1630279) (lf 9372062994310682837068) (lf 1630279) (lf 1630279)) (node (lf 14967038159) (lf 7748299120674179547148) (lf 14967038159) (lf 14967038159)) (node (lf 3482023) (lf 9076536759274302636058) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 106662426919044) (lf 3359007) (lf 9002920919765170602010) (lf 106662426919044)) (node (lf 57727649128485) (lf 8855220868584682405918) (lf 57727649128485) (lf 57727649128485)) (node (lf 128107668906183) (lf 9298276023513268551766) (lf 128107668906183) (lf 128107668906183)) (node (lf 1810649) (lf 9076491715581447454732) (lf 1810649) (lf 1810649))) (node (node (lf 25840603766799) (lf 3383707) (lf 9076843010646034153510) (lf 25840603766799)) (node (lf 1071961176664227982) (lf 8855401018067335692328) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 131405532717199) (lf 945844441963970574) (lf 131405532717199) (lf 131405532717199)) (node (lf 69276682272814) (lf 1098956382188781582) (lf 69276682272814) (lf 69276682272814))) (node (node (lf 7822230218758660702340) (lf 8043555114444149587984) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 16577454263) (lf 9298077843139431333934) (lf 16577454263) (lf 16577454263)) (node (lf 1098997070630109332) (lf 1157536165243994138) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 9150688575524852891828) (lf 7305604288900155785236) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 6936696433977169445004) (lf 8043537106642709839900) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 4228309023) (lf 8855419042361449857082) (lf 4228309023) (lf 4228309023)) (node (lf 138003676356811) (lf 1157552661139882058) (lf 138003676356811) (lf 138003676356811)) (node (lf 8389615733) (lf 1125990074983677974) (lf 8389615733) (lf 8389615733)))) (node (node (node (lf 13490135173) (lf 3375425) (lf 8781397866791225835556) (lf 13490135173)) (node (lf 128105521160357) (lf 8043618172535514284062) (lf 128105521160357) (lf 128105521160357)) (node (lf 129206375243915) (lf 141302814277665) (lf 129206375243915) (lf 129206375243915)) (node (lf 133056612303042) (lf 9076545758776975998988) (lf 133056612303042) (lf 133056612303042))) (node (node (lf 927837191354310794) (lf 927848736225869854) (lf 9224317901636362715206) (lf 927837191354310794)) (node (lf 11879653521) (lf 9297942734051098345516) (lf 11879653521) (lf 11879653521)) (node (lf 7583965261) (lf 738678859507204116) (lf 7583965261) (lf 7583965261)) (node (lf 1974385) (lf 8781388847497343172622) (lf 1974385) (lf 1974385))) (node (node (lf 84628054252200188107210772) (lf 8043708236831480463376) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 16711622839) (lf 9372062977818008420398) (lf 16711622839) (lf 16711622839)) (node (lf 135804653068487) (lf 891802890870751265) (lf 135804653068487) (lf 135804653068487)) (node (lf 140204310421719) (lf 9224110708565712601108) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 86441664369572614550798358) (lf 6863008536317934354460) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 516145) (lf 9150512912042392404040) (lf 516145) (lf 516145)) (node (lf 8389369941) (lf 1157562558757945448) (lf 8389369941) (lf 8389369941)) (node (lf 69826975227999) (lf 945866977925742614) (lf 69826975227999) (lf 69826975227999)))) (node (node (node (lf 13624369291) (lf 3424599) (lf 9224281854147646013476) (lf 13624369291)) (node (lf 3020201997) (lf 8855419026968287068190) (lf 3020201997) (lf 3020201997)) (node (lf 5436448781) (lf 747686058225090572) (lf 5436448781) (lf 5436448781)) (node (lf 136904835899593) (lf 8781596011980690964492) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 7674638256168252850316) (lf 1144026468625399884) (lf 9224416983027188301898) (lf 7674638256168252850316)) (node (lf 1482805) (lf 7822338316140471222316) (lf 1482805) (lf 1482805)) (node (lf 49483795300435) (lf 141297579147286) (lf 49483795300435) (lf 49483795300435)) (node (lf 16443662547) (lf 9002902898769591320590) (lf 16443662547) (lf 16443662547))) (node (node (lf 120407194837147) (lf 6715326495137909162008) (lf 120407194837147) (lf 120407194837147)) (node (lf 16845873339) (lf 9372080995515052818484) (lf 16845873339) (lf 16845873339)) (node (lf 14564384981) (lf 891803994342080550) (lf 14564384981) (lf 14564384981)) (node (lf 113643749955257345633878072) (lf 8560199058696801173524) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 1319071) (lf 8043699236229295472668) (lf 1319071) (lf 1319071)) (node (lf 1450145) (lf 8855392030659290234956) (lf 1450145) (lf 1450145)) (node (lf 8523604059) (lf 7305550241306580729868) (lf 8523604059) (lf 8523604059)) (node (lf 9445881518900173848766) (lf 1108016358136594454) (lf 9445881518900173848766) (lf 9445881518900173848766)))) (node (node (node (lf 112710479126669) (lf 3539313) (lf 9002902911963730853926) (lf 112710479126669)) (node (lf 7449600047) (lf 9150422822457658785832) (lf 7449600047) (lf 7449600047)) (node (lf 61028197556295) (lf 666610818833612814) (lf 61028197556295) (lf 61028197556295)) (node (lf 8389533773) (lf 7305577264003856629774) (lf 8389533773) (lf 8389533773))) (node (node (lf 117108257235091) (lf 6862891436130552741904) (lf 117108257235091) (lf 117108257235091)) (node (lf 134702591025317) (lf 9298140892434703007788) (lf 134702591025317) (lf 134702591025317)) (node (lf 5704933397) (lf 141303619682326) (lf 5704933397) (lf 5704933397)) (node (lf 68177573347380) (lf 9003083042754686468110) (lf 68177573347380) (lf 68177573347380))) (node (node (lf 8043618172539877081226) (lf 6346391615862070296604) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 8389107741) (lf 9372080996614564446262) (lf 8389107741) (lf 8389107741)) (node (lf 52232909905995) (lf 1157536168196784198) (lf 52232909905995) (lf 52232909905995)) (node (lf 69277555056698) (lf 891797393312530454) (lf 69277555056698) (lf 69277555056698))) (node (node (lf 810742502202318980) (lf 6862945487022662680606) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 47284235075655) (lf 9371927887421373104206) (lf 47284235075655) (lf 47284235075655)) (node (lf 14966972575) (lf 9224038646573628030988) (lf 14966972575) (lf 14966972575)) (node (lf 3375377) (lf 7748380193164053757978) (lf 3375377) (lf 3375377))))) (node (node (node (node (lf 10000375941) (lf 3408169) (lf 9002956948562189631514) (lf 10000375941)) (node (lf 97318121824421) (lf 7822230222052832739358) (lf 97318121824421) (lf 97318121824421)) (node (lf 15638143177) (lf 9372026973210245202010) (lf 15638143177) (lf 15638143177)) (node (lf 1777873) (lf 7453223273088327909388) (lf 1777873) (lf 1777873))) (node (node (lf 43433863667727) (lf 3506559) (lf 9224471006431507546150) (lf 43433863667727)) (node (lf 3288702993) (lf 9371927866530652176424) (lf 3288702993) (lf 3288702993)) (node (lf 131406606491791) (lf 1157555955648282638) (lf 131406606491791) (lf 131406606491791)) (node (lf 140203907735759) (lf 6125012664882062114830) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 30238650343447) (lf 7822230214356251344912) (lf 30238650343447) (lf 30238650343447)) (node (lf 3825655861) (lf 9150512897748741242926) (lf 3825655861) (lf 3825655861)) (node (lf 65427317907539) (lf 1157552657918656538) (lf 65427317907539) (lf 65427317907539)) (node (lf 69827109511255) (lf 8781343814799604269076) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 8117414157133615890572) (lf 8855211860285916020764) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 8523341855) (lf 9150666026733141884986) (lf 8523341855) (lf 8523341855)) (node (lf 138003407790235) (lf 1157562556744679498) (lf 138003407790235) (lf 138003407790235)) (node (lf 8389566557) (lf 1044926379994693654) (lf 8389566557) (lf 8389566557)))) (node (node (node (lf 13490266257) (lf 3506497) (lf 7453376408669798318116) (lf 13490266257)) (node (lf 3959808045) (lf 9371783745845017919518) (lf 3959808045) (lf 3959808045)) (node (lf 8634058124478226456770) (lf 137449759055994) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 134155989721252) (lf 8560181039900245147660) (lf 134155989721252) (lf 134155989721252))) (node (node (lf 10035244966473436872716) (lf 1135014319085289502) (lf 9224416980828165046342) (lf 10035244966473436872716)) (node (lf 12282405011) (lf 7527091331768779194412) (lf 12282405011) (lf 12282405011)) (node (lf 7583965201) (lf 909808497246945300) (lf 7583965201) (lf 7583965201)) (node (lf 7584161873) (lf 7305658328797149446158) (lf 7584161873) (lf 7584161873))) (node (node (lf 14564139161) (lf 8855419019271705673744) (lf 14564139161) (lf 14564139161)) (node (lf 12416524441) (lf 8855274923874838855732) (lf 12416524441) (lf 12416524441)) (node (lf 1108004270019068102) (lf 1157536165915082788) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 1144050661371822262) (lf 8560036929110215540756) (lf 1144050661371822262) (lf 1144050661371822262))) (node (node (lf 122606218076303) (lf 7527109337371195686940) (lf 122606218076303) (lf 122606218076303)) (node (lf 1564861) (lf 9298113886230101524552) (lf 1564861) (lf 1564861)) (node (lf 14832853205) (lf 1157560360137310318) (lf 14832853205) (lf 14832853205)) (node (lf 115457138711704186097745982) (lf 1107996566926999574) (lf 115457138711704186097745982) (lf 115457138711704186097745982)))) (node (node (node (lf 42333143965709) (lf 3539291) (lf 9076743930354720194596) (lf 42333143965709)) (node (lf 846773498580074636) (lf 9298239963929923944478) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 114912724082829) (lf 909815644810723340) (lf 114912724082829) (lf 114912724082829)) (node (lf 136905372803241) (lf 8781695091172493295628) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 1269907) (lf 981902379597906006) (lf 9224480033421971603530) (lf 1269907)) (node (lf 11363716799950966136868) (lf 9298077842039919706156) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 120410953392339) (lf 141298384551958) (lf 120410953392339) (lf 120410953392339)) (node (lf 2023667) (lf 8560199055398266290190) (lf 2023667) (lf 2023667))) (node (node (lf 120407060603019) (lf 9297870665461944008728) (lf 120407060603019) (lf 120407060603019)) (node (lf 138001528610971) (lf 9298059833138968330294) (lf 138001528610971) (lf 138001528610971)) (node (lf 14564368585) (lf 945847192018108454) (lf 14564368585) (lf 14564368585)) (node (lf 136905641238713) (lf 8560235087493820203028) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 1351717) (lf 8043708243428550230044) (lf 1351717) (lf 1351717)) (node (lf 1630403) (lf 9298122895628379537484) (lf 1630403) (lf 1630403)) (node (lf 8523604047) (lf 8781289767206029213708) (lf 8523604047) (lf 8523604047)) (node (lf 1056889) (lf 1126035154961088534) (lf 1056889) (lf 1056889)))) (node (node (node (lf 112711552835717) (lf 3449251) (lf 8560199068592405823526) (lf 112711552835717)) (node (lf 97318524477583) (lf 7600959370658021179432) (lf 97318524477583) (lf 97318524477583)) (node (lf 61028197556239) (lf 725164211931660302) (lf 61028197556239) (lf 61028197556239)) (node (lf 8322416716) (lf 8781316789903305113614) (lf 8322416716) (lf 8322416716))) (node (node (lf 86321931657349) (lf 8043483056850111528976) (lf 86321931657349) (lf 86321931657349)) (node (lf 134702322458773) (lf 9372026947921477763116) (lf 134702322458773) (lf 134702322458773)) (node (lf 6241820693) (lf 738675003700289562) (lf 6241820693) (lf 6241820693)) (node (lf 139104933028053) (lf 738671705165316116) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 51129237069845) (lf 6862900449926877265948) (lf 51129237069845) (lf 51129237069845)) (node (lf 16980091067) (lf 8855355991966666555450) (lf 16980091067) (lf 16980091067)) (node (lf 67626072694859) (lf 1157540566243360838) (lf 67626072694859) (lf 67626072694859)) (node (lf 139105067032763) (lf 1071941381091704854) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 1026919682631049348) (lf 7379472335485979164702) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 117661167575234) (lf 9372062995410194464846) (lf 117661167575234) (lf 117661167575234)) (node (lf 778273) (lf 909804095509020684) (lf 778273) (lf 778273)) (node (lf 3490065) (lf 9076545766473557393434) (lf 3490065) (lf 3490065))))) (node (node (node (node (lf 319503) (lf 3522857) (lf 9076843004048964386842) (lf 319503)) (node (lf 11879653543) (lf 8043600158137004769310) (lf 11879653543) (lf 11879653543)) (node (lf 49483258363979) (lf 9298276037806919712880) (lf 49483258363979) (lf 49483258363979)) (node (lf 1712289) (lf 9002749775282748817420) (lf 1712289) (lf 1712289))) (node (node (lf 113811198713999) (lf 981891930814890000) (lf 8781560015069509140550) (lf 113811198713999)) (node (lf 7583703057) (lf 9372062974519473537064) (lf 7583703057) (lf 7583703057)) (node (lf 8781650092566125297806) (lf 1157560353694859278) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 140203773485231) (lf 8781343811501069385742) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 47832447000599) (lf 8043618164838932889616) (lf 47832447000599) (lf 47832447000599)) (node (lf 3825639449) (lf 9298113871936450363438) (lf 3825639449) (lf 3825639449)) (node (lf 65426780905495) (lf 1157559254988521498) (lf 65426780905495) (lf 65426780905495)) (node (lf 69277286588502) (lf 6125057704176870785044) (lf 69277286588502) (lf 69277286588502))) (node (node (lf 52228882915351) (lf 6862972507520915324956) (lf 52228882915351) (lf 52228882915351)) (node (lf 17114325179) (lf 9372062984415078187066) (lf 17114325179) (lf 17114325179)) (node (lf 9224371956933029609626) (lf 1098993766457311314) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1153060609606975676) (lf 1125991174495322134) (lf 1153060609606975676) (lf 1153060609606975676)))) (node (node (node (lf 109962438246532) (lf 3457353) (lf 9002902910864219226148) (lf 109962438246532)) (node (lf 475182) (lf 9298077834343338311710) (lf 475182) (lf 475182)) (node (lf 8634058124478159274122) (lf 88520081457164) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 62129453998121) (lf 9224263826554996965388) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 10035389090458612408332) (lf 954870335063883822) (lf 9224471024023693590598) (lf 10035389090458612408332)) (node (lf 16308936851) (lf 7896044227642150830124) (lf 16308936851) (lf 16308936851)) (node (lf 14027448465) (lf 1157552657516003348) (lf 14027448465) (lf 14027448465)) (node (lf 132507192074417) (lf 8781397854696597929998) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 50029859676187) (lf 9372026932528314974224) (lf 50029859676187) (lf 50029859676187)) (node (lf 4094124059) (lf 9150503893848021368884) (lf 4094124059) (lf 4094124059)) (node (lf 5973401673) (lf 1157555957124677668) (lf 5973401673) (lf 5973401673)) (node (lf 2039929) (lf 7453376399873705295892) (lf 2039929) (lf 2039929))) (node (node (lf 999903581619609754) (lf 8043618171436002656284) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 2105535) (lf 9298239987019668127816) (lf 2105535) (lf 2105535)) (node (lf 14832804045) (lf 1157562559563251828) (lf 14832804045) (lf 14832804045)) (node (lf 140204578889919) (lf 1098993765584617494) (lf 140204578889919) (lf 140204578889919)))) (node (node (node (lf 41784394874893) (lf 3473761) (lf 9003083054849314373668) (lf 41784394874893)) (node (lf 103365704188044) (lf 8855211866882985787432) (lf 103365704188044) (lf 103365704188044)) (node (lf 114362968260748) (lf 1044923633632083980) (lf 114362968260748) (lf 114362968260748)) (node (lf 1117024664621449384) (lf 9003083041655174840332) (lf 1117024664621449384) (lf 1117024664621449384))) (node (node (lf 29139004497941) (lf 1144052856904466556) (lf 9003083080138081812562) (lf 29139004497941)) (node (lf 16443187381) (lf 9371873825534146887724) (lf 16443187381) (lf 16443187381)) (node (lf 8043744303020015894674) (lf 141300800765974) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 2007157) (lf 9224281842053018107918) (lf 2007157) (lf 2007157))) (node (node (lf 120409073901723) (lf 8043618169236979400728) (lf 120409073901723) (lf 120409073901723)) (node (lf 4094124077) (lf 9371900852629469298742) (lf 4094124077) (lf 4094124077)) (node (lf 14564270233) (lf 1071947981584711718) (lf 14564270233) (lf 14564270233)) (node (lf 9445854497302006923448) (lf 8781695095570539806740) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 3490021413) (lf 8043744272225569259548) (lf 3490021413) (lf 3490021413)) (node (lf 5637767240) (lf 9150666036628746534988) (lf 5637767240) (lf 5637767240)) (node (lf 14967070935) (lf 666609712141336588) (lf 14967070935) (lf 14967070935)) (node (lf 2105593) (lf 7748371185964799000602) (lf 2105593) (lf 2105593)))) (node (node (node (lf 7527046280383705464964) (lf 3375485) (lf 9224281855247157641254) (lf 7527046280383705464964)) (node (lf 131404458746023) (lf 9371846801737359360040) (lf 131404458746023) (lf 131404458746023)) (node (lf 131405666967751) (lf 747675606019481614) (lf 131405666967751) (lf 131405666967751)) (node (lf 1957999) (lf 693632409685639182) (lf 1957999) (lf 1957999))) (node (node (lf 117110136316053) (lf 6862900443329807499280) (lf 117110136316053) (lf 117110136316053)) (node (lf 65424767508503) (lf 9297969756748374245422) (lf 65424767508503) (lf 65424767508503)) (node (lf 134704738771155) (lf 747682203089248282) (lf 134704738771155) (lf 134704738771155)) (node (lf 136905641074869) (lf 945837291111366676) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 85837127663781805736280076) (lf 7822131141761518780444) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 12684992669) (lf 8043708259921224646714) (lf 12684992669) (lf 12684992669)) (node (lf 104576584825608357357961242) (lf 1157559257941311558) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 138004481663163) (lf 747687700647411734) (lf 138004481663163) (lf 138004481663163))) (node (node (lf 3691372583) (lf 8855211861385427648542) (lf 3691372583) (lf 3691372583)) (node (lf 5973286983) (lf 9298239993616737894484) (lf 5973286983) (lf 5973286983)) (node (lf 1056857) (lf 1098955282677153804) (lf 1056857) (lf 1056857)) (node (lf 3473689) (lf 8560181047596826542106) (lf 3473689) (lf 3473689)))))) (node (node (node (node (node (lf 1204363) (lf 3473693) (lf 7748542322750639390746) (lf 1204363)) (node (lf 12215238823) (lf 7600842271570151194654) (lf 12215238823) (lf 12215238823)) (node (lf 12101532535098593321030) (lf 9150666042126304673878) (lf 12101532535098593321030) (lf 12101532535098593321030)) (node (lf 1827025) (lf 7305604284502109274124) (lf 1827025) (lf 1827025))) (node (node (lf 2080514063) (lf 3506557) (lf 9224317884044176670758) (lf 2080514063)) (node (lf 1071953480082833550) (lf 8855364989270316662824) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 113813078204559) (lf 1157533965415399438) (lf 113813078204559) (lf 113813078204559)) (node (lf 69276749652046) (lf 945833992576483342) (lf 69276749652046) (lf 69276749652046))) (node (node (lf 6641530511650192507012) (lf 6862963493724590800912) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 12416639143) (lf 9371783754641110941742) (lf 12416639143) (lf 12416639143)) (node (lf 1098999269854716114) (lf 891797397272313882) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 9298276040563618513108) (lf 1125981278890541076) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 121508719730843) (lf 9297870667660967264284) (lf 121508719730843) (lf 121508719730843)) (node (lf 4228341791) (lf 8855392020763685584954) (lf 4228341791) (lf 4228341791)) (node (lf 138003542139083) (lf 945866983227408458) (lf 138003542139083) (lf 138003542139083)) (node (lf 9298289549712696230074) (lf 1071946878649925654) (lf 9298289549712696230074) (lf 9298289549712696230074)))) (node (node (node (lf 11342585989) (lf 3391803) (lf 7453232293481722200100) (lf 11342585989)) (node (lf 11879653541) (lf 7600896314765679738910) (lf 11879653541) (lf 11879653541)) (node (lf 129206509478091) (lf 88520619204628) (lf 129206509478091) (lf 129206509478091)) (node (lf 1990891) (lf 8560036924712169029644) (lf 1990891) (lf 1990891))) (node (node (lf 927828394321764490) (lf 981891931620196380) (lf 8781596043866528170054) (lf 927828394321764490)) (node (lf 11879686313) (lf 8043564137036567134252) (lf 11879686313) (lf 11879686313)) (node (lf 7583965263) (lf 725164212334313492) (lf 7583965263) (lf 7583965263)) (node (lf 1080995317913600174) (lf 7305649321597894688782) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 1253401) (lf 9150503874056812068880) (lf 1253401) (lf 1253401)) (node (lf 12416639157) (lf 9298239972726016966702) (lf 12416639157) (lf 12416639157)) (node (lf 135804250415303) (lf 747687700647411745) (lf 135804250415303) (lf 135804250415303)) (node (lf 140204444672215) (lf 8781388850795878055956) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 52228882882575) (lf 6862999529118679597084) (lf 52228882882575) (lf 52228882882575)) (node (lf 17114325167) (lf 9298077857433082495048) (lf 17114325167) (lf 17114325167)) (node (lf 8389369947) (lf 1157559260223012968) (lf 8389369947) (lf 8389369947)) (node (lf 69827243728991) (lf 1098987168514752534) (lf 69827243728991) (lf 69827243728991)))) (node (node (node (lf 13624254603) (lf 3391829) (lf 8781559996377811468324) (lf 13624254603)) (node (lf 499757) (lf 9371873817837565493278) (lf 499757) (lf 499757)) (node (lf 5167996941) (lf 738678858970333196) (lf 5167996941) (lf 5167996941)) (node (lf 65977744687144) (lf 9076707888363561631756) (lf 65977744687144) (lf 65977744687144))) (node (node (lf 11879456909) (lf 981891933633462330) (lf 9076743951245441122378) (lf 11879456909)) (node (lf 133053122248850) (lf 7527172396562072010796) (lf 133053122248850) (lf 133053122248850)) (node (lf 16174948497) (lf 1157560354097512468) (lf 16174948497) (lf 16174948497)) (node (lf 1153054011328954544) (lf 7748524301755060109326) (lf 1153054011328954544) (lf 1153054011328954544))) (node (node (lf 49481915809819) (lf 6862891440528599253016) (lf 49481915809819) (lf 49481915809819)) (node (lf 8254873627) (lf 9150666023434607001652) (lf 8254873627) (lf 8254873627)) (node (lf 8120901705) (lf 1157562554194542628) (lf 8120901705) (lf 8120901705)) (node (lf 66528440295481) (lf 9076689878363098628116) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 270365) (lf 8043681221830785957916) (lf 270365) (lf 270365)) (node (lf 1515697) (lf 8855365009061525962828) (lf 1515697) (lf 1515697)) (node (lf 16980353181) (lf 5682236762817187397644) (lf 16980353181) (lf 16980353181)) (node (lf 9445881521099734106302) (lf 1108013059601661974) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 112710479093899) (lf 3457393) (lf 7748524314949199642662) (lf 112710479093899)) (node (lf 3154436111) (lf 7379535391378320605224) (lf 3154436111) (lf 3154436111)) (node (lf 44535523139655) (lf 1157562552583929868) (lf 44535523139655) (lf 44535523139655)) (node (lf 16040943819) (lf 5682263785514463297550) (lf 16040943819) (lf 16040943819))) (node (node (lf 46182978256917) (lf 5829873768000938803216) (lf 9224480053213180903534) (lf 46182978256917)) (node (lf 16443154597) (lf 9150548925446248644652) (lf 16443154597) (lf 16443154597)) (node (lf 5973385299) (lf 130852689133590) (lf 5973385299) (lf 5973385299)) (node (lf 68177774944340) (lf 9224317870850037137422) (lf 68177774944340) (lf 68177774944340))) (node (node (lf 8043618172539944263826) (lf 9372026936926361485336) (lf 8043618172539944263826) (lf 8043618172539944263826)) (node (lf 8389107765) (lf 9298239977124063477814) (lf 8389107765) (lf 8389107765)) (node (lf 51133398278171) (lf 1157562554328760358) (lf 51133398278171) (lf 51133398278171)) (node (lf 68727731871803) (lf 9076870022348193775636) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 99517413499013) (lf 9298239962830412316700) (lf 99517413499013) (lf 99517413499013)) (node (lf 5302198343) (lf 9372081008709192351820) (lf 5302198343) (lf 5302198343)) (node (lf 17114587351) (lf 8781316788803793485836) (lf 17114587351) (lf 17114587351)) (node (lf 3514795) (lf 9224110711864247484442) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1155205) (lf 3408159) (lf 9076707896060143026202) (lf 1155205)) (node (lf 10920724719606218145828) (lf 9297942726354516951070) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 14564270279) (lf 9372081014206750490710) (lf 14564270279) (lf 14564270279)) (node (lf 1810641) (lf 9224065668171392303116) (lf 1810641) (lf 1810641))) (node (node (lf 43432789811215) (lf 3408255) (lf 9003083055948826001446) (lf 43432789811215)) (node (lf 3288719401) (lf 9150548923247225389096) (lf 3288719401) (lf 3288719401)) (node (lf 131406606491847) (lf 1157540562485264398) (lf 131406606491847) (lf 131406606491847)) (node (lf 140203907735787) (lf 1107963581577740302) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 7822230220957683957892) (lf 8855211853688846254096) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 16577388711) (lf 9371864819434403758126) (lf 16577388711) (lf 16577388711)) (node (lf 1098999269653364884) (lf 945844442769276954) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 9298262528114529304756) (lf 7453178241490100633620) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 8117288054694580748428) (lf 6862963500321660567580) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 8523341879) (lf 9150566947541339553850) (lf 8523341879) (lf 8523341879)) (node (lf 138003407855819) (lf 1157555959674814538) (lf 138003407855819) (lf 138003407855819)) (node (lf 68727732084797) (lf 891803990382395414) (lf 68727732084797) (lf 68727732084797)))) (node (node (node (lf 13490266245) (lf 3408193) (lf 9002758795676143108132) (lf 13490266245)) (node (lf 15637749925) (lf 8855274911780210950174) (lf 15637749925) (lf 15637749925)) (node (lf 129207314800843) (lf 141303619682337) (lf 129207314800843) (lf 129207314800843)) (node (lf 16443580645) (lf 9224119711366920847372) (lf 16443580645) (lf 16443580645))) (node (node (lf 1187857) (lf 963877533244899358) (lf 8781695123058330501190) (lf 1187857)) (node (lf 16174686377) (lf 9371729710346070769708) (lf 16174686377) (lf 16174686377)) (node (lf 5436448785) (lf 747686058761961492) (lf 5436448785) (lf 5436448785)) (node (lf 7584211049) (lf 9002749776382260445198) (lf 7584211049) (lf 7584211049))) (node (node (lf 10330573028833030774806) (lf 8855364976076177129488) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 12416622761) (lf 9372080992216517935150) (lf 12416622761) (lf 12416622761)) (node (lf 9076798002144061571270) (lf 1157533966891794468) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 135805995245751) (lf 7305658332095684329492) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 86441664369572614550798350) (lf 7822239228152575868956) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 1056831) (lf 7896161336625625464904) (lf 1056831) (lf 1056831)) (node (lf 6241820701) (lf 1099009158747635745) (lf 6241820701) (lf 6241820701)) (node (lf 69826975227967) (lf 1044946171204288534) (lf 69826975227967) (lf 69826975227967)))) (node (node (node (lf 909811796654784651) (lf 3539287) (lf 8560235096289913225252) (lf 909811796654784651)) (node (lf 4094009357) (lf 9150566932148176764958) (lf 4094009357) (lf 4094009357)) (node (lf 761933) (lf 1157516373094875148) (lf 761933) (lf 761933)) (node (lf 136904835899561) (lf 9002956940865608237068) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 10403094675) (lf 963883583041880142) (lf 9003083075740035301450) (lf 10403094675)) (node (lf 64325524299813) (lf 8043699245025388494892) (lf 64325524299813) (lf 64325524299813)) (node (lf 5772050515) (lf 90170758299670) (lf 5772050515) (lf 5772050515)) (node (lf 2007283) (lf 9076689875064563744782) (lf 2007283) (lf 2007283))) (node (node (lf 102814874558611) (lf 6862900447727854010392) (lf 102814874558611) (lf 102814874558611)) (node (lf 138001394393243) (lf 8043618185729653817398) (lf 138001394393243) (lf 138001394393243)) (node (lf 14564384969) (lf 1157533967026012198) (lf 14564384969) (lf 14564384969)) (node (lf 136905775554793) (lf 8781559987581718446100) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 1319069) (lf 8855355975473992138780) (lf 1319069) (lf 1319069)) (node (lf 2105521) (lf 9150539935839179931724) (lf 2105521) (lf 2105521)) (node (lf 6376087583) (lf 7453124193896525578252) (lf 6376087583) (lf 6376087583)) (node (lf 2105473) (lf 1126030756914511894) (lf 2105473) (lf 2105473)))) (node (node (node (lf 112711552868493) (lf 3375481) (lf 9076689888258703278118) (lf 112711552868493)) (node (lf 7449468943) (lf 9297996775047603634216) (lf 7449468943) (lf 7449468943)) (node (lf 43435743043599) (lf 1157506477624295438) (lf 43435743043599) (lf 43435743043599)) (node (lf 8389533741) (lf 7453151216593801478158) (lf 8389533741) (lf 8389533741))) (node (node (lf 99516339626131) (lf 7526974222785304559632) (lf 99516339626131) (lf 99516339626131)) (node (lf 134702591025301) (lf 9371927868729675431980) (lf 134702591025301) (lf 134702591025301)) (node (lf 64327135158293) (lf 141303753916438) (lf 64327135158293) (lf 64327135158293)) (node (lf 139104664576213) (lf 9076897040647423164430) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 1286173) (lf 6420178592157042720796) (lf 1286173) (lf 1286173)) (node (lf 12685107381) (lf 8043681238323460374586) (lf 12685107381) (lf 12685107381)) (node (lf 52232909905947) (lf 945864778902454305) (lf 52232909905947) (lf 52232909905947)) (node (lf 68177976049722) (lf 909811792090447894) (lf 68177976049722) (lf 68177976049722))) (node (node (lf 1026919682631073957) (lf 8043537107742221467678) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 118211393167559) (lf 9150666037728258162766) (lf 118211393167559) (lf 118211393167559)) (node (lf 17114587295) (lf 738667307118805004) (lf 17114587295) (lf 17114587295)) (node (lf 3408145) (lf 8560036932408750424090) (lf 3408145) (lf 3408145))))) (node (node (node (node (lf 11074117765) (lf 3424553) (lf 9076743924857162055706) (lf 11074117765)) (node (lf 101716168335525) (lf 8043591150937750011934) (lf 101716168335525) (lf 101716168335525)) (node (lf 1044953874766045382) (lf 9298276025712291807322) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 2105561) (lf 7748371178268217606156) (lf 2105561) (lf 2105561))) (node (node (lf 96216999387275) (lf 3539327) (lf 9224480013630762303526) (lf 96216999387275)) (node (lf 7583703085) (lf 9298239969427482083368) (lf 7583703085) (lf 7583703085)) (node (lf 8781650092566125297862) (lf 1098966829294845966) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 140203907735727) (lf 7305604285601620901902) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 47830836387863) (lf 9371765723749927010320) (lf 47830836387863) (lf 47830836387863)) (node (lf 3825655833) (lf 9298086850338686091310) (lf 3825655833) (lf 3825655833)) (node (lf 65426781003847) (lf 1071945232335880218) (lf 65426781003847) (lf 65426781003847)) (node (lf 69827109511223) (lf 9002704743684521541652) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 1302559) (lf 9297933718055750565916) (lf 1302559) (lf 1302559)) (node (lf 12819325111) (lf 9298239979323086733370) (lf 12819325111) (lf 12819325111)) (node (lf 9224371956933029675210) (lf 1044950573076250706) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 8389566525) (lf 1071947978161569814) (lf 8389566525) (lf 8389566525)))) (node (node (node (lf 13490266265) (lf 3522881) (lf 7748524313849688014884) (lf 13490266265)) (node (lf 3892690988) (lf 8043681222930297585694) (lf 3892690988) (lf 3892690988)) (node (lf 8043708269824413548682) (lf 725157614727577612) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1908841) (lf 8781541968785162420236) (lf 1908841) (lf 1908841))) (node (node (lf 10035389081661512728588) (lf 954870334661230632) (lf 9003083073541012045894) (lf 10035389081661512728588)) (node (lf 16308953269) (lf 8855256905078282829868) (lf 16308953269) (lf 16308953269)) (node (lf 14027448525) (lf 1157536164841340948) (lf 14027448525) (lf 14027448525)) (node (lf 7584161841) (lf 7453232281387094294542) (lf 7584161841) (lf 7584161841))) (node (node (lf 972878685320454292) (lf 9298140877041540218896) (lf 972878685320454292) (lf 972878685320454292)) (node (lf 16711622825) (lf 7527172400960118521908) (lf 16711622825) (lf 16711622825)) (node (lf 1108007568621101254) (lf 1157540563961659428) (lf 1108007568621101254) (lf 1108007568621101254)) (node (lf 1117028513516011702) (lf 8781397857995132813332) (lf 1117028513516011702) (lf 1117028513516011702))) (node (node (lf 122608365592719) (lf 7600896313666168111132) (lf 122608365592719) (lf 122608365592719)) (node (lf 1564857) (lf 8855401035659521736776) (lf 1564857) (lf 1564857)) (node (lf 14832853197) (lf 1126030759531855982) (lf 14832853197) (lf 14832853197)) (node (lf 115457138711701987074490430) (lf 1126010965704917014) (lf 115457138711701987074490430) (lf 115457138711701987074490430)))) (node (node (node (lf 42334217707533) (lf 3375457) (lf 9224317882944665042980) (lf 42334217707533)) (node (lf 103365905588388) (lf 9372026940224896368670) (lf 103365905588388) (lf 103365905588388)) (node (lf 121509793849485) (lf 1157536164304470028) (lf 121509793849485) (lf 121509793849485)) (node (lf 132506789159081) (lf 9003056020057410568204) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 14161240211) (lf 1144031966183538774) (lf 8781695129655400267858) (lf 14161240211)) (node (lf 93091568025198314593222676) (lf 9371864818334892130348) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 118211795902611) (lf 108862456250390) (lf 118211795902611) (lf 118211795902611)) (node (lf 16846315731) (lf 8781559984283183562766) (lf 16846315731) (lf 16846315731))) (node (node (lf 120409073885339) (lf 7527046284777389129752) (lf 120409073885339) (lf 120409073885339)) (node (lf 16845856923) (lf 9371846809433940754486) (lf 16845856923) (lf 16845856923)) (node (lf 16711885013) (lf 1157540564095877158) (lf 16711885013) (lf 16711885013)) (node (lf 9445854497302812360920) (lf 8781596016378737475604) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 29140078370853) (lf 7896161312436369653788) (lf 29140078370853) (lf 29140078370853)) (node (lf 1663171) (lf 8855419052257054507084) (lf 1663171) (lf 1663171)) (node (lf 6375989279) (lf 9002650696090946486284) (lf 6375989279) (lf 6375989279)) (node (lf 1056881) (lf 6125057707475405668378) (lf 1056881) (lf 1056881)))) (node (node (node (lf 112711552966797) (lf 3473785) (lf 8781559997477323096102) (lf 112711552966797)) (node (lf 131403519221927) (lf 7822320299542938452008) (lf 131403519221927) (lf 131403519221927)) (node (lf 61028197523471) (lf 1157509776159227918) (lf 61028197523471) (lf 61028197523471)) (node (lf 8322416684) (lf 9002677718788222386190) (lf 8322416684) (lf 8322416684))) (node (node (lf 99516339658901) (lf 9297861653864642740240) (lf 99516339658901) (lf 99516339658901)) (node (lf 9002857885867424645268) (lf 9372080991117006307372) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 64327672045589) (lf 738678859909857306) (lf 64327672045589) (lf 64327672045589)) (node (lf 139104933028021) (lf 747678904554274836) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 33537051025421) (lf 7379409283991684235292) (lf 33537051025421) (lf 33537051025421)) (node (lf 12685058221) (lf 9150503897146556252218) (lf 12685058221) (lf 12685058221)) (node (lf 50033349713947) (lf 1157552660871446598) (lf 50033349713947) (lf 50033349713947)) (node (lf 140204578791643) (lf 1098962979258581014) (lf 140204578791643) (lf 140204578791643))) (node (node (lf 1368103) (lf 7527046288075924013086) (lf 1368103) (lf 1368103)) (node (lf 117661570228418) (lf 9372081009808703979598) (lf 117661570228418) (lf 117661570228418)) (node (lf 761945) (lf 945832893064855564) (lf 761945) (lf 761945)) (node (lf 3522833) (lf 9224119719063502241818) (lf 3522833) (lf 3522833))))) (node (node (node (node (lf 581647) (lf 3359023) (lf 9076870025646728658970) (lf 581647)) (node (lf 128104984289447) (lf 9297978755151535980574) (lf 128104984289447) (lf 128104984289447)) (node (lf 5235114059) (lf 9372063014101892137072) (lf 5235114059) (lf 5235114059)) (node (lf 9445732885817342951584) (lf 9224110704167666089996) (lf 9445732885817342951584) (lf 9445732885817342951584))) (node (node (lf 113810124955787) (lf 954870333587488792) (lf 9002920943954426413126) (lf 113810124955787)) (node (lf 11879702701) (lf 9372080988917983051816) (lf 11879702701) (lf 11879702701)) (node (lf 8781650092566125265038) (lf 1125988427059118094) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 131407411798191) (lf 9002704740385986658318) (lf 131407411798191) (lf 131407411798191))) (node (node (lf 3691241495) (lf 9297996761853464100880) (lf 3691241495) (lf 3691241495)) (node (lf 8120639541) (lf 8855419035764380090414) (lf 8120639541) (lf 8120639541)) (node (lf 103367511432038939215151126) (lf 1107974029354909722) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 69277286588470) (lf 7305649324896429572116) (lf 69277286588470) (lf 69277286588470))) (node (node (lf 34636696870927) (lf 7822203199355556839452) (lf 34636696870927) (lf 34636696870927)) (node (lf 12819292335) (lf 9372080998813587701818) (lf 12819292335) (lf 12819292335)) (node (lf 9224362949183415074970) (lf 1157559258746617938) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 1153060609606779068) (lf 909835981346619414) (lf 1153060609606779068) (lf 1153060609606779068)))) (node (node (node (lf 109962438312068) (lf 3490121) (lf 9076689887159191650340) (lf 109962438312068)) (node (lf 1417261) (lf 9371864810638310735902) (lf 1417261) (lf 1417261)) (node (lf 1679437) (lf 141296639590412) (lf 1679437) (lf 1679437)) (node (lf 66527500509225) (lf 7748542315054057996300) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 9731956877) (lf 963877534318641198) (lf 9224480031222948347974) (lf 9731956877)) (node (lf 12550856851) (lf 8043618180232095678508) (lf 12550856851) (lf 12550856851)) (node (lf 14027432137) (lf 1071945231933227028) (lf 14027432137) (lf 14027432137)) (node (lf 1153054011731804368) (lf 9002758783581515202574) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 50031738724379) (lf 9298275985030361579536) (lf 50031738724379) (lf 50031738724379)) (node (lf 67624059232283) (lf 9371864822732938641460) (lf 67624059232283) (lf 67624059232283)) (node (lf 8120901719) (lf 1098968476816801825) (lf 8120901719) (lf 8120901719)) (node (lf 66528440393833) (lf 7748524305053594992660) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 8191210140627843104910) (lf 8855274910680699322396) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 1548473) (lf 9372026963314640552008) (lf 1548473) (lf 1548473)) (node (lf 16980353237) (lf 1126035157578367094) (lf 16980353237) (lf 16980353237)) (node (lf 140204578824415) (lf 1108000964973576214) (lf 140204578824415) (lf 140204578824415)))) (node (node (node (lf 86321394720907) (lf 3490145) (lf 9076870031144286797860) (lf 86321394720907)) (node (lf 846773498580074636) (lf 7379517376979811090472) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 990906280989769868) (lf 1157552656979132428) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 1080992018976014504) (lf 9076870017950147264524) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 46731190542357) (lf 6346364587667236257808) (lf 9076870056433054236754) (lf 46731190542357)) (node (lf 12685058213) (lf 8043735273822407524396) (lf 12685058213) (lf 12685058213)) (node (lf 8929188018558074372242) (lf 115459526115350) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 68727597867093) (lf 8560235084195285319694) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 120409073868947) (lf 9150503878454858579992) (lf 120409073868947) (lf 120409073868947)) (node (lf 4094124061) (lf 8855401025763917086774) (lf 4094124061) (lf 4094124061)) (node (lf 16711884953) (lf 1157555957258895398) (lf 16711884953) (lf 16711884953)) (node (lf 9445854496202495295672) (lf 9003056024455457079316) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 99517413531813) (lf 8855419025868775440412) (lf 99517413531813) (lf 99517413531813)) (node (lf 622664) (lf 9298239989218691383372) (lf 622664) (lf 622664)) (node (lf 14967070927) (lf 6124985642184786214924) (lf 14967070927) (lf 14967070927)) (node (lf 2105585) (lf 8560027925209495666714) (lf 2105585) (lf 2105585)))) (node (node (node (lf 7527046286980976582794) (lf 3391869) (lf 8560235097389424853030) (lf 7527046286980976582794)) (node (lf 131403384938639) (lf 8855355982071061905448) (lf 131403384938639) (lf 131403384938639)) (node (lf 114912858267791) (lf 747686058359308302) (lf 114912858267791) (lf 114912858267791)) (node (lf 69826572574799) (lf 738668406630432782) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 99516339626117) (lf 8043492064049366286352) (lf 99516339626117) (lf 99516339626117)) (node (lf 65425170161703) (lf 7600896323561772761134) (lf 65425170161703) (lf 65425170161703)) (node (lf 119311307530389) (lf 747686059164614682) (lf 119311307530389) (lf 119311307530389)) (node (lf 139104664461525) (lf 1044916484389912596) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 85837127663781805736230924) (lf 7895918118056491204636) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 16980091053) (lf 8855364999165921312826) (lf 16980091053) (lf 16980091053)) (node (lf 104576584825608357357895706) (lf 1107994370789785670) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 9372081034555501134042) (lf 891802890870751254) (lf 9372081034555501134042) (lf 9372081034555501134042))) (node (node (lf 29689901285415) (lf 9150359766565317345310) (lf 29689901285415) (lf 29689901285415)) (node (lf 7047028807) (lf 9372026969911710318676) (lf 7047028807) (lf 7047028807)) (node (lf 729121) (lf 1107962482066112524) (lf 729121) (lf 729121)) (node (lf 3490073) (lf 8781541976481743814682) (lf 3490073) (lf 3490073)))))))
set_option maxRecDepth 524288 in
private def p39818 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x184430d87d90fb62db43ef8b6914ca2d5c3368b5b08c6014422c80470fba2dac31c88c30c2e0f441e5866f157201bc03a8077122e26cc5368325063e256c598800d01d604da8f0c0d3229700540064b61808e0032510c7db0fb22db41b685b30fbe2da425a829d03961f745b587cf07a22882536c7db0fb22db41b685b30fbe2da425a829d03961f745b587cf07a21b7c2a18a218e9a21c443987e10fc620143f8885b02fa02e43008139034202148e38a2094cb1f643ef8b690fb62db490087d90fbe2da43ee8b6b14da18ec5328035122e00dc4ad9205240647843ec87df16d212d43ee8b6b0a9607243ed8b6d00a202f43f787f10fe61f843f187e5100a1fec419885d025e06a44d98077221d06a63ed87d916da1f3c30483d1077a16cc1b6860102fa0ecc0d48139229529b63ec87dd16d61f7c5b487db16da230c30d86170c2219bc3368ab916b6482c903845908c6011c028806f00ee245c4d981cb053a16cc1b691fb0fde1f84402817d02fe036c8ff85090a7e2d8426b8a6ca4171f643ee920516d548260ef865ca40f1f643ee8b6b16ba150c3ed8b6d0dbe1f3c3a688730fc61fc43ef8b690cda2d6c3378ab90c361844901846323f701440378917039647ea902c323064a299401b895aa4070a6c14e8a65006a245a900c66d16b547fe09c87d90fba2dac3ef8b690fb62db43e7861b0c2e18441e883c501b614440c886dd13661d340b888730cde19b43f18ab916b61fc4231806f122e47f614e91fb896a02f28fcc57b1b1121fe440887ea3ef1b7c2a185ad0e9a47d627d884710e147ce32d8da6a3e31b34316488390ea220a400c7e91001331e663873f197947be09f91ed8ece34928f5c0d506b147a606a800ca3cf46c41ac51e5802200328f1c61107a20f140ca80cf032547863ec87df16d21f6c5b683cf078a19bc12d8ab8a3bf035c00651dd8db20d5c06a82caa3b7188c88951d99b0a11b46dc51218c661b3c8904bd98fbe1f745ec866d182146963ef87dd0fb2469435151d781ae4756024800ca3a70b4c0ee51d1847e08e28e7c5bb02aa064a8e6c6550ebd472e8e5836106ba265a8e5c98f06d6270a8e4c3d507ed468630487d92341471e1de8609037d47160a9814f0019470e022807ca38318043d9888b10ad46fe1bc81cf01de05440c84169839e05a28dec3d90a6105a62dd8168a377208416b51b9839e0dcc1cb83d2a36f18c40f951b58d9618b28d9c29f04b546c6022800c82d3177c30f416782d2001c0b346c78fbe130c36351af8c12182c1e951ad8fbe1b1a8d5c0cf020d46a641783b2a34f1abc34551a58c4e1cca8c7d18f0765468e1ea800ca343126424f86670d49467e335862ca33b1b54164519b808a01e28ccc6d10e65465e3f48862a32b1f8c43951938c0220144408858908f2204423485f8fce217c30051918c0a12628c7c82d11172234445518da0ae15dc826518b86a61b6418582c4a3130d4c18591878db20b2a8c2c6590ebd460e6248c4707a535166a28d4707a54606368862ca2ff0ddc15383d2a2fb0b9408341b9839a0e6c0dc517b8f721cea412c88d104945e606c80d11e4545de332862c87e30f541f847b78fa21eda8bac7d30b660ecc0bf882f22e7220440251718fae1ae41d9886710d220ca8b7c7d30fae19da8b6c6330c5945ae36a862ca2d30344006484b911a212a8b3c2f503e9459606c80d11bc9458e3ef87db0fb22fdc3408bf0a2c31f6c8868b0ca2bf184430480d901aa166a8aec3cf077a199c1424a6d8c3618440068a6b801e118a533c7df0fba29b4533863914d5456e133823ca2b3119421151538fbe1f748a942b9804a0ae433287db0fb21b643bf856103ee1f7c1e783bd0d461a942328283091a124c2118d6ca2af1b2c3835155803200325b2c7df0fba18f431f8b64a2a718f431f8c06a2a31994882c7df0fb21a8a15cc7db0fb20ae488286d90efd452e0de8a20a21f19bc55c510585721f6c3ec8561221e452c31187810676453c6cd91471b6618cc882514f867643c28a6c43f07c5452e3088609221e16641eb82b922931b64316514789d61342079c10501e600328a2c1710289450e28984d2a2831b94268513f84d208e289ec4eb07c544ee38a84d2a27313ac6dd513780423382887c2b90fb61f6436b858f221e1e0289ac0251ad944ce6da846d1b0144c600c810ea25f1124210512d8c2e184400c8510a25705c4073512981a60032893c23f0475449602180a8a24710fc21051218fba1f6c1738708a22311b4211510d8fbe1f6c888910ca21f0cec878911f1b1d0ae63ed87d90c4e19a415c8783221e447e2b0911aa23b0364006511b888a108288cc7dd0fb214ac39951178086445605f80a8a227036416551118fbe1f6c3388673164d443e30886090b32189c3108d8f04d208e411f8245049234d462b80d9002e0b2c0f882f9041207fa886caad0cda2aa215cc33b21e20cec3148621047a08ec8828267047e092464a8c610086005c0fa82b90019442e1268449221305c402e5107801e18a487e5105a1e2440e11d9101848a34f287fc00f21fb010c0064af98fba1f6c57c8b150dc22c5a87dc24908922b3a87cc5310e6543de3388673182543d6010802519b143ce1348ce8a1e309a411e50ef84d23692876c4b1053618f435c50eb879e0f2c1008232a1d3186c30b83ef082d) (ReplayFast.packedGroup 6 0x43d446d800f001a03443ed8c210fba307c30883d1078a48a45a586e12456331406e80d5032227a2915c7ef16521f643ef896721e643d446d800f001a034491487dd0fb6185c308870b01b21422914c7df0fb218241e883bd056a035407c81bd022a295a912c11501f145761e583c501a20bda87ac7db0fb21f7c61086110c120f141de8043008a011c64182b906b216746508b990ece3052879cb290fb21f7c3f7896711b618241e883bd010a070452b8115033203e4879895b008a489468050f38fbe1f6430883d1078a0ad406880d51696064465480dd13d12ca687a8cd50fbe1f649128c7322ba2ca487984930d51457666a922518e61f643ef83cf077a0a1424986a322ba489e66e861b0c22116422282d4a44b1f7c3ec83cf077a02141338283165143d687a8cd4977f1f7c3ec861b23421aa254cc1c9026202f451fc7fb10ea1fc23f3c26f1abd0c0e3ed87d90fbe30841b685b3038e1f3c3088609071a0c0c0be880310121fac3f3880d110e06b43cc85cf0ec2167460a4303871a1f643ee87df183e0c643ed8c2106da16cc3e786110c1204f460a859d0ec20ae43cc830310fa208e44688228fdf003c02887df0fb2236c3f7800d07a20f2c30b813701b61f6c3ec87df18421f7460f87cf0c2218241de80cf01a603b407580e9037a2ffc5a5870b13d2295c2d686df06ce30bc90c8d1d101204f43f38c15110e166c3b087988fdf0f441e58617026e036c3ed87d90fbe308430483bd0086070452b87ef105f27a440ac06700ca28fc16a47ef838a010c02887db0fb21f7c61087dd183e1f3c1e783bd0b660db490c88050fc2205441787ef15ea2efc54c832305260ecc1c8838d070e2ca407c8b99050607dc159820f03ae2d2a5dfc7d90fbe00dc0188bbf127a0a5491247ef8fb61f643ef8c210b6607140289219100a1f843f78043079e0f141de806100d224f416a84af017a0a4414c8b2915320a0c10c8256a44b12cc0e387ef0179464e8c9817ca44721843ff50efa4460ffc8778d58a447353c1348d7aa443012c006521f8fbe1f6413f86a4a43b35dc6c6846d1b49486e06791d4a4330db40bf521781a6137a8ddc31f0e9929f63ef87d914fa18e48dd4a7d8fbe1f6453e8bbea42b484c42b47e58fca1fca909c88d1019220e30b860901a614c2424c88310914846098910f02fd483e17c8722a41b08645f2520b8a26133a587c2d522422c3a902c49d2391480e3198708a40301148e34b0f96622a163ef87db0fb22a145878c20a3f71f743ed86cf05d21c228f9c57509a546ee31f8a9897cb18cc0f94ba9888a364a53ec63b14f91c6638c8c0a967f1f743ed87d918461c646074b0f8ce22bda542c7df0fb219b451fc67315e923363ee87db01e203bc3854871822a1c6467748218fbe1f74112865c8fd31fa43fb42d78332324216ac2d51662481216ac7d90fb62f9c3ef8be12402448416b81e923f61f743ec8be50fbe2f8416a8a850c76005c46687db17ce2084438878d1b5a28fc5878b3f16f719948a44b3f879e0ef414282890086081415a800c947f1f743ec8be50fbe2f8416a8a850c76098451f86651b4a09a41018d58947f1f64466914893a71e044b1c33b047521c63ee82d703d21f7c16a865c90430b5c0f487dd0fb22f943ef8be105aa46ea16bc7dd0fb22f943ef8be105aa2a1431d91fb002e1f6c5f38b3f03e61b8431986311b4d0b560ea87d90fba2f943ed8be70fbe2f843e782d51752151c31c866f15ae077c0f08b3f0dc20d9c18f874d10e21f8441082d701b647cc495c7dd0fb6185c30887090e161b3428442d58fb21f6c5f387df17c2480c3ec803712c600d449587dd17ca1f6c5f386e10fba1f645f2831f0fb62f9c1b391fb002e075430883d1078a482c06d80dd13a606440228a3f0fc2208416a4a3f8fba1f645f2831f0fb62f9c1b387df17c20a740e588cd0f9e20bc1d991c5001a2dec0a48387147d482e3ee87d917ca152c18f87db17ce0d9c3ef8be1096a0a740e591fb00a207543e7860907a20ef416b88210fc21fbc3fc882f017204b41d98085034a070451f52078a9604c2902c7d90fbe2f843ed920117cd480e59f81df240319bc56b51ff8c621f7c3ee821b0cb947ee1e283cf0fb21f7c5f087db17ce19bc12d8ad6a3772a1431d865d1b4d443e40288810ff12dae3f2886696d301840064b5d802e0bda5abc3cf078a2d5c0f3c1e716b7003c12f4b57879e0f140068b3103be00f4030825a96630f3c1e2825695731f7c3ee865d006e196a536c7df0fba369c6a08a65845e198a388c86910791c2e38886230e1526ce00b800c92b7003c00649178026003207cc7df0fb61f645b68b69221e1f643ef8b690fb62db407c92008353036c28840f98fb21f745b580f912b60c940e48a6516ae151c3ef8b6909622884028807700de26cc48b829d23f61fbc3f887f30fc21f8c3f288050ff620cc42e81a9025d288630d861108c5230e3f4881c81f3230c3ec87df16d21f745b58a6516ae18e42a387db16da1f3c1e783c515722d6c53680db01fa03e459889b306ce0c7c3a68a2110e2097c3f081d523752d6e46187d90fba2dac3ed8b6d0dc22cc407e8a6c95731f643ef8b690fb6443c5b64a2180a21f643ef8b690fba2dac5328b570c72151c3ed8b6d144219b448b806f16b529b630b83d1079604da461c7d916ba)) (q (ReplayFast.packedGroup 6 0xa7425a874d10e621d43f891fb817a014c12f8af6a2ab1f7426c81d70fbe196a26cc3c5110618441e884d9032a064402287db0fb2237400791e889b31f643ed89eb038e220c36e87dd1846237407c87cf0c2e18441e583bd23f60c942a584d90c7218ec5e28a9f005e00d45a5894100a20a7425a8a99017a037c3f687f50fe6300c446886110d2142440f88790ffa1d24097871301b2003487a8a5b022e04546078b6d21d20c441008bf703ee2cbc04783910d0609ca26cc7db0fb21f7461191fb0a960c944f581c711061b7446e87cf07a218241de8cbd22aa1d3406f8879180621843ff812f1696003c16b800d01ae13640de8d15183604f452d42d78fb61f6487a80450086296c16b8d14a44f114c2318be6a44b01840318b9d15ed47ee3ed87d911062ca61e8861707962ca28aac7db0fb2185c308850913ca300a594c13712d1075e3ed87d90c66075c5988af683af1f643ed8b29001e455444188dd07a218441e281d70322477e02291de83af2ca4319862f001e08fc30d8611173a116402380790fb61f644f591fb0e0a2d3444187dd184603e49128bc50c7234e465e81d701ba2a7c0188968a3f72ca400791faa44b18cc3178b29001e1f6c3ec87dd184603e401a91fb153e1c1431d8b4d03ae34e25cec7db0fb203e43388be696532e7459451fba2aa1f6c06c87d911ba003431191550fb61f6446e888307961f7438580d909c218841e886170c2218245a5804721ea011409b922714b616744b481150f020acc5b651558c5e220c3ed87d90fba308c07c86170c22142460189e50c7218ec5e28a9f006e00d44b48941005e0a7407c84b50fb61f643ee8c23064a150c44188dd07a218441e28b4b00a22a6406f89eb03222c3e02291e893cb32f42768d9891071f6c3ec87dd1846237407c861b0c2e1844587915523f618bc5108459082e00540238bc5001a18e406988831aee36646728519181d1ce65b6873913c903ee07580fb0019486636491ef8c5e18b28aacb4b22aa011c8f751f7848a34e28b3c63322cd47be58791ed8c36184422c515587aa2d2c887c01522d1331e1228d369953091467d4b3f808a48b24f2c7db0fb22cfc4f28c0e9843033c8aa4c1f910e2026430880898171b2431649e5823a33ba4e2c6cf0c5926664cc89e5138a05044c44999933228d409e8b9297ff34643578d14973b0f3c1e2863304bd2e661ea862c96970f141e7912104aa2ca6510830294e3050469249e9879604dc01d49a581f21f743ec8b9d0c7629c24ccc13f0276294a49ec7d9127a26924b3c347047524f63ed87d9165e2c8c8f78b06922704fc69248f9927a23e402c8912927b015402b899891b71c6400648718fba1f6c07f81010e1520be68684491885205612d8302900b185c30483f30a611fbe174870a8fd70f141de866906b103e607c861b0c22118c16a80f9079e0f1412d8a848e33186c30883cf078a0134257c25b08be0c0e54282d481f31f6c3ec87df18421f7460f80510fde259c0e4854b064a03e45a58303221e0c0c00787d90fbe48c452b87ef12ce072446d861107a20f142578191027201148e28719001a2e6443e8151070e1fac60a880d0b9e06b2257c3030fb61f643ef8c210fba307c07c8b4b0dc2003c46d84af001a233467647198fb61f643ef8c210fba307c07c8b4b0dc20d9c00788db0f9e01148e2800d1732054460a85a70ece1e62257c7db0fb21f7c40a8c2086071f7c3ec87ef12ce48c452b811718161f6c61080f91696003c59488db0c2e18243f1853301b200340218045105e05bc06e81071952066463740f9801e1f643ef923114ae2ca43ee8c1f0fde259c192854b00a21f6c61088db0c2e184430483d1078a12bc3f188050d9e1c640068045032227a42d9836d2422037c5ff8303022e045460580f90a6613541598c150f062e6409e91ec86071f643ef83c5095e18441e8800f11b61fbc4b38b290fc6201438c800d008a06444f480470dba48c452b8051060603e41598ccd02762e6238cc0d9056a48a438c80f8900b003c3ec87df2462295c3f7896711b62014438800d056a489467648718fb21f7c9188a570086011464c8d1d033233b2402cb290fc612bc8fb800f0fb21f7c9188a570fde259c3ed8c2111b61f7460f86170c220f441e286df17fe142c06c800d008a06444f487fb027604f45cc8c150566135407c887118151fee68a873f1a411fe66638cc48fc71f743ec830f0fc31b5439a44af801e1f643ee87df183e1fbc4b383250a96072402887db1842236c06d80d1246e003409887f90ff61f843f188050fe248644f4806500be019c57a893d05aa0a5425780bca3ef003c59487d90fba1f7c60f87ef12ce0c942a580510fb6308446d83cb078a18dc8ff923b05ee457406d9237001a011402391f717fe040c4f4836d242147de3ed87d90fbe30843ee8c1f0f9e184430486df23ee34746c884c90aee166460a523b965218bc41052398ffa20664348818a423072490852378fb61f643ef8c210b6616b44f4810317fd1c663ec87dd0fbe307c30b860919de14cc38c52358d9a1c1a919c8750ff548c687a87d90fbe236c4ad922f8c120f441de80d5037948b600a922b819e0032887c9e90b66037490c910f0259480641883b2a1eb0f440219200a1e718441e883c502920642594c7d90fbe1fbc4b38b2921e6) (q (ReplayFast.packedGroup 6 0x9c607187db0fb21f7461188dd01f21f3c30d86170c1214cc38980110e960ec406886b9001a2cc4542867d17ce10a424e41d79932324439f8c9c81c7038c06d81d50fb61f643ee8c2301f2075c14d8271006a00cc54f89690c760c8c27a81c90a9648e4098427183ae12b414d80e30032036c3ed87d90fba308c07c894104e218ec54f803712d20c942a58a9900a21f6c3ec88dd0c3618442d8846313d601545f342718fb21f6c4a081cb03ae12b414d80e301b607543ee8c2301f21f3c138867d0d72219c436886910721ff440e84f5153e00dc4b48325240d13d6191821284e3017c0eb8411079e0ef413882190512080a138cda519221f6c3ec83cf077a09c46ac41d781c600640ea805f07ca00b43ed87d90fba308c07c87cf079e0ef45e284b10c72151c2038a6d107e218443581d7192213d44a0803d053a086435c8d590cfa09c613891fc89eb075c3ed87d9178a038c00c83d10c360f3c06685fb0fb61f6401686170c22141c27a8c028bf7075c07c87db0fb21f746118bc50c72038c00c88dd01a6003416b8ce489eb03e43ed87d90fba308c31c88dd07b613ac5f38d9900c644a20ebc7df0fba2992071c1d500be00b43ed87d90fba308c07c87df01c625040eb8bc50c7229b453287f483af00b43ed87d90fba308c07c8411006a1fd454f863b1b4d038e02f802d0fb61f643ee8c2301f20f4430b8611078a075c0ca89eb09ea104428887f51806369c6628c6301c618ec0298b4d153e077c57b44f587a2004c057861713d1075e07c84b5053a072c02f83e50fb61f643ee8c2300a202f43fb87f3107221a443188410ffa075c5e286390a8e101a0ebc05f005a1f6c3ec87dd184603e43e783d10c2e184430483bd0822144460185430bf61fd464c8da70c7613d454f8601006e25a419281d7025d1fd63ed87d90fba308c01686170c2214446018c6f0bf733143fc84eb197217e6369911880bf1f6c3ec87dd184603e430d861700be18dc31c8417178916c61e88611078a478c46d819289ef00b43ed87d90fba308c3f187f880bf13dc14d84ad0fb21f6c02f8941039616c443087f5017a01443ed87d90c36184491345b18fb21f6c02f894109ee32f4256829b0fba308c07c87cf103621ac35c867d181e07dc1128a9f00d70c8c108405f89ee0a6c01687db0fb21f7461188dd07a2186c1e78029019a00d40198051153e25a419181c90a9617ec02f8c03173a2bdc035806113d6003406f85f902620d943ff8b4d10c2457440d81d50425017e3ec87db0bf62f9c3ee8c230a96014401688dd0c2e1844288850701b6034c006805f00c227ac57b85b106d248422fdc7db0fb21f74611854b00a200b446e86170c22018c037806d001a2bdc4f583690bf2300c28880d30a0d17e606f85af242112b601687db0fb21f7461180f907a2186c30b8611079e17ec2fc84b5095a25045f380cd006a00cc037806d00a22a7c4b48af713d60c8c1b4921101be48b265ec4f7194b186c30b841698f732f417b82d316990a6e07c87db0fb20a6c14e8a9f006a2502637c02d0fb61f6430b861109f248a2607c61b0c120f3c1de915490e700b43ed87d90fba308c30b861107960f1417b8511169a1b8c60144f78fb61f645e2802d07a218241de81c114b621cc4b48c0f1b4e324427b8ce4981f1f643ed887312d22f1446e87df0fba198c112822f181e31ec6378011007648940064c6f8fb61f6401686170c220f2c1e282f7169a31bc66280e1245131ee3ec87db10e625a430483bd07a2070452d8bc5005a31ec5364c0f8fb61f6430483bd07a2070452d802d22ba03445a68c0f18de31ee66884f718f5303e01686170c1233b406c8531181d31be3ed87d90c120ef41e881c114b60b4c6528c6f09ef069c27b52258c360f3c1e880cd0fb61f6491248738fb61f6430483bd07a2070452d87df0fba185c1e58137002221cc3318225045e00c44a09231246f31ec3ed87d91662091457b52318fb61f641e783bd011a0a0c5974c0f8fba1f6c3ec83cb077a303c0918b6d062247ee36a873290e71f6c3ec8609077a0f440e08a5b11ba186c6488d7719ca066468a80cf001a01348fd44f7838a1f6c3ec87dd1846151c07c8639096200b43e786170c2218241928117181e14dc389874b10e621e443a886110b61ffc300813109ee48b606d92298a22300a8aac49f051645528fec28b165d47ee6c6849908de2fda8aac7db0fb22fdc07c8b2f0d061f6c3ec8bf70fbe2cbc354809119292ae6435888390c21fd226cc29d096a02e20ebc1c1034e296a016c4d90c6e075c44186dd0fb61f643ee8c230fbe1f3c1e88611078a00b48aa91fd032a27ac55c8969064a152c3a6887310ea1fc491481c701f21f6c3ec83cf078a250401c829d096a08bc8fd4ab989b2075c55c51fd89b2075c3ed87d923fa2ae44b451fd80a2136431b86dd0fb61f643ee8c2301f21f3c0e483250a961d3443988750fe248b48fe8940a45b1f7426c915503ae1f7c914c0350cb900b626c863703ae220c36e87db0fb21f7461188dd01f21f7c3e783d10c220f14001800f125606544f581c7005a2f1433184b10a8e00ac013896912820c9414e874d10e621d43f880bd00a62d5c57b402d8fb61f641e288830c220f44007819513d6071c00984d90c6e1b743ee8c2301f21f3c1e7802d005225a44a083250a96) (ReplayFast.packedGroup 6 0x145c6cc4a8d8fbe1f6c589866f162d1f9e13387e694f31f745468a789773091411d4a8f9af6145c6cd4a8d8fba2a348a98a8e9703182430b85370fba35ec6d283ff170229e65468bb90c7629e2603cc0723f23442603c5790aea343254ac7dd0fb203e460c863b1529300e6e0873f1b792fde30886090b3a035c2cb4bf59ace00846794beb8fbe1f6c07c8c130eca2e325f3c56109a52f6e3c6876e978b1e943b84bc38cda0b52181cd930f4a0c0a41dc6110c1216743ef87db1b1e20ec46e87f697770fe41048662973f15ec21140f5801e0f4430883c501e92e762bc84d295231f7c3ee8bbb182218fc5484b819b6a14746744b7196322e046c04b1996e22c6258acbf5162a1a045f74b83848608ea5afc7df0fba301c38b8b5e970335d428d8cd896e3145c28e8ce0951b1f7c5464b658a121c1a5a9c26104792d4623282610d51299e53e87df0fba2cbc3b28a67172a18fc5b84b2f8fbe1f743ed8b2e9633368428c8cee953b35dc0118ce4951b2a348a98bb694fb1f743ec80f914fa2a7431e8bc2832b2c646c240f581ea065258cc02319e5298e340823c94c320fc3ef87d916fe1a045c14a5f8fbe1f7452f8b6516a218ec5a94a5f8fbe1f745308a630c72297a544cb030eca2c9a543c7db0fb22c6458b8763084529d65438a890c7229d254ec7dd0fb229f454e4b798f4a1a325b6c0171a792a3e31c8a8e969b1f7c3ee87db0ce619c4597cc1d152e18fc5de4b298ed21d9c0164b11954a2fb43b28bea95ef0d1c11e4aa58fb61f645be8b830ec62e0254fc78d0e7e2e6a542caa90cfe2a92536cabb131e01544834a658cfe2c7a503c249189d27ae3ec8add0c361064308845f0fbe2b2c56c8aa50d022372406c3cf010a0ef414484190c2218241e283590b3a20344f58aff16fa09bc41d49eb88321844304859d07a202148e38475107628b404a8b00901b106430886090b3a0f4404291c70fb61f6440e826f08ea203458c8b1716221d9453848738ec62b0a434c4190c220f14071861b08be1f7c3ed8609077a0d642ce8a0710e621a44f58a4796ea290e3378b7893d71064417857b108121a63ef87db10d121ce503861b0832184422f87db046a27ac586876510e5281e20c86110c1216743ed8a07105e21042bd8866940f106430886090b3a186c22f88db10e527ae20c882f068e21024f4c43f083d25a689a8d52925f0ffc1ef49138492318246ec44918c1236e55d8769159d21ce20c86110c12167430d845f18ce349487d8249157605044fb4869971a19bc5c84867957e1d9457648418892319a41ec83d107f1a1434180f8907b1f7c49e867f1606268c3b48912907734642bd8db8903b34641a38db8902b023c0488a0a901b1f7c3ec8a4714861a0450341618fb61f643c081610efd1ffe17291308ff315ec21047f797b62f5c3378ace8feb0b543ef87db0fe72f1c031c67f159619bc5e44061a1ea1f7c3ed8b1314862fc4046892f00c601845e3867315b11ce60e380df064204c2377c6ef0dfe18b238cc10106fa128a154c2a901991ae62f087cc8bf70f640b684e30bd207022d8c4bf0b6e187a27bc7d70d7112be26280cc895b1f6c19986f70eb5128e0e7819485af0aa412d429b87a60b6412a41118daa0364271410b8222000c08542978656017a138c54f0bca12e430f424f838a128c04a81a78c0248540d841a5803246da076c6cd07b2034c28284e080bf154c09b402d81da00b4007805f00861f6c3ec88dd22d100b6007805f008602143ed87d911ba03e41e88611078a02fc0068941005a072c14e84b5017627ac3f68191238a43cc0a8888d02722e7c52d8c1b101a0e1c2e781ae805b00b43ed87d90c2e18442888c03034a037c59441a58fb61f6401686170c2214446018cc509d6036465c40ed879e0f14510881481c7186c30883cf078a12ba02fc05f01c648da02fc05f01da104407680e3005a1f6c3ec87dd184603e430b8611079e0f2c1e281a505ee09c45a6863b153e08cc01b84f70a2225a40708c02834b03b4071805f0fb61f643ee8c2301f20f4430483bd034a18ec54f8035006e25044b481c114b602340478b2f17ee43ac1f78738834b017c3ed87d907a218241de80110382339452d81991a2a033c8d182d70e3103b6071805f07ca1f6c3ec87dd184603e45e284b10c72151c203883d10d21ff41278c2d04e2036c0768969064a04c2076c7d90fb603b45a680e301f21f746118bc50c72093c1388c2d0962151c02f83e5080e20ec43a885b0f9e0f4430483bd01fa03dc0e08ce5180627ac52d81a70b5e1802076c0f90fb61f643ee8c23178a18e412780e304e2004406d8c2d005a369c69c84b10a8e017c1f28407107a21a43fe883f10c220d446e87cf07a2186c30483cf077a0c7c37182cf0262300c4b480ed001a070467282d714b6069406683b3053a2502138c02d1b4e34e43ed87d907960f1463d424f81f21f6c3ec8bc509621f74611854700be0f9431c8407107e218443c80e3005a1f3c1e583c5049e0bdc43991bb1699093e3ee87df00be1f6c3ec88dd07e60fd433180f9178a12c4611854707ca18e4203883f10c221ac41a887904e2034c29587db0fb218241de83d10382296c0e280e30fba308c46e80f90f9e0f2c0088225001a2cc41888af716da0a5c18c838d07662a14127836904962f9c4f580671891)))) (q (q (ReplayFast.packedGroup 6 0x49aa907d1b7040e40e63d1920e9fbf3d1459f8e389c334a4470c8fdf0aee313c21185130a2e11948e490389c3319949488e192072145c8bf5215847608e419d8261242a3c9617c82069c334a441ea92950492386459f8f25252649ba94ad291047608e419d8261236e081c3d182f90e464a4e28d8f849f47145c28d8fa2a49f111492783e2a5230914934528f84c24a36101928b84120762944cc4f08464a1e2899250a50b077419d9174a507082410152818ac21e1a93fc27f040549f61f9927b87f20f7a93cc49307e5465e11c841f0cf209848cb527789de133a93ac20724e7098411c527188ca0fca8b4c2390cf209848b4526f89da133a936c33107a549ae222841ea4d3076411c820924cf0984101523d847e07d2912c66520570f548b64cfda05633f491e92251fe2494e2bb911aa44b489436c844524a6133a932c37104b5494e62784e524a63fcc39f84ef0e423c2c17c80d105ca0b1a929c63305ce1c3c3c592470cf6381411f9252a4c313ac26752258a2e11142108577244a3fa2926c6b7048219e2127c391049d4896289866507aa45b41fa91c907f21194211841f0aee132c9128ff2a47b04e49269261247a491417c82e70e421cfc847526390be2252930d24d0cca45fa92fc3f907e545fe36c917ea4bb0be48ee525b8676223292cc78b0d5a19d292bc2f90e4149561739244a4a7005c0fa524d8a3649347cb525188ca4722926c51b0a2e199492683d522da3e64922873f088a0b34375924f89961082926d245059a0b9c172906d1e5e492e39f84ef0dd5492622283e2a48f0924224867aa44b1cfc373866d0c8133f667e902d244a3f5c2bb8c4f0846144c28b846523924092912c6d90cca0d5c8ee82f9244a2232921d1c92483119420f502b99fa40ac92192451fde490462752458db20d5c06a82c8a4870b9c172908b1e6a13bc26792418a363e528b6c6cb22d948fe02280cf030205aa91dc449083d48de00d8ebaa46311141ef517f86ae477417c888c99fb1d84122917f05f208e411d916f2462313c91b8cfd03ba0e2c18a923aa47b47747f84cfda3ba33f291dc35b06922094416820d03b148de8ee8feea463145c28d8f8f0a2648c28bfc245047208ec130833b246e313c90a8ff10db203548bf51b78cca46dc35592398ac2456291bc5170a363e3c28d8513048a08ec918c1dd06760b3436c82c901aa47247b5922d88ca47362bb8422a30b0b340ee517f83ba45d616682c8989f15dc2694b5f83020054087488d8e46134c3d185610f1122062b092268bf7035c2fd483d8ac220f214dc377053521d60e3917490c7013462747398a8a1ce2430cb5f01f121763ee91cc90b70cbc8bf48398fba46123a6c7d50e991d2e3ea874a82fb071c0be417b838e05ea0bfc1c702fd1ece3e887b28f6b1f443da47b18fa21ec205ac1cb016902de0e580b68e931f543a440bd839602f205cc1cb017104c60e48130825b0724096412f839204ba3ccc7d30f3120ae41c882a901720e4405484390c2210a409c8611025213643a884c90a7220442948279102209a428c88d10a11806431860090b32174300485790b6180241ac8590c0120ce42b8600876720d41d9471990660eca0d6c1c5035906be0e281ae835707140d540bb839602ea0d8c1c5036101c603887188d731f6435c42a983a60aa2257c1d3095d04461ec811080bf074402f522986e246ca8b3c01922cd13660e584d8a41b004c906521787b2485a8e7c1cf239d458e41f91628323073c0c840cd83a603320c7c1cf031d06360e7818c8327073c0c9443987ae10e20e0c1cd038106f60e681bc8d8b1f7c36246c38fbe1b0a360c7df0d811afe3ef86be89bf0f6426f44dd87b21372876c7d721d90fd61ea83f487e70f541f944e187b21382271c3d909c510d61eb8434887b0f5c21e413783a204da21bc3d7086d10ee1eb843a8f431f6c3d0475f8fba1d7a3e6c7d90f991d763ee875c8eb71f743ad47598fba1d623abc7dd0ead06ee0e681ba837f07340df47cb8fb21f2a3e4c7d90f911f1e3ec87c68f8b1f643e2479f8fb61e7a3cec7db0f390a5e0e88296a37f16ec8df483184220ecc418881790ea205a913c78b0f0d465e35684650d4d20de1d98601232e20da912c51b1ef9485639184d30f4615848db5211848a08e2903c1f903b120b641683b2a3fb0ecc41c8836a3f300847c151e3808602fc03e51c780423e1a8ddc51b1f0d46de33287850f1619dc35686a487ef0f541fb51698d5a1a9a1fbc49307ed457605f80a683f7091411c81fb03b145561059153848a0762250c0bf0149126e2ba8422851b1284303849a850f0a1c1dc828ca26b33cc894c01b19414466308861b08b2322c22287f4903f223440f50fb8402197287ac023003e31ca53ec7dd0fb2185c3048a7ca1d715842114d67993a14746394b11804e0292552caa516522c425bfc0f90fbe1f6c5bf4ce18f1a369a588c7db0fb22c425bfcb7f0eca2fc266cc70501e6144265ec0f305ed29f636a90f894bf297c53e4a879b262a1c6e04c7b87a2186c1e7800f019931be3578d7a975b1cfc3904bab8f1a1b9a53ac7df14ea2eb431f863b17552eb63ef87dd17de18f45d64a5f94be29e2627c5910879306e3ed87d90b1e1dfa52fc71b14bd30662ca82b8951f2a3c6da4a758fbe1f7453a4c118b2a1dfa607cd771b52) (ReplayFast.packedGroup 6 0xcec10382f90e461e8c342868123de108a921c27f240f08941015039884208e411d867b0ac2098419d878b040e40e43c151ef8ac21e0c3c58676a38f1abc322515584ee356e10f82029a5305940e781850c3d349e3ad866299571b2c8f74c45a5220bf2238c57709a10bf622282fd08e21d848aa91c704d2349c6278421083e08e411e856104820924123833b0f0a1f5c33f872305fe0bec1a48825105a49bc67a8c45247e32aa693c51324864b62238c2fd048a08e411d833b088a108433d85610f161e0c3d1924f240d0bf68aa87611ab640b46938d29088a49ac238846908423df42b1851b099e139c275885710be465444392df0d5e19fc391871d05fa1d3296fc6790cea091c3cc4d5ba2aa09146ad92dd847211148db4d5b848a33f46ad8637088a2ee411c838503ba07641ef867906b60c6c14784b122e14b6e2899242a5b3107c23692d780423dfa96ac6af0d12108411e86750f46158419d878b0f051e1633a86890f161e8c3c1c7850c4e1e0a969c269047219c4961868a8e371c6c34452d184de08e2966c46d07d946de20f86830cf145a639f8640a2ab45548b48021236e4b3494992cf88220fca409c81307654456021926b08ca4452966c0251efd4b2e17f82fb106d46de122823b04720cec9278261236e1e8c903d2070e454b2620883f4a2d3493c8b79169258f4094962c0231ef945a6332824524d611948b492c38836134a960d29307e54afe32f865b066e43b62a8875a90cb43b43cc887f10c94af6008803ea2ab19f467e8665257a455494d8c4f258245fc95f52c1a57a199436c922722aa4a6c62783d50c5a18d49618e0324de3c2400a80d105d20034164804325814b0e36c91dd248a0d5c17c87010e461e8c3c052bf804a4afa960ce930676456a95fd1551fb14af68b786651f46313c8bf92bb804a3ff2913c2490892489c95ac5610841209e1668745848a07722fac1390ec217d495a873f104e1d1295ac92f216d209e12387210e3a0be41c787b5040e223c1308827069208f23a2c2390cf21d14130863924ae081a2fac1390ec218cc2fa52ab817e00f2913c23b0cf60cec91345f5a55617d2958c465253f0fcc926c3f9246145be2228747883e119493e4745a49a45bc11c823b0cf219ec13083850d6a0d8410182090c8e1cfc3a287471b5e20da2fad24d047208ec130820705f219ec1b085f4a0bb08240f845c793ca100c332924f189e4a7c130827f047208f4124833b20ba4aec39f85c72562400400f8e9ea56308fc95845c78cca4aec39f823f253e09fc95a844524de10842b092bd00121894315800b02d61e1c2e3800503ea0de43d052bd9fbe007c73b8b3f1bad4aee39092a525730be41048204a56b08fc33292b18c6645b40029214a0bb41642648713088a4172872c21903d93d7639f86ea8f37483c3cd49e593ca3d7487290aea41b483410c82f304060814957c39f07a543960118fc29ebb100c4f292b5189e406495890e5255e3d7410a8e5504064ade1249272a56b146c7e152af989e406487283d5256a4aba7aec3d5167e3d7295ac04918423d7693b8f5ca56318cc958821504060a7c959c01303e14ac6627901907aa49bc7ae8c2100924abe8588289073e4ab610c8204a5534aa4955c23f24294aa693990b18432080a774c445227931761a682c893cb100c62e8fa313ca3174332929f099e09fc93584eb216211bc7745215843207c24f2cc5d13ca4a7428b8c4f242a08fc267916709da3c4a94ed2531ff9499e2bb842093cb493c4f2520f869e499a3cdc6cb0cca1e243c387c10f360f4a4f2c66522da002c00280090c6641642649215047e4a7c26784d322ce07c40fa826104fa15844f2821705e608f41e9833b039a05b262ed22518ba49ac23291c90a2634ea62ed29718ba0924907505d883e119482e526786aa0f4a62ec3d518ba46ee00b8b0e8703171c1c084a29a77313c930901a98bb317c62e8d3aa0bb19948e483f30a9e1b1c29987bf0d45416613b8215040534ee33286d923ba4914183830b0c5a0b7c0f183d304ee080a696c21924cd100e2018d2d252234ec70cd03b1a7f008c7c34d3ba5220f5469d82491c3646ec6278fe1167e49bc7934d3ba52234ec69e823904c2081c10182f9065246ec62787211fc21cfc82e924506160b8c10e83d29a5b4a4482c447385d24912235c5170a363dfa201ce192522199494e846b08e60904123929f04c208f469f82f90706081410492a50e8e1d141028209048e090426987d50ada158c22292a90c8a0ffc2018d2d106d4aa631c83dea54b1c7432187a30d5a19c4950d2410d4534fe19d87230e420e2439f84d30ada34fa94fc20704060be439187a30d561a9425d929e88e74a7490a446b9c324a7462792910cca483c12082472542098413f823d06764a947498cf519f24aa439f87450e8e3f8c3658445083e1084239846b0ac2158c3c488370f460e0c39152a98e420be410282090c8e190c1fc8671254f49041f952a5848e0904627876124ba17d639187210fa20e243a38349104a209c416888f0bea1ed269fc7610e461c8444687d10f6a1d1c36588971a7e47f2951cf8900363aba950c20704060be439187a30d561a9423e929f855e46b2907c23b04720cec130920ea53b4a4494dc5170a364a5c7bf5299888a13b41f152978a264a568e4929388ca)) (q (ReplayFast.packedGroup 6 0xbba414c33b05de493c311882905f208140f182c49053188c310925a8ac7158c99a8e37088a4ad491f45c7905200942e3533b8d961c0c3c345c7815e171c1778239047e4cde117863125654c2e6818fdf802e006494c8de09a0708bc0f84c4785ce07d2414d30b0cca02bc1778761188e20a411c823d253608fc12082470676111421085610aee3f7c10481ff05f20bfc17d8349104a47746814fdfa5323f7c00b80191bc13f7e0f881ed0c46189416687870f164ccc7ef9000a66713ac3764829815e4c2c11c823d003a091c3328445083e108423285610ada15dc8e485130db2129e19d87610f121e1c3d1878b0e4619d417f84a7069211e442188289a0f1cfc3744c478cca0bbc365863322da00140059327041208f40ff833b188d340e6818d0710594a9639f92a4a64f47440f8530b8cca02bc17784190b8e18c4985932722aa086c8ff932f84fa004c0f981f105b20ddc36c91b307a618b4309861d039e074c004845900f54cb61248238a64f4c9c222823d08424a6c94c833b0ac215dc7108f2f247e3fa2985c2ef0c62199499193251a9e352c222926b08ca1a9c210929b25321af42b085771c423cbc7f48013241d447e2758f3898bb1b6416f8c5ca14f111498546bb89d63e622e3c5c719f902be17786bb22de02bc88f82612646420401290a6a32f0aac361511f84c2447c8cb532b800a452288fc02505de4c8c88f519785de0984991906704ce3b1c93584652536406688b8e328d770bbc13080af264645bc35d9019004a4c8c0118f96a0334cbc83546bb85de098405793230d76009428b8c4f0cca0bbc80c84452532465c785823f22ce133c2758ff2a033145c332826124d6119435587a31fff497439146bba2de02bc94d82611ffe1aec80c933124d61194929932ca0334a6c177866525c201249358465220a1a9c05686bd039a00846f984452532005c2108ef90ac2483a35dc2ef264611147108eb50842005c35d85771fd13ffe94d82ef04c24c8c332808504ce2efc6a584451c4249ac94c80130842119479785610aee1a9c7f486bd241d02be8b7826105de02bc995929b1ffe009485890189fff0984719926b08ca42c47ff532ba1ae49b48535019a4da41fa7ffd06704ce445c76349e58f2e169c41b45f588de107a057d32b015e158c28b8c4f24da40622b1d2531ffd02be9958261249e4ccc17789e5088a107c21084650ada158c2fa8001002e006499a801f266e02a4057930f26734a646f35337a53239d299ad2991e854cce67e8025265f00847d2532b8b8e33f4130932b265d445688a8e06a657009494d926b08ca0084995532f8b8e33f4133932f004a4cc69298e96a65f4a6c2e38cfd04ce0094970cdcd088a4a642108e6d0ac24b82996d1171c0d4cae88b8df2a65312ec1f9532785de18c4992c3d516f54c8e10d8202a31f463c3da53218a260fc298fc2e7058d4a262bb9288a63b144c8e446bb85de419c3328049088a352c6a784190e26107c21084650ac21a9c35586bd0d761efc7c785390a3649bc7978c21241e1174465520f8c6248fc907822d05d70bac0f942ed85da2f9298dc56109a14c4e2499312a6333cdc0678ff0a62f3ce40678ff2a62b005c87e531387e61b1c353531189f2492293bc51b24ed4c3e124805aa61b18c411784110cbd4c2e71584eb07ba4c2626783f90a260fd2983c41f0ce21a2a982c4650d0a4bf68e485130e450bbe17788658dae1114210856101b24bf2177c86505de45bc981d0372603008c7c1486590ca091496e511f80463e4a432c86501b2447c43252ffa236158497ed2fb09c1447e88f92fb89ca492288fc6d70107447c270407f8106000403f458b8dae138426f85230b154be63c3878107461ae297bc7890efe0dd43d052f58402198a979c225001e00fa978c37b0f414bbe196875aa5db11f4975c40907e54ba606c82c890cb2194177929120a249ac232929b1c2e4a7c81b846f1d5609fc88b526d87fe48c2432d26d004a2192973c56122454b7e03d829f06fa095a432d26d22de219496b529b8cca09242249196a4db45bc43292c6a3df10842b084e1207313941f14fe38dae1024206858b05fa138429485010c3d38760108dee9c37034c28184e090cb1d841228445084219ec33c83df07c607740ec85a306ce1b944324cf981ba04c267ac3a30595311e17c82ca8b17160c2c5861e988b0cd4119479b80463ee2233c0d909c1100e3c387a1076a1f321a7c0d909c50bf636b84e285df4a6c6278c4505de49ac232846d05fa4a7c7ec42fd85de4a6c2228421099e13942b0926b08ea11b4232926f188a0bf48f7823f04924a7c6978f1f1d4e0d3c70942efa53611146278c4505fa1d84201863724d640e412084210ada158c26784e709d60bbc7f08cf519f23f8c3328cab07aa3f64233883510b221fc5b584f725bd0bbe22284210ac20bf4201929b2072092411f926b08ca49bc6228747099e139427592e9003e0bbc69e8f271d5a386c1a7c049069e060400a8355818201e2177c66522aa44141aa834f25ce387462386250c561e6c3aa82ef0e190d568aa8cad1e5239a43cd827f0446080a1a7c045019e060400a923f02ca0424087834f06aa073493652e99e3e4b8470952e79c363874972c66519554a6e622929aa5c711b420f52e186ae48fa96cc4bb0d8547be11c823b04c2) (q (ReplayFast.packedGroup 6 0x497630483bd015202ac92dc0490379483e1378269190520364068ca0950b1f7c3ec8a84a2ff090c93451698ac20cec3c14b2d8e7e3602592c83f0fbe1f743ec8b250cfe2cb2892cd8d07fe35b288acd8507fe36b2879c67f16152a1656c8a85155d314e69c83ff1a5d2b7662f83ff18a52b6641f87df0fb22b643408adca14f090c0ec40e9801e02fc01d807b001a029407490f2a14b1a843e6505d865a1d721d8c1cb10b2215c3f2923301760ec4098501b8b6a167280cc6d901a20b941644fff86fa096a7efc3d3060e088e11182049f470a943614f25947a04ec4e84d3b8aaa15341f847858d5e19e238dc6d70b26035c27046878f461a1a2b6c73f0c85030605782ef0e3618c4060821b26460984222823d08420cec2b087850d5a0f7c1fc865e81830bbc38d8631015e0304935846508da34ec1348239047e092494f856d1c6534ee94f9066818302bc177871b0c6249ac23680c1047208fc124916f2615030622280af084215dc2b0926b08da119494c8de70e360bbc1308269236e20fc12492b11a963ad47108fdf1e5e3fa489280c1241d1c6e057871b1e4a1114935846d1a764b547d14d3ba4d611b423284451bce09848db82491a7640647634fa3a2de4292792c0af0e36379c222926b08ca3c9496a907f00423ee2792c44504c209a48db8eb90492445c7124d3ba60a0984792471b85de1c6c7d18013015e379c69d82491ffe111420f842108da15dc998929d222a098496a4fff9a7609240578de707aa3ffc98384652392144c627844525aa382c74d8043253200340688f129fff098410382f9260a49aa7d1c2ef0e36004c0578de71ffe34ec80d930708da111496a8fa31d9203548bf80490c52003280dcd2d05dd3ffe0578d3b203608f4983833b08ca472428992c3084215843c2867f1ffd406e69d824907aa02bc6f382ef04c241741014d3ba5ba02ba38dc0af05de429c8b48d3b00261c6a69dc0af04d208e4983846d05de34ec22292d525391c6e134823d067608e411f82ef03e207d410481ff05f21c6c21092d50aee406c8c3471b84d208e4338871b25a534ee1348239260e119431991c90a2634ec269841b25a945a6935846508da494c7f78fe924b61abc22291690cf208fc00981f4a4b70b9494c8f0aa2d318cc8e483f30a260fe46278fef1fe61abc8b450a785de004c0578de705de429c1348239047e0924983846d24b64b84024925d0c4a47a292dc0af04d208e49838465047a0cec11f82ef24b649760f8820924ba07fa92dc6210c4647241f985130a9e496c5f38788a4b71c4c2f38532a14f02bc17790a724d611b492282e5244f4a6479750a7815e379c17783d5214e4b7411f824903e24176104905d23d1429e17786210c4618cc91383d52376429a92ac5eb092d33961fc83f499c7339467183d2a49f0344799523d9c4a010c75c51df9c0a010c74a501b81a20b9c7b98f1324ee406a82ec139008a012482e86af0c86495439f8dd6a3af1e6443f91a8a153146c267505d9ba601247054de788ea09bc6d8d307047136be2a685110c0614da6bcc21b040935ce318822f08224c340f883f305564b626b7c2490475343e97c83a31a1e1e82688c2e525d1343e30187cc9a0718c43164cfd8b26035c17e486588b201fa421c23f20b920a691e823a815f219405744a7854e096a252c6df07b90bfe1ec91de84fb0f648eb40af85de02bc253827d05fe435c3188239045e12923dfc377053e0f4a252c23f049207c400b8e4c85ff09f425382ff210200847dd42ff85de09f425380af047209247268017047a0cec11f84450842158410c81f103da18843118633059a1e1c86e82fb8f16341a13ec0af04fa0bbc3188665047208fc117932b03e109f613e84a7015e08e412082470f7e08240ff801d004a0bfc17d844524d610841ef84650b960fe425283f308f235bc6b9884307651efe17784a704fa004c057823d067608e411f866503e207b43df86230c660b3422284210ac21e1c3c588291a0e316e01290a89053009485247bf85de489411f86650e2607c40f6862311021efc93584652392171e1f9854f0a6509f633284a7015e0bbc20c827d0c62171c8aa821b23fe4cbc99145c78c6208e494d823f1c4a15b600b8d0284fb129c05782ef04fa082411c821920fe111493584650ada24bc833456d8cca48948e490830a264a9213ec4a7015e0bbc11c823d047e0cec009866503e207b43118633059a15b482c8203040a09fc13e82f9064e171c44087a310521c7c39f8ee321523166237926a91031e243c085b925e120a63d186a125f9171e6cb8d99088a0f4c210837b250115b683f90830e7e111437488810841158e62d8c5907a513a66888d0f07a5129e05785c710520bbc11c8249094e496c11c8247048208fc0f881f5041207fc173844524d60f8c1ef842109d6139c27484a50ada36bc6d892ca894f20a411c8249004a08f419d8563048e18843119297189e1114210841f0ac215b400e84a690530bbc414863119fa145c11c823f0492340c00b801924de379a67ec2ef105233f400b8019265a4ce267eccfd07aa35e410d844525b649bc62782391e6e3fc41248b3f1c5135e6318932699fb18c46bc8d7b20d6086c99181f103e6081414f8377064e4aba414c2ef19fa08e411e823f049220a4927925b802e006499c524fa42a) (ReplayFast.packedGroup 6 0x35f2200c7db06d215843ec877f0cca100439f83ff1afa35b489082ee8803186c30484970c7203e41b485cd0a8e01c43ef87db0f9e30c46c98d811b6a44cc2008bf10b4e1a2c42f8393112a1eca408c013043200fa402c01324291e4e59f850889af0f3c1de82850fbe35846d9844504d22c2a1b4c63900e2135c33a87a7088a18dc1fc87df0fb6304c89283db17fa0fd428984d506d2362226bc07107f218dc30d86090f2619cc3d38805102211142298c5707ea0fcc28983691b121b5c2fc862d1752199439f849d1b22010c26b91069023111489248058fb61f64314862b13a51e9e2228d948f27108430d861108b201c46ca863907f218dc3ef87dd0fb62f5c89283f50a260da46c486d70bf213543838a6f1b250da63ee87db099a4b2c27291571b2101c63ef87dd0fb6186c30886090ec22d4407c83690ec61e34038845917ae165c81c8421246a3642038c3690f1a2d443ef87dd0ce601c457883cf078a095c890893a80e30da45a880f90ec61d843088609078a0ef403881390b3a0d645f543198f4a36ca038cb5106d21e3407c87dd0fb601c43d38ba9088a0c645ec8d90863318dc5a883690ce603e403887a717521e4c3c687dd0fb6185c308844508a644946c88c5703ba0f542fc86c9008a34d43838c210a1101c61b48793100a151c25587910f9e20d40389173063120162228c2a8f27111468643198c221d8430483f916a203e41b487630f221e4c18c85970f1a18dc3ee87db088a44946c886cd0e0e2e6c1fa43198fbe277c229817c80e30da43c885470f9e12ac42f878d16a203e43b187610fbe185c3088609063201c42cb8ba90e2a14cc602407186d219cc5a880f90ec61f7c30883d901ae20140a9815715d62ea438a8c0524d21384038800c900b0da45a880f90ec61d943b087df17d62ea438a8b8b17360f6c5c3431990f2225407c87610c221824389874907560c6418f87b70cfa20142cb83d90da6467a402c7df17d62d8c1598b4486d32d4407c876107f21f7c3ee87db0fb21f3c3088609183a23642a388110b2e304c59485cd180e2e5c09c86750cee12ac2d28add0e260da44f3814b14aa20148fd4369838e0da402c9192900b1f3c30d8609038a0e5442f8833112a484c3db81af0cfa021424e880495bb1f7c3ed860901f21f7460e861717521c542998c0890231f6c3ee87df16a2307446c83f9165e18dc94f88110c5a1b3433a8ba90e7e24ee2228d909023189c3ed87df16a2236431686370ec2186c30883c5077a19ac9aa8b9706b247ac40882ff08be2b745ef481182721f7c3ed80f907f218241de83f309261a7c0e091b1164e295449d83930bb212cc046829110214d563ed87df16a2236431687610cd618dc1fc8b2f0fba307494f86110c120ef45948c1317ee167433a8677087e08fc9aa83f507e62e6c249869f0e0e07048d8916103ae2954046893aa6ab18dc56ec2ff224a112456e42ff801e0bfa94fc7db0fbe1d843ee87d90da61ccc94f8b971652304c5cd867507b62ff294fc7dd0fb21b4c39a83cf07960f141de83590fc60acc119801303ea0bfc12d4bd9859a1b243844b5197b24a7c31c86af0cde1e343368b510fba186c30883cf078a448412b845915a52d465a88db2a53f2f6431c87dd0fb6186c308929f0ce24d4e22c8be2a6a3358400e8c98a69f1f7c3ec841f084211945948b530d514a7e222867a96a34a7c3ef87d904722d44211534d83be095a5ecc6390c7a0fe431b87dd0fb6186c308912508b20f541fa8bd917c619c41ed81d90dce34d48908d9097b31d843ee87db0cde1e343368ad31b220b543b18bd917ee2e6c5ab870aa697185c30486d726931b4429953479ac20ae46de4811835e02ec3f28810a68b43ac3bf4a9b87f21f743ed8b2f0c7a18e454d53438486474a26bc7dd0fb6185c30887090e0e03cc26b85089767076469a4a778fbe1f745d98a770c762ec29a0c2010e692e6e308860909aa165a54ac2f9059a0b1a549c7810efe0d5c2cc4a6f8e7e36424d2ca6f134a2ca454a4a6f8fbe1f743ed8a9316521d8c5cb8b9b0c7629ba549c7db17d6305c31d8a930eca29a260bc7dd0fb6305c3b28b8ea67f185c30480d90a6547ae1e283bd23d54cf6246801f191d4ce66d2933587fe35ea998c7df0fb20f3c1de828505061234351532f9b5a306c6cc929d099e1f743ec85132332303a60dc6d71835040608084a2a657144426f530b801a00a40534c238fba1f6c3ec83e303ba13ac37186e5127a308a982c48726094c1e3ef87d9090a1a8a982cc95003633a297ecc99003e35f2978c43f07bd4b861018d62a5bb1f8c6ab52db8c2e184426a850694cb1f743ed8a64a5a7082410582031aad4b2e27584cc96ff08f441f8422954b2ca411e4a878f4a1d84308860916fe2a2433f8aa5150e17e42cb4a898fbe1f6c5444b7f907e1a045bf51b187aa186c1e780cd18f646c2961c87f10692c9627283e0962b2c943ef87dd0fb22c52958c0211ab144de89b92af99ba00846a9513797ea47cc89b8d56a54b19fc593529f965208ea38fc73f0e3d4a766cc84eb1b4d4a5e9408d9f09da3312940c4eb09f232e257fcaff0fbe1f649408b068e5f1cbc9344afb8822196a532cb1b163a1b8457d493d9b421e946d1483d8fbe20fc41e8a6512794a0633f8b02a4ef36b43d28da8a4d3185c30486db0a65))))) (q (q (q (ReplayFast.packedGroup 6 0x188c5ab842501ae118c214862507a218241de81c10bf6059403991c497432d5c31087df0c362e845ec8c03010a2fbc8d04c078fbe1f643f193310d4a2072601cb57177a2f645d08aff0c422d5c2468bbf17df1f8c9984bd9974218245ab84250c46185c29b834e977b33a42468c72823b28ac50d811d129d2e865ab8621260e4c125c5cdb90fb61f6440e8a2d14662d8e3b18a3496af188460d8625078a0ef4431835916c618241de86210c4a218c0de91051836188c1e783cb078a207406c92e923b62d5c2fc831107e62e8414490b117152e86312804b26152d5e3108c1b0c4a218c06c910516ae20725c5c257150a2e1e220834719512d5e31091050c4a186c30b83cf07960f141de8b57082e18bc31882f704ae0044006804b008e0a244e98a8496af18945ab8b87008e256a5c3c621220a186c30883cf077a118c21c800100960a240668a85007a078c4e94b6396c6298430483bd0c42189443181bd220a186c30883cf0512012c0538439017e118a5b1c621220a306c2648ce91b722bfc5968a9fa2061f743ed86330c6236cc54f8da495ff008c6bd4a6194c22bfa5a8cac1158619b455d4a438ce2290a5a6c0390ca200ea549c25700f129d633e861b0c22182420c849714ea11b422c844515252d069088d2e94eb19f420c8a5d0c36182424b86af0c6e1b743ef87dd0fb62fc45f786e11682329453a81e30c6929be3ef87db0c3618241e783bd093a0a243578bf1162627a45e3867314dd27ae1e783c504b627ac546824904de318259bc3cf078a096c23a8913121202445514b2d9b6a17e46cd4b158f2e20da549c7df0fb631bc6bd8bdf178e1e3441f92d523b129762008a9303f218dc3ef87dd0c36185c3088459082e2c542898a5d088a2e8c16a8ba50d5e1c546d98dbb2482469252ec61b0c22116430b8637082e297258ac1f90c36184422c86170c6e105c5498401162a2cb452ec44514b92bc63ef87db15e129763ef87dd0fb60f3c1e28ba3174e2e9455b86e10c762b1c52e8b36965b0f6430b861b0c6e105c1e783c51afa111455b801f158e326412b825b0086005c88e4b158c2e186c31b84170c1211142988ba095e319c43398bbc956f1f7c3ed8ba30cde2e9a554c517099d2a4e36787dd0fb61c1c272840103f229ce22283dc94df0f3c1e2826115b2095c12d90b1222e483a52ed34d14e526566c88b250e0d20461308269102125a638a83ec9277363c6ca866b0f4a1e343168d930d923642200cd6d004633720fcc7df0fb2186c304807103f224ec33286a50d4609842328499243e10044b4493b80e200ac30d8609092e24ec0fc8637224a2c5413087df0fba1f6c3578c1d25aa19cc11c493b80e24cd2487c6d90fb61f643088609152507e649d807187f201c40fc890e8fc31f743ec87e083f30fe44ca87df0fb2199435283f50a264414232826103f20da620083691b1126564ca83f9258126561fc802b1b1e49c435791a70c86098413482091023080c6a941f98dae256401583f9102207e40578d8e83f31abc93883f5234e190c289826104121c8410181f924d6354a408c6d712b217e440886af1b6925661ea917690230f5436b85f900560fe4321862d041219946da9271234e098413492e08e5f1f9c64a44018fb61f6411e916908450da63ed87d9047a45a4269402b902200ac200836900e20fe448785610fb61f643c189590e5e17e41ab82b91a0215dc6ab472f8e5e0ae46b191210e7e4d1a397c61b0c2e18241f9872f002612741fa827d0a6525666a983570571243e6ca83f308ca1e9c20f48118c7200ac31b83cf079608cc31f87df078a095c52e83f90c3618445a6845914fd1cbe3ef87d9079e0ef4249866505061a92220c3cf07960f141de82451a89072e1e783c5267e0acc00681f50393010c12d402b80560fe431c840107aa0fd440883f308ca03e41b485cd0a8e01c43ef87db0fb21f3c30d8609079e0f2c1e283bd04ae1cbc10181cb0076072405f849d0cfa1a943328d95186635141228af31552169c1c987b5112a217c220841e83930f141e7825701f217343ef87db0f9e186c308845f13a603345798aa912b22b4404c85a707260724255800d10be4cfc44a87130f65072e1e283cf04ae03e42e685470fbe1f6c3e78611001e004401384a313a6243c5798aa912b226540e584b30522169c1c9832506da20da397c3f90c7218fc20083d507ea20441e283cf04ae00ac07c83690b9a151c03887df0fb61f3c30d86110e5e003c22f89d315e629744ac8ad10b4e08040e484ab10be2adc44a838f0e2e1eca397c02b07f210041ea83f300e2186c304803b013a127434f862d0fc629ba015c3f908020f541fa83f300e21cbc102820700561f8c99f800d014218b4537c6d90d9e300a4e9c24504923122397c3f90c7210041ea83f510220fcc1b4856100e21cbc4e987dd0fb61c241ea862d08ca2cc4537866b0fc62bc46dd82ef1b212bc639f8d931752107a537c7df0fb60f3c1e583c5077a19946a28dbd048a2bcc3708ab293cf18441e280430092064a050c61b0c121a7c050849c93a71cbc14b86170c1203f407584e10fc614ca408c8110432004c0f881f3040a2d5c0758296880310043ec893b0da21f6c1b485610efe19941ff8d6d1af649ac20d883f25a924ee31b8071222910060388637222a1b6420048d9965a) (ReplayFast.packedGroup 6 0xf141de843b009a011c1ac825b10ce2ca4439479382fe1d8403686210fb60f3c1e283bd0ff610fc40787a5127a1e4c21d804d008e0d64690825b0af2219a3c9c7610ff6203c49e87a50fb6185c3088609079e0f142cd87931b761e344f886310a0e13ac12b8ae093e336a435786768f2718943ee87db0c2e18443198d4308a6077463282cd0f261c2a407c0f90cda00b23fdc7df0fba06fc3d2802d0f1a15b431786311a8207645dd83de8adb03e435787dd0fb60f443198d3903ba0f8c16684e50e150f4607c802d0d5e33820dfc7851b5219ec317878d1b7505fe03686230c421f6c3ec817f0efe06fc21d87fb087e37042b68d4708820f420dfc67d0c120f3c1e283bd009a012c0238d25037e0d64650828918ce096c137824913e22a840a08aa68ff71f643ed86230c4205fc3bf806d0fba1ccc289843b087e1fec220880f0c5e1e146d6480f9b4644f46de47fb8fb21f6c31186210efe368c31992611b790f463c28dad0c5e308c6de417f87a205fa2b6cda30fbe1f7430b86110c6618c42838dbd1b5a13ac357873f17f505fe536856100da188c31087db0fb21844304859b0f0230640bf8d57067601b431283cf07960f141de823d047609841378249048a323c2b18d370096005c10382bf001905fe19d8a7102fe18cc269823b0a360914668417f867619f4544817f1a2a2ffc68e87fb0ada190410483f90fb61f743ef8c1d09a645042898b470566297a0bfc4d3047a134411d8147028a146c28a826f04da16bc12382490362203c8b984ed02fd2a26318823b048a451c6a04a7194e2451c6dd4a718c662ee46a143d194da158403683d11b463704269851b19e529b62b0806d0c461f743ec87330a2628842698da294431f743ec86230e6601b431086170c120ef460c83d10a6206f43f1933119aa006c64184870e0b012c05643d18c4618843ed87d9182107ae28d84d2832f04e43ec86110c120f141de87610af20d1c2cd83591726298c5f5406d8c42186c3088705032e01b4026859101ae17ec0b283d108c601cc13e406d83d601b45108a630c42306c0368a2114da06541de83c506b21c140cb8b570fb20f3c016866d0cde1e3416a8ac5084a095c12d80770c66266468e4a6d9442188460d81eb16ae17e4243843114cf09bc11e4a218c42306c1de83c506b21c140f5867d16ae188c3ed87d9079e0f2c97491db144217e42438311051210c4101826f03c6095c5c38aaf155a1d9467981991a492886311862118360ef41e2835925d20b340f5806d0d5e06541a38d150c622e1c0ee8cfa80db1c140cb81eb16ae188460d83c5077a01b41ac8a21084a299c5368a71068e33340118d0894e3065c036862118360654536c62118360ef41e2835901f207ac33e8b57079e17e42438289086209bc544913494cf03e43ef87dd0fb6186c30b83cf078a2e5c5ca8b750ce62b0412b81e10c6618c40f48b350dc236f46d387a514ce36ec2fc84169443065c0368a6d01b22882536c62118360ef41e2819700da0d6407c81eb0cfa2d5c3ef83cf0bf2121c144843104de2a245818a71163d288631184e10c42306c1de83c506b207ac33e8b570c4a186c30b86110c12127c0258cd925d101b65ab86210c46186c30b86110c1201342c880d70bf605941e884e3090e14dc3f18463266201b405247058c4218241de870514da2a7c5108b570c42306c3ef87db14aa2af42c883d1149a121c3b18194957b1f7c3ed8a55078a0ef41ac8d250eca28ba54fc70503d619f43108c1b0fb60f3c1e28a9f157a34945ff862f0c62347412b8cfb0f1a09145004abd94da07ac3408a9f16ae188431187db0c36185c3088609009a164406b85fb02ca0f4427184870a6e1f8c231933100ee283c33789f0953f188430483bd144307040de8a210bf529b638281eb0cfa2d5c30483bd01f200b433682d5084a10a453681c1037a288613e800f144129b607c802d0cda0b5433787d9079e0f14501825704b601dc3188bff01ae0592382c6211836188c3ec8609079e0f141de8139037a0d6453680f9005a19bc3828a0294db188460d83bd078a04e41ac8609037a07ac3ef87db14da2a7c52a8a2f0eca065254fc68115ee0652536c62118360ef41e2813906b218240de81eb0cfa2d5c1e785f9090e0a24218826f140a0d1c89a43d18c420f442fd4431994232743d280f9005a1abc3c68c910c5e32620f5cb5708622ef40f58487091a2bfa382c25703d24ba2218c08503d707ac5ab8b8b086218845d085fb0c4a03640068611079e0f1400a801718f6064412b807e83d72d5c5c584310c422e842fd8c1b0c4a188c30b860907960f141de8a9f06b22af42428a6d180e0364974853709be03cc006870503d60bda536c3cf078a186c04280cd0c22064c00d83cf078a096c61f824914d92af61e783c504b60ef41ac8609037a33a468c8913033220744f94a9f8c422e842fd8b571836185c30483cf078a0ef41ac825b16a22a7c246848518ee321c6508c390a6e0d1c6b3824915792a7e1e283bd06b236e46da881d153d2d461e783c504b6188460d83bd174217ec1ac87df0fb61f6460387e326621a944898b50971718845d085fb16ae306c31186170c120f141de843b000e012c2718359171612145df8bef0a6d2e2e30483bd037a33a468c8c9503322e2a2fdc04d0b2210ea1e8c61b0c22)) (q (ReplayFast.packedGroup 6 0x11142d586331b661cfc5f18a8117ba19bc31e8ad307ba07a43728b3c8b5701ac6c784450c36184422c828b1b4a1f7c3ee87db1a7a18d492483df09ca2a6c38582cd03ba076c337863f17b90fee55b8ac685171f7c3ee866307f201ac0bfd2311b1d01b6337825715a501ae035828b02fe01b431186210fb61f6430b8611079e0f1412b86330c62078428387930b561dfc1fd85610fce451c6d947e78c36185c3049307082e14bc9978b7114f11e4e310817f051601ac1e283cf04ae18cc31881e10c22185c03685070c461f7c3ec861b0c1215b498386a3091a105c3c9852f16e229e43d5d0f51aed16ae30d86171b7236f46d6930709d6105c88a8a768adb1f7c3ee87db1b663694275878d17fa300431d8a8a87f7188c31087db0fb228843bf42418c7a0762035c17f0c4201ac983828b048249bc66084cf051605fc3ee87db09ca13ac3f78db2848305fc310806b260e0a2c03686230fba1f6430b8611079e0ef428987331b6a47242438c95051209041228d3d0c6618c42838db31b4a13ac39f90b10fce2c6a120c62100d64c1c0bf85130c461f643ee87331b6a47243ed82410e2a203c16a84250efe2bbc11d8b291b710906310806b260e0f3c1de851302fe1f748e48487051232541fa83f915561f9c10182090ca2191c6d2406b80da188c3c98b71051601ac31186210fbe1f640bf8d7b0d4a09843ed8239047a091419d8d2f0f0218cc6c28d7d16524b2a035c06d14fa05fc31087df0fb20904352806d00d60a2c30b86090a5e2a3c1fd8ae50cda15b4317913d1b6515b63ee8ae70fbe2b946d28ca50c722b221fdc7df0c36185c122866f1a7a18c420b9339176d0906035828b00da188c3ef861b0c2e18443c992730482145c122866f1a8618cc31884170a0e44e460783ff1761090693986090c2e01b431187930a5e0a2c30d8611048a09046a186330c62105c28391391b520ffc5d7424180d649cc33787df0c12185c03686230c424cc43c9852f0ce62f4c07c82450fb61f64430820104821a8c24684250efe301400f8763194109060bf861b0c2e34f43188417170101ae0bf806d0c421f7c3ec806b07f6090435243fb94fa1f6c30b86090a5e2a3c5744241a4e601ae0bf806d0c421f7c3ee87db0fb2186c30b86110ada16ac3198631082e141c6d2929d176a1a941208c0117fa0fec99884f7043207dc4368a8b118601aa2d5c17f0c421f7c3ec91f70c5e16ac35291008f271f743ec86170c1243e22d5c62104c2184430b806d0a0e0a2c0bf86230fbe1f6c3ec82451a7a350435184eb17fa19c45e884250efe2fe455284408adb188c31087df0fb218dc2b687930d461a9423293310f5616aa439c0d1032116ae31b861b0c2e105c2d5824518a516ae01687dd0fb61f645e0863b14f6080439a85ab16a91eae31093310c6e0a2c036861b0c2e18443198507082e1eac10c8a9a8f5700b431187dd0fb61f645e08bb512d218ec89c934114f51e4e145817f00da1f6c30d86170c22091469e86330a0e105c6d9933909d62ed22b6c63702fe18843ef87db0fb2186c30b87930d4a2c9c1228d3d0ada19d420b90ef15e11e4e31b86230c42186c30b93310ada1e4c1008417165d1e4e3ed87dd0fbe307401687d90e6a2d9c2d5c7170ff515b631b861b0c2e105c10c8b2e851701b4310817f1b364c1c6ba87d90fbe4cf4351417f80da05fc2b6828b0f261e342d58d9e8f270a2c2b6806d0f261abc6cc8631198d1e4e0bf828b00da1e4c6cf87610ada08fc31087df0fb6185c3088609079e0f2c1e283bd0cea10fc12482450ac634dc023801708760204283859b03024a045fe479380da0a2c2b685ab8c66331a145c56d0c420a2c35787930cea10fc43985ab0c66297a2d5c17f0ada1e4c14586af0cea03e43d587a900da16aa52fc9d3008e10ec2b08a5e8b571f6c3ee87df183a185c308850717fa090412385ab0a861f3c275844b07b630bc41b83230c8921ce3c9817f05161abc07c87a500da1f7c3ed86170c2221cc283913917f921ce14586af02fe03e43d288730ad91e4e0bf828b0d5e03e43d2856d0f1a1e4c6dd88738c661fee1228d428f271abc07c876314bd0a2e0bf856d0f2618bc318828b0f1a09146a0428b82fe00b43d286110f2618bc30b806d0a0e15b43ef87db051636ec2758bfd0ce20f8a145c06d14fa1e4c317828b19da1f8c0108a6c851718843f187fb05164cc4214c02d0fbe1f6c9528b16851715b411f87fb0c2218bc30b806d0a0e19f431287db0c360f3c1de848705162c748b0928108c610a488747fba2c6121c907479382fe0f3c1e583c5077a1e4c36e83d10f4a36a43f192b119c51e4e2b68da70c6647da2b6c17f0ff6203c2b6817f00da1fec07c86af005a1e34439880f05aa188c3ec87dd0f261ccc28986250c361844317846324de011c8878cc490e736643178d9e8ff701b40bf88730ec2188430886091512366435786790cee10fc3c687fb1b3e166c319804d1a6e10e4232868b03b209849694a8980da05fc43987610c42185c3088609079e0f2c1e283bd0c5e18c42838d9f1a6e1e3433d843f08a61fec2b191d303ba166c65c82cd14e300540c080cf021d29b66ac862f1ac121ce3c9887302fe297c3b1867a94bf188c3ec87dd22861cca439c17f0c461f643ee87930e66144c310843f17ce1fee3b087db079e) (q (ReplayFast.packedGroup 6 0x12720e2c61b0c120f3c1de849d05122a1207ac00f23c503a603580a3038a34d2051c06b0c361844074862f0c62116405183c5079e095c3ee87db1b6634f4222824515aa0c8c56940a381d218c41e283cf04ae186c035861108b218bc0df8209088a10041f980a322a63502051c4450c620f141e782570c3601ac30884590526186c0358609093a184422c82d50c620f141e78257037e188c3ee87db0fb20ef44e9804307f61a04125866f22c20a14051809d040228f403f807d0e6a2d6407a871712c20454677440185aa1f7c3ed861b0c12125c3fa806311861fba1fdc61b00d6184422c86310c5e18943ef87db07960f141068bdf197a1f9a191c6df07c50a4e16a87df05172b440f4c67f083d03a6074863303d20a2c69e41e985261abc0f4429381d218cc1458d3883d303a4319861b00d6184422c8b31088a07a2145c0e90fba1f6c97d870b059a06fc10481da83d30f3c03587df0c3618241de8ad113a6003c8f1849d05121fd441f8b0a81d306fc035861b0c2203a422c81e303d236946d3844508d20b541068293144107a60df80e903c6186c035861108b207840f48445041a092c31c83fa84971f743ed8be30cde2b4a106c7df0fba1f6c5ef8bdd0dc22cea0f4c61b00d618440748459037e36cc357821909ad03a6035861b0c12071469e8d411a7229d41f98465093a18941e783cb078a0ef46d8841f04c210fc2249183008603a20e2c245251606fe03587df0fba07a4106863f005a20443578681037e198c6d88d8c837f20440f4863f005a1a041068db107f220440df867103d218fc357820d08020a2c03586230fba1f6c69a8d8d0c5e364459283e103ba474c27586e3196e36245f983ef242d06fe0f488110d5e01ac3ef87dd037e363493d8662837f07a431f802d10221a0435786b3041a1004145806b0c461f743ed87d90f9e186c30484a50f5e2f245868a8317c612741f780a306461ccc5ea8a3d0e2a14fc2e881c5072a350c3a5886f10f6222c8fe87b3049606fa252c63f00d61f743ed861b0c224d4c3ef87dd0cc618fc03587db0c3618442528459174d12960f488110d5e30b431f802d0d62083420083e50f9e151c2038711094a36b420e87a90ad22162408c63f041a100403586230fbe1f743ed87d90c3618445f888110e660fbc3318b2f1b1a111422c8bde9023186c03587db0fbe18fc1068bf108020a2c3088a6d08b22f7c222881094db1f7c3ed87af17be1f6c3ee87df183a00b403586351752198c38a83ef18111ebe03591ec8c7f100414587df0fba18fc3d786349443129493b463f8c7e0834510866d083d18fe31f8a21041a29b231fc0f90c5e288430d806b0c221164106840103d21f7c3ee8a7724ee18fc03587a50ec62ea420e4a7781f218bc30d806b0c2211643ef86090bf2165c53b8dad088a1d8c5eb4a778c2201ac30485f90b2e188c3ec87dd0e6603e430d84590fbe29dc3b1863f8f4e18fa53bc7df17d20fbc5484a219442204631781e900d636341068811234d2886035828b1a6a1f7c3ee8a2094db1f643ed86230c424d1252fc7d90fb61884311878106761dfc2b08b7e89b701ac31186210fb61f64308860909b62fdc2cc815f0f01083652f84450419297e232927d0801230e1228ad08f5f1044331444fa32a215a106c1e908ca1004145806b0fbe1f6c6158d35118600b433f85d5152e0fcc1fc820d08223632106c7df0fb6186c035861108b22f7c225844f0fba30741918637041a18d459286dd0fb61f743ef8c1d005a1f3c5fe870b0a860b3442f860110f21d243d781dd049647f2461c1e900d6186c3088459118619fc5e148c380d60a2c69a87df0fba230c510cd910c6a198c1fc83df0ce6077437283e0918701ac30d861108b211943ef87dd0c5e363446186730c7f29fc5ee863f07bd230e035828b1a6a10043ee87db03ba0b3438584e524be0f823f7cd3508da34ba200c06b0fde1002430c7df0fb621823f7c28b03d21fbc41f846d16812186016867f15e51fbe14583c5079e095c035861b0c12125c0f486110fde2b648b1867308b21fd23f7cdb103d116ae27583e0851701ac318863303d20a2c6c686af0b561e4e6c68d910fbe1f743ed861b0c2e184460e8b2f0e7e105c6c985f91b12141c2758bfc8b5701ac30d861108b218cc6c886311b1a1abc2d586230c421f6c3ec86730f1a36543c0833b102208da2d5c7df0fba1e4c5ee8a7f0dbe18fc1ee428b8c3601ac30884590c6218cc0f486230c421f7c3ee87db0fb20a2c6d3844505aa11a41498da90f4a36b43bf84a517be2f743f3871525b62f4a252c7d90fb6188c310877f0ac219fc20e446980d618c490e841e8527188c3ec87dd0e66144c31886330bf2366494e84ce8517111435780f90c3601ac30884590c6218cc31187df0fba1f643e7879317ba29fc191863f17460a2c61784a5179a150c2d682931b761d24399887921d22f1c2ea846910bd0a4e19187a50f5e1e141b5829323ad129627283dc85171f7c3ee84a517b907a603586230c421f743ed87d90c3618446c7828b1b4a07a46da87330b5618cc22c8db3088a1e4c3c68db90efe1e0496d833b0fce19bc11d47e78fbe1f745ee86df17991e4e3ef87dd0fb62f7c541863b17c501b63ef87dd0fb60f3c1e28be300da2f720f4c28b1b4a01ac6c787df0fba1f6c30d861108b2) (ReplayFast.packedGroup 6 0x1e4c00a844504be273c33789908f2706fc39783cb078a0bdc922472fa25a11144e446b383f236f436f869fa49206fa071c609077a06f40e0804908020f5430b83cb01c604dc31fc011245505663708b3881c7038c0098609077a06f40e0804908020f54917800c81e71f6c3ec815b02b21e0a071c609077a06f40e080490c7e038c30d861108be16cc09c84db03f206fc1e783c504be03cc3cc887d110e2094404817d08921a7c16686b306ae274c55d838906911ace0fc8d470d6309340ee469f805e24ac0fc92451b7903ce3ef83cb078a1b7437082f701e62acc3398b3a81e719b43378ab081c716cc0b7813903f210041ea83cf078a036c610817b04be202444387990dbe038c0798011235503ce20083d501e5038e30d861108be06fc3ef844501c62b3231fc5b302de18241de81bd027207e420083d500a205f440488870f321b7436f86e1167e18241de81bd038201243ef86170c220f2c1e291ed0c7e194400b851105ee2ce43368b428ca3468c200463f8c120ef40de81c10092000c2b4c0bf00f5151e0be84d90fca201a26dc61b0c22116416a44698fb61f642c983570f0510c62ba82fe883b00bc3ef87dd15f50b5640782d4813f1f7c3ed809f159e2bb43368aea813f08fc3ef87db21ee027a0fcc7dd0fbe00bc0fc865b0822100217fc469083907e621881bf0fbe1f6c30d8611079e0f1422c81f9088a096c16a876315aa2f7c20f867f269e244a0fcc61b0c22116417f8431165200bc0fc87610fb608ec26d82090c8a003c521853f88020f541e283bd23d6479a26dc2ff086215843b0840107aa0f141de89a523d60d6426bc04512b5129622281be88d311948a191c885ff0bfc218d11b037d0bfe0df85750af62ca46cc8d151ade0bfc62f4401805e297454e81bf005e1f7c3ee924d0cb50fee017882086d31f7c3ed8b17083e19b45894303a41e1cba106c24918c906fe01792af037e29746c687df0fba47fc69a865d03cb08248a941bf837e08346c841bf837e363c0f28d8d0d5e03e401781f907aa1f743ed83e109ca1c1c18186cb12750c0e3ed87dd0fbe186c308845917be00bc27287070d9a1b2456e420d837e363c0f28d8d0d5e00bc0fc86dd07c2471c32086df04121e4a0f2d2af23fe34d401787df0fba196c1fc865d04121f6c0ec81db07be0f8416686710ce613943858c1d0dc636420dfd2af037e080c10481e51b1a47fc8a98d3483cb1f7c3ec81bf0d4a00bc0fc8627255e080c104864703ca08343f18d92841b362401787dd0fb61cfc6c8870709ca0c0c26741e5805e07e43ee87db0bf2364c39f8994837f4abc1ea802f04c209fc106862d12b21a7c8e481e51b260da46c4823d01b218241de81c11b2a322c0df8d8d255e00bc3ee87db06760d1c8898d0d040246c44d28b9b0e0e364439f878d127e2fcc0478a5886d3185c30484c90a6508360df82610fbe1f6431386a308ca07946c9820d0dae36241b483038a363372106c20d0db63622106cd951b1a4abc30886090992165c11e8239067609144d282191a6907963f192ae83c700bc3688958837f4abc01787df0fba19748ff82011a6a091493a415f8fbe1f6c07c8b270ec62c7a035c61b0c2201cc22f4037972204ec4f1402f80d600dc01787d90c421f7c3ed8623037e1e046ca86a504c208f411c8347049209146868c5702be34d20dfc7d90c420cec3ef802f02ff2d4c352416184962f720afc0170c4a2c3a074cbd101c719bc5e640a3827a27da04fc7df0fb61fda01bc4450fb218843ef92a1005f00bc0df861b0432079403586230c421f6c3ec860901c6127401b877f0f02027c15c8d5314be357a04fc6250092057c00640378c461f643ee80a30c2e186c0df8651005e105c07183ef0e6601ac304849d006e08641e783bd050a00d40f281e10f5e189404f800d245e029204fc61b0c121274024809f107621a407440e3805e06fc0518219079e0ef4142803524ba06fc01781e50c4a038c06a800d02fe188c310816082ff00dc0df802f00d6078c10c863302fe0f3c1de828503c21ebc1068431241e03a423a8af926a1083605183f900d6363c46e83de82ff028c0df86170ca2186c017806b0432105c8e486210bf2243c289913681c7185c30d80a3037e19440178417239200dc10c83cf077a0a140f281e10f5e01ac31286230c421f6c3ec8611078a064c02780e3001a136c3bf8359107620f4543820d1b2900de01781bf0c2e028c328861b04320ef401b8035082e078c0f281e10c661ebc311861107960f1403e807f2386001c0c8810d0a0e17e418882c6805f028c0df86510c36185c20b83c5079e095c05181bf006a00bc3d783f900d618940bf83032386274c0e28323809247a2181c06b037e082405183f90ca205fc18191c71b190c0e051806b0fb21f6c311862106061dfc3c0833b0ac20fe45bf817e86070f3c05181bf0796194411987e30c221824035859d078a06fc0518651079e18d412b80350f5e0fe430d8617060603d403f849d03224724076853286071844304859d077a0f141ac83cf04ae274c5a5883b01d20c0c42083de86071e945d488da841b1f7c3ed88410fe503a61818d94814706fc104806b014603a411f81e1176503a603580a31b1e06fc104861b0c22182407486330c6211640f18d911b1a1abc106845318ae191489283f301ea)))) (q (q (ReplayFast.packedGroup 6 0x54e4e68a3902762dca050c06500c2194403580a117ee47ac0b3815281430184328806301aa0f3c1e2825b0c36184422f8401037e1f743ed87d90c2e18242cc8783013e0afc36c87350a660da48e4857708ca0daa031c40107aa4472030c06500d6136c200802f000e01840aa804f009246c403186d712b21294050406389b606fc03180a1014749048a840a1879e0f1412d861b0c120ef424e8289014230e464a82490389028630d861108be06fc59b89ea80c70f3c1e2825b0c36184422f8401037e18241de84491872030463281e3093a0a244f587a911b9013e1e783c504b6186c308845f0fb61f6402787830ac2018c25287df0fb6028452387df0fb63c943378a3b0276273a050cabb132204ec4fb4063837e20bc210404f80ce013c15c83cf078a096c30d861108be001c0df840107aa00bc30b8609077a1b64316877d013e1acc38a828501421f8c29980631a4220bc621871705de09240e58ab480c713241e783c504b6186c308845f00c612940514063879e0f1412d861b0c22117c0df87df0fb61cbc03186730ce2106c5f840638fbe1f6c0318a3b027a273a38ac3cf078a096c30d861108be027c20081bf0e2a1e4c2bb85f925b91e4e1e783c504b6186c308845f013e0f3c1e2825b0c36184422f840107aa00bc25280a313a6281c0e582068147028c4c847158c36184422f81bf1a3220bc3c9841e8d670f3c1e2825b0c36184422f809f080206fc3ee87d923920bf4399846506d215dc1b5c82f083d0da60df80c11b4105561b5815383f2319c0df88410c2218242ce8d250c36117c1e783c5077a096c1ac809f0492053c0a08aba80c301940fc804300c2019c894414f92da27ec09f89f280cf1004017932480c3010c02281bf0802019c07780610f4d03be03382b90802186c304849d2392185c26485330fc6006c64140678c36182424e81f9101a06fa030c0450572010c1e783bd0512186c304849d008a01ac26d81bf00ce01a459880ef029e01843408368829f06fc5378c8323fe3242077c1bf0fbe20fc23a867f0f2631dc50689a3083604ec5bf4067879e0ef4144861b0c1212743088a8500ce11643d44067879e0ef4144861b0c1212740df8a8d22c619cc20f406580d6136c200802f0c36184430483cf078a0ef4077814f13ce054c8e7815500ce01942cc84c90dae256424e82890d661cbc54287a90e2a44623d4c83f221a1e4a397c1bf0f4e10020a9c9e700d6136c0df8401005e1f6c3ec8611079e0f141de878302a6064c03380650db2027c4ac82890d6615dc397841b0f261e9e0578b2c8f271f7c41f90f28e5f186c304849d0e5e066438a89f88e5f186c304849d2232325238ac7db033201843378a448d670f3c1de82890c36182424e81bf18ee346423a826f151a2a120a7c0ef08020f543ed87d90d661e0c0068611078a053c43946b388020f543088609078a00340a8819101a61662078d1cd1aad03be0fc81bf0c2218241e286b31a4a06440c9859d01de019403b865101a623340788da31b7a15dc3d384eb179503be30886b3078a064c0c881f91a4a01ac3ed80ef0e2a0344328804300ce32840cc8a010ce228f238ac0ef0c221824359859d078a064c0c881f91a4a01ac0df866d0cde1c5432880d3119a03c46d18dbd0aee1b7c56f47158086019c650819913ed03be30886090d6616741e28193032207e4692806b0fbe1f6c077804300ce32840cc8a55147619cc4fe40ef83f206fc3ef87db01de304c328857701a6368a077c1f9037e1f7c32880d301de23346d18dbd0aee1b845a246b383f201ac1b5865101ae368c0678cc9253206fa234c9f70226255a1b5c1f9037e186c30883cf078a0114024825b08be03344208c671942052612480f393ee2424071c08f083d01ae20083d50fb61f6430483bd038206f402480e301e605240a5814d0f0600340fc8611078a01ac3d384690e5d041605f803a81e704140718609077a06f40e0804903f21f6c30d86170c220f2c22c836b0ca2033c06b80f3026e332428487a712c2037c5e8436b8c36184422c80e30c120ef40de81c1009207e43ed861707960dac3d38469026e33244b080df07c511a60fc840107aa1f6c00a8c210f52319c6a3824d15a90dae30d861108b2038c30483bd037a0704024840107aa06fc3ed836b002a30843d4844513a62b521b5c609077a06f400981e7a48a00bc3ee87db0c2e18441e583c505ee1b2c2348b64820b038c0df87db0c36184422c844513a1038e30483bd037a070402480e306ce0dac1b6922f0d6619443c991ed03f20f3c1e281050f4e26440f389a8820b00bc3ee87db0c2e184408240e38c120ef40de81c10092136c01787dd0fb6185c30880e3245e19448f686b30f261c54082c6cb0e121c1c08284690a111c5636e8715027207e43ef86170c221e9c4e789cd0cde17342d389910f3221f4428857d09921ea4664850909da27223d4c40107aa0f3c1e280151842097a38ac1f9080200bc3ee87db0c2218242cb85f90d9a37043d387070e2a2e6c4e547938c120ef40e081bd0092194430883c510e21cbe00784a28d6718241de81bd0fb61f64359872f029605343c1472f8d6618241de81c1245e06f4024865123da1cbc27286df0e364a5c20083d5037e0f3c1e280151842111412f8c631a8209344c8472f837e1f7c1e783c50e5e) (q (ReplayFast.packedGroup 6 0xac01783d70c5a199c03087db079e0f140ac815f04b6011c00b81cb23d6036406a8b911b3615e468c41cb805607161eb800c82bf00ac33391211b6600bc0af843f0cf6244c00b81f5059a0b9466081bf89f21bb20afc15f122608ea0afc02b07ae00bc30883c5008e005c0fa808105ca47a40c8415981de01842b0876e81df027c015802f07ae18b433380610fbe1f7430b8611079e0f1419d881d01aa0b24077815904ae077c89082e50cba36944d285911b36142c2b64159867600ac01783d70c5a199c40e80d5009a0184594815901d226cc4894159805a0354164802b005e0f5c316866700c21f6c30b861110ce16446cd815922420b946d9850b198213bc5704159859a00ac01783d70c5a199c0aac1dd1a7903be594802b0cce1f641e783c50f1a1d946d980f905aa44840774149887e19ea04fc02b07ae00bc3168061013e2ca40a4876301f219bc01582d5084e10b40aa83cf078a057c890815882bf01841e783c507a247fc0acc25715b208da0aac2d50cfa00ac1eb83cf078a0ef41428a8514c2096c03a91eb00190526030809f165219f401583cf077a05540a48285037e109c8b0823f046d05260aa8061013e2ca42b0867d00561f7c3ed86170c120f3c1de81590fc606540af8b9718120a248f585370a66012c24383f309c2052421b415982aa018404f8b290ac219f43ee87d90a261ccc0ca85130fb61f7c5cb91eb09c61f643ee873302b247245b8419580c200b43d286af24ee47fc3fd823682b31f643ee85130e66018401587df0fb60f3c1de815f172e0a248f5848709c62dc20aac061005a1e9404f8b290ac219f401587df0fb6185c30482690d0209bc8b18b9723d605543f18c9d090e360429b8c0909c62c620aac02b0606121c66a80231a9d027e33e806100560f5c01787df0fb60f3c1de862d02aa05643f18285013e44840ca81bf085e2c843408c12837f458c214419580c21e3467680211ac1027e33e83cf077a05643f18285005e00ac1eb862d078a095c04f8a85048a33440108d2a82b30184017802b07ae18b40aa87a5079e0f140ac82570ff6027c56c81950eca08da0cac7db10c22b6a0acc06102aa1e9433e802b07ae1f7c3ed83cf077a44846dd878d02b2304c8af8433085e458c214828523fe27c40b0c00d002e08320acc67d00561f6c1e783bd0d5e1a0433f927723fe0a1458b842f1641055633e802b0fb20f3c1e283bd01f200b416a866f084e10ac5f68aef107e095c5919121050a47fc1e840ef84ae19bc077414987f21394078c43f07b903be2158aee81d300ac3339100813f00ac213842f013d019e32288430cf101860ca8061083a36b2030c0670c4e01840748dbd0e7e37043f18bf481d300bc3ee87db22421c246a384412309018601580670cce36e435780608147121c21e406780564c1c6dc86af07ae00bc31686cf0daa36f46e0873f00c319041fc83f324e2121c8d3826f1941013e2b09142805707e40158cf3037e100402791ed00c217e40774061809e06fc01787dd0fb6185c308860900c2005400b850900ce166425280a322ae185c3088509252e367c68e85771795028e30b86110a121f743ed83cb078a1b7494082f717a205645e74067809e018400a801703cd018602783cf078a0184009825e80c3129403082490fbe2b4416a806705aa06fc3ef828b0182028c6da4067805610040df81e303d233a2030c04f094a0b5420081bf0fbe018414580c118c2078c6324061877a0f3c1e583c50ac61f7c3ed86170c22274c00c8c3b0a1213b4074404f894a47b401580610ca2019c67481bf0c3618241e783bd009e010c639849d051211d41378b08809f0b5430483bd00c2194407881bd0fbe1f7430883cf078a096c0c9804f02c103c60158401037e186c3088609079e0f141de80450092117c61f825b038246c463984490291018e27784d080c300ac0df80d901aa018403180c119dd00ae0df8445005502862ec8395238101c61ca87b480c71f743ec9198805747b401540618fba1f6c3ec86170c2218249a580610b3214cc3c182bf0e6901860038062805700ac3ef87dd17ba018416a8401037e00bc036927b0cb62e9403880671b4901b633f926a80c300ac30d861108b201b43ef87dd17ba092c0fc87db17c60b54030840118660f3c1e2825b00a2005c29f8b7706c20e2405084111b5902863ee861b0c2211643ef8bdd05aa07e40df87cf0d5e1adc35a80a11126225c3f291fd017a249c01a803315020c844af40a18f6a1754935406d83f2100401787df0fba196c5d280711b59018630d861108b201b4015c1bf088a018405084010bf206fc01787df0fba0f7c92483f90056196c94e406180c202840fc8401005e1f7c3ee80f11b8236f439f8afb1b5903c60df80ef8db21114017840112b2186c3088459037e03bc00982ee81df06fc1e783c51b6a03bc00b825b041a0a4a077c1bf079e0f1412b87fb0525028601787dd0fb61b3c38384e50d3d019627c83e280c3018432880d901aa0192035c26109410196035806500c202840aa8401037e1f6c3ec86170c22182403385990f060afc3f0853306d203c48e480ef040e119404e89e900f505560fc865123d62fdc0b38d2501b207e46d181bf080207142898154838b313c0df4155a45a4722078c4010c12185c29991c908ca06fc15c80f11a01) (ReplayFast.packedGroup 6 0x14c24fcc26f0d15150e2a186df0e9127c63e492e50f9927ae2f481bc93d30ccc37e875e93cf0fd425c91c893a710ec25b843c93a301fc2db8458939f139408749cd85ce1b3c38749cb87ae035c43185910c4e138a4d4c0d505920c9c16545638cd24bda200c39703ea158c5f242fd896e1b5c0fc86d705fa100427049a589da13424d1c52b23912656333843c92d3074c0e783c30c3a184c1e6845912c301fc4ac825692bf0a14052495983a6073c00b807a927f1ee4351493d83a60734053493b83a60734495c487014d249e3c6867a922713b4646490fa466480246ec36d0f31236e36782c691b31b641a687808fbb12f43ee48cd865e0c9c10248c385ca069243ec34b005d128e0b185bb094521ce01c803f098a0aa212ece6903323c2212cc25907820972438c3c7077e0c9c12d81ec90d30a7425a84f68a730c942a5812f147e02ea29ac5390c0a14d2430c08d072206c242dc3d507ae12e424c484387ae170c22c4841864a1d220e0c5ef038120fe2bc84d0907b189c1038205058e0b2c1cc82a1065e0b8c017483b8aaa15341fa48398b3e16742ef8529239120be39d87350a4e1d7a15ec623057a07d2128c25104a600ba410c3a30bce1cc43e6481d808609ec05283a1040d204602584870871203e8e486a70d52199415d480d8d664ca436247fb8d8e4ca48d64429854a10a435983f28fef199c24684388feb146426747f38432004c31893230fdf07cc4028205073e0c9c0f347eb8f3a1e8430185b90fcf1f343c447e38b721e7a3f0c3a30f951f7e19582048fbb0a8c04e80cc8fb7180c23147d98bc21dec3e447cf8f061e2436587a08f7f17ac1d187c88f5f1a8c35587ab854a46b23d4c3f32392162e2ee858a8f4f111c1ef47938f1a1bb23bed2c30f311cbe2ba84d08e2f171425147158b82128a378c013045607c235bc013045607ca35ac54d0a6d1ace26186c48d3f004c10c861e8ca309fc103424b85e2092a30fc1f106ee07ca230c36f03e91176230860f08b9186e00990e48c2f1cd439d86118aa21d7a304c5eb0f9517fe2f590a48bf30ffc1f045b18b1e0bf22c5c54f02fd15b623a84228ac70ca4252453f874217a40e0452f8736070226dc5ed0bde1aaa252c2a706e200ba250c4f907c11106667843383a607440098219007110be00c81cf03a203448be442d839e0744068810888571b6c26f442989761a6415286c4883b130c35f44018a9a0fee2f2806087db1ee439943d38b1e10ea1e8c6d9059105761cd85e302ba06f21e7c2e705890f2e36c82c6878b010c05f800f01ea01ec1be8190877b012c334843a86d71cac97743698aa21d7218fc5f70bfa17fc3b2838923ad0c6619b883886070c7c37087488577179c15d42d5815602a42f483a124b50aee1d187310f910ae62af813685371a4c3614293a35a1b0c145c79f0cca09c665587a084970624106c015020d07fe378837b0c5a19943cf41f98b6e16f4270402b80563f7a0f3c02b0f7d075e0158fe2839700ac90641c5805634a20cbc02b0b1505fe01585b082d300ac138415980560a6a0aac02b02d103e6015885a813f00ac8dc40618056187a017c02b07a500b628b83ec805700ac016866907ae00bc8a4402d8056027c31387df0fb203e4352933107f6027c313802b01f24c1c3679105091a4bf404f8627005603e498386d50d9e01840aa8b2906761f7c3ec86a504c244143ee87db0f1a00b40ac817f11b2307460b82390ce2109411f824a82ff027c313802b01f24c1c36d80610f1a182430b86d50a5e1b3c882848d0fba1f6c00f81d7193a323c28b8c0c82b3027c01580f90c4e441424693070f55055604f86270fbe1f640bf80f9813e1b3c0308155005a056407c802f0fbe1f740cb866f07a21974104823904d235848ff81d91a81065e0aa802d0f1a01820aac09f0daa05520b0c43f08ca10e20aac15500c2027c313802b005e1f7c3ee81611b6a065c36781cb0f1a44ec39f85610af2369468c865b009a03541fc843d0876119421f89690cf635ec122891316da468a0cbc161013e065c3678db2832f0554030878d09d61b9a0b0c061013e1e940b086cf1b7506563378681046d058603087a502aa132401583d70fbe1f6c3c681971a42013406a8195038a079c57981610ff5079e01787df0fba0f3c1e2823f04ae48244f841c582aa132436e80610f1a185c308850703f1065603081950676055426487a5032e348406a878d005e1f7c3ee87db079e0f1434081c50cba08240f382c305f207fc6b191ff0402095c3fd8aac83cf1b74030878d059a44e43764195813e01843c687df0fb60f3c1de81e705762e5c3408195050a2c120f3c15500c21e340f387dd0fb60f3c1de81f90d0206541428afd14ca1b8c59541f98fbe1f743ed8c1d16921b8c5fe41e78dba132430b86110a0d078e2b08bda83970c646dd4155813e1b6c0aa41c58d5e49da0aac1c5013e1b540aa41c5805a018404f81c50f1a1b3c6cf41c58db6027a0acc78d1b65055649e8d9a829300dc52840ef827a270a074cb05160e1d8c580409f80c200ac1eb802f0fba1f6c04f862d0cce03bc3c68db30e12448416680e902a903be077809f005600bc1eb862d0fb60f3c1e2815904ae03a456191eb029200ac3ed8ac30fd61f6c56a802b0cce0714007845318c10716015815f809a07120acc0ef013e))) (q (ReplayFast.packedGroup 6 0x1d3414887951342217c34c84a913a90cfe3e981cf03a623d405b81cd03861874389833f0c6e1d2c437887b111647f414a8291053a264c4d089df232e1a5c33e87b113310cfe38980b70fa6073c0e988f50c3207340e1861d0c260f348d68dab13be1abc14e91fd112e21ec3d887490a86266436e89d90a0e048e36a811181b20b2c398811081d30d843e9878b039a073c4c0838703a623d40d880b70c320f240e1861d079a03a43c18999024646b43ae875f1b56277c38986dd0d5e0a743d8888f112e21fc8fe8799063a16b44d586fd13b1048e0e781cd0246277c336866f02a6264c182c1d30c3a184c0e883050cb229ac01c430583a60f0c1e681d1008200ec1178b5a8247074c0e8811d90ba194c02040e98f16186430583c9077603a43e687c90eb61994365878681d30d843e981cd039e26041c381d311ea06c405b81c30c3a0f3438987291362045418b8cf10f721b0c4ef829d105a208c18240b78c160eec3b080b70f9203a43948727023a0d1c0e681d10c260f0c3b0879f03a6070c0e7861d079a28b448e8b91137a25745c48b4f0fa616cc1b681230a82174c18b838d0f1a33ac3a791ad171a0a7425a8836823b1d8430583bb0f921c4c3e5861307861e7c0e681c303a215ac2bc8573067e0ebc07787d30f1e04f4227811d1456150442b884d0a3d1e3e0e681cf12ea26b44dd8115062e150428f884f100204ba19fc1cd039e1e3a074c0b70c260f0c3b0879f039a073c074833f0f1f050409f8767130d0cfe3b0860b07761f2438987cb03a6073c3c8833f0f1e113c09e88ed096a12a44df8695136d1e3e1d7854b064a184c1e187610f3e03bc3e985730ad6074c0e181cf0c3a0f340a4885f0c6e21e48d687490f1e20dc32a813d11da0a744df465583a6073447e829d145d0cfe30983c30ec21e7c07783af0c160eec3e587c90e26195419f4791839a073c518813d138103be0e681cf01dd19560e981cf089e04f41c888ed133a12d434b89be889f074c0e688fd096a12a45178695144d0ebe0e681cf03a2251c09e894e867f0eac1d785730ad6070c2a5885f10f2113a074c7610c160eec05b87c90e26184c1e1879f03a607340e1861d079a074407491ad0f6e0cfc516891d172225745c78b8d0fa60db4192854b053a19543f4880123fa067c0cd834589b205c4096433f83a607340e1833f068a06c409d8a4f14a223fc3c88a4c8f6f074c0e181cf03a226f44f189e111ea252c4ef833f068a1e463e983250a960a748fe865590f6113e3c6874881d31d8430583bb016e1f2438987cb0c260f0c3cf81cd039e18dc074833f068a113c32a89e10276293a32ac1b10e26074c0e181cf0faa0c942a5874b10de21dc43d882316d647f432a81490f2204ec2eb85d3033a23d44ea89dd060a0a44350873113351e4633e81d3039a23fc4348291149a1a5c50546558cfa074c0e6853b027623fc43484a9149a1a54520453b8cfa074c0e788f510d212a44ef869513a9113e30983c30ec21e7c0e681cf07621e444f143b1827616cc52841b1839a073c0e889510276252a0a4c7d5064a152c227874a81d319f40e981cd0386073c0e88a2d123a2e444de895d171e1f4c2d983250a961d2c43b887916d621a45c6869516fa175c254885e816f184c1e187610f3e074c0e681c3039e18741e681d113321f440a4882f145a24745c889bd12ba17642d981b10a760a5414e82990522219c5c68a6901d2465c8d686550cae1a645c78b6f16fa152c259808f10b20ec43f28171016d14ee0e789bd0c260f0c3b0879f172216cc1b681cd145a17641ca81d112ba074c48e87d1038618741e6853b23fa225c43d87b70e2623645c691ad0c6e27f45c7865316de12cc2a4883693fb184c1e187610f3e2e440e8895d0a961e343a648d9838647f443681d112ba074c48e8619079212d443488370c6e152c3ae8b8e8a77073451685d9072a07444ae81d3123a1f4430c83c903860c8418b8325063a29a45a78b8f166621745c684b511b21d744f487130e562e143db8b890a76498a46cc6370cb213dc5b7886b0a92217a42ec61d079a19548d641b18c260f0c3b0879f039a073c4cc8149105e26f45c8836d145a17641ca81d3123a1f4430e83cd0cfa1b0c5c68681053a12d40d880e8902721643f280ba836307444ae81d3123a073451681c3079a0eec1428289010a06c45a7820114d20c8438cc0bb0fca1c620d8c115062e204c0d84149839a073c3b48765029120be0e681cf0ec603be0778a328df70f0c1e682568c9f342c2248c40866f0c3c36a86650f7245ec39a88d90aa21bec8c582c70006002c06c80d1040e08143168277066e193c01791af00be074c29887fb00760fbc35146fb8daa0c3c33287b911b21cd48ee917b066627f4417877f06a61774102885d0df618b41eb83d90b32081c3098277005d27f63dc830f0daa1cd437b820510bb0c3c36a87b90e6a45ec2a8875f0cca20bc1a988d90ca2193c42e821f0c5a1a8c01791af07ae0f5430e8498905f0c3c36a87350aa20b1416591130f021e2400586f713fa0814316864f105d23661a688d906f60b1252ec3270621291e1128205007e198419582b8948720ec0304a3f879a0f0c0e781d3152528f690591c8947313ac2768f289443034406a85ed037a0ed41db83a107360bdc1624a0781aa0d2c16449fd8bba) (q (ReplayFast.packedGroup 6 0xd12050c1b101d2231c0e8895d039e26f40e9891d039a28b405b86190792070c1e1861306ca04ec1908317063a29a45a78b3310ba17545c68999096a176410987a10eb60c6401b871316de16cc2a480a0842707444ae81cf137a073451681c30dba1bf437b8b85006e16bc2a2877c836303a446381cd145a02dc0e783c30c3a184c1e687d70fa21f4c61a8b8d133200dc3b98271235904ee07483b106ca04ec0e8895d039e26f40e9891d039a28b405b86190792070c1e18613079a0ecc8d492011106488c14a887f102e2dbc19f8a690e722e140d887a10ebe00dc31b865304262e340ea84b50cde02f455f805104bd0cfe07483b106ca04ec0e9891d016e217419f84b517190ec646381cd145a073c1ca838d133217545a74365839e03a44de81cd145a0f0c309836506da2ccc34b8036867f07444ae81cf137a074c48e81cd145a18640e183b32352488c43f829516de0c640d88b850b5e151406f8837033a04b214ad2231106152423c41b18dba1bd401b85b30f3104ee0e9891d05320a74534885d171903a605b81d3039a070c0e781b101d204ec1af88b111fe0a542f885fd0bee15142a085490a9629245258a37149e0cfc1d58999076212b48fe8299053a27bc28f8a4c895b18640e68321063a27bc50b86fd06310ec630c83c9039a225c44487b30e261d6c36e86f50bfd0eae30c860b07920eec393835d8eba27c43ad433f839a22c40e78383071228742ea8998852b0734074813b03a623fc458835f036202dc1e481c3039e0f0c14a89ef05320c841d58999076229343eb84b5067e0e0c50e85d5149e18ec1ae8a99017a036c06e87f1142e465440b874d09ea1b740ea82f686bb0c8414c81cd039e0f0c1e6805100a605c40a7813104be1ff40ea881909e90cfe190829907660d74441833e8763074c0e688ff038618741e686c30d2a174c52080ab141612a440a8385184a1c621d5c1b10642074c0e6813b11fe0a641af81c30c3a0f343e8838906ba47f41d98171112e220c05e85f3096a1ed4526867d0d850a560e680e90276074c47f88b1036202dc0e181cf0786184c14a853b07560c5c192831d143a293c50b885d149a12d42ea8999095a1c4c3958a4b0ba21ecc44a885f07621a5e37b87a0895b07340e7813b116217544cc81d311fe12d41af86190792070c256875d25de0ec452887830c6e1b746df8799110a221c5b5885f0f5a21a22eac6190c160f241dd87290eba27c4977453b868214ea2e9c61d079a1a5c361453b81d204ec14a81d3039a23fc05b81c3039e0f0c30e8613079a14ec148829d1416293414d86c30a3e19f434c8697146e29044cc87cf096617543cf87b50762498a29dc0e902760a540e981cd11fe0d7c0d880b70c32070c8fe920107662224919888308f228dc2e98a170a76293c18c86dd0dee0ec42ffc79914a114ee074813b039a174c50b81b103a623fc0e1829506be480491983b3110611e451b851f149a47f444483c30c2614ec3d087030a8629222e9c1c301d204ec14a835f240248cc67c81b08a87037c098453b81d20d7c09d80b7039a073c1e183cd076229443cc86e10cde285c9a6814e8a3f18741e68657235911e6259844f82620cfe0b880bc852b07343eb87d5149a217452740e98362074c0e681c3039e0f0c30981d1130223d41c380e913c61e8414a86f70dea26ac08589d906b60c740708545184e0d744c6885d13be0a7419f435d85320cfe4878130852b184c1e181cf01d2278c3cf87a10d9607344c08387114e06c430e83cd13c20c942a58295235a277c19f877306ba0d6c4d587010c590d760e781d311ea12d414e854b064a1f5436e81c323fa20b41d9887b2426207c441884106ba073c0e988f5039a26040d080ba86bb182c1dd87130f9a19f40e781d311ea0a740e6898106ba268411c85ff0492275404784d886bb2184046802104e50cfe0e781d311ea0f3430e80e913c606c44f083250a960a548d689df053a1f5430983c30f421b740e68981070e02dc0e189990bb20cf48fe889710f61ed4357874c852b073c4f087d50c260f0c3cf87a10dba07344c0838703a623d445381c30c3a0f3431b92e50c5e1d34361887b13be0a748fe835d06b6264c4d5934d0cb9054e30583bb0ee648644f840e9839a073c4c0838703a623d40d8861d0f160d8407489e1064a152c19f878302a618dc227829505220a744c989a113be1a5c8cb444f8f161e0c2a583250fa6073c0e988f5039a260430581c3077647f4416887b108a21b440f874b0e261f3433e853b22e2277c34a869713aa26842eb808f08f2009413941538f160c942a5833f0f061f4c0e781d311ea182c0e1861d079a0eec8d689df053a12d48fe83b310f6220c91181530e9645c4389867d0f99054e3c58783039e0f3430e91ad13be18e44e3888910f6074c47a84b50a960c943e981cd130202dc0e1866d02a6113c3cc86010dbe1b840d0819d09b244ac096444f8a961864305861d0c260eec3ca88410e261f3422c8463082e011c2428994867f1f4c0e781d311ea07344c080b70c16070c30e83cd07760cfc3e489990bb2113c31b91ad13be0a74357918e889f07340e789810bb21f4c0e988f50386113c4ef829d096a47f441b887b0f2a1d32227c1cd039e26042ec87d303a623d40e1861d079a1b0c33e87b51122225444b919523fa) (ReplayFast.packedGroup 6 0x1fa40e988fd04be289c13885d3140a0a44048819f017109c60e68071034600dc1d780a10f22152c0e789750b52070c09e82138c020c940e9821311f9097e0d18037075e02843c8854b039a073c03889750b52070c09e8601064a074c47e8179042719540d8c8010fd2113a09ec03701421e440e681cf00e225d42d488ab075e02dc30583c30c260f341dd85c90ae215bc2e58a2b144e05e4517813d03621a6c10982110f3e1f246d580ef0cde1cb431d814f0c5a27b40f0825684231ee41084213839a0fbc2428a230c72362a108c6190c1614da0d8c54b039a073c4ba88ab0c160f0c30983bb0f9a1f2c389872d034e19a43c3862d0f421c0436e86ff1426210451480dd23e9069e305861d092e14ac6c3413d80e2073401b85cb144e05e432a85c914560ebc05087910a960c940e988fd039e25d4455860b0786187430983bb0c6e04f43e687cb0e261cb43a58879052a288c1f792550cd2068690c87a10f0d04f631b80710caa0734517803703a623f4455867d027621a4077886b110604f20bcc61d079a1a5436140a18346073403888ab006e073c0bc81a1014217242e68a2b075626620d1c1cd00e222ac05b81cf0786187430983cd0fae1f443e98c35145e266451991ad02a61e820d0c1cd00e2073c4ba88ab006e0ebc30c83c90a8a15042a48a291456288c1d5899902e619540cf81a10eba1d7c4f4872b0dea284c50d80ef06ce037418e838f10e906860b98655039a28bc0bc81d311fa0f341dd86370cb227b419080bd0fe2220c40b886b042213dc0fb867d0d020a14502419f839a074c47e81cf12ea066e30e861300a201542318a2482e718741e6817282f307340e988fd0c3a0f3425a84b3145e288c0b9c6532359028601b81cd039e01c44ba85a903a623f41d781c30c3a0f3442f8601110e1fa440080a1145e46b442e865313da288c14c832108f1028601b81cd039e01c44ba85a903a623f41d780b70786184c14e80a10dba1e84077813d8cda28940e681d311fa03a408ec051017903a630e861308c502860e681cf12ea0f0c30988dd14661e8437a86f71452284c18e854280e300dc1d781d3039a070c0e783c30c26074409e85cf11da03a44cc87d1023a26fc25a80a10f3e1e843e786dd0cd201c43c886f50dee26e44d3810b0b46151407088351966211c2bb84fa80e3184c1e180a10f3e03a43e78669039e00dc09e861d02e6073c01b813d023a26fc2e781cd01d226643e881d311da12d41d7854b016e070c42f889514c601c20b9c5a508b226d2050c17303a6073c01b813d11da04744df84b5053a073407489990fa202842e783af016e070c07787830b4e36dc337866d0d5e263c4da8dab060a1e44192854b106e217c3cb88790e9905ce0e981cf006e04f4476811d137e12d414e81cd01d226643e880a10b9e0ebc05b86190792070c1e186130cfa1ed4449889516d613dc31b81750f3e03bc2d3885f0a961e440b9875e82eb0f0c30986650f9d05ce36e888f10fe22540e181cf0b4e1e6442f83670a8a269c37e89b8823b07340e780e913321f4405081d3006e04f445285cf075e02dc30e83cd03a21b0c8d6867d0c6e04ec3da80ef1122225444b85a7232a05cc08e879082e7074c0e788ed03860c942a5874d10be1e5c25491fd136e0a4434c899c81d302840e981cf006e04f447688a50b9e02dc30c83c9039a070c30e83cd01d226fc36191ad0ba61a54347813b133a26dc055817301de0a4404684a9193e1f4c3dc92e519361d6c64b87910e821d0c58a40e9839e00dc09e88a5075e02dc30c860b07920eec074817502f21e442ea89ad022a33c43dc835c82f3074c0e7813d11da267425a87d70b9e0ebc0e1854b02f220cc909811310c105e60e783c30c26169c4e1819b0f3d05d601b813d039e028430583bb02e903a60508037027a182c0e783bb01d205d63e687cb0e2605d43c881790b4e270c0cdc77302e505e601b83af0a960c940e981cf027a23b425a829d0fae02842e781c30786184c1e68149106e217c31d887913161d2436e87a101de472c1b3934d134d05d630583bb0f9a074c0e7813d11da12d414e87d7114a173c1d783c903860f0c30983cd0baa0eac4d689bb022a0c5c2a08ce70d5e338c3a787a119d6279407740e983a6073c09e88ed096a1f5c45285cf075e070c34e86a1136e023c0b980e90f2217541d589ad137604542a081a681d3152c0744173839e22941e186130b4e168c4e189b9025b1bbc3d040e983a6073c47684b5053a1f5c0e188128143074c0e78037027a23b445283af039a0eb41ca819f03360e441c68999133a26b42e985d5137e1e4425a8538806f07340e780e9145a04b45c68037072a0e444cc85d3160100de0e780e9137a073451688c70c3a0f340968b8d0d8646b409d803706da16cc33e81d112ba02845c7854b064a06c40e9891d016e070c0b989990bb21ed444a889710be47f4254829116fa1a6458041738c3a0f3436181d3123a073451681c30ba61a545808b7d0522175c254883680e31764038413b8786184c145412d83a203a44ae80a1171e152c19281b1039e26f40e9891d039a28b40e1829d096a04ec096817302ee2a6209dc1d112ba074c48e81cd145a067c0cd8538825b04ec25a829d106e0ecc0ba81791106488c26c8199025904ee14e81a3034206741d988832446)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x244507413183a607341e186130f4204c40488899027504c645492e4825b11940e981cd120229543b9812d141a02e605580b8825b184c1e181cd14aa1e8445981d112a61e8c0e782610d12345c077c0ef0dde286408580dd194d04762328037039a073c0b3860b0c3a184c1e683bb0f161e0c05b86c31a2e1f3452686d10f0e19a4685841b08ea28ec63a80bd88be010c49e40b78f1601c2050c037039a073c0b381d30c3a0f344ba89811146239c05089830d8646b409d89870ece348c3c185d30d2a02f2050c1cd039e26044ba8167006e182c30e86130776028468b80b7130e1d9c336866f1a4625e44b687830f9a1b443c386691a16117c034841f08ca11d449e8c7481c3098405240b7839a073c0b380370142345c3578d1311460f0c309879f0f42054c4c487cf0d0219fc3348db11a1502860e781cd006e059c05080b7130d02f64b780ab12f602e60488c74816f184c1e1879f0cca1e840e781cd114607444a180ef0dde25c44be810b01c2329a050c1cd039e26044ba8167006e1e2c3b38d2300e3199402bc6d90f0d00de30c83c903a607340e181cf0786184c0e880b7006e01c40a0813f1286239c05089830fae0a7425a80b900ae19f405e899902ea0e243cf87b5130e223c449888b0b4e0d8443f8b6b10661e6427b854b0dba18dc3af8984817b015c33e80b9039e00dc038814103a6073409f88e70142260c25a87d71146070c1e18613026202f4434886b10be169c2d1898712fa1e7c3d087730ddd02f601b8071028204fc09880570172073c0e981cd11ce02844c184b5053a1f5c0e88943016e18641e481c30786184c1e68637017a1c4c3dc879f130e169c1b0866f106a215c42f814f10fe46543cc86dd0ebe2614192863b06060ecc4b589710706077c4b9830f046502f631b8131039e074c0e688e7096a0a743eb88a303a2250c30c860b07920f0c30983bb0f921d743328985064a02f408e85a70b46261c096897c823b04c40e781d3039a239c25a829d0fae070c42c87e5003602ea05ec1cf03a6073447381d11286070c30e8613025e1ff491987e510ae02f42d2805108c625e202bc0b9039e00dc038814103a6073409f88e70142260c25a829d0fae228c0e88943016e18641e483c30c3a184c02b87a1130e169c1b0811d13321e0c1c48db70cda19fc357897912f636ac09e85410a92152c4bf8977130a1d6c326872508b2109c316413d839a07440e789430c32070c419883711160c5c19287b312e6261438992ee823b073c01b80710282073409f861307861e844c385a70172074c47380a1130612d414e87d70c16070c30e83bb0f9a1f2c09886d10f0e216433487e50cda25e408e845e8263073c0e688a303a2250c2a0854b12fe0eac4c240578172073c01b80710282074c0e6813f11ce02844c184b5053a1f5c45181d1128602dc0e186dd00ae261c2d383610f32221c42f85450a82152c4be897f130a1bf41d5897113320c7418f40578172073c01b80710282074c0e6813f11ce02844c184b5053a1f5c45181d11286070c1e186130f3e1b2c02b86f70e061c044c2897d0c5a0c942a585a30ee6217c4cc8389067a0eca02bc61307861e7c05c81cf006e01c40a081d3039a04fc47380a113060a743eb81d1128602dc0e1861d079a0eec4b8835b063a04c44cc87cf071219a41d991fd1106225c3da868112de0a2404284d900a2117c12d897900ae053a098c1cf039a25c430983c30f3e1b2c0e988e7096a228c0e889430c16070c1dd87cd0ee61c4c31686ef0de625f408589850b4603840a486af197d02e601b80710282073c0e6813f1146182c1e18613077617242e685710ade172c4bf899912f602e43e687cb0e621cb40d386690c5a1e1c3d08701058902e60e7803700e204fc0a081cd11460f0c30980b906c20d6c4c389710f4203be38081fe817301c401b8141027e07340e785cd1332172c4bd86a112de0e1433e81d11286228c2e4897f0756261419281d311ce02844c184b5053a02dc0e191710c7225dc1f782110576360c10380251ac9028601b8071027e05040e681cf0c3a0f3436180a10b9a172c4cc869512f5028601b8071028204fc05c80a1039a073c451861d079a1b0c8d6813b130e0d842d387d303a6074405b81c310be1804443881b10021e640778131130a217402041318dba07340e881cf1286186430983250dbe04c40d4897c81df1b7405c81cd039e228c30e83cd0d8646b409d89870c6e074c47381d112860f241e181730a3e26144b583250dc20a6427a89710262075406d82f6817307340e881cf128615242a5897702e62612050c071039a00dc0a0813f039e228c30e83cd0d8646b409d898706c21f4c33e81d311ce07444a180b7038617cc25484b312f625dc0bc869902e626644b7898507120a44192918e80e300dc05b81d3039a070c0e783c30c3a184c1e683af00e222ac4ba88fd034602843c88325017217cc25a84a9145e289c36181790d320a4c33e8999140a03bc1c9829106da463a05cc037075e02843c8854b064a068c0e681cf00e225d42d481d311fa02dc0e1861d079a02e44cc85cd10be180444a813d0d8619f43da83ad036104f601b83af01421e442a581c3039a073c03889750b52068c05c89990b9a084a05cc1a3006e0ebc05087910a9607340e7807112ea16a40e1813d0c02) (ReplayFast.packedGroup 6 0x4f605b81cd039e059c01b84211a1504ee0588037039a073c0b381d30786187430983cd02ea1f3c49c86c31a2e19a409d8934816f02dc11d413b83d2342a05bc0570b9e1d8405980e307860f3412b8051016200dc09e80b70b520d7c0be857f10a2200a05bc3870b9e1d8409d80b70b4e19ea09ec61d0c26106422c413b83a6073c1e1861306c20d6c47b88eb05ce1e82098c67d025b04b40ba412b80ae0e1c3b080e300a200dc2d4835f02fa200c41283488167038c02880b1006e07340e7816700ae186430581d303a201fc46f8907121a23a421f83870b9e02cc2d4835f02fa1d84401921310a206bc0d6857f0afa04f408b84c91a2e242c0ba87b90a65038e0588037039a073c0b381d30786187430983cd1882096c12480e308be193c48440e3839a073c0b3803701620f341e1825b188209240e98907121a02cc3b088e906be16a402b85cf070e106405bc57f10aa20ac1a440b383a60f0c309879f1a461d9c48840b1806e07340e7816700ae02c42228d0b0166012c05b40b3887e074c0e783c30c260f341dd843b086e19a4333879f1a4618244b081d3039e0f0c1e68c4104b6015412488f913261d8c4cb40b1839a073c0b3803700ae074c058823f048a092467b8c41002e04c403c40b1806e07340e7816700ae187430980b10166342c22f80e3029231d2059c1cd039e059c01b8057016e02cc11c40b7810e31d2059c04b03a6073407040b1806e07340e7816700ae30a40e183c3079a074409d8c4104b626444ab8acf157616a42e7838706be02dc68581410ec20ef42bf8c7510aa214c05880b3101647f441a812b02f505061e186130f3e348c3b38ad4816f107c05b82388277074c0e783c3079a01fc12b89590263010c0238c7501c6342a05cc1d30786184c3b087670f3e24a2050c1d303a200e2048c62f0e9e196a038c62f0e9e1972036c5750841015e01b81cd039e059c0508091017201b402b807107ae05043b9861307861e840e981cf027604c411f8245049233dc6208047002e01e2098c6190f720f243ae83d722da344c0e981cd07860f3412b88fb13fe18e44fa8131188201541ef41418c260f0c3d08d170d5e054c6894071839a073c0b38037017201b402b8d0b00e219f4096c7b9015e347a038c7730c260f0c3d081d3039e18740778071047e09141248cf7188245b4421807e81df111468540719a2e050468540578142015c1af806d017202440e681cf02ce00dc30583bb00e2345c3e686d10f0e19a468580ef025a19b40a0c13d18ea05040a4c043248224f20a0c1cd0786187430983cd08be096c4fb413d88ea107a096c60b03a607341e1861d079a29444818a010b52096c0288547010a11d424e8a4481df0d7c0e981cd079a0eec3378235049229444818a0f0b52151c042828880e301c405c4057817203bc3328057025a02e4077866500da1ee40e681d311fa22ac04880a1006e073c0b38619079204ec689875d146218e4511813103363102098c6190c3a011c21e8485082d04b60e681cf02ce00dc6858445144a047630e861308b103be05081cd145a16a40e988fd115601b405c8091039e059c01b860b0c3a184c1dd8d170f9a1abc68980bd0cd21dcc6858a3306da19b4512841f08be11d40288546817b1b441e18613034101b605c8091006e07340e781670786184c0ba87cf0cd202f40368a34817b07340e78167006e024405c81751a2e1abc68983c30c261f3c33480a103a60f341dd835f017a16a4036890501de0a24042854700a2014c12d8a0281df07341e183cd142209a411a8cff14064c8c12b406d9a2e01b468540bd9a2e342c0e6806d14a502e601b81cd039e059c30583bb1a4602e405e87cb01de1d9c3b28a5281df2d8c51640bd839a073c0b380371a4602e43c68d1b012219bc30583c3079a0eec077811d145a22ac4f98a050ec602f451a411d8c1607341e183cd07761d9c3b288b113f6282c52980bd8f921a7405e40ef839a073c0b380371a4602e43c68d1b012219bc30581d307860f341dd811d0ece1d9445888ff13f6294c05b87c901de290208ec1cd039e059c01b8d2301721e3468d80910cde182c0e983c3079a0eec51688ab11fa27cc3b180b7146a289c3e480ef8d3602f6364862d0c66095a05cc1cd039e059c01b8d230c260f0c3cf8091014230a45288a330b521da41af8a5b01720d0c0e681d312060a740e183b3101205f402980550cf502e60e881cd12aa22d418b8325143e175452c40b784c2074c0e684650171024601b81cd039e059c0e983c30c3a184c1e680910f3e348c05b86c3017a294451989030ed2296c2e98695025a02e450740bd879a18740e68613078602443cf8037039e059c69180b7235a1b0c30583bb0f1a346c0778a2d11561d8c05e8a3481df182c0e683bb0ece1d944588a53017b1f243479218816f28bc526876714a9024605e8091014200dc0e681cf02ce0f0c30981d1023a199405b812d12a622cc52a80ef0f4104b60e6861d079a46b434a88ad0276291208ec0bd012200dc0e681cf02ce1a1c68b40bd812200dc0e681cf02ce0f0c30987cf0cd249ac6854091814200dc0e681cf02ce0f0c30e8613079a0eec232811d012205d43e786c31a2e19a45268a570d0a342c506841b051202f451d409188ca074c0e6861d079a04b436191ad0ba602ac63a81311206)) (q (ReplayFast.packedGroup 6 0x39e473283010e46015c3d1833f1cf5147e023862523c1142e1ae84f7804a0e1a1d6c51f06bb011c3128ebf09d613e41ae8eb8872b0eb41ca853b09ee142a29dc0ef0a1b143475e44a98952142a27bd14f029113669248ec4883703641634395875a0e5427b8541008e18841f1843f07c202f421c83f90b02162423d841b192e14ea20dc4f70a82011c31083e3087e10e423d80bd0b1216042b081b10c460e34169841b193e39ec03080d909fe13622a0c541004a3b322a1c34721e11506023862107c610fc05e85610362009420d8ed089ef13dc75f453b80c2148c1fa45398fc21cda27bc0470c420f8c21f80bd03621584761841b97b60cec0a44395808e0eb43108ea518f2106c1f1843f017a10e42c0858908f6018429183948837009475343ad875a106c27b83d3095114360108e8a8953009425e441b88360c94743447985a60e3220dc021075b142c1928eb8875716d42de843a81df0c641d5850d075a0eac31180ef0632143420d851f06ce139427c802108f2137c29485231cca0054254810e8a3f0eb4287c4eb0705106e27286231d9a13ac27c8ec7083639b2286c36709ca188c75f8eb509d613e475c8e6b002a034c90b810f0a52148c254c18b00c24bb431a43ab89520eaa285d2491d6d13de9248ed289eb492474244e980423a3a25ec3871d6912a618c8621008e12a425e8485087a10e43d4836789ca325c27c836689b3148c26f44bd808e189476684eb09f23b1c8f08e6c89530c6425444ad890a4722254c4a90c42011c1f1843f087212141c344a98c42011c63f83651d6912262a9844e88f3034c732444f802a0432215c40109c1106e00a80d3242e043427085530803177429b43ed8c4a256a1e9d20b07290f3e3d4843c85fb163c0d882fd08790ece2da806087630fe41f0438f9d4a008473f40ef863203bc1d583b1075e139431184f9071e188c1c380211d0e14ac90b8e64871f3ad475c838f1cd50ec627583af9d7e0eb60108e8c875749241c9439599ca0f821c9ceb700423a121c8c50f0c1a14321c7c52b242d0e361f186ed0ce607721c4c0251d7d0e162ba911a86cf07440e7810b18d50d768f08e6a864b011c1904319804a06a2181c0470c461884192843a8533115c03041a980463a02077c30305320094311804706ce0b1c8ce830d070a06a41ae8359078203bc141845706320e1e0108e828633011c3108318870b188c3dc833f0707008474341a9861a011c1b3862106d606a47638485229a10e21b5c359229a03ba18cc485063210f435587c30b350d9e31080d9191a3b1c1b2c48506c30fcc8e4843906bf162c21e435d89ca06a477184f916be39c21a4c0d101b20d1673884f91dc50cfe023833e81df0f041b88373008e1894310843901de01fa19fc58f03620c9622b856286070a64192833f00420c0c741433f808e18948878304864b009414c43218c420c5a18fc0231cfd0c7698d843c860b13ac2768e7685333a041828eb905320c6624289a28353011c31186210b2206a44e984e3091214fc29281c4862f134415ec3e30ac20af2182cebf09d63a040118eb50607121451e42bd887e10ea15cc4f905a60f8c21f80e723a60a6e0b7823f01010a660118eb4852b0e5c43e41c5808a0712149c63308010a2e194887084e319948c04105801e041212fc5b311b9091e31989cc84671b6c1a742138cca24fa108c003057907fe025892a83bf0cac09b41c1853e0a6a0d8c66907a506be36883ec835b1b6c68841a987b2218a071c39d01c5069e1d089ea8347155c4f441a1809624ea0cfc3a90381066e21987f282f315441b5417581b210aa0b9c3390571054e1ce87d8829f1b6c88941498db64ba20a0c335026d04f69248ea8827716fc3cf41318b42180c2cf412d8d9e1c32095c29f050503be25e895b0199038e3bd85e10f95037e36b862c817b011c21d40b98046341205bcc750036332a059c6d30a56138a058c48d1329015e3d28722806f07340e7816703a60f0c30980370162038c059823f048a01fc67b80bd0c3a073c07181d3016608fc0e68167006e091467b801700f2011c68580430c1602dc06f81cf0166038c0e98037048e0144058805703a224b448d88f111c2173c1c385a9017102de0e681cf02ce00dc07180b3047e074c1228cf7002e01e40218c75008e342c23a812d1a2d02ce07181cd039e059c01b83c3079a02cc12b80b7087e256402380ee81bf04c424e40b982fa200c9098113035902de0588037039a073c0b381d3016e246449280b911de04ac69140b787860f340598257016200dc0e681cf02ce074c30980b7017b1e7c69180bd01be04ec3b38763124104ee48f87691281037e0888037039a073c0b38d230c260f0c3cf860b07761f2c3e486d501bd044630e861307ae116206fc0b1006e07340e781670c32074c30981d10276346c3c688f711ca10bc0888ca70a16037c498413b8c3a184c319862d0cce116205ec037039a073c0b38d230c260f0c3cf80b103a6227448e89370eca1e3449c8d1b0d9e18cc17383cf0baa1c2205bc0b301c601a41e183cd04ae02dc09d813d0162074c44e81cd039e059c01b860b077619a421e8179126a050468b87cd0d5e02f468941418cd202c40e9889d006e07340e7816707920f0c30983cd07761ee42428d1f1a0a08448b689330f42145c3c386d709d1) (q (ReplayFast.packedGroup 6 0x3441c68007064213b47a191a7048a098413481d925063cba1c6c0d1000e0e347a044d98ae2136425e44f5800e13d2120c2410cf11366317854909b2008c0038621087210fc068892f1dfd1526068862f091a1194281854900463bfc1ff91a7238e0984104820b04063bda2a4c0d10a9115c62b885a28b4f13ac2768f448b47034400385031e8a13ac19045718a060344003832109d6008c781454980463c0225ec0d9097a40dc2a0c0d9260112f625e85408a8b10942c383c48a83034478f850389da0cfa27ac0bf222e13dc05344bd897a18bc27a44f7874a06f227ac0d109ea13b40118ef489eb008c2fc8f8489b313b418e44bd897a40f40688f1f09de001c031431d800e188418e44bd8046034451c80071f12018c77a44a98fd64be2244c4ef08e10c6606c857d0632034424480231cda4a64762448989ea13b47324455861e49d2227c3ff03b224bc338864488270c1c103431981b215f40688007063239b41c6c4ed06410c660688319067f001c190431989da06460118e6483170c6425e4077832201dc2dd80bc827b04dc2ae803c81df180c3068530810301e403e85c5032100ae0778081071a00ac09e40838bbe406a015c02b0c6a036428f862305c205e41b5402b8c6a233406c862505ee00540068047010600ac185830f0566062a041c3cd0c2618740e781d3010621920c5c625002a00340238b3f119a188c310802f043e455410185a70fd6079c15192f900fe062c081883909c100ae102814f043e1684015413d859a1d1409e4179a59e0894101820502f2168a09ec33f027a31e431a8621008e15c21c6c38d01dd0fb60678e72871b209c1c74299808e0a64030847b08710d9e25b845886bb10f421c85dd0b6e166a192c483053105560018411007d020e1bb8256810303bc0408083008e0114166874506cd020e1ae80d90c4a452c31a835d01b2188c0aa84e509be13842ee80830a6e154c1924083861e053c1b780828713073c0e98078868b2334017415582aa0d1426c43679d5217442ea82ef066e3ac21a2c54102ab0d7406c82cd0c42011c0aa8ecd190a0d120aac36702aa151a1b3c04706ba036416686211d5e31e417e84f686bb15142a482cd06ba0e34753435d863e0556166838c8107233417b408182aa036404084e506ba0c64762862301050d7606c8625008e0d748a5845486bb03641c484f9004a011c312914b1cd50d1617e87931da10556040835d02aa009475c415589d60e22040c4a901de011c1f683010006011c166862103ba0f8c11f843f017a46fc04040ef81de05541b384e50c460d1424480d3242e138422785030aa6177403084130c6912261a28635091215122b8c365072915161ae854709d615c21aececd09d63b1a1a2c34506ba055a22acecd09f239b2209c00f044a0324209803c8803185429b4349874e1cd214cc45505310d160ab83050c6a13943118349058e05d414b8401064b153c9794157860a0d120aac0ef064a055c2a281550c6916861cb85a08a3f188c28f45f1881e0fd22a2c157064a0d74077451f8a4620ec26f4157864a055c28f85448bb3008c74445d59d4e3aa475685d3888a4b8a2e8ce931d523acc2e7c4450ff10fee21e89d307f5055e0778157064916861cc82068b3f180c30285108a4b183c30a85108377178c0dd436b89be173c271415786d618d431180d902920b1c18383ad0b3e05d42e883970b6a185430c85550aae055a1b5c4010aa2153c29286190c2a183431a862301b2052416383070b3e0e5c0abc36b08b216841e0821f0cc61af48cb82b100fe055c0c845a1872e03640178295069a16821b5c58f0b220daa200c623075a10042cf450381a60054281818b021d17360e885cc82ab00540aa80d30c460b1c0bc82250406168c96745cd839e041a2d1c3ef0b4617320aac0d30c46485c8e489e709c6140c41d85df02aa01840e881068b9b0fbc33184bb0d321b0a1aec635259e172c2e885cd0002188c06c82c7060e04dc1f7835c8ba305d411985cf8b6a14422e6c0d907d9172e291840d07e916a61b8807e8b4f07e422c8615097e130469345a3854a198a2d0c59d0c0a1774995459f81b208cc6d784e089ef1e4c75943ad81b213da192c0ef064a0eb41e9859f091218d22cfcee308f239c2244c62301a2142c20883f507e61794299854d0911162e7d18662864b0c942becec70ae3008c7434325864a136419285408a933b342a3c0231d19151626c8541804613d229dc43f263602f21d6c6251d560eb4754853b167e11c4749453b875a3aa475592991cd1142e06884f7861e0b1a1d6c3251d550e569648411259e089423d8203040a3e8c0bc866286bb089401f4301863e3a9a031c621057a018a077c0ef072a0c041ae83af0a160eb427c836709ca188c0ba85290a46143c00a80d309c2043c2b0818b00c2008427b8e848a1f0084732450b875a13e41b384e50c463adc735801501a6485c270810f0a52148c2b0818b00c213de211846508160fca1d6c4f909ca13dc3118ebd1d6e39ac75a80d308da43ac270435d860213941ae8ebf1dc63b641828a711d3e15dc6278423004a144c23291c91d990d76275850f1d710cfe75784eb1d550c061ae83ad0a16147c27286230a763bb40ba85130a563bbc74683010e46015c3d1833f1de114ee272862309f239d40ba85130a56) (ReplayFast.packedGroup 6 0x914229932d00ba429c0bb81dd004209b41328809863620c2401c01b1ccd1f9e3f488010c42001c2758cc30fce3d42400c621000e1b74317806b19761f9e00d83cf0fcd1fa603187e90fe613ac06880630c420c5c79e47fd8056370a3facde100360ae23f9c0d11e891fa603186dd01a21fa23f8c44507b90b561fb849304fe194493f82d5006a0fca3f5cee920011fa67a2862f1e811f9e73b862f1ce51f8627583d28be300848324325887a0c9421d45278a4e17c2363c6310c42001c24283650f9e0fcc1dd83cd03421b1c14186a68fb3006c75247d7803a39da3e8c1a1079d1f3e003843306c91f0e27693090a891ede65683cf003639a23dac021204d19d600d8ea88c87471c98484e50d5e471c32181db07b61cf416687b50ce917be2f781bc8f6b1e2c38547b38006001c24283650872184c30e8a3f08c51c967ed80cf1e4118266f18457040511e639b83a30c110f761228240879f204424383ce80c7008c23c863103aa018c06c87b30d821c947dc8fad088a13e41ff83dc8f671ecc03184790c66008c06880d525320c0a3d9c06308f218cc01186311f5e19347d943039df60c0c3b18ef28e4f03647c146c181b21c9a23cc06308f2036406a80231f063e049298f68883b1b0420e82b1055e00f22fec32d0ebd11e601183e50f6611e43da876301b21c9c16984f9225617f437a47b59dd21bf606c86fc88f31ecc03180d901a23eb477d84eb08f11ece3d9844501b21ed4929892f0ded1ed63d980d501a2036437e92991de51ece03180d901a23eb477d8fb309da18bc2fc8fae8f63034406a8f0e8f5b036406a90068f533e0c06b8f688f4710fc07a479b9e9a033c80441bb817e0e320dcc1bb0372067c3c44273903e09ca3cacf210c623d323c8c3e707bd1e3e77f80cf1ee51dee2bb842307d6313a3b9cefb019e3dba3b1c4eb08e11d360118f908e97008c7d6474980423cc23a1c0251f211d060118f6e8e733c4c3178f168e63430431790c48e334034317900880d73d443178f4c80c7036403580630e32008c7c186310cb23ee2394c3ff09411c967c186331f7901ae06c806b00c6008c37a872526861c9e0688efc8e4b0364035806300461bd432c86f68e3301ac03186ff804637da37ec0d51ee11bde7de862f1f711bd606c8df68de717b40de46ed9c9e18bc725457181a215c2370c453049a0172365c7b90f111a8610590a68d3b0924884406381a2018a336c45307bd018e01180630c5e1a6c19f4063804619b434d85f90d3a008c336869b000e018c7e2469d804619b477f864d06051a6e27684eb060519b628186330cda008c77f86050d2f090c22982408cdb1a5c318862f0cd91a5e03580231bba13b42fc8df88d2b13ac3fa466d80d619b40118ddd1bfa11e46f74687873606f233fc4ed0ce70f841f484ce8ce3114c1f1466f855646b2336c4ed09d637a232cc453125d1956277912a8c9b13ac2fc45ff88a6370a2d1c01f1cf915c606a8f1080d70364068864d00d617fc318865507fe168c25085708cab01ac3cd465380463dc2327c0231f31193631985fe8c8b165421e463b848a259a302c0d11de9122e18792ac80d7140c0354317800e0c5a181c0d11e0501ae003862100d610f400f80230bfe0c0c18e80070016308431984251d190c0e003862100d610e421f843d003e008c2ff86330c620c0c18e83ff0c66000c0038e7709163d948e38785041208fc0f691bf00f302fc03c448b8c66009479c8459843249fa181c31d1f8901ae00f80230bfe01ac1ff85ab08ca18cc746848d1f96469c8e382610412080c0128f9880d718142ff800700163084232801f004618cc31884591f8a3a24275848d09163f0c41f84cf09a23f2428b856106063f1c3d187bd0d1a06f40354605803e17fc30283ff0b5611943198e77091a3d948d391c704c2082410180251e71181601185ff0c623bfa2ffc3e50bfb007c15c45f78f1a4cca2f9c24508a911660058458897b18843d744599dfe2cfc7b9431d89d60c7215ed27b0075090612083de82a313b415e89a480ef000c003815100fa01ec1be8076863313b42fc41518006001c05e815100f50ae618c82b901aa034425e84588a93008c7c0454589da0f8222cc4f50c06181c22c83c4897b0ae406a80d1097a18bc2a244bd857203443118a21097915160018007017e151405285ed037a0ed41dc82570101151605f800308ae12dc22c860d0642105c13f8279020a311401e44bd897a18d20a0c141007912f60018007017e029422b84b708b2183419085c504f201e412b83bf026e2d3222bc0bf0006001c96f80f48643180c30784968573035400386210a9212f406880d906420ae406a8fa10006001c24582450042419c05f9275060e0c2c0de80a504020e3609e803885730ae41c64425800e115a15cc321097a0ae406c80d5091a122c06886230c4200940118f930a8a091422a9275057e0c2c3f342b981b20ae431780070c42109421d843f004624bc7dc42b981a2036415c85a28bab0b4c3a24425891602fc21245d180463f02212c0d501b2000c00384250b3616ec03d45a380463bf215cc0d90006001c15c857180463ef22a4c43d08af02fc27a85e3014d0c86190838d800e188421c8457087a035406c838d0b1a13d226cc2a3005d0e36003859b0bc64572190c48d08ca13642b8862f097a)))) (q (q (ReplayFast.packedGroup 6 0x2bc7ac481fa2de3eb23d4c38322f1019e92f80668f470e743e646419e76008478343838c820e0c06c802b0f46086400182b583e60ad410247a381aa3f72320c81f01b2001c320867d06ca199c34581a1003a3232320c81f070603640158003000e1ea43d190811f26006c75c848707e60fe41ef83e1087e139427c8811086e420c31386690c811e8e417802b0006001c24383f307f20f7c1f0843f09ca13e440884370c4e19a401087a31f7a190635791c70c82082439e861f0fc61c1a3d4c82b0f512116249827f101e1942179c2f303e9210e0f981f10c3e081410188cd053e096c1cf896904a121068b79042884b1c3c383833306d10e0e01580d9103e0e0c281813901b61c9c00d8eab090e0fcc1fc83df087e114c1e28e168707036440f813910820e0c2128838870704e400e8383084b001c24383f323920fe41ef83e1087e114c27284f9102210dc33485dd0b3616e412384251c9d0a663348298908320ac39348399d7220c600d8f92905f00741c1482d9f0620ae0109028904b00847d648239f06006c755481f81b200ac8b790431f5a00848398503a162140c402481d80423ec21b2c66706c920662959294902f006c7584815804240ca06fc66901bd0cfe3579167047e19e20e5c80521620a7c0e54303803a39b2015c063060600ac19f873981a23be219fc06300560c0c19f86f781aa3db21cac01d1d2d0cfe031802b060603647d084ed08e20cfc7cf430380561bdc181836181a20354779430380561bdc3608621000e04e40688ca306c23bfc31783030e720d94732801d072a3bda1b0c0d10dee00ac8b78efb000e188406886f70056328c39c8e6506ca0d8478046f78f8603640158621000e337c40b873906ca3a1c40c86f7102a1b7400e83951f2520660158621000e036466f881706ca1ff439c8e8706c31abc1b0846513f1205e015916f0fe1205606c8fb8900700747c8480184de2bda3fec0d91f751fc606c8fac8f9f3ddc0678f028f473dd406b8fba8e63007474546e1803a39fa345c0071aaa0d948404609803a3b622ffc0d11ea900ae01080d90055090622e8bcc805709048b7802a85730344738406b82ee18d2015c24100d60ae4120802b00d6034400d86e10bfe18c43198609072213e439890c11da61a2c861848b043242c435790c7040a10a439f83070eb22fea398c63100d6188400387390f9e323476f8ee106c2119469691a68dc3410c39c8eaa8d1718c4310905904fe4c4a278c6af13b50ae63459072848301ac031906700c601ac015903700ef0864858820504c20ad48e8861a805701ac00d802b22de035406880d903aa018c15c8ffb1e7e442c719402b804201ac06c80d100361b842ff807709f20b4c06a87f100563b4c839912b0f4638fa015c4f905a61b7406c81d50e7244ac0158dd080ef008403580d90dc2006c06a80d100ee3b4c3989073048a49d4248824108a638fa03bc0d101b21ce475c84f1048a49d41858241087e01dc2298dd080ef18840ea87b30e7201dc063828925191b8603580d901aa006c3f880d103aa018c15c8f3f1c6605c406c806b00c6006c0ea82b90dc238ca3f8c0631ff61fc474c47a3892249d4032823f0f451fd611286348fe31ce43d647e989f244aa248c003017e20742488201007a00e420781de892302fc0039117014a12440de4747888e1d1a3f3c62f02ed1ede010924e8f2b124423f80608a5b14b424891c889e33b7c3178ee2880b101427883e08e03006c74a468b8e72006c75c4609a18a1ce477145ff9e961ce473845f18bd2029a22bc44707c50f16001800708ae03d41e280bf0c0601ec052837d037a0ee412b4503847e49ca1bfc48f23910b3e2ca843a80d701ac94c837f0a060b3c03584ed00c642a4850848b0be1140e03584ed059e006c3e18063057210f63388e3087ef114c124878486ff1f0c035431d8e021e02167c50300d503c61bf878080d70344167806b0c6618c40ea831d01e210f400d85ff0c12494c8548f5307ee3d3c26785132392119424591a704d23cc21fbd20b07ed18260358633059e0c7407884eb0c1103c6167806b0c66006c34580f08e731884363c0070fa103c6310800701e11a2e2648621000e13ac0ab8cc3079d03c626784d10a2615841fa843b07f203c2304d2531ea117fe73787631ced10f63ca87631ebd0c162ff830507c50c7631980d51e2e13ac18e86210c663c5c27586311e26001c3638f150d5e13442b0843d08ca121c4fc8e66863b49243d842cf80d618cc3188063064a1fcc275876301a23d0479e90a91e8e006c736831d08ca12347a191a704d2122c797406b859e111403586088c871324060460981a203549338f08868311d4345406b80d61fc4167432581aa034478642cf81a2188400382cf06821edc7904299864a16342c3829886830b3c1a08749059e01ac1a086370c6a006c73782d51e9e0f74321843f08a60824304434180d600841a08621000e32bc00d83cf1cd50d0631080070fa2006c12284551cf2146c1ee843f06372f9c21d42cf80d6018c78f83dd08a61fd2035c0d100d6111406a92671dd21ce20bcc0d51e1101ae068806a82ef05e4964406b8fd2200406a87e7147a05dc3d8806b1e4232c465a824503b2077411d823900420a3c18d82cf068220c20bbc6210f66121c401801b0ffa39d47348c6918da) (ReplayFast.packedGroup 6 0x146c85f47b389da11c47cf469f804a1a7a3d8c57921451d261b0802306491c9628d80568d8f080c3ee803c8d83179c3e2464189f23d722ffc2671dc10d1600583448a5b15dc0f545218aea2692248c57522b228f21f6c84b0a410f7600e8e7086bb007473d433f8aea451a15ac57720f906963e6877e815b13b418b406789da42a201ac0d9006a002c015833f10ae069409c8725056a019c0568245227e08ec1a39086815b02b43fe433f81b20ad48b78035104a41ca160c5e70f95069606c80350dfa0ad401081a4856b4a4403341a581aa3fb201ac7c301b206943db800b00560ad401a80d106ba069431686c70d9e0cfc00e8157062d00d615a803524a60694160435d856a00d492981a500ce00ac09c800b000e0b041ae80d107ba19a4122801b227e39ac79d8487263a2e721eec0210a590b060688748856b00d492981a50d3e0ad443142b981a23bfa15ac067057207543d982b48573199c15ac641048a44fa0d2c02b034a2e640338245058249d2108c57903b30d1c5e241a584221b0401a813900ce00ac001824522de006c93a81d90572199c24391c9034a069c2ff81ff0d2e02fc8b24211806a494c09c80670056000c122927503b219a4108801b04ba034473d885509223d8c34b8dec84bb15e41a38b9d0242051a108c6690cce019c12292750c8221c42bc8347178a0c3c38641d980ce091493a802b0006218c00d81d901a221542488f4d0d2e378a0ecc0d11cdd00d601a825d00420d8201ac03506c2001c8b7801b0f621f44068885e806b15c415a886b06c2019c122916f0f6219a443080350422146c0ec92b900ad00d62b8916f0f620ad44358067000e00d431b83dd07da10fc414403581a245bc3d883610036210c01a885f81aa399a01ac6690ae20ad401580d50069210e06a8f12856b199c33287b105fe2182056c021210100d60038487006a0fcc8e4872b034e0ad40568fa321f51e6e24391c88e4b00ac392478f8216328a392c00b000e0d7217fc575088a0bfa23cc4790e650fb6033824508ca1e3c392801b0f36121c1f6478fa51e469a392c4650ee61e3c24391a704de1c92414d1c9009e10da398c74f0122198415792d88e4b39f40678e6487db0fb474d470d81a23c1234fc0d11ded19060688f008a5b034479b43cf81aa3de213dcf79019e3c1212ec0d101aa3c2a108c0d501a23c620aac01b1f0d00d61038205090e14b413d83f3037a00d40ff406782aa1f0c033417980363e2a033c211079e05e409c815500ce181442180d11e5a09741a38579028d0f3e0aa821100ce05e4243800703420f3c33491c90a2603445ce8f2c82f305e4108c1550f8600ac0aa821100ce190403b800b0006034442b8f3b068e21ec4148f388c83034406a80771e163dac2768a3d090e1c02218c01b1f2d0cfe00d8e6a856b183c30384bf0b3610da033c15504220ad401580030f861904954802b24a603ac2228431088a00ac001924909d64c5c19f80cf1e6a1abc935846500cd0cfe785833f1fdd10c698c924909d64c5c912869f019e10c479d469f88623fda320c7c30056000c95480d11e610d1633291b4856b0d1415a916f0e490d7e364870c868b055492982b5068908460aa84c9005607dc42f8641004208441af869f0016001c436886e8d3f08441af869f10ee1214398469f800e121c0d0836510ee21ba1afc21106be00ac34f487b89d620fa34fc4c90d3e07dc005800710da3f3c7458879868e456a1afc007090e06841f991c906ca144c1af8669173a3f3a43bc4ed1479084610887c306c10846015800b042218b433487c304d22bdc4384211a27e08fc1084875890e0fcc8e483f90a26134c2b092f1086d21c60688f0690db12143338365239218b41dd83cd0c1618640d082830a661cb4355486b81a2035478a48658cd24602386c74f0e190d7e0d0848706be20421aec4850cce0d948e4862d06ba182c30c93488c830084432815510be1f0c3b9844503ee21ac27587cf10da0bfc2ba8f7b019e1902436c44500564894436886f9e02033c7ba486d84d24b54075878e90d7008443281550f8649243b94867803a3a12432c02102aa494c3e1886381a23bea430c0d101aa3c6a414c2e71051217e15a80210c09210e015869f8016215a1c1c4eb215105e60688178868b034479042b58f8605560aa80d907060ad41a2868b805603aa1a2c02b00060d1215ac15501b20e0c0158003209e40a49678411044a069410186990cbd069620882250406197c01e84c71f45055615a80210d8103ae117841101d61a7c0aa40eb845e06940758154856b00ac1c180d90d160ad4421868b01b20e0c3fe8fb9003a2144743485d803a3b4a421c68b01b20e0c7c1867d000635cc7dc42b58e4e3ee415a8f928d1703641c1802b10ba217c421886100420ad434586672101218600390d71b2e0d92421c02110c200ac00180071086420400d88511d712186001802b00420d1215ac00304360ad242fc38301b2217433e802b000600846b983459b2e0d1483f485d81b20e0c82780db0056000c01088552051215e334914890ab1044523469f82e619821a2c69f21620864402820503e60a7c1cf834490a3124c967484f8a26015a426c487259d1fbe991821b0fdd211e991821b04c24c9a421c21b10851ea646681e687070e0c06c87a900ee1ede3db86c09057)) (q (ReplayFast.packedGroup 6 0x73c007807a91ef11d48e648ed839a073c476438989da19c2034c1d3039e0e24034807a91eb090c4b348e78c32074c30e81d111cd23c602681628d1f1a3c32d48ef88921bee124892681431bec21980a091db01240b248e980363222472c475039309bc5bc40a1814207240f0cd4b0046334a0e4c0a1038b00940108cd68143074c0e683c3079a0eec12d80a1008623944af40a1838a23ac0e486fb0142078499288e91925028637d83c3079a096c00b80a091d7182c1e18613077623aa0e2c3c3079a0354476825b0df6186430581d3039a073c30e8017008a1f6403d81c525ce3222476c0d50df6186430581d3039a073c1e1861d079a00746a8825b002e011403d92e7038923a600e8d5c91cb074c0e68493014d07261e183cd11d2072447248eb86b2167401b48e991c20f341dd867d050a074c0e680a502211de63bc8777006d239e01c8225082d239608888e1803a006c669411198e201d60108c7e80d301d403486fb022218640e9861d03a2003401d8039045e00d420b48d9806e186430581cd078618741dd88d891bb00d400648d986b203540e242bd83a6074415e46c78c621b1a461c6d5058d22d61ce835891671b3c98f4217842e0812458c2e70c6604b22a9c553026d22b62f08232915708cc1fd854d0bca14da3cec30f11511d763ce87a10b0616fc1fd46118a6e0daa0d1c6db01b20da41d681a305ce18440ba43698eba0da42ab84de915308141508206914f0874452c2750405228e13b8203055e203a44ec37511331e743f188870f3d1f36352848f0f911ae63e686b90bce08ca44bc3310835154e2a9855909bd03f62ac80fc8a171b5428548958a9a16fc03048938cca4b62448c045008e1672429c34d07a11ec64298ff90f624262429c835215a15ec7fd48358aee15d4802457f906a214c2bf44d9873e1362447c3970621217e1018310898f131c42f42938d9e0b9c149488b854e3ffa081c2b301b208cc1fd810302ce05ac024853e91130de438a48878a02215a16dc30905b60b1a441c00b0c560b1c1648329013d064e083810d0b82064a43fc6cf059103f607e813690fb21f47f38fdd0aea3f6a43ed18d0af615e482148719486127a437c4531c450ad615a90871fda15ec83942b5856a15e42ba8fea856b0ad47fb43fb8db6119a1d5c3ab07f521b625d86991f4521ae16c8309083507be173863303dd1ba63c686e890cb053c52e814890c7218c88f8f3290c713e427690828b8f171c29a46f3814a1bcc054441b8db6106a430c4c70d89217e15880cc85270a4c16448578d9a138242ac39f054a00ba0e0c21b0c6207bc0e0932287f715341fd484b8b6a15342ee8060908f102c23d83f2908b1024994865a8e2f18bc4e245d7845e230a192c2f517c903fe243832480e701cc07f8716849f175c12743618c5e0d820e5c6330395037e1eb80de90530f5c43247f387ae215a17ec66905f914863178520875b1b4c1d642cf809a0b3a192c04d06491fbe00792aa8e03008438047e784d23bb23ecc3d521f91f4602383648f9f211493f87b3855e1fea3d5c4471c791dce23184368edf009c05441ff805207fa260c2130d5613043d54743887e119421a47318fce1cc239cc6310fdd1cc696792c9082208942f286610aa214ca386c3d70cd232aa37bc3d523c91b1e117869f802607ca1b0d2cf08221cc21a2c0210fb10c5e0108ec285734b3c208822500221b1a13dc3d7244105ce02587d082c3145c93740ad8d3e0c5c05682b906c205840b9802b0ee609ec28b8aa9079e13ac43783450f9d1a7e18b816105720d84276929915523ed2302c517079f11b426792cd07b6107a1b0c02b001605cc1388317015a058415c867f0ee6174c43742b9806a02b418b876f02c24a647cf4161806a0c5c05686f706c213b40b9866910522aa41e740ad815a0c5c01a816109da11c43398f9e82c31ecc056c1730cd202b430287f300561a7c18b800302c2211c15c460582e619a4056869f062e4a44302469f862e1c3439c869f09da11c43a147b3862e494c431473982e619a4056869f8d3e1c3618b80350e721fcc3d94161801600ac0b9866923020c5c0b0870c8fe700d418b87f30e711a7e18b869e82c30ffc00381608c8b145c9304161925e0584016431780460c5a167c669059d0c963348644862f00d418b884b10aa4a64192485581aa3fe2425c317006a0c943f9c1730cd202b218bc02302e60c5c33487f3006a00ac001802124a640d495490648fe705cc18b8669006a0084929929120c90c5e0118173006a00ac005831709da13ac8da87f2862f002c0158173230242a418b4843859a44aa18bc03508e20c5c85048298056002c8c047fd89a215d481a47dd88a638823dbc661055e1b0a3b7cf6d019e3be23a4c01d1da11a6e0108fa68a431b243a78706878b3a9c12ec01b1efd091e33386c282e705cc12380350e91091e12e802302e621c42bc834709a2139434d823b0ede1e2c12382450c0909760b980d1006a3d2412e8ef882e719fc1e280d5006a40140b985211ff105ce01a80d5078a3db427680d1000e134426780ad00361584289851b0c4e199c74b83e307c2400c21f83f908a610dc703847902e604121e2c67f006a1edc27680d501a213442bc8fab07c6006c229843f1da238f4010907109160f123dbc4ed006a134426785791f56) (q (ReplayFast.packedGroup 6 0x64e16582c70b420dbc0174037806e0a4a0bfc0370f5105a601b84d882c700dc44a4159806e2152094c0370755049601b884a824300dc438411d806e1ce208dc0370395045e01b8794822700dc14c4111806e0bf2085c0370fa1042601b836481f300dc12840f3806e0a52074c0371079038601b84a481bb00dc0f340b9806e075a05bc037032d02c601b817e814300dc0b4408b806e0562043c03701f1018601b8060805f00dc0174075806e47242ef89e709be147c1d9405b809602c202ac46d173d00de02a80370c3a184c043846280ab047401b40538db61414174870e806f014c00d803700aa0b3c029805b18ea068405c405b80b6014401b8055059e014c0e981cd0386073c1e683bb03a201d400080070096309404580a101ba042405b8c6b050605c4479894912fa27244cf8129033a113422882911025037630c83c30c260744284850705d2064a05bc0530c32182c0e681cf03a204246358171129225f408a8117135e275c18785328143073c0e884e512260424635408b8cd2182c0e9861d03a2163c2d884350222022c24f83ef0075022e2c78485066e22aa03ac053006e01540d88075191a06840e2407580aa00dc334843b0ac210e402983cd077601d40d084850512008463f8207061e07ac64d407580a601d428d85191afe014c0e681d103c2049408d8121061e253203ac055006e19a418d405b80aa016c029810b186e0684045405b81ba015603a81d3039e028403f80530042074462a8d51086634c412180550226016a03ac1d3039e028403f8053004201d40708c4c80eb074c03a81cd016e4a4c05340e1888e092407440b78002074c0e8803b22de239a03ac0530036008463f8433252231e2034c04b0fed016e07088de80ab074c0e681cf13ee25b402a88fa806f00dc0e981cd00d2016c475810b00ea322402480b680eb23ac050844701d2035403a88ed0ac244ba03ac24300a631e4219807481d3014c0e681d108d103860e781d1128a01544ab405b80a6006c03480e101e6016c0b1848501d1058e1e683bb051201441e183cd02c5016e02883c3079a0eec085805b0cce0a240b1c25b0492114c551405b8c16184c21c8435009a016c2cd40f381c201a4028860b07860f341dd80f30216016c0f48359009a10e433387cb1926096c124845315961a1456b405b80a60f0c1dd805b06b20524166802118fe10cc3588c7881e703cc0298485003603a607080e900a503ce13080e100d2182c1dd87cb01e609bc1348c9f18fe081c1878c9b0f4a10cc02881d3039e0f0c1e6825518f223e41218ad681e7042c64940e1806e074c0e6804b016f038411e406980a6042c0348c370116074c0e681a111d6315406a804911da48e405340698c16184c46c8891120900de029860b0c260cec01b81e901b201a444880b7120603cc19d803703d2036405b805b1206158489788e900a502de19d803700d2182c309859d0096014c05b8347032901a619d81e9039a073c06c81630c16184c01b859d00a601a4011801b1a0a068463a4069867607a40e681cf01b2058c3058613006e16740298347003601a20f4c0370c1607340e786130b36165c06a88f080d3327c0d08068838b008c6b841958036327a085c01b00a503ce00d8c3681d3008c642408b80463142034c0231b05014e0348cdb00a610fc0e981cf014201fc2248c3c80d3021c61e845300a7014c0348cdb01e630f412483c3079a096c33486130f3e199c67383bb0c161f2c678861d048e022c5688ad515ae1d940ca408b81e603a2029c0f300d2336c30e8613038a31c40298ce7003e0af466b8001090a118c21c405b81ae042a029c1c518e209bc0e28c7101e630f402989010116093402d4053879a0f241e183bb00a6469c6714053838a31c400f8cd700d2336c1eb805319d618bc4708b9918161b3439841c581e630f40348cdb03a6073402581a1014a098447f8243047103ce0348cdb010f011c482406983a6073c20c80a10762074c0e6808701e601a493980aa80d301a407981e919a6124c0e241e985a601a620c861d0c26117c673808700d21064050842f0c3a0f343618ad103d21de456b442f8832028404388b919ce014c675806907920f0c30e83cd077632ac67186c5085b1abc56842d381e6074c0e6827f248202aa079c087083202840e981cd0c3a184c638845b01e5021e1248c3c80d31064050805319d607340e788eb256a236461e80d502ca000403492b512c600da034c243199e18cc623405380a630f436e808705a601a402381d3039e02841d8c11d00fd0b4e1e483c3002a2d72029c053010e0b34358842f199d014e1698c71010e1b741e483c305ee075402981a111fd014e65186dd00a218640e981cf0c3a184c66d851108b613e422389231392014c0508acc85a70b4c008842d05a6139400881d303a20ec401d42d3810e1b741e483c305ee10cc470410b839a073c47140dd808e23f2043c6dd0c32073c30981d10216328c3c786dd0c32184c28880dd0b9a31c40e688e1010e0b4c22045cd8f1e0f8c22989068217042c28380d3002217323c7c1cf03a2139427c878e920f30f40218905801e01a2481c1cd039e01240b148e38b2201340b240dd83a6073c0e8891511e6037447148ff888223fa480c44111c10b4e1698a1491ff335c0128cd283c307140f048fd83a6) (ReplayFast.packedGroup 6 0xbc451827704060f243e647bf8f7e4722444c2e1140d040e1fd80d7029e05240b58103111123b6312921a91d7117c8d948e9804237e23eac52b00e91cae27586728b771f4c3ea86e686d3003c466418f831e16ec443432d81b21b6c26f841b0e160cb4395836885f70b3417d82b68e6b1cd416348e787aa46f2471c32f05312386194832f0835219e1dc886691bf1f7c76341b18362080a46ec02b0c460cac19882c691b318cc8f848cd87ae2d82461d12300f522e68ef8049008a372a45ac5050c6922a61878193915200ac3118193119a0b1a34ec4490d390f2e42983cb112b0c1c01748918db20b2c3c382c906f60c9c01743f187f211941f84871a5ae4092118c231005d21a6854904a8fbf006c7d0405f8fbe017a433c2ad0de5218601088668fbf0cd43ef485580363e92425c2612421212612292d089eb092427a483d84c2481a2c5c2010b150e6e1cd80a48f6f066450445f1800e47242f884f68cb71edc32d48338b020182048c44524920f7c27283f901211c26384870f0aae417239ac48f05951a2635e865c8d0b0e840de45c18592038446144b381ae170210ac329042911a636d846883a30db40e843bb8db20eea0d1c21703450836067820c811312cc04445fb802a17ea219c6d70865018e005806285b7034416d435f8c5e0d7a1bfc32906fd173606885cc8aab0dd434444fb8da613ea094c0d702510ce62aa83388aa31d3c364862f0e0e0dec1af44298852080a0d2c6d907760692092c685024903be39d873501de1a142f4855100c1204e1ff81ca8fef114c98747d189761aaa3e5c7b90c2d1ea60128f448f47090c89f44c58a9e13140304775814e12543ba479f849244fa158c2b110c11e760118e3a8f33008c7c54795804237fa0e8c25f0b66074228cc2ef1ff1084e109879520de146484247958a361474833479184ce09bc844478f9fea00847bc43ed87da20ca3bcc4531ba91dd624080608b5b179c3d140dd87320372290c0211f41127e2d6849e839311dc0e440918a42496404843ad8a560fc21cec3ad061e0e723b9c7b9116918362ee85370c1a167216ec2dd05c600ba381c00f0fb1048e2c9871b248a0d5c8ee870326761e0c1d1866502461ae239cc6690b1e10d2123c52b0906091c1fa47318096042227ac4490f0903f619880fc81f713d47c880170d421cc47c7801f24da3a047ca8043017e1b1c11780390fde03ec198855d026d1cc627a8f91088a1ce4350803509ae3dac94a8513189e3e4c29587311f3513d639c8f97002e011c350810b001a3e3c056801f1f263a0406b805b091a162427a4739802e1a8439c8f91008e003405680d91f251ce600b87391f2a49b47c78de708a23a0239cc0eb0ba63e3a39bc02f01f2089c0f64731815e1fe47ce46a187b23e4c1ea8f8f0ce60f647c983d71f221a849298f6a8d430f547c783d71f221a846f884470f22107a350c3d91f2613b477b86a109ca0ba453846cb808602fc37946c587aa23722fdc181233517062c8804d0bf610dc313848308f61384271843b0a9a1704030468d8ed21a3227bc0a709ee02a20b7c05d07c605bc4e746bb8d663c0c2768fbc8d6713ac27c8efc8d431aec7c946898eea1f8a039c37900e50226148808901751a1630386150a61187633484348c33406417280e10795184e1ce841a8c1701342c486070c061dca2f7c5890c0e180c11985e50ee50486241847b0241178e163839d891e053a160c7370e6a0e74160448f86de1684454848e8b9b0b84429420d830208322dac3c721da188414982af0cc116a60258110891f233401742218d9a1dd411041e9891e07a22d1c5c10a0d165e17488da8abf187c12d455b81a200da1aac04306a914be06c8036842b0c4410a802e8a23008c2d14217860e085a285c6152321028e02580a28a130b6c285830f0f3a0b2c14c820689f7000c26cc52b0983138c26f91c913ce177c2da883b00c11296369852b06d5127e3cc884909f5044e0238112893b156c3ad4493808e0442070c39703ea07cc19480e088fb155c0d744698aa615640ef889688bf0ed41e0828288b7114c124867a88a300d43ec42b785660adc97c432580320c92226c7b90cca1302220c03f0072131420b443b82ca14bc0b541298c46164409484e288733ed42958f9e8253188c3108591009a04a427040758c4601d427144338b1e138218ec6230c420acc18e442f846604a41fd43cd81aa0b244d480dc87530ea42f743c9855e0ca401743c38f72199435243bb86a633d43c44289876a0f0414440cd854603321d9c5df09390ec61d387c887570ee43e4437f872e03820e5c8691572072a01bc03711650df63668505242d0d9615786570d650ce62de84bf00c10c6e007804301ea0df403d42fd86e616a2169c55f06721d6a0e5c4b503950af612282491c250a661b78399005d0a5697685cb00c214a41bf42938c424afa12ac249248e09463b3823a848f156c25c80608443135438742139f1e3e6c28b8f9283d311f403041e7897e0fca0f0c52900c1075e3508dfe83a728e482984f91e45074660f817a839f008478141cd888a38520e5c29d0175018e031862c838b178c2f4823283871abc34441b1843a088401741a18da21994365408389be020c27140eb87aa003c99b8631045e03ac5b4819d882200f20cbc66902e5065625c84c30425))))) (q (q (q (ReplayFast.packedGroup 6 0x23ae9368fe891c3111444b48db804a400a458c025115300847b6489787c61084272856107f5045e08b83f490a700943f547ad803a3a823c7cee91fe51d063c7873185de01d226cd16f00e9046e0108f6880eb01d408d900d09b23fe434a8f6e89b31f8403a411b90a6046c26c42a3a3120a8a38cc8a922d51b7636a830f0e69196e367887f058e1c2419d878b0ed90676101820504c20be45bc928700ad03ae16e887e8133004c11792cf01d64c340ce8099098d1556009803683df086c173852f03de052400b92292645038600c82e501c102e6185889480eb01d43a08ff880eb401c26c8853017201d428140b990a6136405c90070a56403c289900901b203a417c811b0aa9178e62e802e8237085c08d4117822e0fca26cc4d910a515565d6900c89b34a447ed40b9a00e1eb43988feb01721b740bb40e98db6178a05cc6db09b2403c26285290a26172c31b83d9201a1c6438b80e905f202e437692ed0aa902e68058057202202e4390873d108a196a447c52b098921962cf901a81c3106c07081488cc3106c0a4839706220ca419592bc85a74af4169866090a71cc47f548338da613623edc62f17311f560118f688f67160c4434557a4f649e20a0c7b9035e155c2fe403b828200ea10fc02f043e0c423d7c0c7043a00e23cec2431ba91dce0da80a6822f148c08b47718bd61f1225dc4bb0d491ce60108f708e6300847b7433986720fca396c40b00c117f639985fd0e75166e3cd84870096135421b454f872e0d6209dc375027513de13782691d6d100e0268591080610da262c6db01b2130225fcfb51f5e1cfc7d944798b6e16f426e42478da6091c23c4417897e105a25ed0bb0f1a42da259c6af1c6912b612482451c2d12161539264886b005c4664403890e12ca1d8c04b09ee13141f943aba5ee16b420142ab82120aaa0efc1df112e04da155c52b0b59096e39f8baa84630d1c2bc877082a700747ce404f821212140a984ad0cce013c21a4153890a1e72085c01b1f050426242810907e60fe433387388213054c0858109009a0ec425685dd0b36183c24283f3008e0aac333854f04621cb412d8631097a0eac3fd472d8cae1eca12dc1f10c3e096a118c54f02a6042c084804d076212b42ee859b0c1e12141f980470556199c39883d7046218b439686ab0f5e195c08e88eb03e108c61f983f90c6212f415d92ad0cda08c22a7c153021604241d884ad090a011c33386a70d46098415d92ad265a08c20a9c109009a042c0a983b1095a17742cd860f090a199c1eb85c7259e18d43d7872d0c5914ce17b82c6832b0b2c1b782c682a714cc1d881090216013425685dd0b36183c0ca84850cce1ebc15d86cf11b60b2c171877302a514ce1d884ad0bba12141f9854f0cce0f5c90c85328f3b10fc93e43b1890a199c8e483f30a460fe41d885870e734bc421a44c38492259a1d8c6070216121433384c30d4e1a8c8e4852b0761161e2c488328217042c0cac0070211042e242810b0cce0fcc21a85870b1a12b42a780610e720654299417f8faa3842095c17f0255042e24292cf02160fcc256854f097e1e7421987db089a14ca3cec3f3097e16f423142ab8002042212dd1b304b60aac353431b817e0c6a3bed18506bd1d5636782e7116222cc164870f86be1d5444746ed8c5e1b3c0749155060e0c2c01782dd05920dd4387464585d221fa2d9c1c70b661df22d1c0c11eb1162e06c85a8863b188436c831d029d10ae31086d906a6053c0a483a3063b0c744404237803a3742118cdf7004238920e6c8e10461064e10a81ec812f00746e7403f807e080c10e8193061606c4903810d0056188c31a82dd10fe214c503833b177237bc70f8e03012e23f4310817311f5025e0e687f91c2900fe01f802b0c460b2419d8b5280d70cec11b403f821a064c18582cd007e01ac16e8275012d0a263d281c2807f064c18582cd021a00fc16e82750e8a372400f8e12807f0b34086803f04fe025e04b87451bdd025e3a288fa807f1894015803f021a18d431b91e503260c1c17b837b0c420acc18782f90c460a2497c80970b461bb46fe8e610a362192099c4451be9025e015862523ca064c100830f060e188c2a98097008203142c590ed25de03362ab8174812f1894015800d23ca064c1878623082a00a41b58537038a1794053403f83260804086830f060e0c2c0158623007e03f404b813305d20b84017827500d6033421584de819b064c18780cd0b47168c6f98dff0c8a37da2d1c79d00460e0c71940cd9bae007c71c40978002077c09e8615012e0332086c193060e00ac31185a321620864009810d11fe0b9416f8169027923fe30d9229059123f60118e1291f7006c6e448f9804237da432ce6300ae397203ac02b00e90c9e16482cb10ca0c9c1da82f691e700846f9483b90763882478c0251c7123b60108dfc91230044476483b804637c23eac01d1b91168e0158625122d04368588219007d041e08681071076168a3c1c02b0fa91d7629485558a020182257c02b0c46138431782c90aaa0cb2151c2dd079500fe000803f0072025c15184ae8d7300740128dcc8d1f188434745958db20b2c3c387830cca20821a6c0d9076a0f041a688910f06199435c42cf81b21d741bd885280e7000c0008357248a0b3c2ca807302d51f3628b8b9c8f7f0aec3df43c98c42) (ReplayFast.packedGroup 6 0xefc46e8359041a0a2a1bdd131054707cc44581f4843b18d48cf40cb898a14a429180d905461ecc10e80610816032c02042b7860e0c2c1e5802f06f60ada1d9c2e5035a186c1b8835886fb2eb477680571de10dd615187b30a0907a606c88330db61cd4262852320ba0c1c18587bf03d20f0417187fb02920dd4384870b0c42140425741e99066226401783c90e0e228c28081e884ef41642f141af805e09dc0d84141860e0c2c82c80f3005e0b7c16440e3828214ac0ba80d901661b6c1ea83b309fe17f43bb80e322d6406431a41418a5605d406c83d50cca2dec0d7814122da22d217dc2c905f60b2a16dc1750db60b6c1be84ff0ebe14e42fe422385160c4210dc2ef1d6107063c1850282b318c41ea821b0b9635e4101811d09f61b6c0f782170c5a088c422865d03820b7c0ac41e181b21b6c3aa850109fa130497681e0881b1b4c1ea8d0309f614ac31880d901c200dc25283b30ea6103434787328b67005c01b40998d160f540098099001912be0f486a286db0db42d94247809e091a029c4af00a5087e194821e8d230a8443345c18daa17020b1c60302c5088e11187568caf013c1d543cba3120f2a284c0d10a1111a606c84688247035409140ed81b203b2084c4c90211192e00787ae8c930f6488e44d587b22362092c4d50249147e015851e8b2f03442cb464581a2191226cc2a111c50b6e36a82da8403148c26c40e981b203a42e58833098a1b6c3768223040116e62bd81d887df3acc00d8f8c852711945cf41638b72058c1fd420184020fbc149869925e90a4e1f782030526192c3488b9885270a4c352420187e60804324865717321a4c1014201901e1a8c10086210cb92476752891b80363df2111c75b25de088a489c0d71225246691b8f94922716144434251888a094488d49119152244c488883d1232024402481fb00421c0c37b8def0e823bd248cd2891225236e36c88da922b00847c0491383f647e2488c0ad03f6009401a9036921f009484c490d8e063932485cf4f0e72390a2fdc5fb07191e1e94480908eff18d499246f9804a008406c8fa08b7f00847d945ad80421fc226cc5290df102de42892cf082202da23fc011009206042b440b788fe1b5c08b852b016e160c44385bf0b5a136414945ad8efe16b43c349098d7a0f0a481c517189d030e061803891fb00847da488d80423bea251c51b111911f6251816c81e3199436887b901e20682110c04511d5048e67e859302460d5c167859481db03b41be84af0c8a0ba411041418a5605020d7d3250dae14ac0d786d70a56129423e84de876714ac05984a509be18541d98d3a8fa319943dc87d10785239e0108f9e863b0c740a447a18bca239a0d0c7b90da219940d087818f0216e43d048eb87aa256a46dc881059122c627684eb1ea122a60fd802525ad042636b866907ae04246558b99055700ac1554897804a1482449c4930056037a436c0cf02bd214e1eb804b23c901ce02680d500e51c063808e7c881f033c37b407387ae01cc00640b1881e02c2425cea7009e3ab241ec0250dde07ec334817325ad1bbe0fd86e180421b82226c4eb1eb901a6034848d0899179e06891e48ac7179c2b144c7807a131c33145b1802a2332155c4330b621b5c2c78669016614a415543ab81be00ac2d885290b1e02cc219866907ae069437782ce85570eac2df878705561dfa41ac01d0fc719c46e64387803a0e1a3a0c4ed08ad16d6121823b03ba0cec16683d080a7036402980ed0c8a0dd43f145198eb64bbc19982c689b316d444943eb90961b2a08dc0432295024608d83eb0122132e05686dc87d7046c26c80750996146481180750aea108c1f591f28a33241442944cb812201d4177926d203a174c265427584ea356a265d01f044a49fc3a043cf88da0f3c33984cb0845136608d807509b2146441a911a8a33146480147db88ea126a0bbc225240e05dc20892cf0c5e21b432f47318aea07aa08dc11b0e6201d208dc091073a01d408d8731a2de194a08dc11b09b21f6a08dc11b00ea1cc480e844522de24bc801450583d2228a257c2e90a0a12ba08dc11b252202423edc07525f6240a3aec23d0676076c16682c28ddb4bb43ed85cb01b213143ae86ec8fb71b343ed47d5888e225a3a0c01f1d4117d60f2927e8237024403a8fe502363f9c3a087d51fb220f47f084450bea490c749483d88da20f45bc47d582ee02423a0cfdd0faa1d0403a478f85f2015a3a0c0350d9a4bfa37cc0610812045a08dc7311fc90246048811b00ea136447541af89be1be40d7411b8122046c7eb88a91fda3fbc03a878f0e8201d2454c8e100e9050636a814102e9214e0118f7a8fab1f547ec47ad8f5a3a8a40cc6d505820b2a3d6d0ff1c1d024603a809109b24aec93688a88e7300543ec409182361ce403a84d90122214a3a0c2450e811df64f392048e731ce445880751032046a3a0d2fb0ef90bfe236849a84a30914128867a82371d0403a811b05fe3fd446d90230aea3fd405689a5225e3c6470680150fb21eb217fc741023601d447e8ff7120a0bfc7f448fd8e82046c03a84d911fa24148f9851b1ed9241e1cb8359077e0c42482c51723e51a36134823d0d1a108a481c3fb0c1a05d2329c6531ff52406223806491ff111c497411b80ea046c4708fec823707ec08d48fd804a401247dc44723dd)) (q (ReplayFast.packedGroup 6 0x8760108e011bea1a346fd41e782c602cc04281e70492114c06c86db0ce244fc2728175261e08ec33c83df0a260cec0e582cb0c72495a10ac0211f6d07e612181e9a50a08ea0f3c16301b202cc3818e1d22a6082c474416382c604e40f3404188224b3c96480d901661c0c3098225240e0ae414b804083cf036405992c9016e214438183d502ee19ac38b88e11c4641f443786fb20f1058e06c80b30e060f5412c88e102a6058c0258487009e162c2f384fd03ce0924074896305ed079e7148e111c4e38bc35787a50512091457a8261056202a20b1c0d901661c0c71190270d2e41d20a9c0d90db602cc0a980cb0096121c2c081f9086d054e06c86db01660f542628613114e1f3c06583070616183c0b1802f02a608742c1834c82a70b74280832c81d303a40a941c18d821dc48e44159844e4aca0a9c6cd0166012c24381730f36188429483b10b02140421b85c3084904e642680b2822f1d1c70040e981ae03a2084c51324a22de2074c6cd1226032e26085290a46032c05940df827202fc14985f0813b111c3fc4041813a0102065c72d022d02ce0e080b301d21c040e080e902b202ce05980cb009e054c0e0850d016607040a980cb009e10c2059c0df0196036402781090a5613ec1d680b302ea14bc2c08589048e0b6c69d84a482a7037c0e0815303ce3a442a18e8083cf042406f81c10792054c00980990a5e0c5c0108919190231f47608e6b1d7e0df457b823b0f4a2f1420284f909421904136826506c61c7c2b5857307c612ac18a883682a7006c06f81c11002054a0e0c0cb01b2042421a840a82b3006c00e8f6a824308f4049814681d3032c02785910806035c07489cb08f2048426e40e98196013406b84030b22148c294843b0b8a018423d81e681c7004c0af40df8196038c06f80cb009e132415540e3819619a481581088197042404c916f0382223c76d916f0382032c1c981c101d207a2065d16f03820e4c8b781c10212038c76d8159098a184c76a851305f22eb40658ed88383042404c81c083c313e437341c3802614ba0e0c01d038645bc0f0810922de07042f141e1911e41ea0e1c10922de1c4c0e1821504ee0f2483a907d03c23cc483c84f904b509de8b784c50bfa184a10ad16f0386042406c9325085618d410b8276838745bc0e1863503d345bc08484c50c26144c17c81e90c5a015c39090cb0e7e433a0f4c66b09a9070e8b7871302121b5c0e180d903d241dc83a907909ee08f419d82c920320b343208f3083d3042406c8c5d042e13143099189005e208410a8203053e004c0f881ed05660c720e1d16f021218cc00d85031f21042606c8109038607a44198eb083d307a408481c301b220cc27441e9911e04240e18ec1038604240f480d906d20ce20e1c1c30dc204240e183e503d2212c0278ea5098a0eac30985130f1e3aca0e1c1e90212070c14a83ef06ea07a21f7c04f01b20fbc74e83690f3a259a1f7c0d90f46150c1b48dc6852b042414a8533038707a408482950386013c06c86db07de13142918529108e01842c38e1b110e39d47768369268637521f7c0d90db60df45e285610466144c02b82f9104e0b1a1bec0d90db60cec16582f9109e13120e1c0d90db63b0c26287350a26148c29482f903860df40bb8eea86fb013c1be8887108e01820e1c4c50a46211c2c34109803a042448d81e90212195c02780d90db6131439a851305f20fbc0aa8057073a05e2084c01d03d2070c1ba8109009e006c2048f6b1f3a20047cb4409875a042406c86db098a172c27f85130a5201842c388871c3610247e88f0526860da46ff44098e6a0be4027840900ae3c047e5934306d237ea204cfd30baa3c1a1d6c10901b214ac05981750b02091c1d68d3b081113fe23d92ea8387007427f81c3252207a406c8375106607a40278ff5100242420e1c01d03d20dd427f929103d2013c0e18fef0f222bda0e1c4ff03d24a4400d804f1f2e1e9413781c289ff006c00e9291052a3e7227ec6c1115a1f12217c591009a10ba1bac59108060fec21f9038852b195c0f4c53922de13f414a839301d3036436d916f073a131439a8edb0a260be415d80e903d23b545d68ed8852b45bc27e853901b21b6c27f839d0e6a46241ba8307052a45bc27e84ff0a3e14e227ec4fd0a7d18d600d8f9089fb45bc1ce85e322de14e427e86db01b21cd426282bb01d217f60f482f90a26006c2fe462da19a2eb486945fd9f5e2eb47d944fd89fa036436d839d0e6a462418383750a3e0a5614a91550b0600bc167834c8a3f1dfc1bad3250a3e1b6c06c83750e69178e00d8fb48a7345bc282929122de14e41c9453fa2de006c40140cb898a148c07681df019514e68b7801b084f21247d84339a2fe3762094c129080616442608b9909c214a42138338881310242c3438f871e007448d4431803a10c2299c0211d21141633a8f8089ff3adc0fd8ea889fb006c257cf8103f63e420b3c16705951036070810d0791102e086850282cf14fc0b3419381b2317436d80e105ca10ac1638193051608548d9885e864f0c442994195920e065217bc0d90db60c9a0cac2c7032a0bdc1db8358879708cc432817483270b9400c8193058d078636d80d903c1038e27d80d9006e103407141e183c222cc17386330e1222740a443c981c2036436d82e5035a006416383970622) (q (ReplayFast.packedGroup 6 0x145c8f984ed1e4103ce13d80a925220a52075c24503d1039e07980ea81873f340b08f008153012c246827f0152009c101405f8cfa06d402f8041078a030c33e805f036a010478f858b206a036409182971fb1030e02f80410cfa06d40618ea700820972061c05f008219f40da887100be010433e81b52082030c7ec83471e3e03641ec839d21fe384c8a285610af608cc1fd90350a9a012c2f785368187030c02f80410cfa0aaa061c67d036a017c02080d907b2030c81a84d70faa384a061c05f00820e7413e86db01b2003c12d405f8186017c33e8841055d037e36c80350e69017e02f867d055e030c06f891503ee0f54056801d1cd213b426881290aee04e202fc0df0cfa017c06189111229037e33e82af00be030c06f80e709962472073c67d00be030c07340df810a037c1ea80e7099602b487f8231088e44bc20f85610aee119404891c900920d5c0b583810b29039e13b80dfa04e3c8427680ad0dba21a47c040cb9f02190c7c540c38cfa017c36c82af00e620f40cb80c31d4a40a47eb8f1d044609bc05684d1047a04fc19d917501cd030e33e82af00be065c41186690db22e6401580c306d207fc00d8e6900ce3ac2061c3d50e31017e02f905701863f7406585432051032e02f80c3055e208c82b8fdd0196410c43e912f1c2e046482a80df0db9046682190570b723f72065c035034d030e02f882300be0abc41683d5064600a4821800f0185017e02f838f0196017c08c88150042088c397411983a6032e157805f01961ed43cd85130042088c26740cb855e3e043cd8513043d017e0658419055e1e1c06582af01aa1b740e081d300be418c08f872e80bf035436e851b056215d43d2849b00ae119408c91c90b8e017c2ee89648563146c9378f2c83a74a6477a40cb815a032c36e82b103a60ae67c68e7f10023da2158c0cb0a0a035436e836903fe074e40b851b03a61cd417c801b00ae3aca0ffcef5071237ba0e9c6cf03a642a2065c2af019602b40ecc6dd034e4134825809110fa07620d3c27b02e61e6c243862707e61cd40d381fe819700a479080d50dba412c27690a91f0100a606a86dd07aa0c8c24383f30052032a157c1b510e206d41579035052a40dc05686dd05de40fa157c1b5078a06d414a90371e3e13b498d914d07790aae0da8870852b06d481b90411e3e13b43fe81b51e3e40dc2769041052a20fc7ec4295836a40dc05683d71e3e13b426b829482bf03540af4297808211141ec90ff1c260af488442958ce2384a149c429055e203213bc2ef023e4922132c2ef2069091e1248e14844713b478e421f9f0649bc77a4201890e21da0f3c4eb0ce106d60da80ad0a8106d669f81e7036a08041ec90ff004611b412341b58a92079c10083d90096099487f85ef036a0f6402585e70b520f940c9826d0ac2008c1118f69043e3bd2136c3fb0d6a08ca132c6db07b20f9487f81b504b7164427084e30a9a14dc2f2860a849f0dcc1ac42019a7e4c04100824f036b1b740da424f804618147c5420180463e041eb81e70096479410042319d4a43fc70842239f020da46f74201804619fc77a416583a60f82092c1250a6e17a40b241e7803e0c7a0efc24925a1075e3c6867682ff3a4c759817f046107363a782c0836b009496241959e560c6482d419380463e32076c2f90b2d014e0768052830f4b1c96b8025258d05fe75987a51d61058e2758456828f093c0a3415385ea0dea09cc4d7012104a60bf87411cd1047e2768f2a81d315d489740cb809201048e480a7036a171a061c7471c2d02de3f0907881671d1c7274041911e032c05986db01b2030c26082010272172c08f80990e0610440208851016e058c09480e911f904a630780d90db614640ca82f7030e0d440e683270cc60f1c36140e98186036405986db09820804967846521d6221a065c0c301661b6c06c84c10402386c2b0813901961ce408f92cf082201042328661059a108c82586b11c8d030e05980d907aa03a498a811f0026102c13e827b018604a447e8795088e00847ea87f91ef104a67168ff520f6027484b40e981d2036436d80b307aa054c0c9804b0b16179c09481948327047c06c80b30e06054c0c986db11fa008447d8dfe832740c484686971c5903a60e180d901661c0c074811f02a6058c0c9811f0042075c7e3419380423e2a0b1d07b0faa38b2065c0b301b20f5498a80cb0819047e08f81f7016603641ea8163262a026400980c304fa14bc13d840d0326144c0ef807500423edc25f872103fa2bda0efc0b301b20f5498a840d0db600843ea8df91bba37f40f384f9152a3d7208fc163013202cc0b1811f002609f208fc0b301b20f540b193150816004c061852f0c9209ec20681930a26077c7118f9100ea41f483c90751e6205c41a38bad023e050a0efc0b301b20f5498a808503be173c3ea88b883bf1f547174193816608cc0ba83cb0b02166c2928462819700640c940c38166004c06c83d5262a064c62e852f0db6130406585230b060b3c0ef859506a6088c16382d9005e089c061421f868e45120c3c0d9009216141a5818702d5087639a8307043e2294017419581b21b6c0ca82f683cf37e45d68dfc82c70364059870302c6079c09c92cf08ca08740108f81048f48ec6f7421da592036405992cf08ca02dc4288703027208743ea87a31039) (ReplayFast.packedGroup 6 0x145c93080ad1d1a1b3c1b481f91b89015e00f802d805a015c02780ad0195015e016801b009e02b41b480c2805b132c0168057003e008c747802300ce2aa42768511027e3992033ce8f0f9a3a42016c0ad0dba015c00f80231d1e145c334926109a615840168e890e1a3a32016c3ff125e1d0c0164057815a1b740a280571d9e3b2c0358ed10f4a3a0c28d806724c21c8c73680ed1d9901ae05685b50171015e02b80ad0fc23bbc12291530412077410182cd04c201ac43f40578362015c74581951d21015e28d8057015a133c8bf84ed1baa16c473a40578a3602b4854806724c245fc0ab86cf0e6a0be402b8e7b0b62376a0abc1570b62375a0d8c0ad0db219a48c48735056e0f040c9819da56e06c20a2c145003602b40ce81a78d9e03aa0cec8490fc23f2a0cbc6d9015a03aa0c9c7f300560da401f41658aea07ac741411981220464090c3470af204820adc7db1f3d051600d88491f4904fe1eb804d0c7d04c60118e9082471d3c36687070aa2226208cc01b1f55037e026840e819745fc05cc3691b9902a602f8f2680c7017c81d405580aa02a2014c02900c60b5405c86d1019617cc28480f2819702b436e80b980c600d406580b90051032e065802900c60b540cb904320a203cc36c80df006a111439c85cd06160964256845d043a0a4c216904e81974a44014876100c6065c16a80cb05de417c02f80ad114e1b648c487350b9a2252065d04b208e34cc056805f01b61ce41238e150ce2114c22d84eb09ce0f7c02e867909620db40e885150ade134a031c0cb005204640548063028a00a408c80a9066e008c0918fbe8197018c09881a7048a1154855802901960bbc84c40cb819604fa098c13f00c6069c09880230be63efa098c0cb026200a20a2c0630052426436e82ef215504fe01480630172069a098c02302470bbc7d641198056002c5bd4063815a018a065c02b0fe600a2031c02900c602e636c80ea80c700a403180b9001600ac068805f16f640ea05cc6dd207e09941eb804b015240ec2f3805e80c700a40da86d90cca018c05483370046032a014c0b9006a00a2079c05f20a102e6014811901e6194415f830f005214d406a80b90122048c1a38bb9026240dc393887d20aa14745c441238172087a079c0b901e5046601480b900aa03ce0d3821f0c7600a405c80d50ca502e6056802880b7000c003834712ce0a6c0a2405584fe194402d848d0cce1c140ad84db0d0900a601480b901e6015439c82d50446046404886dd038204c40f28347024645fc72682071ca1046605c80f304460244098805505aa415c82890430dba0704103905480ab03cc11180b901220464014805504fe194493f820906161b2c09f90a71c6504fe05c80f30446024408c802900aa09fc328927f04120c2c36590a70dfd015610f86dd0262015408d862b0e6a14d418587c702ca04fc84c4165868e15ec0b2413fa186431c7d687a50a3a235a02ac34700aa2e0c7194123970638fa02ac8f51c7e01547264119a60603ce05c802902321ce416a82230122048c07992890af21b7439c80db068e06745e2917f121503ce94480f28247046411180b901224a2405c811905aa088c0ec4119817200a411181310dba048c13f865124fe02441858535027e1b2c08c81ff018608248538e3b0a3608c208cc11900461f3447a8dfe827f14d4048813110fa064c09f903f08d608c446a811a827f1524482879882471b7405c8223026208440918091027e15e436e834703a605940f4413f8f9a1b740118fcd05fe3ed2091c0b90dba088c04881230f6204fa091c6dd024508460da903f1fb240ec108904083b307648234231868e15e45c4837f057a2b8a0e9c5790dba0d1c0e981e904622e0c71d423191ea16e471b41d38dba074c47a87cd05fe397a0e9c3470f9a2e0c723413f83a642fa091c1230aee240c09f422390a600a209cc78f027102e605c8028822f045c7db40a9815209ea05cc04923ca18ac4538735111202e20c9c1932081087e2e890ac834f06d481b40f3a2fe3922061d17f1be500a606182d501e6069c01490c30e8e24320d3c0c301e6069c02f42078af60d1c3d28b9f047a1194341826107e630541b28202834f1b740d38207032a1d1c3818e50840f1c0c0f2d17f1ca5069e01486dd21920654863419da2fe391a079d29101e506560f2819c81e7030c16a805f20c21b74014904705aa417c3988f86805300a40d340c38dba030c0ca80f3206e42b4128909883ff428c85f852d1f5507a684e8bc5214106560ca80f3018607a47a38f3d0e623be20f4d2992142019c7cf4195818606547a441d383d63eaa0cad0bf00ce3eaa061c6dd018504663bd8122818703cc08c80c3012204c4980874b0ba20d1c2bd816511ea1bfa0b2d0ff008602fc00788c7118616841274139840e081413082090eb9030e09c85f5018505860118fd4827f44448734139823203cc04880231f1a1f347c54119827217d408c413981e604e436e874b004601247dd8fc11f7e11b491d841f16f237dc21f8261017e0c6c05281b3036104e636e80c381e604fc0618138827f008c77d81611f69030e01182ff018504e601183cf1f9d04a605f800f0719048e0118fb6823f02fc0078038823306d413f86510826046490388a7209e0ffc18580e702c904660da80f30dba490c0c981951552)))) (q (q (ReplayFast.packedGroup 6 0x8c4010801d0386004c06c804100fe07f413d8e8283fb008402083cb2136428c21c8513068e08f40fe8bac84631b1c16687e8844738c413d86b881bf13e410880410832088c89582cd02920cec06f4223842201042e78e3c843f18c45bd421d873207a210ac0d90db60c340f2421181b20f6487f817e841b0fec2cf8138840f010430841e9805e03e40ac41e586a20b2a0e9c013045e157c99b41d1a18e3d6434e9016816319a424380a3102215842c680b12642134a09ec013045e4cdc363861f00720b5c198813c82b70b5c1c6411b805618948ea41119e7a23bc6f040e189f20f4a001c0010006044203fc07f035a0b9420d839701c2079406980190236056c1ac824b04a606240f68117006213948a682fc8237009403f81ad05ca106c1cb833b01a601040f2801902360d641b9811709ca007406f81c184f61f8a08dc07f05ca106c00c828b035a0e5c19d834b03a5037e924820681a349b4744403983e2187c16b8038812f0064436407f812e0064068807f04f620ba04bc07f012e1f8400c80d104f6013c01b81e501be084400e8ef115ee3a7a04bc07f07ae034400c9221004a0064068803705ca079400e8e831da23b3427590a9107e3b3c74b85c102b61f8a03fc0190ab6079400c80970236188c01582e5058e0b241cb815b06b2094c0c4824b03da045c2ac8507006216f403f415b85ca188c01582c705920e5c00c8889041a237439b411b812e056c00c82e503ea08fc068801d04760cec164862b0042046c743415b83a2056c0f283850381056e00c82e503ea08fc0f980d100a207948a3801d02b615842bb823b06760b2491f862b0f59074600c80d103a207a430441d180320b940fa81f303a203440f284eb042a056e275823f05ca451c0ad8561041a48fc19a835101f1085686a801d1dba2aa43ec90a283d31f640aa41c180423f4a0b7c01905e2094c0fa409783ca07a43188097088a05bc0e08e530ff238244488236838301b47318e5b09d629cc1ff81c11c7905be31881e502de085410dc2550841085686d926d0e8e42b20b7c06d03ca00941f1874709d642f204bc1e502de38fc7228e4909d620fc03a8891012d05be01580190492114c172816e83d307a410d821511f1086e41281e983ca07a410d821d067e23b210ec0211c01086e0f4821580320b940fa823f088e0b94068801902dd07a600c82e503ea16fc0f28215047e0064275815b0e56008443081e91f3d084613387e6840f35bc718419d8f8206720ffc0410d3507ae0208f9e83cb00640f241e987aa486a0f2c0d10db20b942e69019058e0cec1a9823b047e07b41948227005d076600c80d10c31074e0178227224e07b20e8c01901a20b942e041c189d64984289926b07e229ca0d8c6d10f95069e84f81e71c6106763c0878881e31ee43688665110203c40fa419784d217fa0cac3c30fa219ba0c9ced70f3e373a0bfc04102f300941c341318e92007c0984177803a14ca0b2c0252159056e397896700e9055e0108fc082ab009484f4145804a42f2065c0d5019504e6020826c8243010c2b44119808222aa031c1b500c5045e06887fe821703642b84109805240a2016c1d5005900a6014806681db03b473f8067068903b600e80671235032e1ab88da8187199c2174067805a019c0618eab00820c02061c067005a007c00d80b99f0601047bf4067899600b405c8e7f0186008c01684c900ce19f4425821b1d51030e01680b91cfe008c05c802d1d6613240338e7f1d6200b433e884b0e623aa205cc01f0992030c01680cb003603547bf8f8107aa135c05c40cb8992030c00d802d1efe1e1c7c040c380ce00b400f804f04b9019e01681b500ce3a9c7558ead07aa017c0658ea901862cfc3a38dc8818700b406140cb805a3ab402f81b51d4e037c016805f01a216c46e4817f231217340ce40c3a5123a4a033c02d036a019c016825c80cf019c016815507aa035426b802d00be037c00d8f8101731d1c6f74067805a042c033802d02a9019e0168067005a05e405c802d00360ae205cc177005a19a436c805f01a2006c5338f8506760bec32292a280cf024400d88f71f0100b601680578db60364075402d80ae019c0168e8680d7035426b402d80ae019c0618057005a019c8b78ed280cf007c02b802d0036207c7d0405780ce065c02b80b9019601ac4828e908197015c0168e850173008c033c06700ae00b4742916f1d05019e02b80ad005a1b7405c8067005a015c0cb80b90196059476840cb805a015c8b780b9815a1b7476d80ad0706069c76c4067a2de3b3a02bc01f015a1b7402b8067003645bc7d4406780ae02b4016801b0171015e00f802d00ae065c00d80671f3e04647d5833f015a3e9c367873506160c1c07383c1035d019e8b7802d003602b40d387e11f65015e01680cb003603b40488067005a02b402b874707aa02b408484d71bf504261ea88e509ae045a02bc02d1f623edc137805681db00b4065801b00ce00b494481211f6d032e00d802d05de109a05cc6dd1f69019e7d2815b1f5500b601680670172013c2be40b9803e019c027802d0fbd019e0168067017215f2061c0231d8d02e6033802d01723b9401a86dc817300b403380351dc202e40ca8ee6817316d40c94067803600b44248fba80af042409c402d805a015c011806700d702b436e8e8e80cf) (q (ReplayFast.packedGroup 6 0x1abc87f8240815f016c035802b18ba1b640d08353015e0b1c184802f044e004c0f6829f032902be16c815480d7051c02d806b03ee02bc009815b03ea08fc89f881c815f016c03581470db207dc0b38013042207d40f9823f02ca03e41a983d1015a016c06f913f015e437a0b3c05b00d6051c0fb815b8db2004c10881f503e6056c0b2c4a7090a0ed418882c482b703e4129815986a6055a0a3c06b028e004c05685c0828f01ac02d815901be004c0fa821101f20444138807f028e06420acc6d906a60c34162414780b64914009811104e20a8c0a34111800a002c2e0406b80b60b3416f82d902ee04440f4816500d601fc47e85bf111a13bc37590a9097d01ae02d82df05b204440f4806b02ca05dc02d801301be01fc94c801d02ce03042288e7882af19940ce406b80b60b6416f811103d201ac8ee4111822205dc166807f02b2055c0ad8075031a064c0d888b1225506c6722924b1c81064e6f1879f1e9d0636868879f1c8d056e0ab811102ee016c321815a82cf009478687631e89056e03f92990319055e00982d905be016c03f816502ad0566088817705b20b7c02d807f03ee03548ee835702b2056c00e819300920c441d0847c82b7016c009816702b506367b38f6109ea37aa0b3c3d50646190c00e8eef03ce37620adc643004a38ec85c84f5216505668ee8013061a055e017822702b60562088c05b05be0b640aa932502ee0b3403f81670222055c0128f3c82af01d40128e310caa427a088c07f0c86044478c877b1e8d04460ab929b022105de16c805b05be05dc0f4816501be209402d80df00fe168c0bec17d00b6037c060417d81be4c4487041658db20c340b2417780fe05dc16f818d02fa037c0a381919eae1e7c6f2414781be004c03f8021083a37dc0a381711f763ef47dc83910d6613c20bec17705b20b7c02d86d90cca05540be81e906a606720bec05b264a037c03f817d0182243a0bec1d11ca101ae1d180cb0c5201aa0bbc0df0026007401280211f423a1c1ea832282cf016c8ee82d905be07dc332815501961f0418841658f7a185a0abd0210d3a39820aac1a1056606c20a3c79f202504c630a8136820b14ec1f1405b820a0394082805b00fe004c098804f02be051c056827b06ba01fc00e8e750a86399a0a3c1050f8604c20a2c013028904c60a381050026016c0a28130828f0414009805b028a004c00e802502be3b3443d8e96828b02b413d4127803a0644736410581be055c06f805b0166004c0af8021009e3eec2a18f70813b008477e405b80b6027407280130b5a00da04ec05b013a03960568554813b016c06f809d002e00dc01280350a41027602d801301be00dc01086f51f82027437e40b381be225a02dc0b301ca005c02d80ad0fb2041403f88b109a2007476e8579044201d2085c04501aa23aa082c0e5002e02cc02d807f015a1f6408287d7020a005c05687d900fe0cfc1ae410589da005c05687d90e5e05da072c0e5020a434c02d807f116202cc1ea8013003a3b6426883230af201d2082c05b0fc202ca072c05b00fe4a64072807f039d039627584570e5e37b2059c05b00fe02cc08588b101ca3cf47a883e10c9a0fe47a6822f003a1fbc73740e580b602cc085807f1162051484f8d691ad6428c0289261228e01941f085c90a7a15e42b2801d07f212ac7628601101617dc168817d01ca049c08241458cfe016a085c0251dd20e1485e40b380b602cc0aa805b01661cac47340b380fe02cc3d4833f004a3d22059c0b3028a03a447840b38e5613b439787ab07c5016e0b280b3002e037c03f81471e963d6c02d810b04423c4202dc7f90af621e421f805b0fb239c20a3c1650166051c00b80df00421fc43ec885c828f02641ea80df00d64c448718d9d21b240543fc8b9f15ee15ec1a384050042110c0a340b382ca037c0b390c501be02ca0b3c0df02ca059c864807f01be3d2c27c83d507c20fe4009885d064649e403a85432185059e0b2807f01be0f540b38de51eb6111c3fc8f1100260c8c1ee416789f2004c1ea80df07c20f8c1fc8447003a394c6e8832324f238242a18e4c82cb037c03f816502ce42648628f4b09f20f841fc83ff218208bc3f7885c82cf037c03f816703fd084616c86b682cf037c9888c5a82cb037c48780df02ca01fc06f816703ff009479f416782ce037c62d86c7059a13e43c941eb8c620b6411681f282cf01fc06f81eb1e7e059c6f241eb81be316c06f81eb1202392a0f5c0df00ca1ca42238e3282cf23fc7aa41118912383206fc07f0db6084406f81eb0222036436d83570e36164c67e81030e2a059a088c6db01be084406c804100fe04442c883fb042a096a088c0df002609f40e180250082084403f81ff003a3b3427c8110842b1b6c0f5821510d600bc11384690026086c318813c84370104119854d088104460888f4883ff010441a41678092059a0fec449043507ae16f8a0681bf004c06c804101be00940f5807504f60e520f5c0410386400403f8f0d09f2084422b8e0681bf009406f81c303fd037e03f82110082009406c80df03d637840fe8f3d0866139433841fd808201fc10887d51bc107ae0fe8041004200740f5858b1d0507f627c84570422010447940df804a01fc10880410026036406f8de11e92027479e827b0605037e01282110082004c06c80df0446) (ReplayFast.packedGroup 6 0x1ae0308009017e0294007834b0296095c02d4061818e0f1c1df82570c5604ec1ec8127078e0a0c142806b017e26a4004800f00fa466c2e2814b00c204d408f84d91105031e315813b07b2049c00780c7050600bc1a58183079a016a063c00f0542031c14f85fa82770e7c0ad41278c4a035e281802881970f5448b404d803600840004047842e05a410140078432085c0a382050c36043418580f88003000475b8445083e0f7c23283f907ce0fcc75a4001824e0004761804d008e3a542618dca8003049c0268e95008e372c0038001019609240ab823b067640641e880371cd6218c42140cb8196035c0ac8dca81af3b04076866902ae3ae436c8b830d620cec16682c505f2128c74040cb82ae3ae4065813d027e1cac75a40cb81ae055c75c80ad01960da46e540cb82ca03b40278453049a04ec0654165809e05646e58453049202640654159808e049a09fc13d02ae1f8475c413b81ae04ec09f8eb7009e0d8209fc1571d7204fc2488ec2827f0f5497283608277055c75c84e509da0d7c1748e6a824f04ec73581571d72049c3e18eb4824f0f5c0ab8eb9015a19fc093800c8277055c75c80ad0dee035a015c02b02ca03460cd8066819b43b4066875a805705fc0ab8067255a05642ec813b02b204f4394802302fe055c033830b005605640688e651d0a04fc1d9415982fe055c09d813d0db6036401580411da23b240b382f9061e3b3c5d6851302b2078c2714167a55a019a09dc02b02760596045815682770364366806703de18cc17381a310fe480c09d812c8237085c10c8147100a0b9408d413d875e04f40b28dd6827b151c76680411dc6019c05683d5086a04f476c92891d3d0596028840b00cd056e06a81e482b30cec0a4814f059a0be468387650e3d055e02080d6805701040aa802b00ce035a015c1550082035c281802b021a124c0ab802b021a124c318802301a23a120abc6d700824bfc7624155800a1bba0a3c2190d3d015602a8066827b01144d9413186620cd40f9412980320baa059c0b320c9049e0088e6a80bf017c816411d80461a8208dc38d10e604c4154411380464192088c0410171043e00f81a881e7005c08e40f1800a07ec96b40e58b1e1b5c02084e30866153429b86030ac5037e05880d783523ad2065cebd0f0a3aea058c01f0161031605285ed092e185425c803a80e718ac1db839f074a0e9c03980a70c2e1cec3a887a081830f1c150812880e31d3c3648073050a0a94348807081731d3483240b3803e3ada058c01b1f1d02a60118f9c813b007c836408b83f60274045800501da02c4056804b07aa4794076804f040202a2058c00501da012c027804107aa179c079408b800a03b404e83d5011602c405690ff000a02cc70a879f208d02ce00287471c3902c6045800501da027493c83f9015a02c439c92310a8a3c82058c00501da49e41fc80b10cda3852058c00501da493493c40158b2e0ba43228397002a29c4087818906b102be1ec85e680c301840628774813b0014454408b800a009401080b880ff005c034863301f20bcc0f4407981ae096a039c39f069101ae02280bf092a1dca034c22b05d9016e0218078800b016c035866907ae45b404e801300d601fc00280ad04f60da400e8304800b0274039800500d2016c0358669003a02c405684ed134a31741b483e30ac21de41dd90f10676022a04ec0df00d6004c0398021003a3a1c02586c480e701cc059406980d6016c33480df00fe01a404e80af02e6007428740af80d601fc00980ad04f6049a034c06b00b619a403480af0a4e05cc0898021003a3a340f38dc4815f01a4039c06b0026007401280ad04f610d46e681e71d9901a603f80df072201ac02d8669000a01a4059852702e6044c0108df703be3a1a034c66900e61b640fb90dd202613e444b817303723eec0cb82870f6e3b82002c00500d6013c057802b002601ac13d806b00fe009400e84350b4e1f8a002c00500b607dc108815b05be03040f4806881831b640ac4069802602bc035804f00fe007401280ad0b4e0702002c05b000a01ac027806902f102be035804f016501ae0358631042208bc04c801300fe05e40dd813c81171b642549186800b18c410f80af000a04440f5808b266d02be36c821f000a002c0f58c5d015e056401740af8c6208a434486bd093a197a045c63101e20d4c06e80f91212022a035c06b01ca01ac0098037006a1be2035c0af00fe037c0358625005603040aa807f01be01ac312802b015e030445880130056189400e84cf07c219fc28983f907ea00340d380431d8903068628f4b09f200743388ed321fe38fa057c0af00b601ac0158c5d0c4201fc06080cb028e0304057806b0056189406f807f003a05f40c890ff1ce1032e36c91dd06ae343c06540c1815e01ac03f80c10236051e94c92531dd23c5a08dc05b0056317436c81f723ba49141ab82d902ae0c42060c67d015e016c06f807f1056492427c80c121c102be035802b0c4a01fc0a380af023605567a881e7003a378c87f8e6e823713b4012802107a63e7a057c147015e01ac03f811b02aa008477987631e05055603580af028e046c01084ed1dd211c47bb411b8026188402d91dd0196046c41087bb0efa05e20a3c0df104a004c057806b0056189406f807f003a008420e83911f763ee435d8e87088a))) (q (ReplayFast.packedGroup 6 0xd400480d0813b41c404cc3d3210d025611786310cbe1af40e9408fa0e200c600f803100860002018c03500610236014902480ef00a47be4035815a01dc06c808b1f26008c01a906680ef036403b8028810b0364004408182120104812407fa13e426c850844d2131013677b804d0e8e377a026c0350e06013203dc02300f501f60f3805080f7001477b4075811600ca039c0250065002e7f6800b0ff101c633286a680df007c0154045819e0114018406b8e421c8c3718769099901a61a38fe880a30144847864f20da013c8b7803280a3016c8418051205e02b4034803306d238ac121806b00d200cc02d9083015a193c836827b0022080479c406980b6420c056864f20da01a42bb856d000244bc3818e2a80d301a47f98f990046042c83640699f323fcc715806900360004024802320da010407f840f0066218c22b40699c563fcc0348051205e090c11d86b106760b3406a919c80d34254028902f04863e647f990930d6208ec166833b01aa0524161908305f21c92028c05100d201bc0198071000209bc0209083015a0da49968e2a80e3010484180ad0cd209ec05180190ac2218c268406f80a2004c03783d50082420c19192531fe501be000826f08ea043c8368099234e422a034c06900b6420a034c069000242540378033015a03a424d8e2b08da005c3ec906c80df01a40a2800080d301a484a806f015a4b4412483691c5501be3ed803280d3420c020809c80b70104028c64f20d900ce02880b907a600cc27590790c5e13b479884e50c8a0ba42cb870f025900ce02d8f3109da00cc1e9906480b7016c81380ad003201a4275803720f101a602d9027003202b40199065006e02da01dc03b00d241e2035d2d1000100ee028803b1e6201ac33f906480d700ec0708f308077014401d809920ca01ac7118009016501ae33f8f31045e0c940f3907880d304448398099045e4194192867f1e61016e7c8811307a63e4405b80ad09da3cc4322833b003600040048b831c4501460889072807b00640a9403b81a602b483940338bf241d2004c00921fd00c600780090019002e22290728013003c31283d9024e00f40ea800500120edc189822b026204a437880690d6e047c1c88863066604ac45e889f116e234c147854b041e206c911804d025d002601e800507b2049c1ea862907ae01fc02d8535042601440008009033e0e94005828d0bda0312005c3d50c520f5c46786ab00d5002601e800507b2049c028800107aa016c109853500fe03ec312800f115e00244678095011e22fc44d839f118204544508033006223240f981f101fa01bc46883db119500261ec8127007a001407d805100020f5402d8535042622bc0cc800907ae003c285800b0932216c06484b7007601ec0c0807518b23fa2005c3d507ae0144285828d07b2016c29a8127007a001410988af000201fc1dc80fb001618ac31280090c52181c2ef85eb11aa031c0608397117e1a94460808d022a226c4508033006204dc19282d32359014605f807f00fa01441cc80dc80a302fc03f807d010a0f541ec8127007a001402d82130a6a00241eb8051222e029445f81b7016a19f404f80710c2a125a02dc07f0012029c05f8073014a06cc02d4073814e02fc03f807d007a18ac1ea800907ae0a041d3807301021cec117832101421fba062c4bb0931029e1ec8127007a001402680fa80ff189401e800507b2049c007807f01f207a406280a703ea0bc422f839110c622f4462823511750376005862b0595031e3c4816d0569029e01e8625001e03e40f4811d03e9020605f8625007a002488b80a701020e940b781e8818b00f4312800f01f211840f440c18c4a00f41ec812708be087205ac3d907aa14d4109889b11820a4405a838b04e61fb204fc3d507ae0a3405f8009001e0312040c3d9024e002405f9117014e0e94060828480e302fc1ec81270c560f54004862907ae445c05283210bda125c29884b708fe016c1d486870b32084c3c482b511a901ae035906508ea41aa035c47708de41da030c1b52049016e1ec862b07aa002405f86cb014a01f41d480ee807b022c01e83d9024e018201ec06b07ae00f404883d9024e0f54004809f07720f1c040805b018e047c3f786cb0aba0a7c13c80f5087e105c350831100e2499c832869520f1031e004869080b701ac04f803d001618ac00482c70d220f1c1e083b90012047c02d80dd0d950206035809f007a031a02dc0bf001e016c07b8080818f0f6409383d720e60f5483383b90d960a7c13c80f5210210fc971409f801618ac06382c7013e0cac194811e813f0e5c007809f005e0dc402d40c7817e00241b780c705320e6c01740c786620cbc08f406b80d6031a08ec37900b5031e1ec812707aa0474833406b801618ac165803d07b2049c350806b009a02fc1f5807d801201f2035c3d9024e0f5c01e809100d60f543bd902480fb0e7c1d080a480d70f541eb83d9024e0474832403d87b2049c01e808b00c300041ea80b0807b0184004800f017e0294035807d029604841aa843f054e49ec01e407d80d60f1c0308009017e02940d991170c56002c1eb800f0592031c0c28181071a021c1b3807c826b419c1ff907e818f002c00483d7001e05ac09085b706cd01ae0308009017e02940d9800b0c56003c03582c9135200bc0c1837700b5) (q (ReplayFast.packedGroup 6 0xc01d80150ba600ae00a801d1c51009e08c8014803f000c00f8149067608945a98202803f0c2c1838003073a007c0338275005e00540da86db059a0b8c17080cd041a047c36181db0412198c20a80fb0bba030200ac003002a010400f809f240e0af4939401f8336000a00ac0150082022c710824911c21f7403a83e309ca0fec068859120e201a411d4015808203da001c003002a007c020839d004e42bc85c802b00ba03fc08e90b7097a3d0c39f81e08057010444988e12139009e00a86db0006009c0158067023a085c533833b029202dc16f802f0196192a013c0410db6000c1ec8043018e443c07580628007010400a839d003e009c01580391c6a38dc08a8e3b04de0a2471e8003068238c201cc01f004e00ac01c804110a900e601381df0055009e00a80410db600e407580271c3100e601c801f008200fc3ea80570b160fdc85a4057803e01041fb909a807f010471e858b11c238c201cc041002a0e7400f83d90ec213f401f845d00720c8c02480570ac201e4272817501ce1afc02d80410faa426c85086af08a61e945f04079803e0104338805ba23638c202bc04107f608cc08181390a9a03bc1a58603020100e600a839d003e015c2b083fb09ca007c02080390af610f202bc04100720d1c5e28e3b225e428201cc041007100fe1ce86db0082012c06280790bde015c2b08041007e2f141a3803980723ff201fc041007e42ca02bc39d027100fe020803912ce004c15e403987ee381a00ac08b003e0104834906b0d5e005471087dd049219e200ac0850082022c835802b007203fc02d8de714ce01d419d8893002a05240d6878d059a06fc79740398db613240758080805b015c0da4027842e1b6c0098219000e043401c82e50195007e0458027003e23840078110804f007c02e8027003f00b400e801f01160e74713402d803e007472c80891caa022c0e1802d1c4e06d472d803f048a1e948c280d88113007400f8e551cae00b472d81c90f4a1e346e9876b0eda158419d83471c160124081402d803a007c0458e271caa174c0018e40803f1b6c016801d07b2007c011802b1bf60244025800d00260222048cdf502664b8a001c39d0005022607581b4805b009c0da801f005901760048066805b0174004802c80bb082c227402d805a0002013c06f07b2031a00ec24908a6009c00e867107be19ec27984f90f2e4c3c02e817b100e1f94044402788a6092402e8671003a116c229802707be097c44287e50fee0226044932c804f0924229930f0cf235bc3b287670686114c1ef83fd096a0a743e985af038e4cb400f80bb10261fb43f286832426216401181ab07d2176a00ec45307c6007401384c30992114c124823b0cf60f7c19e83fd2212127a013c453049219c4497867b07be1b7c987932d0cf2007c1f481cb0d021c72001c58b0006039401b8066803b00742618027073a0582013c01d073a008c00f802b0b161f547da401d8986022c020801d0246009a041c0910105049e853864720961cfc82441198026031403740fd838a057409c40f7810a0072073c607080103560198041003a048c09240b980260312052c04107b2031c00e40278066162c0474021808200840e18027014a048c00e40a581160104092801c804302e40198021014a02e605c802780ce09fc2098651004e0c2c45380e6817318cc28180a2804f009c00280b901aa02e40138459004e02e407b8023000a1b3400480fd1be103de05c8027000a1b3402080f70232002407e8e20823302e422c802681ef02e4013800501ab116401940b9804e18cc281805380820072013c041004e019c00ec01d0315009e01383d925ca02e42728053249201d205cc62f0d9a010407b80b881230104306811880e707140de4053a486009e02980910082009c02180d504b211744708073057a3cf4718817108a62642039c0231bea19647d74027804e01cc03a808b024b010404287d51c4101ce01380730247009401180090faa37c2013c65124fe09fc324830b004e1bca090c00902a9032612684530ce20774372867a816f0c2c05b40b981721834064411f8c0e185407d41078082041a08ec2e5000d04562598e36821f043c79a41138ec600ca087ce27008a3fba085c0091c5900f60078e24806b00d401e4107806a041a07fc0350b6503f601a88fa81cb00d407240fb806a081a07cc0350b6103de01a812281eb00d40fc40e7806a039a077c035024903ae01a80ea81c700d407140e9806a0502070c0351031037601a86dc81b300d432d40d5806a063a069c0350349034601a8432810700d404140cf806a21fa01bc035006d032e01a8552819300d442b40c7806a4c52062c03504f5030601a836a801300d400440bf806a317205cc03509bd003601a800c816f00d416540b3806a0b1a054c0350591027601a80ca813338940228f32811f02a48388041210e005471780b3013240ca007c00f0139005600a808e813b00d44664099a0e20104843809d1e7613b404c409d806a027402882e910fe0cec5c14099a0e2010404c409da0e2010484384eb013902ce05980b581620142059c4eb09921cac04e40b1806a1552056c03508690056020908707a600d4020908709da3cec275805109ca0052053c6c90399005e00b8736814b028c257401d803a02c2051c0050065028601a82c2813f) (ReplayFast.packedGroup 6 0x22c001800f0001000e0028003005100160ea8001800200540088001042e004c10c8039000d0006008800b002e004c051800d000a000400484eb006e0142004c0370146001402885bb09a2133c2e4808f0cd216ac89e81050a7a12ac2d2801d0afd0006002800d000218cc02884eb0e560092000c003000a023c006882903b200dc0288863227a003422584cf000214f42d54001801a00142688561011e10fc1de80010ade159c267801b0e5600240278005011e19a421f80bd003a16ec42c87110c3a00242418019080e16aa00ec453189500662dd808f07da1cfc373878b01a5005e008800b001a005c94c8005009a01ec00440178022002c0068005002e0114222913d07c601442728020802f0044005800d000a023c774805122ce08fc002823904c2494c222926b0cf246dc23286ad00e23fc2006c005011e00340018005006600640588051017e004c00e87a709423894799901903b20b941a9810711ba005a00ec003000a027401983f9254e111c418923c8033000c00280090032389422387a725c60fe409a80952101006600480050061003600180050026031441c400b802200740098003000a002c05180191e660f5c01b8051003e3fb41a38065047608f4056800d1c4a012c02c80010126050a00fc00b02be028a00cc0030032007c2728761000a0b9408b80971fda259c11f81f50c4602a405983730a9d007e00180050ce200f200ec0110016028c00e800500460144275883f004e03e400f4027800a01f4011c019006d007e00280e31c09007600f80030022001405888628017000c002800b0162218c924400b800600141c280db001607f404c400b80060e1420c800500150046001808b00520074019801102121114011805f1dd201b40288473011d008e001808b00520074019844501da008c2ab80088047000c045802300ed007600180ed00220124014808b004d0046001802901163f5c001808b021200a400e8003021203b400880030052061a013c10907ae0044030866702a2179c78e402587a6002200fc3d30ce60022008c04b10e9003e0078245002200ec0478967004a3c2a008c0110076023a008c24522a6036c00f8011005a259c10484eb0f1a075c2d586e70d5a18f41fc873d0cc6043a007c01f048a0044007804522a6077410482cd248a023c015805109d61e340eb85ab0dce1ab431e83f90e7a198c713400f848a004400780251bbd003e12281dd059a49140478251001e00ca00fc003002203ac36786d900a2023c2ea80990c763fb2008c0c90059002600480f1002200ac01740118006002401480f120ce00bc00f808f002200d41218051047603d419d86d50d62009c16680a105f2084c035401f801203c401d802e80230484001801108320024014801e806b000c00480291c4207ec70940098012001401a840b1c4100d601f8003006a0014019906702c6014401b80190e823cba01fc009081500e61c682df008e4ab2004c0030072002446f403980224a640208039008a494c3f540398006010401f80dd0072085c3ac8f411e8a3d1c1c885a70ec61cfc78688d3237501063198503007f000c0029067006a00cc9138005008a3fa40018005006a419c08980b48073000c01a800501e600cc00fd0672532007c797403588320042017c003011900460458003002200bc0198029006a18cc2458007059a01fa01ac003005e035c019402f800600bc014800f0172004c086811a805f000c833803501bd004601c8011005e00cc01c80010c6e00fc0768d4d1a92003c71090a7048608e45c186b104d6098c1ad8808807f000c01c9067002602c42eb822f0d8e01444318f2f059a1bac2a2873d07f2003c263402f870e004601c800900ea0314008808b000600bc8334039800600e201dc6d901d500960ee91d3004a08ea01cc19b005100d6001804b07ae002406285e7002600a4017cf2f09da1f741f1402d80a200ae36780ea804f022c837402580a20b3419d80ce804318cc01a401f800601147f49067003b494c0194015800604740144003802a014c04580090042092400a80030082114c00e812500ea012c061801f221202bc797402180120054020883a803f00540208e05003a3fa200ac0030db6184c00a80e9000600541ec806724fe09fc02483230ede0054001839d0c26019c93f827f07b20c8c00f81c5027205342b0830b01fa052404382cd0412030c232848101362744903802503b6000c0108423208a38541ff8126804b000c00a80c300ce09fc1ce927f07b20c8c00f81c5027203f40a484650ac20b34104804103b6108c81a401f80922c4200ac6130616000c1ce86db00e6007c02a806724fe09fc012802701560ab400a9207235a1aa415d87c90bc20d3a013c6db0105009600183d916f6007c033927f00aa00843fa401f800e184c1858003060e0b7c0d740158c1e181c2ce81388007007c0a7841b091e005401280d5002a009401380510006007c20d82cd029e0cec36d879317b613942b084668007000c04788930055009e00f841b059a00b400a4003803e053c19d8a670002009c0478015003e106c166814f0676000c3d2876d0f1a0144016c2e70e8a06d2001c01f08360b340a7801500060074085808f01c2029c39e86e900a1009e00a858b00dd007e00a802d003e029400f8027000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39818 : (runProg 6 (evenMask 217) (s39818,get4 s39818 0) p39818).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1_H3_R1.H2 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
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
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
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
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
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
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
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
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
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
  have Z1466 := (m.sepC 28 (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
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
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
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
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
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
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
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
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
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
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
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
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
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
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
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
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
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
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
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
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3146 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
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
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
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
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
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
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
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
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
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
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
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
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5922 := (m.poolC false [36] [15, 63] 0 1 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5946 := (m.poolC false [58] [15, 63] 0 1 (by decide))
  have Z5950 := (m.poolC false [60] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6045 := (m.poolC false [5, 17] [15] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6049 := (m.poolC false [5, 18] [15] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6101 := (m.poolC false [6, 9] [15] 0 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6103 := (m.poolC false [6, 9] [63] 0 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6117 := (m.poolC false [6, 18] [15] 0 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6119 := (m.poolC false [6, 18] [63] 0 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [63] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 12] [63] 0 1 (by decide))
  have Z6177 := (m.poolC false [9, 17] [15] 0 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6201 := (m.poolC false [9, 36] [15] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6203 := (m.poolC false [9, 36] [63] 0 0 (by decide))
  have Z6204 := (m.poolC false [9, 36] [63] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [15] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [15] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [63] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [15] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 60] [63] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 12] [63] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6293 := (m.poolC false [12, 17] [15] 0 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6295 := (m.poolC false [12, 17] [63] 0 0 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6297 := (m.poolC false [12, 18] [15] 0 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6313 := (m.poolC false [12, 34] [15] 0 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6315 := (m.poolC false [12, 34] [63] 0 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6349 := (m.poolC false [17, 18] [15] 0 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [63] 0 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 36] [63] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [15] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6389 := (m.poolC false [17, 57] [15] 0 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6413 := (m.poolC false [18, 34] [15] 0 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6415 := (m.poolC false [18, 34] [63] 0 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6433 := (m.poolC false [18, 54] [15] 0 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [63] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 40] [15] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 40] [63] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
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
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6643 := (m.poolC false [40, 57] [63] 0 0 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6689 := (m.poolC false [54, 57] [15] 0 0 (by decide))
  have Z6691 := (m.poolC false [54, 57] [63] 0 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 60] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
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
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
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
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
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
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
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
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  intro h3 h9 h21 h34 h50 h51 h54 h57 h68 h75 h85 h89 h98 h115 h118
  have u3 := posOk (f:=f) (i:=3) ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mpr h3)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u3 (R u1 Z3 1) 3)
  have u5 := (R u3 (R u1 Z8 1) 3)
  have u17 := (R u3 (R u1 Z10 1) 3)
  have u33 := (R u3 (R u1 Z11 1) 3)
  have u67 := (R u3 Z88 3)
  have u4 := (R u68 Z141 68)
  have u25 := (R u89 Z1254 89)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u53 := (R u54 (R u49 (R u21 Z2688 21) 49) 54)
  have u81 := (R u113 (R u89 (R u65 Z876 65) 89) 113)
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
  have u162 := (R Z3632 u194 194)
  have u163 := (R Z3644 u196 196)
  have u165 := (R Z3665 u198 198)
  have u169 := (R Z3703 u200 200)
  have u175 := (R Z3752 u196 196)
  have u180 := (R Z3793 u194 194)
  have u182 := (R Z3810 u194 194)
  have u183 := (R Z3820 u196 196)
  have good : Claims4 f s39818 := ⟨⟨⟨⟨⟨⟨(R u65 Z20 65),Z3439,Z7458,(R u65 Z20 65)⟩,⟨Z967,Z5220,Z967,Z967⟩,⟨Z1824,Z5850,Z1824,Z1824⟩,⟨(R u48 Z2471 48),(R Z6931 u75 75),(R u48 Z2471 48),(R u48 Z2471 48)⟩⟩,⟨⟨Z298,Z3875,Z7614,Z298⟩,⟨Z1194,Z5387,Z1194,Z1194⟩,⟨Z2013,Z6119,Z2013,Z2013⟩,⟨Z2796,(R Z7055 u75 75),Z2796,Z2796⟩⟩,⟨⟨Z503,Z4780,Z503,Z503⟩,⟨Z1380,Z5537,Z1380,Z1380⟩,⟨Z2168,Z6300,Z2168,Z2168⟩,⟨Z2990,(R Z7184 u75 75),Z2990,Z2990⟩⟩,⟨⟨Z702,Z5068,Z702,Z702⟩,⟨(R u96 Z1561 96),Z5730,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2326,Z6596,Z2326,Z2326⟩,⟨Z3153,(R Z7312 u75 75),Z3153,Z3153⟩⟩⟩,⟨⟨⟨(R u3 (R u1 Z102 1) 3),Z3564,Z7486,(R u3 (R u1 Z102 1) 3)⟩,⟨(R u68 Z1023 68),Z5257,(R u68 Z1023 68),(R u68 Z1023 68)⟩,⟨(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165),Z5871,(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165)⟩,⟨(R u113 Z2507 113),Z6962,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z342,Z4100,Z7774,Z342⟩,⟨(R u96 Z1232 96),Z5420,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2029,Z6168,Z2029,Z2029⟩,⟨Z2833,Z7080,Z2833,Z2833⟩⟩,⟨⟨(R u3 Z530 3),Z4858,(R u3 Z530 3),(R u3 Z530 3)⟩,⟨(R u32 Z1430 32),Z5579,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2214,Z6344,Z2214,Z2214⟩,⟨(R (R (R Z3023 u51 51) u57 57) u187 187),Z7207,(R (R (R Z3023 u51 51) u57 57) u187 187),(R (R (R Z3023 u51 51) u57 57) u187 187)⟩⟩,⟨⟨Z739,Z5110,Z739,Z739⟩,⟨(R u96 Z1604 96),Z5755,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨Z2347,Z6648,Z2347,Z2347⟩,⟨(R Z3210 u118 118),(R Z7363 u75 75),(R Z3210 u118 118),(R Z3210 u118 118)⟩⟩⟩,⟨⟨⟨(R u68 (R Z192 u67 67) 68),Z3660,Z7538,(R u68 (R Z192 u67 67) 68)⟩,⟨(R u54 (R u21 Z1099 21) 54),Z5287,(R u54 (R u21 Z1099 21) 54),(R u54 (R u21 Z1099 21) 54)⟩,⟨(R u54 Z1927 54),Z6042,(R u54 Z1927 54),(R u54 Z1927 54)⟩,⟨(R (R (R Z2649 u50 50) u51 51) u180 180),Z7010,(R (R (R Z2649 u50 50) u51 51) u180 180),(R (R (R Z2649 u50 50) u51 51) u180 180)⟩⟩,⟨⟨Z382,Z4492,Z7797,Z382⟩,⟨(R u89 Z1296 89),Z5460,(R u89 Z1296 89),(R u89 Z1296 89)⟩,⟨(R u112 Z2070 112),Z6220,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R Z2888 u118 118),Z7105,(R Z2888 u118 118),(R Z2888 u118 118)⟩⟩,⟨⟨Z634,Z4903,Z634,Z634⟩,⟨(R u21 Z1480 21),Z5628,(R u21 Z1480 21),(R u21 Z1480 21)⟩,⟨(R u48 Z2249 48),Z6392,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3055,Z7259,Z3055,Z3055⟩⟩,⟨⟨(R Z775 u75 75),Z5145,(R Z775 u75 75),(R Z775 u75 75)⟩,⟨(R u96 Z1649 96),Z5786,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2387 112),Z6712,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3252,(R Z7382 u75 75),Z3252,Z3252⟩⟩⟩,⟨⟨⟨Z276,Z3763,Z7563,Z276⟩,⟨Z1148,Z5359,Z1148,Z1148⟩,⟨(R (R Z1975 u98 98) u118 118),Z6088,(R (R Z1975 u98 98) u118 118),(R (R Z1975 u98 98) u118 118)⟩,⟨(R Z2678 u115 115),Z7034,(R Z2678 u115 115),(R Z2678 u115 115)⟩⟩,⟨⟨Z475,Z4743,Z7830,Z475⟩,⟨(R u89 Z1339 89),Z5492,(R u89 Z1339 89),(R u89 Z1339 89)⟩,⟨Z2134,(R Z6268 u75 75),Z2134,Z2134⟩,⟨Z2959,Z7154,Z2959,Z2959⟩⟩,⟨⟨Z664,Z5027,Z664,Z664⟩,⟨(R u32 Z1523 32),Z5697,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2295,Z6440,Z2295,Z2295⟩,⟨Z3105,Z7281,Z3105,Z3105⟩⟩,⟨⟨Z922,Z5184,Z922,Z922⟩,⟨(R (R (R u34 (R (R Z1736 u2 2) u33 33) 34) u50 50) u162 162),Z5813,(R (R (R u34 (R (R Z1736 u2 2) u33 33) 34) u50 50) u162 162),(R (R (R u34 (R (R Z1736 u2 2) u33 33) 34) u50 50) u162 162)⟩,⟨(R u112 Z2430 112),Z6908,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3331,Z7407,Z3331,Z3331⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3456,Z7462,(R u65 Z30 65)⟩,⟨Z989,Z5228,Z989,Z989⟩,⟨Z1850,Z5858,Z1850,Z1850⟩,⟨(R u112 Z2475 112),Z6939,(R u112 Z2475 112),(R u112 Z2475 112)⟩⟩,⟨⟨(R u3 Z306 3),Z3879,Z7619,(R u3 Z306 3)⟩,⟨(R Z1198 u85 85),Z5394,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨Z2017,Z6138,Z2017,Z2017⟩,⟨(R (R (R Z2809 u51 51) u53 53) u183 183),(R Z7062 u75 75),(R (R (R Z2809 u51 51) u53 53) u183 183),(R (R (R Z2809 u51 51) u53 53) u183 183)⟩⟩,⟨⟨Z507,Z4804,Z507,Z507⟩,⟨(R u89 Z1390 89),Z5551,(R u89 Z1390 89),(R u89 Z1390 89)⟩,⟨(R Z2184 u98 98),Z6316,(R Z2184 u98 98),(R Z2184 u98 98)⟩,⟨Z2994,Z7188,Z2994,Z2994⟩⟩,⟨⟨Z714,Z5072,Z714,Z714⟩,⟨(R u32 Z1576 32),Z5738,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2332,Z6604,Z2332,Z2332⟩,⟨Z3157,(R Z7317 u75 75),Z3157,Z3157⟩⟩⟩,⟨⟨⟨(R u68 Z180 68),Z3595,Z7494,(R u68 Z180 68)⟩,⟨Z1028,Z5261,Z1028,Z1028⟩,⟨Z1901,Z5895,Z1901,Z1901⟩,⟨(R u113 Z2516 113),Z6967,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R Z349 u67 67),Z4200,Z7779,(R Z349 u67 67)⟩,⟨(R u96 Z1241 96),Z5427,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u48 Z2039 48),Z6176,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R Z2838 u115 115),Z7087,(R Z2838 u115 115),(R Z2838 u115 115)⟩⟩,⟨⟨Z569,Z4874,Z569,Z569⟩,⟨(R u96 Z1444 96),Z5583,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2226,Z6351,Z2226,Z2226⟩,⟨Z3032,Z7212,Z3032,Z3032⟩⟩,⟨⟨Z743,Z5118,Z743,Z743⟩,⟨(R u96 Z1608 96),Z5760,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u48 Z2352 48),Z6668,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3225,(R Z7368 u75 75),Z3225,Z3225⟩⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3710,Z7543,(R u65 Z231 65)⟩,⟨(R u54 (R u21 Z1105 21) 54),Z5293,(R u54 (R u21 Z1105 21) 54),(R u54 (R u21 Z1105 21) 54)⟩,⟨(R u54 Z1934 54),Z6048,(R u54 Z1934 54),(R u54 Z1934 54)⟩,⟨Z2666,Z7015,Z2666,Z2666⟩⟩,⟨⟨(R u68 Z392 68),Z4568,Z7802,(R u68 Z392 68)⟩,⟨(R u89 (R Z1305 u81 81) 89),Z5467,(R u89 (R Z1305 u81 81) 89),(R u89 (R Z1305 u81 81) 89)⟩,⟨Z2083,Z6232,Z2083,Z2083⟩,⟨(R u113 Z2921 113),Z7139,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z645,Z4914,Z645,Z645⟩,⟨(R Z1489 u25 25),Z5648,(R Z1489 u25 25),(R Z1489 u25 25)⟩,⟨(R u48 Z2260 48),Z6413,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3075,Z7264,Z3075,Z3075⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5158,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u96 Z1653 96),Z5794,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u48 Z2402 48),Z6887,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3260,(R Z7387 u75 75),Z3260,Z3260⟩⟩⟩,⟨⟨⟨Z283,Z3830,Z7599,Z283⟩,⟨(R u21 Z1161 21),Z5368,(R u21 Z1161 21),(R u21 Z1161 21)⟩,⟨Z1980,Z6101,Z1980,Z1980⟩,⟨(R u113 Z2724 113),Z7039,(R u113 Z2724 113),(R u113 Z2724 113)⟩⟩,⟨⟨Z486,Z4753,Z486,Z486⟩,⟨(R u89 Z1343 89),Z5497,(R u89 Z1343 89),(R u89 Z1343 89)⟩,⟨(R u34 Z2141 34),(R Z6280 u75 75),(R u34 Z2141 34),(R u34 Z2141 34)⟩,⟨(R (R (R Z2968 u50 50) u57 57) u186 186),Z7160,(R (R (R Z2968 u50 50) u57 57) u186 186),(R (R (R Z2968 u50 50) u57 57) u186 186)⟩⟩,⟨⟨Z668,Z5056,Z668,Z668⟩,⟨(R u32 Z1533 32),Z5704,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2303,Z6569,Z2303,Z2303⟩,⟨Z3121,(R Z7293 u75 75),Z3121,Z3121⟩⟩,⟨⟨Z927,Z5189,Z927,Z927⟩,⟨(R u3 Z1774 3),Z5828,(R u3 Z1774 3),(R u3 Z1774 3)⟩,⟨(R u112 Z2434 112),Z6914,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3339,Z7414,Z3339,Z3339⟩⟩⟩⟩,⟨⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3464,Z7467,(R u68 (R u65 Z63 65) 68)⟩,⟨(R Z1014 u4 4),Z5234,(R Z1014 u4 4),(R Z1014 u4 4)⟩,⟨(R u68 Z1854 68),Z5863,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u112 Z2479 112),Z6946,(R u112 Z2479 112),(R u112 Z2479 112)⟩⟩,⟨⟨Z310,Z3883,Z7628,Z310⟩,⟨(R u32 Z1209 32),Z5408,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2021,Z6148,Z2021,Z2021⟩,⟨Z2816,(R Z7067 u75 75),Z2816,Z2816⟩⟩,⟨⟨Z511,Z4811,Z511,Z511⟩,⟨(R Z1411 u75 75),Z5561,(R Z1411 u75 75),(R Z1411 u75 75)⟩,⟨(R Z2188 u98 98),Z6324,(R Z2188 u98 98),(R Z2188 u98 98)⟩,⟨Z2998,Z7195,Z2998,Z2998⟩⟩,⟨⟨Z720,Z5093,Z720,Z720⟩,⟨(R u32 Z1580 32),Z5745,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨Z2339,Z6620,Z2339,Z2339⟩,⟨(R u54 Z3166 54),(R Z7324 u75 75),(R u54 Z3166 54),(R u54 Z3166 54)⟩⟩⟩,⟨⟨⟨(R u68 Z184 68),Z3616,Z7499,(R u68 Z184 68)⟩,⟨(R u68 Z1034 68),Z5265,(R u68 Z1034 68),(R u68 Z1034 68)⟩,⟨Z1912,Z5946,Z1912,Z1912⟩,⟨(R u113 Z2552 113),Z7001,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z356,Z4236,Z7784,Z356⟩,⟨(R u96 Z1247 96),Z5434,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u48 Z2047 48),Z6201,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R u54 Z2843 54),Z7093,(R u54 Z2843 54),(R u54 Z2843 54)⟩⟩,⟨⟨(R Z591 u4 4),Z4887,(R Z591 u4 4),(R Z591 u4 4)⟩,⟨(R u96 Z1451 96),Z5597,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R Z2237 u75 75),Z6370,(R Z2237 u75 75),(R Z2237 u75 75)⟩,⟨Z3044,Z7219,Z3044,Z3044⟩⟩,⟨⟨Z749,Z5133,Z749,Z749⟩,⟨(R u32 Z1636 32),Z5770,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u48 Z2363 48),Z6691,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3233,(R Z7373 u75 75),Z3233,Z3233⟩⟩⟩,⟨⟨⟨Z247,Z3733,Z7548,Z247⟩,⟨Z1133,Z5305,Z1133,Z1133⟩,⟨(R u34 Z1942 34),Z6066,(R u34 Z1942 34),(R u34 Z1942 34)⟩,⟨Z2670,Z7020,Z2670,Z2670⟩⟩,⟨⟨(R u89 (R u65 Z440 65) 89),Z4652,Z7813,(R u89 (R u65 Z440 65) 89)⟩,⟨Z1326,Z5477,Z1326,Z1326⟩,⟨(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169),(R Z6240 u75 75),(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169)⟩,⟨(R u113 Z2930 113),Z7144,(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨Z651,Z4932,Z651,Z651⟩,⟨(R u89 Z1504 89),Z5668,(R u89 Z1504 89),(R u89 Z1504 89)⟩,⟨(R u112 Z2274 112),Z6418,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3081,Z7269,Z3081,Z3081⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5163,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u96 Z1657 96),Z5800,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u48 Z2407 48),Z6894,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R Z7395 u75 75),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩⟩,⟨⟨⟨Z290,Z3859,Z7604,Z290⟩,⟨Z1167,Z5372,Z1167,Z1167⟩,⟨Z1991,(R Z6106 u75 75),Z1991,Z1991⟩,⟨(R u54 Z2750 54),Z7046,(R u54 Z2750 54),(R u54 Z2750 54)⟩⟩,⟨⟨Z492,Z4760,Z492,Z492⟩,⟨Z1350,Z5503,Z1350,Z1350⟩,⟨(R u34 Z2151 34),(R Z6290 u75 75),(R u34 Z2151 34),(R u34 Z2151 34)⟩,⟨Z2979,Z7171,Z2979,Z2979⟩⟩,⟨⟨Z676,Z5060,Z676,Z676⟩,⟨(R u96 Z1547 96),Z5713,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2310,Z6574,Z2310,Z2310⟩,⟨(R (R (R Z3131 u53 53) u57 57) u189 189),(R Z7300 u75 75),(R (R (R Z3131 u53 53) u57 57) u189 189),(R (R (R Z3131 u53 53) u57 57) u189 189)⟩⟩,⟨⟨(R Z932 u81 81),Z5208,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨(R Z1812 u115 115),Z5833,(R Z1812 u115 115),(R Z1812 u115 115)⟩,⟨(R u48 Z2457 48),(R Z6919 u75 75),(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3394,Z7419,Z3394,Z3394⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z69 65),Z3512,Z7475,(R u65 Z69 65)⟩,⟨(R u68 Z1018 68),Z5243,(R u68 Z1018 68),(R u68 Z1018 68)⟩,⟨Z1871,Z5867,Z1871,Z1871⟩,⟨(R u112 Z2483 112),Z6953,(R u112 Z2483 112),(R u112 Z2483 112)⟩⟩,⟨⟨Z330,Z3984,Z7769,Z330⟩,⟨(R u32 Z1218 32),Z5414,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2025,Z6160,Z2025,Z2025⟩,⟨Z2823,Z7075,Z2823,Z2823⟩⟩,⟨⟨(R u3 Z520 3),Z4850,(R u3 Z520 3),(R u3 Z520 3)⟩,⟨(R u32 Z1420 32),Z5565,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2204,Z6336,Z2204,Z2204⟩,⟨Z3009,Z7200,Z3009,Z3009⟩⟩,⟨⟨Z735,Z5101,Z735,Z735⟩,⟨(R u96 Z1600 96),Z5749,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨Z2343,Z6632,Z2343,Z2343⟩,⟨Z3181,(R Z7329 u75 75),Z3181,Z3181⟩⟩⟩,⟨⟨⟨(R u68 (R Z188 u67 67) 68),Z3620,Z7533,(R u68 (R Z188 u67 67) 68)⟩,⟨(R (R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53) u149 149),Z5280,(R (R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53) u149 149),(R (R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53) u149 149)⟩,⟨Z1920,Z6032,Z1920,Z1920⟩,⟨Z2645,Z7006,Z2645,Z2645⟩⟩,⟨⟨Z377,Z4336,Z7792,Z377⟩,⟨(R u89 Z1286 89),Z5453,(R u89 Z1286 89),(R u89 Z1286 89)⟩,⟨(R u112 Z2061 112),Z6208,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2865,Z7100,Z2865,Z2865⟩⟩,⟨⟨Z618,Z4897,Z618,Z618⟩,⟨(R u96 Z1458 96),Z5618,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R Z2241 u75 75),Z6380,(R Z2241 u75 75),(R Z2241 u75 75)⟩,⟨(R Z3050 u115 115),Z7224,(R Z3050 u115 115),(R Z3050 u115 115)⟩⟩,⟨⟨(R Z771 u75 75),Z5141,(R Z771 u75 75),(R Z771 u75 75)⟩,⟨(R u96 Z1645 96),Z5776,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2377 112),Z6700,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3248,(R Z7377 u75 75),Z3248,Z3248⟩⟩⟩,⟨⟨⟨Z267,Z3759,Z7553,Z267⟩,⟨(R (R Z1144 u85 85) u118 118),Z5310,(R (R Z1144 u85 85) u118 118),(R (R Z1144 u85 85) u118 118)⟩,⟨(R (R Z1971 u98 98) u118 118),Z6074,(R (R Z1971 u98 98) u118 118),(R (R Z1971 u98 98) u118 118)⟩,⟨Z2674,Z7025,Z2674,Z2674⟩⟩,⟨⟨(R u89 (R u65 Z452 65) 89),Z4716,Z7820,(R u89 (R u65 Z452 65) 89)⟩,⟨(R u89 Z1335 89),Z5484,(R u89 Z1335 89),(R u89 Z1335 89)⟩,⟨Z2116,(R Z6260 u75 75),Z2116,Z2116⟩,⟨(R u113 (R u89 Z2937 89) 113),Z7149,(R u113 (R u89 Z2937 89) 113),(R u113 (R u89 Z2937 89) 113)⟩⟩,⟨⟨Z656,Z4962,Z656,Z656⟩,⟨(R Z1516 u85 85),Z5678,(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨(R u112 Z2281 112),Z6428,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3100,Z7276,Z3100,Z3100⟩⟩,⟨⟨(R (R (R (R Z906 u2 2) u17 17) u50 50) u146 146),Z5173,(R (R (R (R Z906 u2 2) u17 17) u50 50) u146 146),(R (R (R (R Z906 u2 2) u17 17) u50 50) u146 146)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5808,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u48 Z2411 48),Z6899,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨(R u112 (R u96 Z3300 96) 112),Z7402,(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩⟩,⟨⟨⟨Z294,Z3863,Z7609,Z294⟩,⟨Z1184,Z5376,Z1184,Z1184⟩,⟨Z2002,Z6114,Z2002,Z2002⟩,⟨(R (R u54 (R (R Z2757 u50 50) u53 53) 54) u182 182),Z7051,(R (R u54 (R (R Z2757 u50 50) u53 53) 54) u182 182),(R (R u54 (R (R Z2757 u50 50) u53 53) 54) u182 182)⟩⟩,⟨⟨Z498,Z4767,Z498,Z498⟩,⟨Z1360,Z5513,Z1360,Z1360⟩,⟨(R u34 Z2156 34),Z6295,(R u34 Z2156 34),(R u34 Z2156 34)⟩,⟨Z2986,(R Z7179 u75 75),Z2986,Z2986⟩⟩,⟨⟨Z680,Z5064,Z680,Z680⟩,⟨(R u96 Z1557 96),Z5723,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2314,Z6586,Z2314,Z2314⟩,⟨Z3146,(R Z7305 u75 75),Z3146,Z3146⟩⟩,⟨⟨Z941,Z5214,Z941,Z941⟩,⟨Z1818,Z5845,Z1818,Z1818⟩,⟨(R u48 Z2462 48),(R Z6926 u75 75),(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3433,Z7453,Z3433,Z3433⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3451,Z7459,(R u65 Z21 65)⟩,⟨(R (R (R Z985 u67 67) u81 81) u115 115),Z5221,(R (R (R Z985 u67 67) u81 81) u115 115),(R (R (R Z985 u67 67) u81 81) u115 115)⟩,⟨(R u34 Z1830 34),Z5852,(R u34 Z1830 34),(R u34 Z1830 34)⟩,⟨(R u112 Z2472 112),Z6932,(R u112 Z2472 112),(R u112 Z2472 112)⟩⟩,⟨⟨Z299,Z3876,Z7615,Z299⟩,⟨(R Z1195 u85 85),Z5388,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨Z2014,Z6120,Z2014,Z2014⟩,⟨Z2797,(R Z7059 u75 75),Z2797,Z2797⟩⟩,⟨⟨Z504,Z4782,Z504,Z504⟩,⟨(R Z1381 u25 25),Z5538,(R Z1381 u25 25),(R Z1381 u25 25)⟩,⟨Z2169,Z6313,Z2169,Z2169⟩,⟨Z2991,(R Z7185 u75 75),Z2991,Z2991⟩⟩,⟨⟨Z705,Z5069,Z705,Z705⟩,⟨(R u32 Z1573 32),Z5731,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2327,Z6598,Z2327,Z2327⟩,⟨Z3154,(R Z7313 u75 75),Z3154,Z3154⟩⟩⟩,⟨⟨⟨(R u3 (R u1 Z103 1) 3),Z3572,Z7488,(R u3 (R u1 Z103 1) 3)⟩,⟨Z1024,Z5258,Z1024,Z1024⟩,⟨(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165),Z5872,(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165)⟩,⟨(R u113 Z2508 113),Z6963,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z346,Z4124,Z7775,Z346⟩,⟨(R u96 Z1235 96),Z5422,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u48 Z2032 48),(R Z6170 u75 75),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R Z2834 u115 115),Z7081,(R Z2834 u115 115),(R Z2834 u115 115)⟩⟩,⟨⟨Z531,Z4869,Z531,Z531⟩,⟨(R u32 Z1431 32),Z5580,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2217,Z6346,Z2217,Z2217⟩,⟨(R (R (R Z3025 u51 51) u57 57) u187 187),Z7208,(R (R (R Z3025 u51 51) u57 57) u187 187),(R (R (R Z3025 u51 51) u57 57) u187 187)⟩⟩,⟨⟨Z740,Z5111,Z740,Z740⟩,⟨(R u96 Z1605 96),Z5757,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u48 Z2349 48),Z6652,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3211,(R Z7364 u75 75),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3686,Z7539,(R u65 Z221 65)⟩,⟨(R u21 Z1101 21),Z5288,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨(R u34 Z1929 34),Z6044,(R u34 Z1929 34),(R u34 Z1929 34)⟩,⟨(R (R (R Z2650 u50 50) u51 51) u180 180),Z7012,(R (R (R Z2650 u50 50) u51 51) u180 180),(R (R (R Z2650 u50 50) u51 51) u180 180)⟩⟩,⟨⟨(R u68 Z385 68),Z4512,Z7799,(R u68 Z385 68)⟩,⟨(R u89 (R Z1301 u81 81) 89),Z5462,(R u89 (R Z1301 u81 81) 89),(R u89 (R Z1301 u81 81) 89)⟩,⟨(R u112 Z2073 112),Z6222,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R Z2890 u118 118),Z7106,(R Z2890 u118 118),(R Z2890 u118 118)⟩⟩,⟨⟨(R (R (R Z639 u5 5) u9 9) u141 141),Z4904,(R (R (R Z639 u5 5) u9 9) u141 141),(R (R (R Z639 u5 5) u9 9) u141 141)⟩,⟨(R u21 Z1481 21),Z5634,(R u21 Z1481 21),(R u21 Z1481 21)⟩,⟨(R u48 Z2254 48),Z6396,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3056,Z7261,Z3056,Z3056⟩⟩,⟨⟨Z777,Z5146,Z777,Z777⟩,⟨(R u96 Z1650 96),Z5787,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2388 112),Z6884,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3254,(R Z7384 u75 75),Z3254,Z3254⟩⟩⟩,⟨⟨⟨Z277,Z3764,Z7566,Z277⟩,⟨(R u21 Z1151 21),Z5360,(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨(R (R Z1976 u98 98) u118 118),Z6092,(R (R Z1976 u98 98) u118 118),(R (R Z1976 u98 98) u118 118)⟩,⟨(R Z2679 u115 115),Z7035,(R Z2679 u115 115),(R Z2679 u115 115)⟩⟩,⟨⟨Z478,Z4744,Z7831,Z478⟩,⟨(R u89 Z1340 89),Z5494,(R u89 Z1340 89),(R u89 Z1340 89)⟩,⟨Z2135,(R Z6270 u75 75),Z2135,Z2135⟩,⟨Z2962,Z7155,Z2962,Z2962⟩⟩,⟨⟨Z665,Z5028,Z665,Z665⟩,⟨(R u32 Z1530 32),Z5698,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨Z2300,Z6444,Z2300,Z2300⟩,⟨Z3108,Z7282,Z3108,Z3108⟩⟩,⟨⟨Z924,Z5185,Z924,Z924⟩,⟨(R (R (R u34 (R (R Z1737 u2 2) u33 33) 34) u50 50) u162 162),Z5814,(R (R (R u34 (R (R Z1737 u2 2) u33 33) 34) u50 50) u162 162),(R (R (R u34 (R (R Z1737 u2 2) u33 33) 34) u50 50) u162 162)⟩,⟨(R u112 Z2431 112),Z6909,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3333,Z7408,Z3333,Z3333⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3458,Z7464,(R u65 Z32 65)⟩,⟨Z993,Z5230,Z993,Z993⟩,⟨(R u68 Z1851 68),Z5859,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u112 Z2476 112),Z6940,(R u112 Z2476 112),(R u112 Z2476 112)⟩⟩,⟨⟨(R u3 Z307 3),Z3880,Z7620,(R u3 Z307 3)⟩,⟨Z1199,Z5401,Z1199,Z1199⟩,⟨Z2018,Z6140,Z2018,Z2018⟩,⟨(R (R (R Z2810 u51 51) u53 53) u183 183),(R Z7064 u75 75),(R (R (R Z2810 u51 51) u53 53) u183 183),(R (R (R Z2810 u51 51) u53 53) u183 183)⟩⟩,⟨⟨Z508,Z4807,Z508,Z508⟩,⟨(R u89 Z1397 89),Z5555,(R u89 Z1397 89),(R u89 Z1397 89)⟩,⟨Z2185,Z6318,Z2185,Z2185⟩,⟨Z2995,Z7189,Z2995,Z2995⟩⟩,⟨⟨Z715,Z5077,Z715,Z715⟩,⟨(R u32 Z1577 32),Z5739,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨Z2333,Z6606,Z2333,Z2333⟩,⟨Z3158,(R Z7318 u75 75),Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u68 Z181 68),Z3596,Z7495,(R u68 Z181 68)⟩,⟨(R u68 Z1029 68),Z5262,(R u68 Z1029 68),(R u68 Z1029 68)⟩,⟨Z1905,Z5922,Z1905,Z1905⟩,⟨(R u113 Z2518 113),Z6968,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R Z351 u67 67),Z4212,Z7780,(R Z351 u67 67)⟩,⟨(R u96 Z1242 96),Z5428,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u48 Z2041 48),Z6177,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R Z2839 u115 115),Z7088,(R Z2839 u115 115),(R Z2839 u115 115)⟩⟩,⟨⟨Z581,Z4875,Z581,Z581⟩,⟨(R u96 Z1445 96),Z5584,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2229,Z6352,Z2229,Z2229⟩,⟨Z3035,Z7213,Z3035,Z3035⟩⟩,⟨⟨Z745,Z5122,Z745,Z745⟩,⟨(R u32 Z1628 32),Z5764,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u48 Z2359 48),Z6670,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3226,(R Z7369 u75 75),Z3226,Z3226⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3716,Z7544,(R u65 Z233 65)⟩,⟨(R u54 Z1113 54),Z5298,(R u54 Z1113 54),(R u54 Z1113 54)⟩,⟨(R u54 (R u34 Z1936 34) 54),Z6049,(R u54 (R u34 Z1936 34) 54),(R u54 (R u34 Z1936 34) 54)⟩,⟨Z2667,Z7016,Z2667,Z2667⟩⟩,⟨⟨(R u68 Z398 68),Z4600,Z7804,(R u68 Z398 68)⟩,⟨(R u89 (R Z1306 u81 81) 89),Z5473,(R u89 (R Z1306 u81 81) 89),(R u89 (R Z1306 u81 81) 89)⟩,⟨Z2084,(R Z6234 u75 75),Z2084,Z2084⟩,⟨(R u113 Z2924 113),Z7141,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z647,Z4916,Z647,Z647⟩,⟨(R u89 Z1498 89),Z5649,(R u89 Z1498 89),(R u89 Z1498 89)⟩,⟨(R u48 Z2261 48),Z6414,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3077,Z7265,Z3077,Z3077⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5159,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u96 Z1654 96),Z5797,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u48 Z2403 48),Z6888,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3261,(R Z7392 u75 75),Z3261,Z3261⟩⟩⟩,⟨⟨⟨Z287,Z3831,Z7601,Z287⟩,⟨(R u21 Z1162 21),Z5369,(R u21 Z1162 21),(R u21 Z1162 21)⟩,⟨Z1981,Z6102,Z1981,Z1981⟩,⟨(R (R Z2731 u85 85) u118 118),Z7040,(R (R Z2731 u85 85) u118 118),(R (R Z2731 u85 85) u118 118)⟩⟩,⟨⟨Z488,Z4755,Z488,Z488⟩,⟨Z1347,Z5499,Z1347,Z1347⟩,⟨(R u34 Z2144 34),(R Z6282 u75 75),(R u34 Z2144 34),(R u34 Z2144 34)⟩,⟨(R (R (R Z2970 u50 50) u57 57) u186 186),Z7162,(R (R (R Z2970 u50 50) u57 57) u186 186),(R (R (R Z2970 u50 50) u57 57) u186 186)⟩⟩,⟨⟨Z669,Z5057,Z669,Z669⟩,⟨(R u32 Z1534 32),Z5706,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2305,Z6571,Z2305,Z2305⟩,⟨(R (R (R Z3126 u53 53) u57 57) u189 189),(R Z7294 u75 75),(R (R (R Z3126 u53 53) u57 57) u189 189),(R (R (R Z3126 u53 53) u57 57) u189 189)⟩⟩,⟨⟨Z929,Z5192,Z929,Z929⟩,⟨(R u3 Z1783 3),Z5830,(R u3 Z1783 3),(R u3 Z1783 3)⟩,⟨(R u112 Z2435 112),Z6915,(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3341,Z7415,Z3341,Z3341⟩⟩⟩⟩,⟨⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3465,Z7470,(R u68 (R u65 Z64 65) 68)⟩,⟨(R Z1015 u4 4),Z5236,(R Z1015 u4 4),(R Z1015 u4 4)⟩,⟨(R u68 Z1863 68),Z5864,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u112 Z2480 112),Z6950,(R u112 Z2480 112),(R u112 Z2480 112)⟩⟩,⟨⟨(R u3 Z317 3),Z3884,Z7630,(R u3 Z317 3)⟩,⟨(R u32 Z1212 32),Z5410,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z2022,Z6154,Z2022,Z2022⟩,⟨Z2817,Z7068,Z2817,Z2817⟩⟩,⟨⟨(R u3 Z517 3),Z4812,(R u3 Z517 3),(R u3 Z517 3)⟩,⟨Z1413,Z5562,Z1413,Z1413⟩,⟨Z2189,Z6326,Z2189,Z2189⟩,⟨Z2999,Z7196,Z2999,Z2999⟩⟩,⟨⟨Z721,Z5097,Z721,Z721⟩,⟨(R u32 Z1581 32),Z5746,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨Z2340,Z6624,Z2340,Z2340⟩,⟨(R u54 Z3167 54),(R Z7325 u75 75),(R u54 Z3167 54),(R u54 Z3167 54)⟩⟩⟩,⟨⟨⟨(R u68 Z185 68),Z3617,Z7500,(R u68 Z185 68)⟩,⟨Z1037,Z5266,Z1037,Z1037⟩,⟨Z1917,Z5950,Z1917,Z1917⟩,⟨(R u113 Z2557 113),Z7002,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z357,Z4240,Z7785,Z357⟩,⟨(R u89 Z1281 89),Z5439,(R u89 Z1281 89),(R u89 Z1281 89)⟩,⟨(R u48 Z2048 48),Z6202,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R u54 Z2844 54),Z7094,(R u54 Z2844 54),(R u54 Z2844 54)⟩⟩,⟨⟨(R u68 Z606 68),Z4889,(R u68 Z606 68),(R u68 Z606 68)⟩,⟨(R u96 Z1452 96),Z5603,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R Z2238 u75 75),Z6371,(R Z2238 u75 75),(R Z2238 u75 75)⟩,⟨(R Z3046 u115 115),Z7220,(R Z3046 u115 115),(R Z3046 u115 115)⟩⟩,⟨⟨Z764,Z5137,Z764,Z764⟩,⟨(R u32 Z1642 32),Z5771,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2364 48),Z6692,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3234,(R Z7374 u75 75),Z3234,Z3234⟩⟩⟩,⟨⟨⟨Z261,Z3735,Z7549,Z261⟩,⟨Z1138,Z5306,Z1138,Z1138⟩,⟨(R u54 (R u34 Z1943 34) 54),Z6068,(R u54 (R u34 Z1943 34) 54),(R u54 (R u34 Z1943 34) 54)⟩,⟨Z2671,Z7021,Z2671,Z2671⟩⟩,⟨⟨(R u65 Z441 65),Z4664,Z7816,(R u65 Z441 65)⟩,⟨Z1327,Z5478,Z1327,Z1327⟩,⟨(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169),(R Z6242 u75 75),(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169)⟩,⟨(R u113 Z2933 113),Z7145,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z652,Z4933,Z652,Z652⟩,⟨(R u89 Z1505 89),Z5669,(R u89 Z1505 89),(R u89 Z1505 89)⟩,⟨(R u112 Z2275 112),Z6420,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3086,Z7270,Z3086,Z3086⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5164,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u96 Z1658 96),Z5803,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u48 Z2408 48),Z6895,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R Z7396 u75 75),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩⟩,⟨⟨⟨Z291,Z3860,Z7605,Z291⟩,⟨Z1173,Z5373,Z1173,Z1173⟩,⟨Z1992,(R Z6108 u75 75),Z1992,Z1992⟩,⟨(R u54 Z2754 54),Z7047,(R u54 Z2754 54),(R u54 Z2754 54)⟩⟩,⟨⟨Z495,Z4761,Z495,Z495⟩,⟨Z1351,Z5504,Z1351,Z1351⟩,⟨(R u34 Z2153 34),(R Z6292 u75 75),(R u34 Z2153 34),(R u34 Z2153 34)⟩,⟨Z2983,(R Z7173 u75 75),Z2983,Z2983⟩⟩,⟨⟨Z677,Z5061,Z677,Z677⟩,⟨(R u96 Z1548 96),Z5720,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2311,Z6575,Z2311,Z2311⟩,⟨Z3133,(R Z7301 u75 75),Z3133,Z3133⟩⟩,⟨⟨(R Z933 u81 81),Z5211,(R Z933 u81 81),(R Z933 u81 81)⟩,⟨(R (R Z1814 u67 67) u115 115),Z5835,(R (R Z1814 u67 67) u115 115),(R (R Z1814 u67 67) u115 115)⟩,⟨(R u48 Z2458 48),(R Z6923 u75 75),(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3395,Z7420,Z3395,Z3395⟩⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z99 1) 3),Z3514,Z7476,(R u3 (R u1 Z99 1) 3)⟩,⟨Z1019,Z5247,Z1019,Z1019⟩,⟨Z1873,Z5868,Z1873,Z1873⟩,⟨(R u112 Z2484 112),Z6955,(R u112 Z2484 112),(R u112 Z2484 112)⟩⟩,⟨⟨Z335,Z4028,Z7770,Z335⟩,⟨(R u32 Z1219 32),Z5415,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2026,Z6162,Z2026,Z2026⟩,⟨Z2827,Z7076,Z2827,Z2827⟩⟩,⟨⟨(R u3 Z521 3),Z4851,(R u3 Z521 3),(R u3 Z521 3)⟩,⟨(R u32 Z1424 32),Z5569,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2205,Z6338,Z2205,Z2205⟩,⟨Z3018,Z7201,Z3018,Z3018⟩⟩,⟨⟨Z736,Z5103,Z736,Z736⟩,⟨(R u96 Z1601 96),Z5750,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨Z2344,Z6640,Z2344,Z2344⟩,⟨Z3191,(R Z7330 u75 75),Z3191,Z3191⟩⟩⟩,⟨⟨⟨(R u68 (R Z189 u67 67) 68),Z3654,Z7535,(R u68 (R Z189 u67 67) 68)⟩,⟨(R (R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53) u149 149),Z5281,(R (R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53) u149 149),(R (R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53) u149 149)⟩,⟨Z1922,Z6036,Z1922,Z1922⟩,⟨Z2646,Z7007,Z2646,Z2646⟩⟩,⟨⟨(R Z378 u4 4),Z4344,Z7793,(R Z378 u4 4)⟩,⟨(R u89 Z1287 89),Z5455,(R u89 Z1287 89),(R u89 Z1287 89)⟩,⟨(R u112 Z2064 112),Z6210,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2872,Z7101,Z2872,Z2872⟩⟩,⟨⟨Z621,Z4899,Z621,Z621⟩,⟨Z1466,Z5621,Z1466,Z1466⟩,⟨(R u48 Z2243 48),Z6386,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨(R Z3051 u115 115),Z7226,(R Z3051 u115 115),(R Z3051 u115 115)⟩⟩,⟨⟨(R Z772 u75 75),Z5142,(R Z772 u75 75),(R Z772 u75 75)⟩,⟨(R u96 Z1646 96),Z5779,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2378 112),Z6704,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3249,(R Z7379 u75 75),Z3249,Z3249⟩⟩⟩,⟨⟨⟨(R (R (R Z270 u2 2) u5 5) u134 134),Z3760,Z7555,(R (R (R Z270 u2 2) u5 5) u134 134)⟩,⟨(R (R Z1145 u85 85) u118 118),Z5312,(R (R Z1145 u85 85) u118 118),(R (R Z1145 u85 85) u118 118)⟩,⟨(R Z1972 u98 98),Z6076,(R Z1972 u98 98),(R Z1972 u98 98)⟩,⟨(R Z2675 u115 115),Z7026,(R Z2675 u115 115),(R Z2675 u115 115)⟩⟩,⟨⟨Z459,Z4720,Z7822,Z459⟩,⟨(R u89 Z1336 89),Z5486,(R u89 Z1336 89),(R u89 Z1336 89)⟩,⟨Z2122,(R Z6262 u75 75),Z2122,Z2122⟩,⟨(R u113 (R u89 Z2939 89) 113),Z7150,(R u113 (R u89 Z2939 89) 113),(R u113 (R u89 Z2939 89) 113)⟩⟩,⟨⟨Z657,Z5001,Z657,Z657⟩,⟨(R u32 Z1520 32),Z5679,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u112 Z2285 112),Z6433,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3101,Z7277,Z3101,Z3101⟩⟩,⟨⟨(R (R (R (R Z907 u2 2) u17 17) u50 50) u146 146),Z5174,(R (R (R (R Z907 u2 2) u17 17) u50 50) u146 146),(R (R (R (R Z907 u2 2) u17 17) u50 50) u146 146)⟩,⟨(R u34 Z1723 34),Z5809,(R u34 Z1723 34),(R u34 Z1723 34)⟩,⟨(R Z2427 u175 175),Z6900,(R Z2427 u175 175),(R Z2427 u175 175)⟩,⟨(R u112 (R u96 Z3306 96) 112),Z7403,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩⟩,⟨⟨⟨Z295,Z3864,Z7610,Z295⟩,⟨Z1191,Z5380,Z1191,Z1191⟩,⟨Z2004,Z6116,Z2004,Z2004⟩,⟨(R (R u54 (R (R Z2759 u50 50) u53 53) 54) u182 182),Z7052,(R (R u54 (R (R Z2759 u50 50) u53 53) 54) u182 182),(R (R u54 (R (R Z2759 u50 50) u53 53) 54) u182 182)⟩⟩,⟨⟨Z499,Z4769,Z499,Z499⟩,⟨Z1369,Z5514,Z1369,Z1369⟩,⟨Z2159,Z6296,Z2159,Z2159⟩,⟨Z2987,(R Z7180 u75 75),Z2987,Z2987⟩⟩,⟨⟨Z694,Z5065,Z694,Z694⟩,⟨(R u96 Z1558 96),Z5724,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2315,Z6588,Z2315,Z2315⟩,⟨Z3147,(R Z7306 u75 75),Z3147,Z3147⟩⟩,⟨⟨(R u3 Z942 3),Z5217,(R u3 Z942 3),(R u3 Z942 3)⟩,⟨(R u34 Z1819 34),Z5847,(R u34 Z1819 34),(R u34 Z1819 34)⟩,⟨(R u48 Z2465 48),(R Z6928 u75 75),(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3434,Z7454,Z3434,Z3434⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z3452,Z7460,(R u65 Z23 65)⟩,⟨(R (R (R Z986 u67 67) u81 81) u115 115),Z5224,(R (R (R Z986 u67 67) u81 81) u115 115),(R (R (R Z986 u67 67) u81 81) u115 115)⟩,⟨(R u34 Z1832 34),Z5853,(R u34 Z1832 34),(R u34 Z1832 34)⟩,⟨(R u112 Z2473 112),Z6933,(R u112 Z2473 112),(R u112 Z2473 112)⟩⟩,⟨⟨Z300,Z3877,Z7616,Z300⟩,⟨(R Z1196 u85 85),Z5389,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨Z2015,Z6134,Z2015,Z2015⟩,⟨Z2807,(R Z7060 u75 75),Z2807,Z2807⟩⟩,⟨⟨Z505,Z4783,Z505,Z505⟩,⟨(R Z1383 u25 25),Z5540,(R Z1383 u25 25),(R Z1383 u25 25)⟩,⟨Z2172,Z6314,Z2172,Z2172⟩,⟨Z2992,(R Z7186 u75 75),Z2992,Z2992⟩⟩,⟨⟨Z706,Z5070,Z706,Z706⟩,⟨(R u32 Z1574 32),Z5733,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨Z2328,Z6600,Z2328,Z2328⟩,⟨Z3155,(R Z7314 u75 75),Z3155,Z3155⟩⟩⟩,⟨⟨⟨(R u3 (R u1 Z104 1) 3),Z3589,Z7492,(R u3 (R u1 Z104 1) 3)⟩,⟨(R u68 Z1025 68),Z5259,(R u68 Z1025 68),(R u68 Z1025 68)⟩,⟨Z1899,Z5883,Z1899,Z1899⟩,⟨(R u113 Z2509 113),Z6964,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R Z347 u67 67),Z4148,Z7776,(R Z347 u67 67)⟩,⟨(R u96 Z1236 96),Z5423,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u48 Z2035 48),(R Z6172 u75 75),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R Z2835 u115 115),Z7082,(R Z2835 u115 115),(R Z2835 u115 115)⟩⟩,⟨⟨(R u3 Z532 3),Z4871,(R u3 Z532 3),(R u3 Z532 3)⟩,⟨(R u32 Z1432 32),Z5581,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2218,Z6348,Z2218,Z2218⟩,⟨Z3028,Z7209,Z3028,Z3028⟩⟩,⟨⟨Z741,Z5114,Z741,Z741⟩,⟨(R u96 Z1606 96),Z5758,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2350 48),Z6660,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3222,(R Z7366 u75 75),Z3222,Z3222⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3688,Z7540,(R u65 Z225 65)⟩,⟨(R u54 (R u21 Z1102 21) 54),Z5290,(R u54 (R u21 Z1102 21) 54),(R u54 (R u21 Z1102 21) 54)⟩,⟨(R u54 (R u34 Z1930 34) 54),Z6045,(R u54 (R u34 Z1930 34) 54),(R u54 (R u34 Z1930 34) 54)⟩,⟨(R (R (R Z2651 u50 50) u51 51) u180 180),Z7013,(R (R (R Z2651 u50 50) u51 51) u180 180),(R (R (R Z2651 u50 50) u51 51) u180 180)⟩⟩,⟨⟨(R u68 Z386 68),Z4528,Z7800,(R u68 Z386 68)⟩,⟨(R u89 (R Z1302 u81 81) 89),Z5463,(R u89 (R Z1302 u81 81) 89),(R u89 (R Z1302 u81 81) 89)⟩,⟨(R u112 Z2074 112),Z6224,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z2891,Z7137,Z2891,Z2891⟩⟩,⟨⟨(R (R (R Z643 u5 5) u9 9) u141 141),Z4906,(R (R (R Z643 u5 5) u9 9) u141 141),(R (R (R Z643 u5 5) u9 9) u141 141)⟩,⟨Z1482,Z5643,Z1482,Z1482⟩,⟨(R u48 Z2255 48),Z6398,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3060,Z7262,Z3060,Z3060⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5147,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u96 Z1651 96),Z5788,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2389 112),(R Z6885 u75 75),(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3258,(R Z7385 u75 75),Z3258,Z3258⟩⟩⟩,⟨⟨⟨Z281,Z3827,Z7597,Z281⟩,⟨(R u21 Z1152 21),Z5362,(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨Z1977,Z6096,Z1977,Z1977⟩,⟨(R u113 Z2718 113),(R Z7037 u75 75),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R (R (R Z481 u2 2) u9 9) u138 138),Z4749,Z7837,(R (R (R Z481 u2 2) u9 9) u138 138)⟩,⟨(R u89 Z1341 89),Z5495,(R u89 Z1341 89),(R u89 Z1341 89)⟩,⟨Z2136,(R Z6272 u75 75),Z2136,Z2136⟩,⟨Z2965,Z7156,Z2965,Z2965⟩⟩,⟨⟨Z666,Z5050,Z666,Z666⟩,⟨(R u32 Z1531 32),Z5702,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2301,Z6446,Z2301,Z2301⟩,⟨Z3109,Z7287,Z3109,Z3109⟩⟩,⟨⟨Z925,Z5186,Z925,Z925⟩,⟨Z1765,Z5815,Z1765,Z1765⟩,⟨(R u112 Z2432 112),Z6910,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3335,Z7409,Z3335,Z3335⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u81 81),Z3460,Z7465,(R (R (R u65 Z34 65) u67 67) u81 81)⟩,⟨Z1002,Z5231,Z1002,Z1002⟩,⟨Z1852,Z5860,Z1852,Z1852⟩,⟨(R u112 Z2477 112),Z6944,(R u112 Z2477 112),(R u112 Z2477 112)⟩⟩,⟨⟨Z308,Z3881,Z7621,Z308⟩,⟨(R Z1200 u85 85),Z5404,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨Z2019,Z6142,Z2019,Z2019⟩,⟨(R (R (R Z2813 u51 51) u53 53) u183 183),(R Z7065 u75 75),(R (R (R Z2813 u51 51) u53 53) u183 183),(R (R (R Z2813 u51 51) u53 53) u183 183)⟩⟩,⟨⟨Z509,Z4808,Z509,Z509⟩,⟨(R u89 Z1399 89),Z5557,(R u89 Z1399 89),(R u89 Z1399 89)⟩,⟨(R Z2186 u98 98),Z6320,(R Z2186 u98 98),(R Z2186 u98 98)⟩,⟨Z2996,Z7193,Z2996,Z2996⟩⟩,⟨⟨Z718,Z5083,Z718,Z718⟩,⟨(R u32 Z1578 32),Z5743,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2335,Z6608,Z2335,Z2335⟩,⟨(R u54 Z3163 54),(R Z7319 u75 75),(R u54 Z3163 54),(R u54 Z3163 54)⟩⟩⟩,⟨⟨⟨(R u68 Z182 68),Z3614,Z7497,(R u68 Z182 68)⟩,⟨Z1030,Z5263,Z1030,Z1030⟩,⟨Z1907,Z5930,Z1907,Z1907⟩,⟨(R (R u113 (R Z2521 u81 81) 113) u115 115),Z6969,(R (R u113 (R Z2521 u81 81) 113) u115 115),(R (R u113 (R Z2521 u81 81) 113) u115 115)⟩⟩,⟨⟨(R Z352 u67 67),Z4224,Z7781,(R Z352 u67 67)⟩,⟨(R u96 Z1244 96),Z5429,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u48 Z2044 48),Z6178,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z2840,Z7091,Z2840,Z2840⟩⟩,⟨⟨Z588,Z4878,Z588,Z588⟩,⟨(R u96 Z1446 96),Z5585,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2232,Z6365,Z2232,Z2232⟩,⟨Z3037,Z7214,Z3037,Z3037⟩⟩,⟨⟨Z747,Z5127,Z747,Z747⟩,⟨(R u32 Z1629 32),Z5765,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2360 48),Z6672,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3228,(R Z7370 u75 75),Z3228,Z3228⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3719,Z7545,(R u65 Z238 65)⟩,⟨(R u54 Z1114 54),Z5303,(R u54 Z1114 54),(R u54 Z1114 54)⟩,⟨(R u34 Z1937 34),Z6050,(R u34 Z1937 34),(R u34 Z1937 34)⟩,⟨Z2668,Z7018,Z2668,Z2668⟩⟩,⟨⟨Z403,Z4620,Z7807,Z403⟩,⟨Z1307,Z5474,Z1307,Z1307⟩,⟨(R (R (R Z2105 u9 9) u33 33) u169 169),(R Z6236 u75 75),(R (R (R Z2105 u9 9) u33 33) u169 169),(R (R (R Z2105 u9 9) u33 33) u169 169)⟩,⟨(R u113 Z2927 113),Z7142,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z648,Z4925,Z648,Z648⟩,⟨(R u89 Z1499 89),Z5652,(R u89 Z1499 89),(R u89 Z1499 89)⟩,⟨(R u112 Z2269 112),Z6415,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3078,Z7266,Z3078,Z3078⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5160,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u96 Z1655 96),Z5798,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u48 Z2404 48),Z6892,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3262,(R Z7393 u75 75),Z3262,Z3262⟩⟩⟩,⟨⟨⟨Z288,Z3832,Z7602,Z288⟩,⟨(R u21 Z1163 21),Z5370,(R u21 Z1163 21),(R u21 Z1163 21)⟩,⟨Z1989,Z6103,Z1989,Z1989⟩,⟨(R u54 Z2748 54),Z7044,(R u54 Z2748 54),(R u54 Z2748 54)⟩⟩,⟨⟨Z489,Z4757,Z489,Z489⟩,⟨Z1348,Z5501,Z1348,Z1348⟩,⟨(R u34 Z2145 34),(R Z6284 u75 75),(R u34 Z2145 34),(R u34 Z2145 34)⟩,⟨(R (R (R Z2971 u50 50) u57 57) u186 186),Z7167,(R (R (R Z2971 u50 50) u57 57) u186 186),(R (R (R Z2971 u50 50) u57 57) u186 186)⟩⟩,⟨⟨Z670,Z5058,Z670,Z670⟩,⟨(R u32 Z1535 32),Z5707,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2306,Z6572,Z2306,Z2306⟩,⟨(R (R (R Z3127 u53 53) u57 57) u189 189),(R Z7298 u75 75),(R (R (R Z3127 u53 53) u57 57) u189 189),(R (R (R Z3127 u53 53) u57 57) u189 189)⟩⟩,⟨⟨(R Z930 u81 81),Z5197,(R Z930 u81 81),(R Z930 u81 81)⟩,⟨(R (R (R Z1786 u33 33) u51 51) u163 163),Z5831,(R (R (R Z1786 u33 33) u51 51) u163 163),(R (R (R Z1786 u33 33) u51 51) u163 163)⟩,⟨(R u112 Z2436 112),Z6916,(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3392,Z7416,Z3392,Z3392⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z66 65),Z3509,Z7471,(R u65 Z66 65)⟩,⟨Z1016,Z5240,Z1016,Z1016⟩,⟨(R u68 Z1864 68),Z5865,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u112 Z2481 112),Z6951,(R u112 Z2481 112),(R u112 Z2481 112)⟩⟩,⟨⟨Z320,Z3885,Z7631,Z320⟩,⟨(R u32 Z1215 32),Z5411,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2023,Z6156,Z2023,Z2023⟩,⟨Z2821,Z7069,Z2821,Z2821⟩⟩,⟨⟨Z518,Z4831,Z518,Z518⟩,⟨(R u32 Z1414 32),Z5563,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2201,Z6328,Z2201,Z2201⟩,⟨Z3005,Z7198,Z3005,Z3005⟩⟩,⟨⟨Z723,Z5098,Z723,Z723⟩,⟨(R u32 Z1582 32),Z5747,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨Z2341,Z6628,Z2341,Z2341⟩,⟨(R u54 Z3175 54),(R Z7326 u75 75),(R u54 Z3175 54),(R u54 Z3175 54)⟩⟩⟩,⟨⟨⟨(R u68 Z186 68),Z3618,Z7531,(R u68 Z186 68)⟩,⟨(R u21 Z1044 21),Z5267,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨Z1918,Z5951,Z1918,Z1918⟩,⟨(R (R Z2574 u98 98) u118 118),Z7003,(R (R Z2574 u98 98) u118 118),(R (R Z2574 u98 98) u118 118)⟩⟩,⟨⟨(R Z374 u4 4),Z4248,Z7786,(R Z374 u4 4)⟩,⟨(R u89 Z1283 89),Z5445,(R u89 Z1283 89),(R u89 Z1283 89)⟩,⟨(R u48 Z2050 48),Z6203,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u54 Z2852 54),Z7098,(R u54 Z2852 54),(R u54 Z2852 54)⟩⟩,⟨⟨(R u68 Z611 68),Z4894,(R u68 Z611 68),(R u68 Z611 68)⟩,⟨(R u96 Z1456 96),Z5604,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R Z2239 u75 75),Z6372,(R Z2239 u75 75),(R Z2239 u75 75)⟩,⟨(R Z3047 u115 115),Z7221,(R Z3047 u115 115),(R Z3047 u115 115)⟩⟩,⟨⟨Z765,Z5139,Z765,Z765⟩,⟨(R u96 Z1643 96),Z5772,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2375 112),Z6696,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3235,(R Z7375 u75 75),Z3235,Z3235⟩⟩⟩,⟨⟨⟨Z262,Z3741,Z7550,Z262⟩,⟨(R Z1142 u85 85),Z5308,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨Z1954,Z6070,Z1954,Z1954⟩,⟨Z2672,Z7023,Z2672,Z2672⟩⟩,⟨⟨(R u89 (R u65 Z449 65) 89),Z4676,Z7817,(R u89 (R u65 Z449 65) 89)⟩,⟨(R Z1329 u25 25),Z5479,(R Z1329 u25 25),(R Z1329 u25 25)⟩,⟨Z2110,(R Z6244 u75 75),Z2110,Z2110⟩,⟨(R u113 (R u89 Z2934 89) 113),Z7146,(R u113 (R u89 Z2934 89) 113),(R u113 (R u89 Z2934 89) 113)⟩⟩,⟨⟨Z653,Z4935,Z653,Z653⟩,⟨Z1508,Z5670,Z1508,Z1508⟩,⟨(R u112 Z2279 112),Z6422,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3093,Z7272,Z3093,Z3093⟩⟩,⟨⟨Z883,Z5167,Z883,Z883⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5805,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u48 Z2409 48),Z6897,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R Z7397 u75 75),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩⟩,⟨⟨⟨Z292,Z3861,Z7606,Z292⟩,⟨Z1180,Z5374,Z1180,Z1180⟩,⟨Z1993,Z6110,Z1993,Z1993⟩,⟨(R (R u54 (R (R Z2755 u50 50) u53 53) 54) u182 182),Z7049,(R (R u54 (R (R Z2755 u50 50) u53 53) 54) u182 182),(R (R u54 (R (R Z2755 u50 50) u53 53) 54) u182 182)⟩⟩,⟨⟨Z496,Z4763,Z496,Z496⟩,⟨Z1353,Z5505,Z1353,Z1353⟩,⟨(R u34 Z2154 34),Z6293,(R u34 Z2154 34),(R u34 Z2154 34)⟩,⟨Z2984,(R Z7174 u75 75),Z2984,Z2984⟩⟩,⟨⟨Z678,Z5062,Z678,Z678⟩,⟨(R u96 Z1549 96),Z5721,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2312,Z6576,Z2312,Z2312⟩,⟨Z3141,(R Z7303 u75 75),Z3141,Z3141⟩⟩,⟨⟨(R Z934 u81 81),Z5212,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨(R (R Z1815 u67 67) u115 115),Z5836,(R (R Z1815 u67 67) u115 115),(R (R Z1815 u67 67) u115 115)⟩,⟨(R u48 Z2460 48),(R Z6924 u75 75),(R u48 Z2460 48),(R u48 Z2460 48)⟩,⟨Z3397,Z7421,Z3397,Z3397⟩⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z100 1) 3),Z3515,Z7477,(R u3 (R u1 Z100 1) 3)⟩,⟨(R u68 Z1021 68),Z5253,(R u68 Z1021 68),(R u68 Z1021 68)⟩,⟨(R (R (R Z1892 u33 33) u53 53) u165 165),Z5869,(R (R (R Z1892 u33 33) u53 53) u165 165),(R (R (R Z1892 u33 33) u53 53) u165 165)⟩,⟨(R u112 Z2485 112),Z6956,(R u112 Z2485 112),(R u112 Z2485 112)⟩⟩,⟨⟨Z336,Z4032,Z7772,Z336⟩,⟨(R u32 Z1221 32),Z5416,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2027,Z6164,Z2027,Z2027⟩,⟨Z2828,Z7078,Z2828,Z2828⟩⟩,⟨⟨Z522,Z4854,Z522,Z522⟩,⟨(R u32 Z1425 32),Z5570,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2209,Z6340,Z2209,Z2209⟩,⟨(R (R (R Z3020 u51 51) u57 57) u187 187),Z7202,(R (R (R Z3020 u51 51) u57 57) u187 187),(R (R (R Z3020 u51 51) u57 57) u187 187)⟩⟩,⟨⟨Z737,Z5104,Z737,Z737⟩,⟨(R u96 Z1602 96),Z5751,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨Z2345,Z6643,Z2345,Z2345⟩,⟨(R Z3206 u118 118),(R Z7331 u75 75),(R Z3206 u118 118),(R Z3206 u118 118)⟩⟩⟩,⟨⟨⟨(R u68 (R Z190 u67 67) 68),Z3656,Z7536,(R u68 (R Z190 u67 67) 68)⟩,⟨(R (R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53) u149 149),Z5283,(R (R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53) u149 149),(R (R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53) u149 149)⟩,⟨Z1923,(R Z6038 u75 75),Z1923,Z1923⟩,⟨Z2647,Z7008,Z2647,Z2647⟩⟩,⟨⟨(R Z379 u4 4),Z4396,Z7795,(R Z379 u4 4)⟩,⟨(R u89 Z1290 89),Z5458,(R u89 Z1290 89),(R u89 Z1290 89)⟩,⟨(R u112 Z2065 112),Z6212,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2873,Z7103,Z2873,Z2873⟩⟩,⟨⟨Z622,Z4900,Z622,Z622⟩,⟨(R u21 Z1474 21),Z5622,(R u21 Z1474 21),(R u21 Z1474 21)⟩,⟨(R u48 Z2247 48),Z6388,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3052,Z7257,Z3052,Z3052⟩⟩,⟨⟨(R Z773 u75 75),Z5143,(R Z773 u75 75),(R Z773 u75 75)⟩,⟨(R u96 Z1647 96),Z5784,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2385 112),Z6708,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3250,(R Z7380 u75 75),Z3250,Z3250⟩⟩⟩,⟨⟨⟨(R (R (R Z272 u2 2) u5 5) u134 134),Z3761,Z7561,(R (R (R Z272 u2 2) u5 5) u134 134)⟩,⟨(R (R Z1146 u85 85) u118 118),Z5323,(R (R Z1146 u85 85) u118 118),(R (R Z1146 u85 85) u118 118)⟩,⟨(R (R Z1973 u98 98) u118 118),Z6078,(R (R Z1973 u98 98) u118 118),(R (R Z1973 u98 98) u118 118)⟩,⟨(R Z2676 u115 115),Z7031,(R Z2676 u115 115),(R Z2676 u115 115)⟩⟩,⟨⟨Z471,Z4732,Z7827,Z471⟩,⟨(R u89 Z1337 89),Z5487,(R u89 Z1337 89),(R u89 Z1337 89)⟩,⟨Z2131,(R Z6264 u75 75),Z2131,Z2131⟩,⟨Z2946,Z7151,Z2946,Z2946⟩⟩,⟨⟨Z660,Z5007,Z660,Z660⟩,⟨(R u32 Z1521 32),Z5692,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u112 Z2286 112),Z6434,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3103,Z7279,Z3103,Z3103⟩⟩,⟨⟨(R (R (R (R Z908 u2 2) u17 17) u50 50) u146 146),Z5178,(R (R (R (R Z908 u2 2) u17 17) u50 50) u146 146),(R (R (R (R Z908 u2 2) u17 17) u50 50) u146 146)⟩,⟨(R (R (R u34 (R Z1733 u33 33) 34) u50 50) u162 162),Z5811,(R (R (R u34 (R Z1733 u33 33) 34) u50 50) u162 162),(R (R (R u34 (R Z1733 u33 33) 34) u50 50) u162 162)⟩,⟨(R u112 Z2428 112),(R Z6901 u75 75),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨(R u112 (R u96 Z3309 96) 112),Z7404,(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩⟩,⟨⟨⟨Z296,Z3873,Z7611,Z296⟩,⟨Z1192,Z5381,Z1192,Z1192⟩,⟨Z2009,Z6117,Z2009,Z2009⟩,⟨Z2787,(R Z7053 u75 75),Z2787,Z2787⟩⟩,⟨⟨Z501,Z4773,Z501,Z501⟩,⟨Z1370,Z5519,Z1370,Z1370⟩,⟨Z2165,Z6297,Z2165,Z2165⟩,⟨Z2988,(R Z7181 u75 75),Z2988,Z2988⟩⟩,⟨⟨Z695,Z5066,Z695,Z695⟩,⟨(R u96 Z1559 96),Z5727,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2318,Z6592,Z2318,Z2318⟩,⟨Z3151,(R Z7307 u75 75),Z3151,Z3151⟩⟩,⟨⟨(R u3 Z953 3),Z5218,(R u3 Z953 3),(R u3 Z953 3)⟩,⟨(R u34 Z1820 34),Z5848,(R u34 Z1820 34),(R u34 Z1820 34)⟩,⟨(R u48 Z2466 48),(R Z6929 u75 75),(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3436,Z7455,Z3436,Z3436⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),Z3455,Z7461,(R u65 Z28 65)⟩,⟨(R (R (R Z988 u67 67) u81 81) u115 115),Z5227,(R (R (R Z988 u67 67) u81 81) u115 115),(R (R (R Z988 u67 67) u81 81) u115 115)⟩,⟨(R Z1843 u4 4),Z5857,(R Z1843 u4 4),(R Z1843 u4 4)⟩,⟨(R u112 Z2474 112),Z6937,(R u112 Z2474 112),(R u112 Z2474 112)⟩⟩,⟨⟨(R u3 Z305 3),Z3878,Z7617,(R u3 Z305 3)⟩,⟨(R Z1197 u85 85),Z5393,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨Z2016,Z6136,Z2016,Z2016⟩,⟨(R (R (R Z2808 u51 51) u53 53) u183 183),(R Z7061 u75 75),(R (R (R Z2808 u51 51) u53 53) u183 183),(R (R (R Z2808 u51 51) u53 53) u183 183)⟩⟩,⟨⟨Z506,Z4802,Z506,Z506⟩,⟨(R u89 Z1388 89),Z5541,(R u89 Z1388 89),(R u89 Z1388 89)⟩,⟨(R Z2183 u98 98),Z6315,(R Z2183 u98 98),(R Z2183 u98 98)⟩,⟨Z2993,(R Z7187 u75 75),Z2993,Z2993⟩⟩,⟨⟨Z707,Z5071,Z707,Z707⟩,⟨(R u32 Z1575 32),Z5734,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2329,Z6602,Z2329,Z2329⟩,⟨Z3156,(R Z7316 u75 75),Z3156,Z3156⟩⟩⟩,⟨⟨⟨(R u68 Z179 68),Z3591,Z7493,(R u68 Z179 68)⟩,⟨(R u68 Z1027 68),Z5260,(R u68 Z1027 68),(R u68 Z1027 68)⟩,⟨Z1900,Z5887,Z1900,Z1900⟩,⟨(R u113 Z2515 113),Z6965,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R Z348 u67 67),Z4172,Z7778,(R Z348 u67 67)⟩,⟨(R u96 Z1238 96),Z5426,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u48 Z2038 48),Z6174,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R Z2836 u115 115),Z7086,(R Z2836 u115 115),(R Z2836 u115 115)⟩⟩,⟨⟨Z565,Z4873,Z565,Z565⟩,⟨(R u96 Z1440 96),Z5582,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2223,Z6349,Z2223,Z2223⟩,⟨Z3031,Z7211,Z3031,Z3031⟩⟩,⟨⟨Z742,Z5116,Z742,Z742⟩,⟨(R u96 Z1607 96),Z5759,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u48 Z2351 48),Z6664,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3223,(R Z7367 u75 75),Z3223,Z3223⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3708,Z7542,(R u65 Z227 65)⟩,⟨(R u54 (R u21 Z1104 21) 54),Z5291,(R u54 (R u21 Z1104 21) 54),(R u54 (R u21 Z1104 21) 54)⟩,⟨(R u34 Z1931 34),Z6046,(R u34 Z1931 34),(R u34 Z1931 34)⟩,⟨(R (R (R Z2652 u50 50) u51 51) u180 180),Z7014,(R (R (R Z2652 u50 50) u51 51) u180 180),(R (R (R Z2652 u50 50) u51 51) u180 180)⟩⟩,⟨⟨(R u68 Z391 68),Z4536,Z7801,(R u68 Z391 68)⟩,⟨(R u89 (R Z1304 u81 81) 89),Z5464,(R u89 (R Z1304 u81 81) 89),(R u89 (R Z1304 u81 81) 89)⟩,⟨(R u112 Z2076 112),Z6228,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R Z2892 u118 118),Z7138,(R Z2892 u118 118),(R Z2892 u118 118)⟩⟩,⟨⟨(R (R (R Z644 u5 5) u9 9) u141 141),Z4910,(R (R (R Z644 u5 5) u9 9) u141 141),(R (R (R Z644 u5 5) u9 9) u141 141)⟩,⟨(R u21 Z1486 21),Z5647,(R u21 Z1486 21),(R u21 Z1486 21)⟩,⟨(R u48 Z2259 48),Z6400,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3061,Z7263,Z3061,Z3061⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5152,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1652 96),Z5792,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2390 112),Z6886,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3259,(R Z7386 u75 75),Z3259,Z3259⟩⟩⟩,⟨⟨⟨Z282,Z3829,Z7598,Z282⟩,⟨(R u21 Z1160 21),Z5363,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨Z1978,Z6100,Z1978,Z1978⟩,⟨(R u113 Z2719 113),Z7038,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R (R (R Z484 u2 2) u9 9) u138 138),Z4751,Z7851,(R (R (R Z484 u2 2) u9 9) u138 138)⟩,⟨(R u89 Z1342 89),Z5496,(R u89 Z1342 89),(R u89 Z1342 89)⟩,⟨(R u34 Z2138 34),(R Z6278 u75 75),(R u34 Z2138 34),(R u34 Z2138 34)⟩,⟨(R (R (R Z2967 u50 50) u57 57) u186 186),Z7157,(R (R (R Z2967 u50 50) u57 57) u186 186),(R (R (R Z2967 u50 50) u57 57) u186 186)⟩⟩,⟨⟨Z667,Z5053,Z667,Z667⟩,⟨(R u32 Z1532 32),Z5703,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2302,Z6448,Z2302,Z2302⟩,⟨Z3115,Z7288,Z3115,Z3115⟩⟩,⟨⟨Z926,Z5188,Z926,Z926⟩,⟨(R u3 Z1772 3),Z5816,(R u3 Z1772 3),(R u3 Z1772 3)⟩,⟨(R u112 Z2433 112),Z6913,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3337,Z7410,Z3337,Z3337⟩⟩⟩⟩,⟨⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3462,Z7466,(R u68 (R u65 Z62 65) 68)⟩,⟨(R Z1010 u4 4),Z5233,(R Z1010 u4 4),(R Z1010 u4 4)⟩,⟨(R u68 Z1853 68),Z5862,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u112 Z2478 112),Z6945,(R u112 Z2478 112),(R u112 Z2478 112)⟩⟩,⟨⟨Z309,Z3882,Z7627,Z309⟩,⟨(R u32 Z1206 32),Z5405,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z2020,Z6144,Z2020,Z2020⟩,⟨Z2815,(R Z7066 u75 75),Z2815,Z2815⟩⟩,⟨⟨Z510,Z4809,Z510,Z510⟩,⟨(R u89 Z1401 89),Z5558,(R u89 Z1401 89),(R u89 Z1401 89)⟩,⟨(R Z2187 u98 98),Z6322,(R Z2187 u98 98),(R Z2187 u98 98)⟩,⟨Z2997,Z7194,Z2997,Z2997⟩⟩,⟨⟨Z719,Z5091,Z719,Z719⟩,⟨(R u32 Z1579 32),Z5744,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨Z2338,Z6616,Z2338,Z2338⟩,⟨Z3165,(R Z7323 u75 75),Z3165,Z3165⟩⟩⟩,⟨⟨⟨(R u68 Z183 68),Z3615,Z7498,(R u68 Z183 68)⟩,⟨(R u68 Z1031 68),Z5264,(R u68 Z1031 68),(R u68 Z1031 68)⟩,⟨Z1911,Z5942,Z1911,Z1911⟩,⟨(R u113 Z2550 113),Z6970,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z353,Z4232,Z7783,Z353⟩,⟨(R u96 Z1245 96),Z5430,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u48 Z2045 48),Z6182,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R u54 Z2841 54),Z7092,(R u54 Z2841 54),(R u54 Z2841 54)⟩⟩,⟨⟨(R Z590 u4 4),Z4879,(R Z590 u4 4),(R Z590 u4 4)⟩,⟨(R u96 Z1450 96),Z5586,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2236,Z6368,Z2236,Z2236⟩,⟨Z3041,Z7218,Z3041,Z3041⟩⟩,⟨⟨Z748,Z5131,Z748,Z748⟩,⟨(R u32 Z1631 32),Z5768,(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨(R u48 Z2361 48),Z6689,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3229,(R Z7371 u75 75),Z3229,Z3229⟩⟩⟩,⟨⟨⟨(R Z244 u85 85),Z3724,Z7546,(R Z244 u85 85)⟩,⟨(R u54 Z1115 54),Z5304,(R u54 Z1115 54),(R u54 Z1115 54)⟩,⟨(R u54 (R u34 Z1941 34) 54),Z6052,(R u54 (R u34 Z1941 34) 54),(R u54 (R u34 Z1941 34) 54)⟩,⟨Z2669,Z7019,Z2669,Z2669⟩⟩,⟨⟨(R u65 Z437 65),Z4628,Z7812,(R u65 Z437 65)⟩,⟨Z1325,Z5476,Z1325,Z1325⟩,⟨(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169),(R Z6238 u75 75),(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169)⟩,⟨(R u113 (R u89 Z2928 89) 113),Z7143,(R u113 (R u89 Z2928 89) 113),(R u113 (R u89 Z2928 89) 113)⟩⟩,⟨⟨Z650,Z4926,Z650,Z650⟩,⟨Z1502,Z5658,Z1502,Z1502⟩,⟨(R u112 Z2273 112),Z6416,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3080,Z7268,Z3080,Z3080⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5161,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u96 Z1656 96),Z5799,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u48 Z2405 48),Z6893,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3264,(R Z7394 u75 75),Z3264,Z3264⟩⟩⟩,⟨⟨⟨Z289,Z3858,Z7603,Z289⟩,⟨(R u21 Z1164 21),Z5371,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨Z1990,Z6104,Z1990,Z1990⟩,⟨(R u54 Z2749 54),Z7045,(R u54 Z2749 54),(R u54 Z2749 54)⟩⟩,⟨⟨Z491,Z4759,Z491,Z491⟩,⟨Z1349,Z5502,Z1349,Z1349⟩,⟨Z2146,(R Z6288 u75 75),Z2146,Z2146⟩,⟨Z2978,Z7170,Z2978,Z2978⟩⟩,⟨⟨Z671,Z5059,Z671,Z671⟩,⟨(R u96 Z1546 96),Z5712,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2308,Z6573,Z2308,Z2308⟩,⟨(R (R (R Z3130 u53 53) u57 57) u189 189),(R Z7299 u75 75),(R (R (R Z3130 u53 53) u57 57) u189 189),(R (R (R Z3130 u53 53) u57 57) u189 189)⟩⟩,⟨⟨(R Z931 u81 81),Z5203,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨Z1796,Z5832,Z1796,Z1796⟩,⟨(R u112 Z2437 112),(R Z6918 u75 75),(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3393,Z7417,Z3393,Z3393⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z3510,Z7472,(R u65 Z67 65)⟩,⟨Z1017,Z5242,Z1017,Z1017⟩,⟨(R Z1865 u98 98),Z5866,(R Z1865 u98 98),(R Z1865 u98 98)⟩,⟨(R u112 Z2482 112),Z6952,(R u112 Z2482 112),(R u112 Z2482 112)⟩⟩,⟨⟨Z329,Z3886,Z7632,Z329⟩,⟨(R u32 Z1216 32),Z5413,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2024,Z6158,Z2024,Z2024⟩,⟨Z2822,Z7073,Z2822,Z2822⟩⟩,⟨⟨Z519,Z4848,Z519,Z519⟩,⟨(R u32 Z1419 32),Z5564,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2203,Z6334,Z2203,Z2203⟩,⟨Z3006,Z7199,Z3006,Z3006⟩⟩,⟨⟨Z724,Z5100,Z724,Z724⟩,⟨(R u96 Z1599 96),Z5748,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨Z2342,Z6630,Z2342,Z2342⟩,⟨(R u54 Z3176 54),(R Z7328 u75 75),(R u54 Z3176 54),(R u54 Z3176 54)⟩⟩⟩,⟨⟨⟨(R u68 Z187 68),Z3619,Z7532,(R u68 Z187 68)⟩,⟨(R (R (R u21 (R Z1064 u17 17) 21) u53 53) u149 149),Z5272,(R (R (R u21 (R Z1064 u17 17) 21) u53 53) u149 149),(R (R (R u21 (R Z1064 u17 17) 21) u53 53) u149 149)⟩,⟨Z1919,Z6030,Z1919,Z1919⟩,⟨Z2628,Z7005,Z2628,Z2628⟩⟩,⟨⟨(R Z375 u4 4),Z4288,Z7791,(R Z375 u4 4)⟩,⟨(R u89 Z1284 89),Z5450,(R u89 Z1284 89),(R u89 Z1284 89)⟩,⟨(R u112 Z2058 112),Z6204,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R u54 Z2853 54),Z7099,(R u54 Z2853 54),(R u54 Z2853 54)⟩⟩,⟨⟨(R Z614 u75 75),Z4896,(R Z614 u75 75),(R Z614 u75 75)⟩,⟨(R u96 Z1457 96),Z5608,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R Z2240 u75 75),Z6376,(R Z2240 u75 75),(R Z2240 u75 75)⟩,⟨(R Z3049 u115 115),Z7223,(R Z3049 u115 115),(R Z3049 u115 115)⟩⟩,⟨⟨Z770,Z5140,Z770,Z770⟩,⟨(R u96 Z1644 96),Z5775,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2376 112),Z6698,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3236,(R Z7376 u75 75),Z3236,Z3236⟩⟩⟩,⟨⟨⟨Z263,Z3758,Z7551,Z263⟩,⟨(R (R Z1143 u85 85) u118 118),Z5309,(R (R Z1143 u85 85) u118 118),(R (R Z1143 u85 85) u118 118)⟩,⟨Z1959,Z6072,Z1959,Z1959⟩,⟨Z2673,Z7024,Z2673,Z2673⟩⟩,⟨⟨(R u65 Z450 65),Z4692,Z7819,(R u65 Z450 65)⟩,⟨Z1333,Z5480,Z1333,Z1333⟩,⟨Z2113,(R Z6258 u75 75),Z2113,Z2113⟩,⟨(R u113 Z2936 113),Z7148,(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨Z654,Z4957,Z654,Z654⟩,⟨(R u89 Z1511 89),Z5671,(R u89 Z1511 89),(R u89 Z1511 89)⟩,⟨(R u112 Z2280 112),Z6424,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3099,Z7274,Z3099,Z3099⟩⟩,⟨⟨Z894,Z5172,Z894,Z894⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5807,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u48 Z2410 48),Z6898,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨(R u48 (R u32 Z3284 32) 48),Z7398,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩⟩,⟨⟨⟨Z293,Z3862,Z7608,Z293⟩,⟨Z1181,Z5375,Z1181,Z1181⟩,⟨Z1996,Z6112,Z1996,Z1996⟩,⟨(R (R u54 (R (R Z2756 u50 50) u53 53) 54) u182 182),Z7050,(R (R u54 (R (R Z2756 u50 50) u53 53) 54) u182 182),(R (R u54 (R (R Z2756 u50 50) u53 53) 54) u182 182)⟩⟩,⟨⟨Z497,Z4766,Z497,Z497⟩,⟨Z1359,Z5508,Z1359,Z1359⟩,⟨Z2155,Z6294,Z2155,Z2155⟩,⟨Z2985,(R Z7175 u75 75),Z2985,Z2985⟩⟩,⟨⟨Z679,Z5063,Z679,Z679⟩,⟨(R u96 Z1556 96),Z5722,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2313,Z6580,Z2313,Z2313⟩,⟨Z3145,(R Z7304 u75 75),Z3145,Z3145⟩⟩,⟨⟨Z936,Z5213,Z936,Z936⟩,⟨(R (R Z1817 u67 67) u115 115),Z5837,(R (R Z1817 u67 67) u115 115),(R (R Z1817 u67 67) u115 115)⟩,⟨(R u48 Z2461 48),(R Z6925 u75 75),(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3399,Z7422,Z3399,Z3399⟩⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z101 1) 3),Z3536,Z7484,(R u3 (R u1 Z101 1) 3)⟩,⟨Z1022,Z5256,Z1022,Z1022⟩,⟨(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165),Z5870,(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165)⟩,⟨(R u112 Z2487 112),Z6958,(R u112 Z2487 112),(R u112 Z2487 112)⟩⟩,⟨⟨Z341,Z4096,Z7773,Z341⟩,⟨(R u96 Z1229 96),Z5417,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2028,Z6166,Z2028,Z2028⟩,⟨Z2829,Z7079,Z2829,Z2829⟩⟩,⟨⟨(R u3 Z529 3),Z4857,(R u3 Z529 3),(R u3 Z529 3)⟩,⟨(R u32 Z1426 32),Z5577,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2212,Z6342,Z2212,Z2212⟩,⟨(R (R (R Z3021 u51 51) u57 57) u187 187),Z7206,(R (R (R Z3021 u51 51) u57 57) u187 187),(R (R (R Z3021 u51 51) u57 57) u187 187)⟩⟩,⟨⟨Z738,Z5108,Z738,Z738⟩,⟨(R u96 Z1603 96),Z5752,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨Z2346,Z6644,Z2346,Z2346⟩,⟨(R Z3208 u118 118),(R Z7362 u75 75),(R Z3208 u118 118),(R Z3208 u118 118)⟩⟩⟩,⟨⟨⟨(R u68 (R Z191 u67 67) 68),Z3658,Z7537,(R u68 (R Z191 u67 67) 68)⟩,⟨Z1095,Z5284,Z1095,Z1095⟩,⟨Z1924,(R Z6040 u75 75),Z1924,Z1924⟩,⟨Z2648,Z7009,Z2648,Z2648⟩⟩,⟨⟨(R u68 Z380 68),Z4400,Z7796,(R u68 Z380 68)⟩,⟨(R u89 Z1292 89),Z5459,(R u89 Z1292 89),(R u89 Z1292 89)⟩,⟨(R u112 Z2067 112),Z6218,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R Z2887 u118 118),Z7104,(R Z2887 u118 118),(R Z2887 u118 118)⟩⟩,⟨⟨Z628,Z4901,Z628,Z628⟩,⟨Z1476,Z5624,Z1476,Z1476⟩,⟨(R u48 Z2248 48),Z6389,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3054,Z7258,Z3054,Z3054⟩⟩,⟨⟨Z774,Z5144,Z774,Z774⟩,⟨(R u96 Z1648 96),Z5785,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2386 112),Z6710,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3251,(R Z7381 u75 75),Z3251,Z3251⟩⟩⟩,⟨⟨⟨Z275,Z3762,Z7562,Z275⟩,⟨(R Z1147 u118 118),Z5353,(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨(R Z1974 u118 118),Z6080,(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R Z2677 u115 115),Z7032,(R Z2677 u115 115),(R Z2677 u115 115)⟩⟩,⟨⟨Z472,Z4736,Z7828,Z472⟩,⟨(R u89 Z1338 89),Z5489,(R u89 Z1338 89),(R u89 Z1338 89)⟩,⟨Z2133,(R Z6266 u75 75),Z2133,Z2133⟩,⟨Z2958,Z7152,Z2958,Z2958⟩⟩,⟨⟨Z663,Z5026,Z663,Z663⟩,⟨(R u32 Z1522 32),Z5694,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u112 Z2287 112),Z6436,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3104,Z7280,Z3104,Z3104⟩⟩,⟨⟨Z920,Z5183,Z920,Z920⟩,⟨(R (R (R u34 (R (R Z1735 u2 2) u33 33) 34) u50 50) u162 162),Z5812,(R (R (R u34 (R (R Z1735 u2 2) u33 33) 34) u50 50) u162 162),(R (R (R u34 (R (R Z1735 u2 2) u33 33) 34) u50 50) u162 162)⟩,⟨(R u112 Z2429 112),Z6904,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨(R u112 (R u96 Z3310 96) 112),Z7405,(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩⟩,⟨⟨⟨Z297,Z3874,Z7612,Z297⟩,⟨Z1193,Z5386,Z1193,Z1193⟩,⟨Z2010,Z6118,Z2010,Z2010⟩,⟨Z2795,(R Z7054 u75 75),Z2795,Z2795⟩⟩,⟨⟨Z502,Z4779,Z502,Z502⟩,⟨Z1378,Z5534,Z1378,Z1378⟩,⟨Z2166,Z6298,Z2166,Z2166⟩,⟨Z2989,(R Z7182 u75 75),Z2989,Z2989⟩⟩,⟨⟨Z697,Z5067,Z697,Z697⟩,⟨(R u96 Z1560 96),Z5728,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2319,Z6594,Z2319,Z2319⟩,⟨Z3152,(R Z7311 u75 75),Z3152,Z3152⟩⟩,⟨⟨(R (R (R Z958 u17 17) u51 51) u147 147),Z5219,(R (R (R Z958 u17 17) u51 51) u147 147),(R (R (R Z958 u17 17) u51 51) u147 147)⟩,⟨(R u34 Z1821 34),Z5849,(R u34 Z1821 34),(R u34 Z1821 34)⟩,⟨(R u48 Z2467 48),(R Z6930 u75 75),(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3437,Z7457,Z3437,Z3437⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39818 ok39818)
