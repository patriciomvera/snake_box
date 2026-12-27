import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H3_R1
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
private def s40241 : Store4 := (node (node (node (node (node (node (lf 1138821) (lf 3490077) (lf 7453232293481722200100) (lf 1138821)) (node (lf 12416524453) (lf 1144030864524427348) (lf 12416524453) (lf 12416524453)) (node (lf 14027399365) (lf 9150666016837537234984) (lf 14027399365) (lf 14027399365)) (node (lf 1777825) (lf 13557047370) (lf 1777825) (lf 1777825))) (node (node (lf 25840603766799) (lf 3227987) (lf 9224443984833743274022) (lf 25840603766799)) (node (lf 1089973376486105250) (lf 9371864802941729341456) (lf 1089973376486105250) (lf 1089973376486105250)) (node (lf 7583965263) (lf 9150539922645040398388) (lf 7583965263) (lf 7583965263)) (node (lf 131956697825452) (lf 7453151215494289850380) (lf 131956697825452) (lf 131956697825452))) (node (node (lf 14362787992) (lf 3383707) (lf 14362787992) (lf 14362787992)) (node (lf 12416639145) (lf 711654511353249820) (lf 12416639145) (lf 12416639145)) (node (lf 1540282755513507922) (lf 9371900864724097204300) (lf 1540282755513507922) (lf 1540282755513507922)) (node (lf 69827109511255) (lf 8781397854696597929998) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 86441664369572614550798350) (lf 810742501865848876) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 12819226783) (lf 8043537107742221467678) (lf 12819226783) (lf 12819226783)) (node (lf 8191345281055680184474) (lf 1098956383061966862) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 14020102025498824769596) (lf 130851816718356) (lf 14020102025498824769596) (lf 14020102025498824769596)))) (node (node (node (lf 13490069637) (lf 3391789) (lf 8560172045895129923620) (lf 13490069637)) (node (lf 12684992653) (lf 7379382255796850196496) (lf 12684992653) (lf 12684992653)) (node (lf 129206375243915) (lf 9371756733043346669614) (lf 129206375243915) (lf 129206375243915)) (node (lf 2007269) (lf 1157532868319674418) (lf 2007269) (lf 2007269))) (node (node (lf 927828394321764490) (lf 3514795) (lf 137452107808836) (lf 927828394321764490)) (node (lf 134702591025331) (lf 6198817661073102192664) (lf 134702591025331) (lf 134702591025331)) (node (lf 14027399313) (lf 8855392018564662329398) (lf 14027399313) (lf 14027399313)) (node (lf 140203773255855) (lf 9002758782482003574796) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 50031738724379) (lf 89619862355984) (lf 50031738724379) (lf 50031738724379)) (node (lf 11585104751533025091610) (lf 7527055294175667142684) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 1777753) (lf 1080980467123880020) (lf 1777753) (lf 1777753)) (node (lf 140204310192311) (lf 9002812826777043746830) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 1319057) (lf 1080959579020197934) (lf 1319057) (lf 1319057)) (node (lf 2105535) (lf 7822257243650597011486) (lf 2105535) (lf 2105535)) (node (lf 14832853205) (lf 1157552657516003348) (lf 14832853205) (lf 14832853205)) (node (lf 9445881521099733975230) (lf 6567779565245240213530) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 10403045515) (lf 3350935) (lf 111061815083046) (lf 10403045515)) (node (lf 1450033) (lf 9371648630159615164432) (lf 1450033) (lf 1450033)) (node (lf 13758980237) (lf 7600959373956556062766) (lf 13758980237) (lf 13758980237)) (node (lf 128108474212521) (lf 1157552661139882058) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 14026940557) (lf 3441009) (lf 134156391448686) (lf 14026940557)) (node (lf 9002839869819446395028) (lf 8043618169236979400728) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1744981) (lf 8043708259921224646714) (lf 1744981) (lf 1744981)) (node (lf 16175145137) (lf 9076680866765797359628) (lf 16175145137) (lf 16175145137))) (node (node (lf 837756402579759242) (lf 783715955829489692) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 8389107771) (lf 8043618171436002656284) (lf 8389107771) (lf 8389107771)) (node (lf 16711885013) (lf 134151224172660) (lf 16711885013) (lf 16711885013)) (node (lf 136905775554793) (lf 9224317870850037137422) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 125906229502117) (lf 837769597188259894) (lf 125906229502117) (lf 125906229502117)) (node (lf 178126521434181) (lf 8043744273325080887326) (lf 178126521434181) (lf 178126521434181)) (node (lf 6375989279) (lf 1157555956453589018) (lf 6375989279) (lf 6375989279)) (node (lf 3416479) (lf 9224119719063502241818) (lf 3416479) (lf 3416479)))) (node (node (node (lf 112711552835723) (lf 3424585) (lf 8560172046994641551398) (lf 112711552835723)) (node (lf 16174686381) (lf 7379481334988652527632) (lf 16174686381) (lf 16174686381)) (node (lf 16040730831) (lf 9150548926545760272430) (lf 16040730831) (lf 16040730831)) (node (lf 2056427) (lf 1157560360137310318) (lf 2056427) (lf 2056427))) (node (node (lf 117108257235077) (lf 3449251) (lf 9002956971651933814852) (lf 117108257235077)) (node (lf 135801968418983) (lf 9150566928849641881624) (lf 135801968418983) (lf 135801968418983)) (node (lf 134704470319253) (lf 7822347338732888768584) (lf 134704470319253) (lf 134704470319253)) (node (lf 68727597867061) (lf 7748326143371455447054) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 121506572230797) (lf 837759151492251678) (lf 121506572230797) (lf 121506572230797)) (node (lf 4228341807) (lf 8043708243428550230044) (lf 4228341807) (lf 4228341807)) (node (lf 121510733439179) (lf 1157560353560641548) (lf 121510733439179) (lf 121510733439179)) (node (lf 67627146502203) (lf 90169885884436) (lf 67627146502203) (lf 67627146502203))) (node (node (lf 31338833174565) (lf 1117002669690388552) (lf 31338833174565) (lf 31338833174565)) (node (lf 1753294) (lf 9371783751342576058408) (lf 1753294) (lf 1753294)) (node (lf 761937) (lf 1157532867514368038) (lf 761937) (lf 761937)) (node (lf 3277077) (lf 8781532969282489057306) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 1155205) (lf 3473695) (lf 111061680865316) (lf 1155205)) (node (lf 8560118009301034123428) (lf 1144031964036055126) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 1663051) (lf 9372062974519473537064) (lf 1663051) (lf 1663051)) (node (lf 2900074) (lf 15570108449) (lf 2900074) (lf 2900074))) (node (node (lf 43433863667727) (lf 3391829) (lf 115460666966066) (lf 43433863667727)) (node (lf 33538661834789) (lf 9372026932528314974224) (lf 33538661834789) (lf 33538661834789)) (node (lf 5436448785) (lf 9371927873127721943092) (lf 5436448785) (lf 5436448785)) (node (lf 69826572574799) (lf 84671790792716) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 1261038684137005076) (lf 3539327) (lf 1261038684137005076) (lf 1261038684137005076)) (node (lf 12416622745) (lf 7600815248872875294748) (lf 12416622745) (lf 12416622745)) (node (lf 16577667287) (lf 1144026463994871884) (lf 16577667287) (lf 16577667287)) (node (lf 1684415537923154006) (lf 111060204470286) (lf 1684415537923154006) (lf 1684415537923154006))) (node (node (lf 14966579355) (lf 963864889196724268) (lf 14966579355) (lf 14966579355)) (node (lf 516153) (lf 7379481342685233922078) (lf 516153) (lf 516153)) (node (lf 9224371956382669815962) (lf 725164212334313492) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 69826975227999) (lf 7453286327881157722132) (lf 69826975227999) (lf 69826975227999)))) (node (node (node (lf 11342651537) (lf 3162419) (lf 9224254832549881741348) (lf 11342651537)) (node (lf 91277957943850287122137102) (lf 7895891089861657165840) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1053962173263995018) (lf 7822239238048180518958) (lf 1053962173263995018) (lf 1053962173263995018)) (node (lf 16443547813) (lf 1157562555134066738) (lf 16443547813) (lf 16443547813))) (node (node (lf 1187857) (lf 3228003) (lf 134153975529546) (lf 1187857)) (node (lf 99517816152213) (lf 6862900447727854010392) (lf 99517816152213) (lf 99517816152213)) (node (lf 1522266157846528083) (lf 981884782647132214) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 1144046262788145326) (lf 111060070252556) (lf 1144046262788145326) (lf 1144046262788145326))) (node (node (lf 1270064576834273307) (lf 810737553325326360) (lf 1270064576834273307) (lf 1270064576834273307)) (node (lf 105015911276699) (lf 8855220867485170778140) (lf 105015911276699) (lf 105015911276699)) (node (lf 5973401625) (lf 1080981566635507798) (lf 5973401625) (lf 5973401625)) (node (lf 1144050661371592886) (lf 7748515294555805351950) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 1351717) (lf 819754099167117364) (lf 1351717) (lf 1351717)) (node (lf 2105533) (lf 9150422816960100646942) (lf 2105533) (lf 2105533)) (node (lf 14832803997) (lf 1107974028952256532) (lf 14832803997) (lf 14832803997)) (node (lf 1056895) (lf 8781388854094412939290) (lf 1056895) (lf 1056895)))) (node (node (node (lf 1155085) (lf 3473729) (lf 134151559610406) (lf 1155085)) (node (lf 3288703017) (lf 7526983229984559317008) (lf 3288703017) (lf 3288703017)) (node (lf 121509793800333) (lf 9371846805035894243374) (lf 121509793800333) (lf 121509793800333)) (node (lf 136904835670185) (lf 1157562556744679498) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 29139004497941) (lf 3539313) (lf 137455329034356) (lf 29139004497941)) (node (lf 31339772796967) (lf 8855337958876459368472) (lf 31339772796967) (lf 31339772796967)) (node (lf 64327135158293) (lf 8043735281518988918842) (lf 64327135158293) (lf 64327135158293)) (node (lf 16846332147) (lf 9002956940865608237068) (lf 16846332147) (lf 16846332147))) (node (node (lf 981886983952621706) (lf 900809546141335580) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 4094009373) (lf 9371783744745506291740) (lf 4094009373) (lf 4094009373)) (node (lf 16711884953) (lf 747686058225090572) (lf 16711884953) (lf 16711884953)) (node (lf 136905641107641) (lf 9224416950041839468558) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 8412526040113556504708) (lf 900822190994817082) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 125908377215173) (lf 9371927861033094037534) (lf 125908377215173) (lf 125908377215173)) (node (lf 17114587355) (lf 11006148641) (lf 17114587355) (lf 17114587355)) (node (lf 3547567) (lf 115459056353306) (lf 3547567) (lf 3547567)))) (node (node (node (lf 95118293082253) (lf 3162443) (lf 9224254833649393369126) (lf 95118293082253)) (node (lf 1466419) (lf 8855220860888101011472) (lf 1466419) (lf 1466419)) (node (lf 16040714443) (lf 9150566940944269787182) (lf 16040714443) (lf 16040714443)) (node (lf 16846250187) (lf 1126035157578367094) (lf 16846250187) (lf 16846250187))) (node (node (lf 117110136283269) (lf 3219847) (lf 9076870048736472842308) (lf 117110136283269)) (node (lf 16577388711) (lf 6198817663272125448220) (lf 16577388711) (lf 16577388711)) (node (lf 134705007206597) (lf 954873080487510088) (lf 134705007206597) (lf 134705007206597)) (node (lf 1675405039931916340) (lf 6125057700878335901710) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 6936696433977169445004) (lf 89620801880094) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 4228309023) (lf 8855392004271011168284) (lf 4228309023) (lf 4228309023)) (node (lf 121510733373595) (lf 738668412871671822) (lf 121510733373595) (lf 121510733373595)) (node (lf 140204578791611) (lf 9002749779680795328532) (lf 140204578791611) (lf 140204578791611))) (node (node (lf 10920940896786848227366) (lf 112161125793868) (lf 10920940896786848227366) (lf 10920940896786848227366)) (node (lf 1477237858288402505) (lf 900812292772921384) (lf 1477237858288402505) (lf 1477237858288402505)) (node (lf 106390194915959185433296928) (lf 1157552658723962918) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3424537) (lf 8560235090792355086362) (lf 3424537) (lf 3424537))))) (node (node (node (node (lf 10000375941) (lf 3195173) (lf 134151425392676) (lf 10000375941)) (node (lf 1351112876781576204) (lf 1144034163059310682) (lf 1351112876781576204) (lf 1351112876781576204)) (node (lf 58829979639883) (lf 8043618180232095678508) (lf 58829979639883) (lf 58829979639883)) (node (lf 1990891) (lf 16375513121) (lf 1990891) (lf 1990891))) (node (node (lf 96217938927759) (lf 3391835) (lf 135251876560946) (lf 96217938927759)) (node (lf 64324987412501) (lf 6641530511643681980440) (lf 64324987412501) (lf 64324987412501)) (node (lf 14027448525) (lf 8043618185729653817398) (lf 14027448525) (lf 14027448525)) (node (lf 61030076637231) (lf 9224065668171392303116) (lf 61030076637231) (lf 61030076637231))) (node (node (lf 1253525) (lf 774708755769425936) (lf 1253525) (lf 1253525)) (node (lf 16711622809) (lf 756690507627036700) (lf 16711622809) (lf 16711622809)) (node (lf 14967038163) (lf 9150666037728258162766) (lf 14967038163) (lf 14967038163)) (node (lf 140204444672243) (lf 134149948997646) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 1318945) (lf 819750800632234030) (lf 1318945) (lf 1318945)) (node (lf 1056825) (lf 6862999530218191224862) (lf 1056825) (lf 1056825)) (node (lf 8389369947) (lf 10805739540) (lf 8389369947) (lf 8389369947)) (node (lf 140204578889967) (lf 9224254823753788719124) (lf 140204578889967) (lf 140204578889967)))) (node (node (node (lf 92369178460292) (lf 3309875) (lf 9076707901557701165092) (lf 92369178460292)) (node (lf 131404458746023) (lf 5829873768000938803216) (lf 131404458746023) (lf 131404458746023)) (node (lf 42336231399437) (lf 819750798014988334) (lf 42336231399437) (lf 42336231399437)) (node (lf 66528037642281) (lf 1157552660737228868) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 82209907429036952849072140) (lf 3178857) (lf 130855977467986) (lf 82209907429036952849072140)) (node (lf 134702591025317) (lf 8043492068447412797464) (lf 134702591025317) (lf 134702591025317)) (node (lf 120410953392339) (lf 1116992771468492854) (lf 120410953392339) (lf 120410953392339)) (node (lf 111225898279995991730552880) (lf 134149814779916) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 120407194837147) (lf 963859940656201752) (lf 120407194837147) (lf 120407194837147)) (node (lf 855787295844221082) (lf 8043591149838238384156) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 8120901705) (lf 9372026973210245202010) (lf 8120901705) (lf 8120901705)) (node (lf 66528440393817) (lf 9076680867865308987406) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 160532187643941) (lf 927840490224205876) (lf 160532187643941) (lf 160532187643941)) (node (lf 1450145) (lf 7822320294045380313118) (lf 1450145) (lf 1450145)) (node (lf 6376087639) (lf 747686059164614682) (lf 6376087639) (lf 6376087639)) (node (lf 2105599) (lf 91269800181786) (lf 2105599) (lf 2105599)))) (node (node (node (lf 42334217805837) (lf 3178821) (lf 7453286337776762372134) (lf 42334217805837)) (node (lf 7583703081) (lf 7379454313390888255504) (lf 7583703081) (lf 7583703081)) (node (lf 1695823) (lf 9150512897748741242926) (lf 1695823) (lf 1695823)) (node (lf 1117020815994978472) (lf 1157559258746617938) (lf 1117020815994978472) (lf 1117020815994978472))) (node (node (lf 1243022086335823893) (lf 3342709) (lf 9224254840246463135794) (lf 1243022086335823893)) (node (lf 11437512784544570728486) (lf 7896134288639582126104) (lf 11437512784544570728486) (lf 11437512784544570728486)) (node (lf 102762974726248130400518164) (lf 981886981670387770) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 16577880275) (lf 81373390077966) (lf 16577880275) (lf 16577880275))) (node (node (lf 33537051025421) (lf 963859940924637212) (lf 33537051025421) (lf 33537051025421)) (node (lf 12685107373) (lf 8855337961075482624028) (lf 12685107373) (lf 12685107373)) (node (lf 52232909905995) (lf 10805673996) (lf 52232909905995) (lf 52232909905995)) (node (lf 9445854497302006923448) (lf 9224480000436622770190) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 3691372583) (lf 963872585778118714) (lf 3691372583) (lf 3691372583)) (node (lf 954875284611965060) (lf 7379481348182792060968) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 14967038111) (lf 1157555957124677668) (lf 14967038111) (lf 14967038111)) (node (lf 3375377) (lf 135250265948186) (lf 3375377) (lf 3375377)))) (node (node (node (lf 112711552835717) (lf 3342667) (lf 9002920926362240368678) (lf 112711552835717)) (node (lf 168229171789875) (lf 8043618164838932889616) (lf 168229171789875) (lf 168229171789875)) (node (lf 131405532717199) (lf 1080959576402952238) (lf 131405532717199) (lf 131405532717199)) (node (lf 16175112397) (lf 6567680478356856487948) (lf 16175112397) (lf 16175112397))) (node (node (lf 954862087250813060) (lf 3375485) (lf 8781695125257353756746) (lf 954862087250813060)) (node (lf 3825655833) (lf 6862900449926877265948) (lf 3825655833) (lf 3825655833)) (node (lf 9003002018649834406084) (lf 9371927884122838220872) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 136905641074869) (lf 7748371179367729233934) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 8117414157133615890572) (lf 918826693899681832) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 8523341855) (lf 9150566931048665137180) (lf 8523341855) (lf 8523341855)) (node (lf 122610245066907) (lf 17248141326) (lf 122610245066907) (lf 122610245066907)) (node (lf 1144052309766652090) (lf 7453232284685629177876) (lf 1144052309766652090) (lf 1144052309766652090))) (node (node (lf 128104447402149) (lf 1080977171206242382) (lf 128104447402149) (lf 128104447402149)) (node (lf 15638012101) (lf 927833890537193512) (lf 15638012101) (lf 15638012101)) (node (lf 2105567) (lf 1157562554328760358) (lf 2105567) (lf 2105567)) (node (lf 3162395) (lf 9224416956638909235226) (lf 3162395) (lf 3162395))))) (node (node (node (node (lf 13221666949) (lf 3326247) (lf 7748434241857140441124) (lf 13221666949)) (node (lf 11879686285) (lf 139648916504700) (lf 11879686285) (lf 11879686285)) (node (lf 1486246157188972619) (lf 1144008871808827436) (lf 1486246157188972619) (lf 1486246157188972619)) (node (lf 1908965) (lf 17248993398) (lf 1908965) (lf 1908965))) (node (node (lf 113810124955787) (lf 3408225) (lf 127556503011396) (lf 113810124955787)) (node (lf 93091568025198314593337364) (lf 8043483061248158040088) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14027432137) (lf 9371864823832450269238) (lf 14027432137) (lf 14027432137)) (node (lf 140203907735759) (lf 6567788564747913576460) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 14563877013) (lf 927831143100301328) (lf 14563877013) (lf 14563877013)) (node (lf 34638576115739) (lf 8043555121041219354652) (lf 34638576115739) (lf 34638576115739)) (node (lf 16577716439) (lf 1144027563506499662) (lf 16577716439) (lf 16577716439)) (node (lf 140204444672183) (lf 7453286324582622838798) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 270353) (lf 927837191689322542) (lf 270353) (lf 270353)) (node (lf 1564861) (lf 8043600158137004769310) (lf 1564861) (lf 1564861)) (node (lf 6241820701) (lf 1157532866306408468) (lf 6241820701) (lf 6241820701)) (node (lf 140204578824383) (lf 9002920916466635718676) (lf 140204578824383) (lf 140204578824383)))) (node (node (node (lf 109962438312080) (lf 3359031) (lf 9224443983734231646244) (lf 109962438312080)) (node (lf 1071953480082833550) (lf 7379400270195359711248) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 14027432139) (lf 8855274920576303972398) (lf 14027432139) (lf 14027432139)) (node (lf 1621361844068098088) (lf 1107993268392067105) (lf 1621361844068098088) (lf 1621361844068098088))) (node (node (lf 97316511015053) (lf 3211631) (lf 130857453863016) (lf 97316511015053)) (node (lf 134702322458773) (lf 7895981166252251250712) (lf 134702322458773) (lf 134702322458773)) (node (lf 119861130461395) (lf 900822188377571386) (lf 119861130461395) (lf 119861130461395)) (node (lf 16175194289) (lf 7748434228663000907788) (lf 16175194289) (lf 16175194289))) (node (node (lf 102815008776331) (lf 89620399226904) (lf 102815008776331) (lf 102815008776331)) (node (lf 1126003273486450842) (lf 7379535384781250838556) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 14564384969) (lf 1144046255204171888) (lf 14564384969) (lf 14564384969)) (node (lf 113643749955258445950943320) (lf 9224281842053018107918) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 125905692598437) (lf 1080962877555081268) (lf 125905692598437) (lf 125905692598437)) (node (lf 1613893) (lf 8043699237328807100446) (lf 1613893) (lf 1613893)) (node (lf 6376054863) (lf 17248239642) (lf 6376054863) (lf 6376054863)) (node (lf 3252619) (lf 7748380193164053757978) (lf 3252619) (lf 3252619)))) (node (node (node (lf 95117487743115) (lf 3293509) (lf 9076599816266155704358) (lf 95117487743115)) (node (lf 11879702673) (lf 9371702673355143708688) (lf 11879702673) (lf 11879702673)) (node (lf 12322920488879407095822) (lf 8855392014166615818286) (lf 12322920488879407095822) (lf 12322920488879407095822)) (node (lf 8255299691) (lf 1157559260223012968) (lf 8255299691) (lf 8255299691))) (node (node (lf 1243039680132513813) (lf 3277175) (lf 9224317890641246437426) (lf 1243039680132513813)) (node (lf 16577405111) (lf 9150539907251877609496) (lf 16577405111) (lf 16577405111)) (node (lf 134705007206611) (lf 1116994970491748410) (lf 134705007206611) (lf 134705007206611)) (node (lf 16309182643) (lf 9002677718788222386190) (lf 16309182643) (lf 16309182643))) (node (node (lf 85837127663781805736230924) (lf 89620667662364) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 12684992669) (lf 8043699236229295472668) (lf 12684992669) (lf 12684992669)) (node (lf 50033349713947) (lf 945844441829752844) (lf 50033349713947) (lf 50033349713947)) (node (lf 69827377979451) (lf 9002704743684521541652) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 100066833784994) (lf 102265521143866) (lf 100066833784994) (lf 100066833784994)) (node (lf 14430101705) (lf 9371729708147047514152) (lf 14430101705) (lf 14430101705)) (node (lf 778333) (lf 11140382753) (lf 778333) (lf 778333)) (node (lf 3490065) (lf 9002812833374113513498) (lf 3490065) (lf 3490065)))) (node (node (node (lf 7527046280383705464964) (lf 3490125) (lf 8781695105466144456742) (lf 7527046280383705464964)) (node (lf 133603213615283) (lf 8855337954478412857360) (lf 133603213615283) (lf 133603213615283)) (node (lf 131406606491791) (lf 1144009971320455214) (lf 131406606491791) (lf 131406606491791)) (node (lf 131957100675244) (lf 8781289767206029213708) (lf 131957100675244) (lf 131957100675244))) (node (node (lf 14429905049) (lf 3473789) (lf 9224471026222716846154) (lf 14429905049)) (node (lf 3825541145) (lf 7822131141761518780444) (lf 3825541145) (lf 3825541145)) (node (lf 9003002017000365523092) (lf 9372062992111659581512) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 9150688575524852891828) (lf 9224110705267177717774) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 52231030431771) (lf 981877088682983464) (lf 52231030431771) (lf 52231030431771)) (node (lf 17114325179) (lf 9372026939125384740892) (lf 17114325179) (lf 17114325179)) (node (lf 120410684874907) (lf 1157532865903755278) (lf 120410684874907) (lf 120410684874907)) (node (lf 14020102025499227619420) (lf 107762072190996) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 128105521160359) (lf 981901277938794580) (lf 128105521160359) (lf 128105521160359)) (node (lf 15638143177) (lf 8855401018067335692328) (lf 15638143177) (lf 15638143177)) (node (lf 2105565) (lf 13153894433) (lf 2105565) (lf 2105565)) (node (lf 3326235) (lf 9224480007033692536858) (lf 3326235) (lf 3326235)))))) (node (node (node (node (node (lf 1335429) (lf 3359007) (lf 7748380198661611896868) (lf 1335429)) (node (lf 15637749925) (lf 981902377450422358) (lf 15637749925) (lf 15637749925)) (node (lf 14564270277) (lf 1080956277868068904) (lf 14564270277) (lf 14564270277)) (node (lf 2105553) (lf 17248632906) (lf 2105553) (lf 2105553))) (node (node (lf 43432789811215) (lf 3277139) (lf 9224480013630762303526) (lf 43432789811215)) (node (lf 1089973376620322978) (lf 8043708236831480463376) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 5436465169) (lf 9150548929844295155764) (lf 5436465169) (lf 5436465169)) (node (lf 1957999) (lf 7748299120674179547148) (lf 1957999) (lf 1957999))) (node (node (lf 117659959279768) (lf 3441023) (lf 117659959279768) (lf 117659959279768)) (node (lf 12416639129) (lf 9371657643955939688476) (lf 12416639129) (lf 12416639129)) (node (lf 12618104422856315822162) (lf 9371927886321861476428) (lf 12618104422856315822162) (lf 12618104422856315822162)) (node (lf 69827109511223) (lf 9002758783581515202574) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 10551960982613844549646) (lf 837764099630121004) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 17114325167) (lf 6862963501421172195358) (lf 17114325167) (lf 17114325167)) (node (lf 9224371956933029675162) (lf 1157559254183215118) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2089087) (lf 134150351650836) (lf 2089087) (lf 2089087)))) (node (node (node (lf 11342651525) (lf 3457325) (lf 8781532974780047196196) (lf 11342651525)) (node (lf 846773498580074636) (lf 7526956208386795044880) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 1053962173398221003) (lf 6863008546213539004462) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 1876165) (lf 1157536166854606898) (lf 1876165) (lf 1876165))) (node (node (lf 927837190414786698) (lf 3539297) (lf 115462277578826) (lf 927837190414786698)) (node (lf 103915996995749) (lf 6346391613663047041048) (lf 103915996995749) (lf 103915996995749)) (node (lf 16174948497) (lf 9150539923744552026166) (lf 16174948497) (lf 16174948497)) (node (lf 1144046262788374734) (lf 9076545758776975998988) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 50031738740763) (lf 734172511369134104) (lf 50031738740763) (lf 50031738740763)) (node (lf 103916399648923) (lf 7600842270470639566876) (lf 103916399648923) (lf 103916399648923)) (node (lf 5973401685) (lf 9372026969911710318676) (lf 5973401685) (lf 5973401685)) (node (lf 1144050661371822294) (lf 9076599803072016171022) (lf 1144050661371822294) (lf 1144050661371822294))) (node (node (lf 1351843) (lf 1116988376039227438) (lf 1351843) (lf 1351843)) (node (lf 1548473) (lf 7896044219945569435678) (lf 1548473) (lf 1548473)) (node (lf 14832853197) (lf 1157555956050935828) (lf 14832853197) (lf 14832853197)) (node (lf 9445881521099197104318) (lf 7231862351899992031258) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 13624270987) (lf 3375425) (lf 115459861659686) (lf 13624270987)) (node (lf 3288719405) (lf 6346391609265000529936) (lf 3288719405) (lf 3288719405)) (node (lf 14027432133) (lf 7822320302841473335342) (lf 14027432133) (lf 14027432133)) (node (lf 136905372803273) (lf 1157555959674814538) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 14027202705) (lf 3457393) (lf 135255903092846) (lf 14027202705)) (node (lf 9002857884217955877012) (lf 7600959361861928157208) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 48933972369429) (lf 8855364999165921312826) (lf 48933972369429) (lf 48933972369429)) (node (lf 16174948529) (lf 9224254819355742208012) (lf 16174948529) (lf 16174948529))) (node (node (lf 981871590655615114) (lf 810737553593761820) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 4094074925) (lf 8855274910680699322396) (lf 4094074925) (lf 4094074925)) (node (lf 14564368537) (lf 725157614727577612) (lf 14564368537) (lf 14564368537)) (node (lf 136905775554777) (lf 8781695092272004923406) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 6641602578041397330052) (lf 981884785264377910) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 178126521466949) (lf 8855419026968287068190) (lf 178126521466949) (lf 178126521466949)) (node (lf 8523603999) (lf 1157559254988521498) (lf 8523603999) (lf 8523603999)) (node (lf 3449251) (lf 97866870046746) (lf 3449251) (lf 3449251)))) (node (node (node (lf 86321394720901) (lf 3457353) (lf 8781532975879558823974) (lf 86321394720901)) (node (lf 11879653521) (lf 7527055287578597376016) (lf 11879653521) (lf 11879653521)) (node (lf 14027448463) (lf 963865986091106350) (lf 14027448463) (lf 14027448463)) (node (lf 1925323) (lf 1157562559160598638) (lf 1925323) (lf 1925323))) (node (node (lf 117110136316053) (lf 3473785) (lf 8781695121958818873412) (lf 117110136316053)) (node (lf 16577388723) (lf 1080947481775046680) (lf 16577388723) (lf 16577388723)) (node (lf 134704738771141) (lf 8855365006862502707272) (lf 134704738771141) (lf 134704738771141)) (node (lf 66528305913909) (lf 8781343811501069385742) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 103914386137229) (lf 927831144039825438) (lf 103914386137229) (lf 103914386137229)) (node (lf 4228341791) (lf 8855364982673246896156) (lf 4228341791) (lf 4228341791)) (node (lf 138003542139091) (lf 1125988426924900364) (lf 138003542139091) (lf 138003542139091)) (node (lf 13946297033705294348346) (lf 7231862348601457147924) (lf 13946297033705294348346) (lf 13946297033705294348346))) (node (node (lf 57727112241189) (lf 109962102538312) (lf 57727112241189) (lf 57727112241189)) (node (lf 1646665) (lf 7600959370658021179432) (lf 1646665) (lf 1646665)) (node (lf 729169) (lf 909818394999078950) (lf 729169) (lf 729169)) (node (lf 3293461) (lf 9002893898167406329882) (lf 3293461) (lf 3293461))))) (node (node (node (node (lf 1220741) (lf 3490079) (lf 115459727441956) (lf 1220741)) (node (lf 1417261) (lf 1080983768276009050) (lf 1417261) (lf 1417261)) (node (lf 50033081294923) (lf 1144006672785571880) (lf 50033081294923) (lf 50033081294923)) (node (lf 1925349) (lf 17248878696) (lf 1925349) (lf 1925349))) (node (node (lf 87420906365067) (lf 3424597) (lf 127555295051826) (lf 87420906365067)) (node (lf 64325524299827) (lf 9372062961325334003728) (lf 64325524299827) (lf 64325524299827)) (node (lf 7583965257) (lf 9372026952319524274228) (lf 7583965257) (lf 7583965257)) (node (lf 69826572574767) (lf 7748326142271943819276) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 10330573028833030774804) (lf 734170311808974864) (lf 10330573028833030774804) (lf 10330573028833030774804)) (node (lf 16711622837) (lf 7822176177757792567324) (lf 16711622837) (lf 16711622837)) (node (lf 1777879) (lf 8855392031758801862734) (lf 1777879) (lf 1777879)) (node (lf 1684415537923153974) (lf 115458251046926) (lf 1684415537923153974) (lf 1684415537923153974))) (node (node (lf 12819095695) (lf 981879287706239020) (lf 12819095695) (lf 12819095695)) (node (lf 516145) (lf 8043564129339985739806) (lf 516145) (lf 516145)) (node (lf 1810525) (lf 738678859507204116) (lf 1810525) (lf 1810525)) (node (lf 115457138711704186634616894) (lf 7453367392674450538516) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 13490135185) (lf 3195187) (lf 7748542328248197529636) (lf 13490135185)) (node (lf 97318524477583) (lf 8043465042451602014224) (lf 97318524477583) (lf 97318524477583)) (node (lf 1053962173398212746) (lf 7896026214343152943150) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 15369543845) (lf 1157536168062566468) (lf 15369543845) (lf 15369543845))) (node (node (lf 26939175854093) (lf 3260771) (lf 135253487173706) (lf 26939175854093)) (node (lf 134702322573477) (lf 7379409281792660979736) (lf 134702322573477) (lf 134702322573477)) (node (lf 185823237144659) (lf 9371927874227233570870) (lf 185823237144659) (lf 185823237144659)) (node (lf 1144045712696787118) (lf 115458116829196) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 1270064576834289691) (lf 837759151089598488) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 138001528610995) (lf 9371729701549977747484) (lf 138001528610995) (lf 138001528610995)) (node (lf 5973385289) (lf 9372026971011221946454) (lf 5973385289) (lf 5973385289)) (node (lf 1144050111280234678) (lf 8560172033800502018062) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 29140078370853) (lf 837768497676632116) (lf 29140078370853) (lf 29140078370853)) (node (lf 1515697) (lf 837756400431480862) (lf 1515697) (lf 1515697)) (node (lf 14832738461) (lf 1157560354097512468) (lf 14832738461) (lf 14832738461)) (node (lf 1056893) (lf 9002749782979330211866) (lf 1056893) (lf 1056893)))) (node (node (node (lf 24740957921293) (lf 3506497) (lf 135251071254566) (lf 24740957921293)) (node (lf 3288702993) (lf 7822131135164449013776) (lf 3288702993) (lf 3288702993)) (node (lf 13758931085) (lf 9371864819434403758126) (lf 13758931085) (lf 13758931085)) (node (lf 1117024664621449416) (lf 1157552661676752978) (lf 1117024664621449416) (lf 1117024664621449416))) (node (node (lf 46731190542357) (lf 3178869) (lf 137455463252086) (lf 46731190542357)) (node (lf 34638307680295) (lf 900803496679899160) (lf 34638307680295) (lf 34638307680295)) (node (lf 64327135043605) (lf 9371909862027747311674) (lf 64327135043605) (lf 64327135043605)) (node (lf 16443662547) (lf 9076743917160580661260) (lf 16443662547) (lf 16443662547))) (node (node (lf 1286173) (lf 918823944650850332) (lf 1286173) (lf 1286173)) (node (lf 8389107757) (lf 7600959364060951412764) (lf 8389107757) (lf 8389107757)) (node (lf 1794139) (lf 747674512614801420) (lf 1794139) (lf 1794139)) (node (lf 9445854497302812360920) (lf 9003083042754686468110) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 1368103) (lf 918836589504331834) (lf 1368103) (lf 1368103)) (node (lf 125908377247941) (lf 9372026940224896368670) (lf 125908377247941) (lf 125908377247941)) (node (lf 14967070879) (lf 17248321572) (lf 14967070879) (lf 14967070879)) (node (lf 3383707) (lf 127553684439066) (lf 3383707) (lf 3383707)))) (node (node (node (lf 112710479126669) (lf 3244363) (lf 7748542329347709157414) (lf 112710479126669)) (node (lf 32439284441139) (lf 9371729694952907980816) (lf 32439284441139) (lf 32439284441139)) (node (lf 13893197967) (lf 981880384600621102) (lf 13893197967) (lf 13893197967)) (node (lf 16175161549) (lf 1157562559697469558) (lf 16175161549) (lf 16175161549))) (node (node (lf 810733705035423876) (lf 3244411) (lf 9224480030123436720196) (lf 810733705035423876)) (node (lf 9076653869361651925158) (lf 6346391615862070296604) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 121510330671253) (lf 963880279742267464) (lf 121510330671253) (lf 121510330671253)) (node (lf 1675407238955171892) (lf 90169483231246) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 8117288054694580748428) (lf 783718705078321192) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 8523341879) (lf 954848891231698972) (lf 8523341879) (lf 8523341879)) (node (lf 138003542139035) (lf 1157516373229092878) (lf 138003542139035) (lf 138003542139035)) (node (lf 1144052310303654106) (lf 9224110708565712601108) (lf 1144052310303654106) (lf 1144052310303654106))) (node (node (lf 10920940896786848227364) (lf 1144026466477916236) (lf 10920940896786848227364) (lf 10920940896786848227364)) (node (lf 12101532535098593321028) (lf 9371846801737359360040) (lf 12101532535098593321028) (lf 12101532535098593321028)) (node (lf 1827037) (lf 1157559255793827878) (lf 1827037) (lf 1827037)) (node (lf 3473689) (lf 9002956948562189631514) (lf 3473689) (lf 3473689))))) (node (node (node (node (lf 11074117765) (lf 3260709) (lf 135250937036836) (lf 11074117765)) (node (lf 11068316686594672459788) (lf 131952335093872) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 12175328519692063703115) (lf 7822338316140471222316) (lf 12175328519692063703115) (lf 12175328519692063703115)) (node (lf 1925283) (lf 16375881844) (lf 1925283) (lf 1925283))) (node (node (lf 113810124972175) (lf 3490139) (lf 137450899849266) (lf 113810124972175)) (node (lf 64325255864357) (lf 6862891440528599253016) (lf 64325255864357) (lf 64325255864357)) (node (lf 14027448521) (lf 837769594571014198) (lf 14027448521) (lf 14027448521)) (node (lf 69826438094895) (lf 6125057699778824273932) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 1515673) (lf 783715955024183312) (lf 1515673) (lf 1515673)) (node (lf 1531963) (lf 9371702679952213475356) (lf 1531963) (lf 1531963)) (node (lf 16577650899) (lf 1080977168588996686) (lf 16577650899) (lf 16577650899)) (node (lf 136905775538391) (lf 135249460641806) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 270367) (lf 837765199141748782) (lf 270367) (lf 270367)) (node (lf 401441) (lf 7822230222052832739358) (lf 401441) (lf 401441)) (node (lf 6241869853) (lf 17248190484) (lf 6241869853) (lf 6241869853)) (node (lf 140204578889951) (lf 7748542319452104507412) (lf 140204578889951) (lf 140204578889951)))) (node (node (node (lf 109961364504708) (lf 3326259) (lf 9224281854147646013476) (lf 109961364504708)) (node (lf 131403384938639) (lf 6198808649475800924176) (lf 131403384938639) (lf 131403384938639)) (node (lf 12249052440094493458444) (lf 9371765740242601426990) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 62129453998121) (lf 1157555959272161348) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 10035389090458612408334) (lf 3211625) (lf 134154512400466) (lf 10035389090458612408334)) (node (lf 134702591025301) (lf 9150296712871999160344) (lf 134702591025301) (lf 134702591025301)) (node (lf 133605092925651) (lf 9372062982216054931510) (lf 133605092925651) (lf 133605092925651)) (node (lf 13577380161131920359472) (lf 135249326424076) (lf 13577380161131920359472) (lf 13577380161131920359472))) (node (node (lf 102814874558603) (lf 981874339165716504) (lf 102814874558603) (lf 102814874558603)) (node (lf 1126004373065261234) (lf 6863008536317934354460) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 5973286937) (lf 1117012562677792858) (lf 5973286937) (lf 5973286937)) (node (lf 66528440393785) (lf 9224254820455253835790) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 160532187676709) (lf 954862087988478004) (lf 160532187676709) (lf 160532187676709)) (node (lf 2105521) (lf 8043681222930297585694) (lf 2105521) (lf 2105521)) (node (lf 6376087631) (lf 1157516374034399258) (lf 6376087631) (lf 6376087631)) (node (lf 2105593) (lf 6567788572444494970906) (lf 2105593) (lf 2105593)))) (node (node (node (lf 1206988891270283277) (lf 3195205) (lf 8560090982201348735014) (lf 1206988891270283277)) (node (lf 7583703057) (lf 7600815242275805528080) (lf 7583703057) (lf 7583703057)) (node (lf 61028197556239) (lf 927837189072076846) (lf 61028197556239) (lf 61028197556239)) (node (lf 1117024664621220008) (lf 1157560358258262098) (lf 1117024664621220008) (lf 1117024664621220008))) (node (node (lf 1243039678521868309) (lf 3162487) (lf 8560199075189475590194) (lf 1243039678521868309)) (node (lf 101717107957927) (lf 8855364980474223640600) (lf 101717107957927) (lf 101717107957927)) (node (lf 119311307530437) (lf 9371927876426256826426) (lf 119311307530437) (lf 119311307530437)) (node (lf 16577880243) (lf 7231790287708884205582) (lf 16577880243) (lf 16577880243))) (node (node (lf 51129237069837) (lf 981874339434151964) (lf 51129237069837) (lf 51129237069837)) (node (lf 12685107357) (lf 900805695703154716) (lf 12685107357) (lf 12685107357)) (node (lf 67626341195859) (lf 17248124940) (lf 67626341195859) (lf 67626341195859)) (node (lf 9445854496202495295672) (lf 6051225691885624573972) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 1324087980348211239) (lf 981886984287633466) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 1026932878649892996) (lf 7822203205952626606120) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 17114587343) (lf 1098968479837356068) (lf 17114587343) (lf 17114587343)) (node (lf 3408145) (lf 137449289236506) (lf 3408145) (lf 3408145)))) (node (node (node (lf 112711552966797) (lf 3391821) (lf 9224281855247157641254) (lf 112711552966797)) (node (lf 168229171806259) (lf 7600959357463881646096) (lf 168229171806259) (lf 168229171806259)) (node (lf 16040845519) (lf 9372026949020989390894) (lf 16040845519) (lf 16040845519)) (node (lf 16175112365) (lf 7231763265011608305676) (lf 16175112365) (lf 16175112365))) (node (node (lf 954862087519248516) (lf 3391869) (lf 9224416983027188301898) (lf 954862087519248516)) (node (lf 8120639543) (lf 7379409283991684235292) (lf 8120639543) (lf 8120639543)) (node (lf 8117540287063797563540) (lf 1080973870054113352) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 1117027414004498644) (lf 8560027918612425900046) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 1302559) (lf 927833893154439208) (lf 1302559) (lf 1302559)) (node (lf 12819325111) (lf 981870488995971100) (lf 12819325111) (lf 12819325111)) (node (lf 138003676356811) (lf 801718807654973454) (lf 138003676356811) (lf 138003676356811)) (node (lf 1130536563082215610) (lf 7748380189865518874644) (lf 1130536563082215610) (lf 1130536563082215610))) (node (node (lf 11879653543) (lf 113260637421646) (lf 11879653543) (lf 11879653543)) (node (lf 1646789) (lf 9150539916047970631720) (lf 1646789) (lf 1646789)) (node (lf 1826977) (lf 11945787425) (lf 1826977) (lf 1826977)) (node (lf 3244315) (lf 9224443978236673507354) (lf 3244315) (lf 3244315))))) (node (node (node (node (lf 13221798021) (lf 3424553) (lf 9224173767756588924964) (lf 13221798021)) (node (lf 103915460010125) (lf 5756068777307456864272) (lf 103915460010125) (lf 103915460010125)) (node (lf 120410416455883) (lf 7822230230848925761582) (lf 120410416455883) (lf 120410416455883)) (node (lf 16443580645) (lf 16778215457) (lf 16443580645) (lf 16443580645))) (node (node (lf 113811198697611) (lf 3440993) (lf 130855037943876) (lf 113811198697611)) (node (lf 93091568025198314593222676) (lf 9150287705672744402968) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 16174948557) (lf 7822347328837284118582) (lf 16174948557) (lf 16174948557)) (node (lf 140203907735727) (lf 7231871351402665394188) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 1269787) (lf 963859940119330832) (lf 1269787) (lf 1269787)) (node (lf 67624193450035) (lf 774704906136551452) (lf 67624193450035) (lf 67624193450035)) (node (lf 1827031) (lf 8855401042256591503444) (lf 1827031) (lf 1827031)) (node (lf 136905775308983) (lf 7748434229762512535566) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 1319071) (lf 954858789453594670) (lf 1319071) (lf 1319071)) (node (lf 1564857) (lf 7379535385880762466334) (lf 1564857) (lf 1564857)) (node (lf 8389369933) (lf 945844442366623764) (lf 8389369933) (lf 8389369933)) (node (lf 140204578693311) (lf 9224281845351552991252) (lf 140204578693311) (lf 140204578693311)))) (node (node (node (lf 9597722763) (lf 3359035) (lf 9224471005331995918372) (lf 9597722763)) (node (lf 1071961176731410574) (lf 7600761199080276983824) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 121509793849541) (lf 9150422825756193669166) (lf 121509793849541) (lf 121509793849541)) (node (lf 1621357445551554600) (lf 1157560357318737988) (lf 1621357445551554600) (lf 1621357445551554600))) (node (node (lf 11879456911) (lf 3244399) (lf 134155988795496) (lf 11879456911)) (node (lf 6936804533563976614036) (lf 9371729699350954491928) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 133055269994707) (lf 9371846811632964010042) (lf 133055269994707) (lf 133055269994707)) (node (lf 132507192074449) (lf 9002812825677532119052) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 120407194820747) (lf 734173611149213724) (lf 120407194820747) (lf 120407194820747)) (node (lf 1126004372998078618) (lf 7527109337371195686940) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 16711885015) (lf 1144050653250683000) (lf 16711885015) (lf 16711885015)) (node (lf 113643749955258445950812216) (lf 8781596013080202592270) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 99517145063557) (lf 1116991674574110772) (lf 99517145063557) (lf 99517145063557)) (node (lf 46734412161093) (lf 9371864810638310735902) (lf 46734412161093) (lf 46734412161093)) (node (lf 8523604055) (lf 1157536165243994138) (lf 8523604055) (lf 8523604055)) (node (lf 3285391) (lf 8781397861293667696666) (lf 3285391) (lf 3285391)))) (node (node (node (lf 112709673787531) (lf 3342661) (lf 9224173768856100552742) (lf 112709673787531)) (node (lf 16174686383) (lf 6420241635954756255760) (lf 16174686383) (lf 16174686383)) (node (lf 14027448523) (lf 9150539919346505515054) (lf 14027448523) (lf 14027448523)) (node (lf 7449960523) (lf 1157560359734657128) (lf 7449960523) (lf 7449960523))) (node (node (lf 99516339658901) (lf 3309943) (lf 9224443991430813040690) (lf 99516339658901)) (node (lf 105015642841255) (lf 954846692208443416) (lf 105015642841255) (lf 105015642841255)) (node (lf 121510330785941) (lf 9372062984415078187066) (lf 121510330785941) (lf 121510330785941)) (node (lf 9224480056519836713138) (lf 6051225688587089690638) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 86322065875085) (lf 1144003926019784732) (lf 86322065875085) (lf 86322065875085)) (node (lf 851282596235411612) (lf 918820094212669468) (lf 851282596235411612) (lf 851282596235411612)) (node (lf 67626072694811) (lf 1157552656979132428) (lf 67626072694811) (lf 67626072694811)) (node (lf 68727732002875) (lf 9076491719979493965844) (lf 68727732002875) (lf 68727732002875))) (node (node (lf 100067236438178) (lf 1144016570873266234) (lf 100067236438178) (lf 100067236438178)) (node (lf 14362984648) (lf 9371765736944066543656) (lf 14362984648) (lf 14362984648)) (node (lf 778329) (lf 11141390374) (lf 778329) (lf 778329)) (node (lf 3522833) (lf 9076599809669085937690) (lf 3522833) (lf 3522833)))) (node (node (node (lf 7527046286980775231620) (lf 3457359) (lf 9003056034351061729318) (lf 7527046286980775231620)) (node (lf 133603213631667) (lf 9371846788543219826704) (lf 133603213631667) (lf 133603213631667)) (node (lf 8781650092566125297806) (lf 9371765743541136310324) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1080992568731861164) (lf 6124985642184786214924) (lf 1080992568731861164) (lf 1080992568731861164))) (node (node (lf 14429905055) (lf 3506557) (lf 9224480033421971603530) (lf 14429905055)) (node (lf 8120639529) (lf 8043492070646436053020) (lf 8120639529) (lf 8120639529)) (node (lf 9003002018649834291348) (lf 1144024264971616328) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 1103514964915290292) (lf 91268994875406) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 10551816850933027127310) (lf 1080956280485314600) (lf 10551816850933027127310) (lf 10551816850933027127310)) (node (lf 12819292335) (lf 9372062967922403770396) (lf 12819292335) (lf 12819292335)) (node (lf 138003407855771) (lf 1157552657113350158) (lf 138003407855771) (lf 138003407855771)) (node (lf 14020102025499227619388) (lf 111060607123476) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 15637749927) (lf 1080980469741125716) (lf 15637749927) (lf 15637749927)) (node (lf 1777865) (lf 963862687556223016) (lf 1777865) (lf 1777865)) (node (lf 1810593) (lf 13154656324) (lf 1810593) (lf 1810593)) (node (lf 3375389) (lf 91270471270436) (lf 3375389) (lf 3375389)))))) (node (node (node (node (node (lf 1335435) (lf 3408159) (lf 97867541135396) (lf 1335435)) (node (lf 15637815465) (lf 1080981569252753494) (lf 15637815465) (lf 15637815465)) (node (lf 15638012101) (lf 9372026945722454507560) (lf 15638012101) (lf 15638012101)) (node (lf 1712289) (lf 14093533217) (lf 1712289) (lf 1712289))) (node (node (lf 43433863553039) (lf 3293523) (lf 107764085456946) (lf 43433863553039)) (node (lf 1482805) (lf 8855391997673941401616) (lf 1482805) (lf 1482805)) (node (lf 5436448841) (lf 9150566944242804670516) (lf 5436448841) (lf 5436448841)) (node (lf 69826572574827) (lf 9076464693983683182604) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 14362787998) (lf 3473791) (lf 14362787998) (lf 14362787998)) (node (lf 16711622839) (lf 6862945485923151052828) (lf 16711622839) (lf 16711622839)) (node (lf 14564384979) (lf 9372026965513663807564) (lf 14564384979) (lf 14564384979)) (node (lf 66528440148023) (lf 97866064740366) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 10671579279) (lf 918828892922937388) (lf 10671579279) (lf 10671579279)) (node (lf 17114325151) (lf 8043555122140730982430) (lf 17114325151) (lf 17114325151)) (node (lf 9224371956933029609626) (lf 1157560353694859278) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 69827243729007) (lf 135249863294996) (lf 69827243729007) (lf 69827243729007)))) (node (node (node (lf 13490135173) (lf 3506477) (lf 9002893903664964468772) (lf 13490135173)) (node (lf 1433647) (lf 7600743184681767469072) (lf 1433647) (lf 1433647)) (node (lf 981897982156300426) (lf 7379517380278345973806) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 1876133) (lf 1157552659529269298) (lf 1876133) (lf 1876133))) (node (node (lf 927837191354318991) (lf 3162467) (lf 127556905664586) (lf 927837191354318991)) (node (lf 103915996995733) (lf 6420178589958019465240) (lf 103915996995733) (lf 103915996995733)) (node (lf 1728595) (lf 9371900852629469298742) (lf 1728595) (lf 1728595)) (node (lf 1144046262788374702) (lf 97865930522636) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 1270046982769180699) (lf 734173610880778264) (lf 1270046982769180699) (lf 1270046982769180699)) (node (lf 138001394393267) (lf 7822203199355556839452) (lf 138001394393267) (lf 138001394393267)) (node (lf 5973401673) (lf 9372062998708729348180) (lf 5973401673) (lf 5973401673)) (node (lf 1144050661371822262) (lf 9224173755661961019406) (lf 1144050661371822262) (lf 1144050661371822262))) (node (node (lf 1368227) (lf 95668451377198) (lf 1368227) (lf 1368227)) (node (lf 1548465) (lf 8043618172535514284062) (lf 1548465) (lf 1548465)) (node (lf 14832853149) (lf 1098966829697499156) (lf 14832853149) (lf 14832853149)) (node (lf 9445881518900173848766) (lf 7453223280784909303834) (lf 9445881518900173848766) (lf 9445881518900173848766)))) (node (node (node (lf 13624369291) (lf 3408193) (lf 127554489745446) (lf 13624369291)) (node (lf 3288719377) (lf 6862900443329807499280) (lf 3288719377) (lf 3288719377)) (node (lf 14027432077) (lf 8855337970971087274030) (lf 14027432077) (lf 14027432077)) (node (lf 136905372803241) (lf 1157559258209747018) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 7674638256168252850316) (lf 3482023) (lf 137454926381166) (lf 7674638256168252850316)) (node (lf 9002857885867424645268) (lf 7822320290746845429784) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 64327135158341) (lf 927843786141843514) (lf 64327135158341) (lf 64327135158341)) (node (lf 9445818464106941382832) (lf 7748542315054057996300) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 981886983952629915) (lf 819744752848519196) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 4094074909) (lf 9150422815860589019164) (lf 4094074909) (lf 4094074909)) (node (lf 16711885001) (lf 1157506477490077708) (lf 16711885001) (lf 16711885001)) (node (lf 136905641238745) (lf 9003056021156922195982) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 8412490009117514285188) (lf 100066497888310) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 117111747322053) (lf 9150566932148176764958) (lf 117111747322053) (lf 117111747322053)) (node (lf 14967070935) (lf 1157562553523453978) (lf 14967070935) (lf 14967070935)) (node (lf 3482023) (lf 107762474844186) (lf 3482023) (lf 3482023)))) (node (node (node (lf 95117487743109) (lf 3490121) (lf 9002893904764476096550) (lf 95117487743109)) (node (lf 16174686377) (lf 7822203192758487072784) (lf 16174686377) (lf 16174686377)) (node (lf 131405666967695) (lf 9371909855430677545006) (lf 131405666967695) (lf 131405666967695)) (node (lf 16846282987) (lf 1157560360539963508) (lf 16846282987) (lf 16846282987))) (node (node (lf 99516339626117) (lf 3506553) (lf 9224416979728653418564) (lf 99516339626117)) (node (lf 12819292327) (lf 9372026936926361485336) (lf 12819292327) (lf 12819292327)) (node (lf 119311307415701) (lf 8855392028460266979400) (lf 119311307415701) (lf 119311307415701)) (node (lf 68727329169461) (lf 9076491716680959082510) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 121506572181645) (lf 963859941058854942) (lf 121506572181645) (lf 121506572181645)) (node (lf 8523341883) (lf 9371873816738053865500) (lf 8523341883) (lf 8523341883)) (node (lf 121510733439131) (lf 1157509776159227918) (lf 121510733439131) (lf 121510733439131)) (node (lf 13946306040904549089338) (lf 7453223277486374420500) (lf 13946306040904549089338) (lf 13946306040904549089338))) (node (node (lf 57727649128485) (lf 927853684363739212) (lf 57727649128485) (lf 57727649128485)) (node (lf 57729796874309) (lf 7896107275837910876200) (lf 57729796874309) (lf 57729796874309)) (node (lf 1056849) (lf 1157536166049300518) (lf 1056849) (lf 1056849)) (node (lf 3326229) (lf 9224254827052323602458) (lf 3326229) (lf 3326229))))) (node (node (node (node (lf 1351813) (lf 3522847) (lf 127554355527716) (lf 1351813)) (node (lf 26941055082509) (lf 1117012565295038554) (lf 26941055082509) (lf 26941055082509)) (node (lf 58829174317131) (lf 7527055302971760164908) (lf 58829174317131) (lf 58829174317131)) (node (lf 1990885) (lf 15972810785) (lf 1990885) (lf 1990885))) (node (node (lf 96216999387275) (lf 3359063) (lf 130853829984306) (lf 96216999387275)) (node (lf 29140480991253) (lf 1143993478646038544) (lf 29140480991253) (lf 29140480991253)) (node (lf 5436416017) (lf 9372062981116543303732) (lf 5436416017) (lf 5436416017)) (node (lf 62129856700463) (lf 9002704739286475030540) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 1261056277933719577) (lf 734172510832263184) (lf 1261056277933719577) (lf 1261056277933719577)) (node (lf 12416524441) (lf 7895963154052764991516) (lf 12416524441) (lf 12416524441)) (node (lf 16577667287) (lf 981897976786665550) (lf 16577667287) (lf 16577667287)) (node (lf 1684412239320891446) (lf 127552879132686) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 14966579343) (lf 94568939749420) (lf 14966579343) (lf 14966579343)) (node (lf 499761) (lf 8855220868584682405918) (lf 499761) (lf 499761)) (node (lf 6241869909) (lf 1157515274120101908) (lf 6241869909) (lf 6241869909)) (node (lf 115457138711704186097745982) (lf 7748515297854340235284) (lf 115457138711704186097745982) (lf 115457138711704186097745982)))) (node (node (node (lf 13490266257) (lf 3227955) (lf 8781559996377811468324) (lf 13490266257)) (node (lf 131403519221927) (lf 9150269686876188377104) (lf 131403519221927) (lf 131403519221927)) (node (lf 1679437) (lf 8855256906177794457646) (lf 1679437) (lf 1679437)) (node (lf 1908841) (lf 945863684692525124) (lf 1908841) (lf 1908841))) (node (node (lf 44531361898509) (lf 3309923) (lf 137452510462026) (lf 44531361898509)) (node (lf 134702322573461) (lf 7822131139562495524888) (lf 134702322573461) (lf 134702322573461)) (node (lf 185823505580115) (lf 9150666024534118629430) (lf 185823505580115) (lf 185823505580115)) (node (lf 1974385) (lf 127552744914956) (lf 1974385) (lf 1974385))) (node (node (lf 87421711769739) (lf 918823944382414872) (lf 87421711769739) (lf 87421711769739)) (node (lf 138001528610971) (lf 6862999529118679597084) (lf 138001528610971) (lf 138001528610971)) (node (lf 8120901717) (lf 1144031961553010774) (lf 8120901717) (lf 8120901717)) (node (lf 2039929) (lf 8781532962685419290638) (lf 2039929) (lf 2039929))) (node (node (lf 1315079681447624741) (lf 900818892459933748) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 1515681) (lf 9371783745845017919518) (lf 1515681) (lf 1515681)) (node (lf 995415378645057692) (lf 1125988427461771284) (lf 995415378645057692) (lf 995415378645057692)) (node (lf 1056889) (lf 9076536759274302636058) (lf 1056889) (lf 1056889)))) (node (node (node (lf 42333143965709) (lf 3522881) (lf 137450094542886) (lf 42333143965709)) (node (lf 7583703085) (lf 7895918111459421437968) (lf 7583703085) (lf 7583703085)) (node (lf 14832738445) (lf 7822347324439237607470) (lf 14832738445) (lf 14832738445)) (node (lf 1117024664621449384) (lf 1157555960211685458) (lf 1117024664621449384) (lf 1117024664621449384))) (node (node (lf 46732801155093) (lf 3277173) (lf 7453367409167124955186) (lf 46732801155093)) (node (lf 65424633258023) (lf 9371864807339775852568) (lf 65424633258023) (lf 65424633258023)) (node (lf 102762974726248130400632852) (lf 8855419042361449857082) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16443662515) (lf 9224317869750525509644) (lf 16443662515) (lf 16443662515))) (node (node (lf 15944730714125) (lf 927831143905607708) (lf 15944730714125) (lf 15944730714125)) (node (lf 8389107741) (lf 7822320292945868685340) (lf 8389107741) (lf 8389107741)) (node (lf 51133398278219) (lf 1157516373094875148) (lf 51133398278219) (lf 51133398278219)) (node (lf 9445854497302812360888) (lf 9224443971639603740686) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 30239724216359) (lf 927843788759089210) (lf 30239724216359) (lf 30239724216359)) (node (lf 117111747289221) (lf 1144001175227432990) (lf 117111747289221) (lf 117111747289221)) (node (lf 14967038159) (lf 1157532867380150308) (lf 14967038159) (lf 14967038159)) (node (lf 3244301) (lf 130852219371546) (lf 3244301) (lf 3244301)))) (node (node (node (lf 112711552868493) (lf 3260747) (lf 8560199068592405823526) (lf 112711552868493)) (node (lf 1378133375436881971) (lf 7822230214356251344912) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 131406606491851) (lf 9371927869829187059758) (lf 131406606491851) (lf 131406606491851)) (node (lf 16175161517) (lf 5460875833932270125068) (lf 16175161517) (lf 16175161517))) (node (node (lf 954848893111279748) (lf 3277179) (lf 8781596046065551425610) (lf 954848893111279748)) (node (lf 1515577) (lf 6420178592157042720796) (lf 1515577) (lf 1515577)) (node (lf 134705007206549) (lf 9150566955237920948296) (lf 134705007206549) (lf 134705007206549)) (node (lf 134706483601589) (lf 6567779558648170446862) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 8117414157133615939732) (lf 810740302842593320) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 4228243487) (lf 8855401011470265925660) (lf 4228243487) (lf 4228243487)) (node (lf 122610245066955) (lf 9529729038) (lf 122610245066955) (lf 122610245066955)) (node (lf 1144052310303654074) (lf 91269397528596) (lf 1144052310303654074) (lf 1144052310303654074))) (node (node (lf 101716168335525) (lf 963883580894396494) (lf 101716168335525) (lf 101716168335525)) (node (lf 14027399365) (lf 9371864816135868874792) (lf 14027399365) (lf 14027399365)) (node (lf 1827033) (lf 1157560355305472038) (lf 1827033) (lf 1827033)) (node (lf 3490073) (lf 9076743924857162055706) (lf 3490073) (lf 3490073))))) (node (node (node (node (lf 13221601413) (lf 3309861) (lf 137449960325156) (lf 13221601413)) (node (lf 97318390243469) (lf 1144046257687216240) (lf 97318390243469) (lf 97318390243469)) (node (lf 1486246156383649867) (lf 9372026947921477763116) (lf 1486246156383649867) (lf 1486246156383649867)) (node (lf 1990819) (lf 17248977012) (lf 1990819) (lf 1990819))) (node (node (lf 113811198713999) (lf 3318163) (lf 111063828348996) (lf 113811198713999)) (node (lf 33538661720085) (lf 7822122132363240767512) (lf 33538661720085) (lf 33538661720085)) (node (lf 16174948559) (lf 9371783759039157452854) (lf 16174948559) (lf 16174948559)) (node (lf 13503584177088541573166) (lf 90169349013516) (lf 13503584177088541573166) (lf 13503584177088541573166))) (node (node (lf 1777817) (lf 837759150552727568) (lf 1777817) (lf 1777817)) (node (lf 67624059232307) (lf 6862963500321660567580) (lf 67624059232307) (lf 67624059232307)) (node (lf 1761491) (lf 9372026966613175435342) (lf 1761491) (lf 1761491)) (node (lf 136905775538359) (lf 137448483930126) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 270365) (lf 900815593925050414) (lf 270365) (lf 270365)) (node (lf 1056817) (lf 8043591150937750011934) (lf 1056817) (lf 1056817)) (node (lf 6241820749) (lf 1157522970701611028) (lf 6241820749) (lf 6241820749)) (node (lf 140204578889919) (lf 8560199058696801173524) (lf 140204578889919) (lf 140204578889919)))) (node (node (node (lf 109962438246532) (lf 3391797) (lf 9002956954059747770404) (lf 109962438246532)) (node (lf 855780697969049742) (lf 6420169578360718196752) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 12249052440094493409292) (lf 7600896323561772761134) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 66527500509225) (lf 1098986072023400516) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 10035389090458612408332) (lf 3309929) (lf 135254024044626) (lf 10035389090458612408332)) (node (lf 134702859460773) (lf 711652312329994264) (lf 134702859460773) (lf 134702859460773)) (node (lf 133605361377491) (lf 1144014369366966326) (lf 133605361377491) (lf 133605361377491)) (node (lf 16175194345) (lf 137448349712396) (lf 16175194345) (lf 16175194345))) (node (node (lf 120407060603019) (lf 1080953530968047640) (lf 120407060603019) (lf 120407060603019)) (node (lf 9224227824150620029082) (lf 8043600157037493141532) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 8120901657) (lf 9372063002007264231514) (lf 8120901657) (lf 8120901657)) (node (lf 66528306077785) (lf 7748542316153569624078) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 99517413531813) (lf 963869287243235380) (lf 99517413531813) (lf 99517413531813)) (node (lf 2105505) (lf 8855337962174994251806) (lf 2105505) (lf 2105505)) (node (lf 8523604059) (lf 10335035418) (lf 8523604059) (lf 8523604059)) (node (lf 2105585) (lf 7231871359099246788634) (lf 2105585) (lf 2105585)))) (node (node (node (lf 1207006483456327693) (lf 3227973) (lf 8781451911086266007590) (lf 1207006483456327693)) (node (lf 11879702701) (lf 7895963147455695224848) (lf 11879702701) (lf 11879702701)) (node (lf 61029271330831) (lf 9371873826633658515502) (lf 61029271330831) (lf 61029271330831)) (node (lf 9150666052578913616040) (lf 1157562557281550418) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 10182981059645553180693) (lf 3211639) (lf 9002920932959310135346) (lf 10182981059645553180693)) (node (lf 12416639155) (lf 7896161310237346398232) (lf 12416639155) (lf 12416639155)) (node (lf 119311307530389) (lf 1080966173472718906) (lf 119311307530389) (lf 119311307530389)) (node (lf 16846315731) (lf 7453151216593801478158) (lf 16846315731) (lf 16846315731))) (node (node (lf 85837127663781805736280084) (lf 1080953531236483100) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 12685058221) (lf 9371846795140289593372) (lf 12685058221) (lf 12685058221)) (node (lf 67626341195803) (lf 801729253753634828) (lf 67626341195803) (lf 67626341195803)) (node (lf 2056315) (lf 84672327663636) (lf 2056315) (lf 2056315))) (node (node (lf 100617059377319) (lf 1080966176089964602) (lf 100617059377319) (lf 100617059377319)) (node (lf 1026937276696404100) (lf 8855220874082240544808) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 14966972575) (lf 1157559255659610148) (lf 14966972575) (lf 14966972575)) (node (lf 3440913) (lf 7231925402294775332890) (lf 3440913) (lf 3440913)))) (node (node (node (lf 6346382602072256233604) (lf 3440973) (lf 9002956955159259398182) (lf 6346382602072256233604)) (node (lf 102816619602099) (lf 7822320286348798918672) (lf 102816619602099) (lf 102816619602099)) (node (lf 14966972559) (lf 1116988373421981742) (lf 14966972559) (lf 14966972559)) (node (lf 16174915757) (lf 7453124193896525578252) (lf 16174915757) (lf 16174915757))) (node (node (lf 12282224793) (lf 3416479) (lf 9076870052035007725642) (lf 12282224793)) (node (lf 3825639449) (lf 7526983236581629083676) (lf 3825639449) (lf 3825639449)) (node (lf 9003002018649834406036) (lf 9372026963314640552008) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1117027414004498612) (lf 9002749776382260445198) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 34636696870927) (lf 954855490918711336) (lf 34636696870927) (lf 34636696870927)) (node (lf 12819325103) (lf 9371927859933582409756) (lf 12819325103) (lf 12819325103)) (node (lf 138003676356763) (lf 1157522970298957838) (lf 138003676356763) (lf 138003676356763)) (node (lf 9372076526007534436538) (lf 9002758786880050085908) (lf 9372076526007534436538) (lf 9372076526007534436538))) (node (node (lf 128104984289447) (lf 1144027565989544014) (lf 128104984289447) (lf 128104984289447)) (node (lf 15638077641) (lf 954855488301465640) (lf 15638077641) (lf 15638077641)) (node (lf 1810649) (lf 11946696754) (lf 1810649) (lf 1810649)) (node (lf 3277083) (lf 9076897047244492931098) (lf 3277083) (lf 3277083))))) (node (node (node (node (lf 319503) (lf 3457321) (lf 7453367401470543560740) (lf 319503)) (node (lf 12684992677) (lf 5829855753602429288464) (lf 12684992677) (lf 12684992677)) (node (lf 113813212455051) (lf 9150395804158429397038) (lf 113813212455051) (lf 113813212455051)) (node (lf 15638241477) (lf 16778535034) (lf 15638241477) (lf 15638241477))) (node (node (lf 113811198828687) (lf 3473761) (lf 134153572876356) (lf 113811198828687)) (node (lf 101716973740197) (lf 702645113075236888) (lf 101716973740197) (lf 101716973740197)) (node (lf 14027432081) (lf 8855364996966898057270) (lf 14027432081) (lf 14027432081)) (node (lf 132507191861423) (lf 7748380185467472363532) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 32437673631771) (lf 981874338628845584) (lf 32437673631771) (lf 32437673631771)) (node (lf 67624193450011) (lf 9371720694350722990108) (lf 67624193450011) (lf 67624193450011)) (node (lf 16577716439) (lf 9150548947436481200212) (lf 16577716439) (lf 16577716439)) (node (lf 140204310421719) (lf 8560090969007209201678) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 1319069) (lf 963865988708352046) (lf 1319069) (lf 1319069)) (node (lf 1564849) (lf 7527109338470707314718) (lf 1564849) (lf 1564849)) (node (lf 6241755165) (lf 1157540562887917588) (lf 6241755165) (lf 6241755165)) (node (lf 140204310388959) (lf 6125057707475405668378) (lf 140204310388959) (lf 140204310388959)))) (node (node (node (lf 10403029131) (lf 3506491) (lf 97867675353126) (lf 10403029131)) (node (lf 8781505959783715618958) (lf 7822122127965194256400) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 13758980293) (lf 837765196524503086) (lf 13758980293) (lf 13758980293)) (node (lf 1621361843598065704) (lf 1157562556342026308) (lf 1621361843598065704) (lf 1621361843598065704))) (node (node (lf 14026940559) (lf 3285391) (lf 135255500439656) (lf 14026940559)) (node (lf 9002857885867424759972) (lf 7822230218754297856024) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 133055538430163) (lf 8043699252721969889338) (lf 133055538430163) (lf 133055538430163)) (node (lf 132507191877809) (lf 9076599801972504543244) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 120409073901723) (lf 756694358065217564) (lf 120409073901723) (lf 120409073901723)) (node (lf 4094124077) (lf 7600896313666168111132) (lf 4094124077) (lf 4094124077)) (node (lf 14564384921) (lf 141302814277665) (lf 14564384921) (lf 14564384921)) (node (lf 113643749955258445145505848) (lf 9002956941965119864846) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 125906229469349) (lf 98966986260532) (lf 125906229469349) (lf 125906229469349)) (node (lf 1459212463857270853) (lf 8043708244528061857822) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 6376054815) (lf 1157540563290570778) (lf 6376054815) (lf 6376054815)) (node (lf 3318163) (lf 9002758790178584969242) (lf 3318163) (lf 3318163)))) (node (node (node (lf 95118293049483) (lf 3375433) (lf 7453367402570055188518) (lf 95118293049483)) (node (lf 11879686313) (lf 7600833256674315042832) (lf 11879686313) (lf 11879686313)) (node (lf 131405666967755) (lf 954858786836348974) (lf 131405666967755) (lf 131405666967755)) (node (lf 8255266891) (lf 1157562558757945448) (lf 8255266891) (lf 8255266891))) (node (node (lf 117108525703317) (lf 3408249) (lf 8560199085085080240196) (lf 117108525703317)) (node (lf 12819292339) (lf 8855401009271242670104) (lf 12819292339) (lf 12819292339)) (node (lf 134704470319301) (lf 1144016568390221882) (lf 134704470319301) (lf 134704470319301)) (node (lf 2007157) (lf 84671925010446) (lf 2007157) (lf 2007157))) (node (node (lf 103914386186389) (lf 783715955963707422) (lf 103914386186389) (lf 103914386186389)) (node (lf 1564735) (lf 9371864809538799108124) (lf 1564735) (lf 1564735)) (node (lf 67626072629275) (lf 1157555955514064908) (lf 67626072629275) (lf 67626072629275)) (node (lf 68727731871803) (lf 9224065672569438814228) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 1384489) (lf 963880282359513160) (lf 1384489) (lf 1384489)) (node (lf 1687752) (lf 8043618178033072422952) (lf 1687752) (lf 1687752)) (node (lf 778321) (lf 11141128230) (lf 778321) (lf 778321)) (node (lf 3178773) (lf 9224173762259030786074) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1171471) (lf 3162451) (lf 9224416963235979001894) (lf 1171471)) (node (lf 837769598330101922) (lf 7600977371862391160848) (lf 837769598330101922) (lf 837769598330101922)) (node (lf 5436465229) (lf 8043618184630142189620) (lf 5436465229) (lf 5436465229)) (node (lf 131957100478636) (lf 81373255860236) (lf 131957100478636) (lf 131957100478636))) (node (node (lf 12215107736) (lf 3539325) (lf 9224444009022999085138) (lf 12215107736)) (node (lf 8120639513) (lf 8855148809891132719132) (lf 8120639513) (lf 8120639513)) (node (lf 1761367) (lf 9371873843126332932172) (lf 1761367) (lf 1761367)) (node (lf 1117027413064843444) (lf 7231871352502177021966) (lf 1117027413064843444) (lf 1117027413064843444))) (node (node (lf 10551960966121102983182) (lf 92369916493864) (lf 10551960966121102983182) (lf 10551960966121102983182)) (node (lf 12819292319) (lf 1144000075715805212) (lf 12819292319) (lf 12819292319)) (node (lf 138003407790235) (lf 1071945231530573838) (lf 138003407790235) (lf 138003407790235)) (node (lf 114852675792889672658288700) (lf 115458653700116) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 11879653541) (lf 1117009266760155220) (lf 11879653541) (lf 11879653541)) (node (lf 1908937) (lf 981877086065737768) (lf 1908937) (lf 1908937)) (node (lf 1777873) (lf 17248583748) (lf 1777873) (lf 1777873)) (node (lf 3391773) (lf 6567788577942053109796) (lf 3391773) (lf 3391773)))))) (node (node (node (node (node (lf 10872766596) (lf 3440927) (lf 107763145932836) (lf 10872766596)) (node (lf 15637881001) (lf 117658683932758) (lf 15637881001) (lf 15637881001)) (node (lf 15638077641) (lf 1116985074887098408) (lf 15638077641) (lf 15638077641)) (node (lf 9445732885817342951584) (lf 17248698450) (lf 9445732885817342951584) (lf 9445732885817342951584))) (node (node (lf 5301854223) (lf 3342675) (lf 111062620389426) (lf 5301854223)) (node (lf 31339638579237) (lf 1080943083728535568) (lf 31339638579237) (lf 31339638579237)) (node (lf 7583965261) (lf 981883683135504436) (lf 7583965261) (lf 7583965261)) (node (lf 62129856929839) (lf 6051225687487578062860) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 1253401) (lf 3506559) (lf 1253401) (lf 1253401)) (node (lf 12416622761) (lf 7379454319987958022172) (lf 12416622761) (lf 12416622761)) (node (lf 14564384979) (lf 9372062994310682837068) (lf 14564384979) (lf 14564384979)) (node (lf 69826975031351) (lf 107761669537806) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 12819095707) (lf 954857689941966892) (lf 12819095707) (lf 12819095707)) (node (lf 516157) (lf 6862972508620426952734) (lf 516157) (lf 516157)) (node (lf 9224362949183415074970) (lf 1157562552718147598) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 69827243663423) (lf 137448886583316) (lf 69827243663423) (lf 69827243663423)))) (node (node (node (lf 13490266245) (lf 3457327) (lf 9076680879959936892964) (lf 13490266245)) (node (lf 61026049777679) (lf 7822104113566684741648) (lf 61026049777679) (lf 61026049777679)) (node (lf 1053955576194228362) (lf 7600878309163263246382) (lf 1053955576194228362) (lf 1053955576194228362)) (node (lf 16443547845) (lf 1157559256599134258) (lf 16443547845) (lf 16443547845))) (node (node (lf 927837191354310794) (lf 3195235) (lf 130855440597066) (lf 927837191354310794)) (node (lf 134702859460787) (lf 6641539518842936737816) (lf 134702859460787) (lf 134702859460787)) (node (lf 50033618231379) (lf 9371909859828724056118) (lf 50033618231379) (lf 50033618231379)) (node (lf 1080995317913600174) (lf 107761535320076) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 1270064574955225115) (lf 783715955561054232) (lf 1270064574955225115) (lf 1270064574955225115)) (node (lf 138001394393243) (lf 8043564128240474112028) (lf 138001394393243) (lf 138001394393243)) (node (lf 8120901719) (lf 1144030862041382996) (lf 8120901719) (lf 8120901719)) (node (lf 1117028513516011702) (lf 7453367389375915655182) (lf 1117028513516011702) (lf 1117028513516011702))) (node (node (lf 1466531) (lf 1144009973803499566) (lf 1466531) (lf 1466531)) (node (lf 1548449) (lf 8855274911780210950174) (lf 1548449) (lf 1548449)) (node (lf 14832804045) (lf 1157559254585868308) (lf 14832804045) (lf 14832804045)) (node (lf 2105473) (lf 7748371185964799000602) (lf 2105473) (lf 2105473)))) (node (node (node (lf 909811796654784651) (lf 3440961) (lf 130853024677926) (lf 909811796654784651)) (node (lf 7583703087) (lf 7379409277394614468624) (lf 7583703087) (lf 7583703087)) (node (lf 14832738501) (lf 9150485876150976970798) (lf 14832738501) (lf 14832738501)) (node (lf 132506789159081) (lf 1157560357721391178) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 1220629) (lf 3506545) (lf 135256305746036) (lf 1220629)) (node (lf 1499191) (lf 7896107267041817853976) (lf 1499191) (lf 1499191)) (node (lf 46734814781461) (lf 9371873833230728282170) (lf 46734814781461) (lf 46734814781461)) (node (lf 16577896691) (lf 8781596011980690964492) (lf 16577896691) (lf 16577896691))) (node (node (lf 981886983818403978) (lf 837759151358033948) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 8389107765) (lf 837755300919853084) (lf 8389107765) (lf 8389107765)) (node (lf 14564270233) (lf 747674506507853836) (lf 14564270233) (lf 14564270233)) (node (lf 136905641238713) (lf 9076842997451894620174) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 8412526037914533249156) (lf 1144014371850010678) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 112713432342661) (lf 981871588507598878) (lf 112713432342661) (lf 112713432342661)) (node (lf 14967070927) (lf 747687708901818404) (lf 14967070927) (lf 14967070927)) (node (lf 3514795) (lf 111061009776666) (lf 3514795) (lf 3514795)))) (node (node (node (lf 112709673787525) (lf 3539273) (lf 9076680881059448520742) (lf 112709673787525)) (node (lf 16174686353) (lf 8043564121643404345360) (lf 16174686353) (lf 16174686353)) (node (lf 14966972619) (lf 8855419035764380090414) (lf 14966972619) (lf 14966972619)) (node (lf 16040943819) (lf 1157562559563251828) (lf 16040943819) (lf 16040943819))) (node (node (lf 117110136348821) (lf 3187075) (lf 9003083072441500418116) (lf 117110136348821)) (node (lf 16577454263) (lf 1143997876692549656) (lf 16577454263) (lf 16577454263)) (node (lf 134704738771093) (lf 9150539933640156676168) (lf 134704738771093) (lf 134704738771093)) (node (lf 1675407239156768852) (lf 9224065669270903930894) (lf 1675407239156768852) (lf 1675407239156768852))) (node (node (lf 121508719730837) (lf 981874339568369694) (lf 121508719730837) (lf 121508719730837)) (node (lf 4228309039) (lf 8043735265026314502172) (lf 4228309039) (lf 4228309039)) (node (lf 138003542139083) (lf 738678859104550926) (lf 138003542139083) (lf 138003542139083)) (node (lf 140204578857179) (lf 7748371182666264117268) (lf 140204578857179) (lf 140204578857179))) (node (node (lf 57728185999397) (lf 981896879892283468) (lf 57728185999397) (lf 57728185999397)) (node (lf 1477229061658452036) (lf 8855337967672552390696) (lf 1477229061658452036) (lf 1477229061658452036)) (node (lf 663585) (lf 945847192018108454) (lf 663585) (lf 663585)) (node (lf 3408153) (lf 9224281848650087874586) (lf 3408153) (lf 3408153))))) (node (node (node (node (lf 1613957) (lf 3178789) (lf 130852890460196) (lf 1613957)) (node (lf 11068316686594672459788) (lf 119857707188314) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 58829979623499) (lf 9371765739143089799212) (lf 58829979623499) (lf 58829979623499)) (node (lf 1876131) (lf 17248927854) (lf 1876131) (lf 1876131))) (node (node (lf 113809185431691) (lf 3359067) (lf 134152364916786) (lf 113809185431691)) (node (lf 64324987412517) (lf 5829873772398985314328) (lf 64324987412517) (lf 64324987412517)) (node (lf 7583965201) (lf 1144013269855338548) (lf 7583965201) (lf 7583965201)) (node (lf 69826438324271) (lf 9076491715581447454732) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 10330573028833030774804) (lf 734173610343907344) (lf 10330573028833030774804) (lf 10330573028833030774804)) (node (lf 16711622825) (lf 8043537106642709839900) (lf 16711622825) (lf 16711622825)) (node (lf 14967038163) (lf 9371927887421373104206) (lf 14967038163) (lf 14967038163)) (node (lf 1684415537855774774) (lf 130851414065166) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 8191210140627843104910) (lf 810743601377476654) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 466993) (lf 9371729702649489375262) (lf 466993) (lf 466993)) (node (lf 6241869901) (lf 9932382228) (lf 6241869901) (lf 6241869901)) (node (lf 115457138711701987074490430) (lf 8781532965983954173972) (lf 115457138711701987074490430) (lf 115457138711701987074490430)))) (node (node (node (lf 13490266265) (lf 3277107) (lf 9002920925262728740900) (lf 13490266265)) (node (lf 105015105872015) (lf 684626316519211024) (lf 105015105872015) (lf 105015105872015)) (node (lf 44535388921869) (lf 9150404811357684154414) (lf 44535388921869) (lf 44535388921869)) (node (lf 66528037642313) (lf 1157540566109143108) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 10035389081661512728588) (lf 3342691) (lf 127557442535506) (lf 10035389081661512728588)) (node (lf 101716973625493) (lf 7895918115857467949080) (lf 101716973625493) (lf 101716973625493)) (node (lf 185823505596499) (lf 9372026953419035902006) (lf 185823505596499) (lf 185823505596499)) (node (lf 13577380161132323012656) (lf 130851279847436) (lf 13577380161132323012656) (lf 13577380161132323012656))) (node (node (lf 102815008792731) (lf 954852741401444376) (lf 102815008792731) (lf 102815008792731)) (node (lf 138001260109979) (lf 7822230220953321111580) (lf 138001260109979) (lf 138001260109979)) (node (lf 5973385241) (lf 1080983765658763354) (lf 5973385241) (lf 5973385241)) (node (lf 66528440393833) (lf 9002893891570336563214) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 160531650773029) (lf 918833290969448500) (lf 160531650773029) (lf 160531650773029)) (node (lf 2105529) (lf 7600959365160463040542) (lf 2105529) (lf 2105529)) (node (lf 1826911) (lf 1157562553120800788) (lf 1826911) (lf 1826911)) (node (lf 1056881) (lf 9224110711864247484442) (lf 1056881) (lf 1056881)))) (node (node (node (lf 42334217707533) (lf 3547567) (lf 7231925408891845099558) (lf 42334217707533)) (node (lf 3288670225) (lf 8043492064049366286352) (lf 3288670225) (lf 3288670225)) (node (lf 8117504253868195217548) (lf 8043708253324154880046) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1080992018976014504) (lf 1098993768604794962) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 46732801187861) (lf 3309941) (lf 7748515314347014651954) (lf 46732801187861)) (node (lf 11437260579666835947558) (lf 7822347312344609701912) (lf 11437260579666835947558) (lf 11437260579666835947558)) (node (lf 102762974726246480931749908) (lf 9150566947541339553850) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 16846348531) (lf 6051198666989325418510) (lf 16846348531) (lf 16846348531))) (node (node (lf 51129237069845) (lf 954852741669879836) (lf 51129237069845) (lf 51129237069845)) (node (lf 12685107381) (lf 7896107269240841109532) (lf 12685107381) (lf 12685107381)) (node (lf 67626206978131) (lf 9395511308) (lf 67626206978131) (lf 67626206978131)) (node (lf 9445854497302812229816) (lf 9224470993237368012814) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 3691323431) (lf 954865386523361338) (lf 3691323431) (lf 3691323431)) (node (lf 1026937276964864197) (lf 6715398561528040243240) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 17114587351) (lf 1157552658589745188) (lf 17114587351) (lf 17114587351)) (node (lf 3293453) (lf 134150754304026) (lf 3293453) (lf 3293453)))) (node (node (node (lf 112710479093893) (lf 3293515) (lf 8781559997477323096102) (lf 112710479093893)) (node (lf 168228903354419) (lf 9371765723749927010320) (lf 168228903354419) (lf 168228903354419)) (node (lf 122609439694991) (lf 9150666020136072118318) (lf 122609439694991) (lf 122609439694991)) (node (lf 15772262573) (lf 78074720927756) (lf 15772262573) (lf 15772262573))) (node (node (lf 954862087519273109) (lf 3309947) (lf 9224317903835385970762) (lf 954862087519273109)) (node (lf 3825655861) (lf 6641539521041959993372) (lf 3825655861) (lf 3825655861)) (node (lf 134704470204565) (lf 981894678251782216) (lf 134704470204565) (lf 134704470204565)) (node (lf 136905641205941) (lf 7231862345302922264590) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 8117414157133615939724) (lf 837761900606865448) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 8523341871) (lf 8855419025868775440412) (lf 8523341871) (lf 8523341871)) (node (lf 138003676356819) (lf 10805690382) (lf 138003676356819) (lf 138003676356819)) (node (lf 1144052310303523002) (lf 7231871355800711905300) (lf 1144052310303523002) (lf 1144052310303523002))) (node (node (lf 11342766245) (lf 981897979403911246) (lf 11342766245) (lf 11342766245)) (node (lf 14564270277) (lf 8855364989270316662824) (lf 14564270277) (lf 14564270277)) (node (lf 1827025) (lf 1125991177113255974) (lf 1827025) (lf 1827025)) (node (lf 3522841) (lf 9076843004048964386842) (lf 3522841) (lf 3522841))))) (node (node (node (node (lf 11074183301) (lf 3326245) (lf 7453286336677250744356) (lf 11074183301)) (node (lf 11879686309) (lf 136350381604984) (lf 11879686309) (lf 11879686309)) (node (lf 1486246157188956235) (lf 9372062976718496792620) (lf 1486246157188956235) (lf 1486246157188956235)) (node (lf 133056612303010) (lf 16509747233) (lf 133056612303010) (lf 133056612303010))) (node (node (lf 96217938911371) (lf 3375457) (lf 115461874925636) (lf 96217938911371)) (node (lf 64324987297813) (lf 7895909108658213191704) (lf 64324987297813) (lf 64324987297813)) (node (lf 14027448465) (lf 9371846809433940754486) (lf 14027448465) (lf 14027448465)) (node (lf 13503584176538449985582) (lf 91268860657676) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 12416393365) (lf 918823943845543952) (lf 12416393365) (lf 12416393365)) (node (lf 67624059232283) (lf 7822194192156302082076) (lf 67624059232283) (lf 67624059232283)) (node (lf 16577650899) (lf 9372062995410194464846) (lf 16577650899) (lf 16577650899)) (node (lf 140204444672215) (lf 7231925395697705566222) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 270361) (lf 918829992434565166) (lf 270361) (lf 270361)) (node (lf 96718788214909369626001440) (lf 6863008537417445982238) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 8389369941) (lf 882794047583322132) (lf 8389369941) (lf 8389369941)) (node (lf 140204578824415) (lf 8781559987581718446100) (lf 140204578824415) (lf 140204578824415)))) (node (node (node (lf 109962438312068) (lf 3424565) (lf 9224317882944665042980) (lf 109962438312068)) (node (lf 1071961176731410598) (lf 6862891436130552741904) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 114912724082885) (lf 8043618181331607306286) (lf 114912724082885) (lf 114912724082885)) (node (lf 1621361844068098120) (lf 1157559257807093828) (lf 1621361844068098120) (lf 1621361844068098120))) (node (node (lf 9731956877) (lf 3342697) (lf 137453047332946) (lf 9731956877)) (node (lf 134702859460757) (lf 6715371531134182948888) (lf 134702859460757) (lf 134702859460757)) (node (lf 1089990970954121427) (lf 8043681238323460374586) (lf 1089990970954121427) (lf 1089990970954121427)) (node (lf 16175194321) (lf 7231925394598193938444) (lf 16175194321) (lf 16175194321))) (node (node (lf 120409073885339) (lf 1116982327987077144) (lf 120409073885339) (lf 120409073885339)) (node (lf 1126004373065261210) (lf 9371765730346996776988) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 14564384981) (lf 9372063014101892137072) (lf 14564384981) (lf 14564384981)) (node (lf 66528306077753) (lf 8781559984283183562766) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 95119098552453) (lf 981883685752750132) (lf 95119098552453) (lf 95119098552453)) (node (lf 9445588753034933305504) (lf 7600977379558972555294) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 6376087583) (lf 10805788698) (lf 6376087583) (lf 6376087583)) (node (lf 3187075) (lf 7453232287984164061210) (lf 3187075) (lf 3187075)))) (node (node (node (lf 86321394720907) (lf 3260741) (lf 9002812839971183280166) (lf 86321394720907)) (node (lf 11879702697) (lf 756683910557270032) (lf 11879702697) (lf 11879702697)) (node (lf 100949364644900102929465358) (lf 8043735274921919152174) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1925227) (lf 1157555961688080488) (lf 1925227) (lf 1925227))) (node (node (lf 1243039680132481045) (lf 3252619) (lf 9076707909254282559538) (lf 1243039680132481045)) (node (lf 12416639143) (lf 8855392002071987912728) (lf 12416639143) (lf 12416639143)) (node (lf 121510330785989) (lf 9372026955618059157562) (lf 121510330785989) (lf 121510330785989)) (node (lf 16846315699) (lf 7748299121773691174926) (lf 16846315699) (lf 16846315699))) (node (node (lf 85837127663781805736280076) (lf 1116982328255512604) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 12685058205) (lf 7822338307344378200092) (lf 12685058205) (lf 12685058205)) (node (lf 67626072694859) (lf 1157522970164740108) (lf 67626072694859) (lf 67626072694859)) (node (lf 69827377979483) (lf 7231817312605183361044) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 95668787273890) (lf 1116994973108994106) (lf 95668787273890) (lf 95668787273890)) (node (lf 1026937276964839556) (lf 9150368779262130241576) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 17114587295) (lf 1157562554194542628) (lf 17114587295) (lf 17114587295)) (node (lf 3457297) (lf 7748434236359582302234) (lf 3457297) (lf 3457297)))) (node (node (node (lf 7526974222789667537028) (lf 3457357) (lf 9224317884044176670758) (lf 7526974222789667537028)) (node (lf 133602945179827) (lf 7896107262643771342864) (lf 133602945179827) (lf 133602945179827)) (node (lf 16040714383) (lf 9372062977818008420398) (lf 16040714383) (lf 16040714383)) (node (lf 131957100675276) (lf 7748272099076415275020) (lf 131957100675276) (lf 131957100675276))) (node (node (lf 14429708441) (lf 3441021) (lf 9076897073632771997770) (lf 14429708441)) (node (lf 8120639541) (lf 7600770212876601507868) (lf 8120639541) (lf 8120639541)) (node (lf 9002984002601856041108) (lf 1117002667073142856) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1117027414004367540) (lf 9076536752677232869390) (lf 1117027414004367540) (lf 1117027414004367540))) (node (node (lf 52228882915343) (lf 963862690173468712) (lf 52228882915343) (lf 52228882915343)) (node (lf 12819325087) (lf 1080949680798302236) (lf 12819325087) (lf 12819325087)) (node (lf 138003407855819) (lf 882794047180668942) (lf 138003407855819) (lf 138003407855819)) (node (lf 68727732084829) (lf 97866467393556) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 12416524455) (lf 963886879429279828) (lf 12416524455) (lf 12416524455)) (node (lf 1712329) (lf 9371900844932887904296) (lf 1712329) (lf 1712329)) (node (lf 1810641) (lf 17248436274) (lf 1810641) (lf 1810641)) (node (lf 3293467) (lf 9224470999834437779482) (lf 3293467) (lf 3293467))))) (node (node (node (node (lf 10268844165) (lf 3522857) (lf 7748515306650433257508) (lf 10268844165)) (node (lf 11611185293) (lf 6641512492847125954576) (lf 11611185293) (lf 11611185293)) (node (lf 120410282221707) (lf 810743598760230958) (lf 120410282221707) (lf 120410282221707)) (node (lf 15638241445) (lf 17249026170) (lf 15638241445) (lf 15638241445))) (node (node (lf 783713206245908618) (lf 3490145) (lf 135253084520516) (lf 783713206245908618)) (node (lf 101716973740181) (lf 9371648634557661675544) (lf 101716973740181) (lf 101716973740181)) (node (lf 16174948553) (lf 9371873831031705026614) (lf 16174948553) (lf 16174948553)) (node (lf 140203773485263) (lf 8560036924712169029644) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 50029859676187) (lf 1080953530431176720) (lf 50029859676187) (lf 50029859676187)) (node (lf 67623924949019) (lf 6862972507520915324956) (lf 67623924949019) (lf 67623924949019)) (node (lf 2023639) (lf 9371927890719907987540) (lf 2023639) (lf 2023639)) (node (lf 135805995245751) (lf 8781451897892126474254) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 1319065) (lf 981880387217866798) (lf 1319065) (lf 1319065)) (node (lf 1564833) (lf 7600896314765679738910) (lf 1564833) (lf 1564833)) (node (lf 8389369885) (lf 1044923634168954900) (lf 8389369885) (lf 8389369885)) (node (lf 9445881521099734106334) (lf 90170288537626) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 13624254603) (lf 3522875) (lf 107763280150566) (lf 13624254603)) (node (lf 1071961176664227982) (lf 8043483056850111528976) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 14832738507) (lf 9371783754641110941742) (lf 14832738507) (lf 14832738507)) (node (lf 136904835899593) (lf 1157540566511796298) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 11879456909) (lf 3408241) (lf 137454523727976) (lf 11879456909)) (node (lf 9002857885867424759956) (lf 9371765728147973521432) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 133055538446547) (lf 9371864826031473524794) (lf 133055538446547) (lf 133055538446547)) (node (lf 16175145169) (lf 7748515293456293724172) (lf 16175145169) (lf 16175145169))) (node (node (lf 120409073868939) (lf 774708756574732316) (lf 120409073868939) (lf 120409073868939)) (node (lf 4094124061) (lf 7822257242551085383708) (lf 4094124061) (lf 4094124061)) (node (lf 14564368585) (lf 141303619682337) (lf 14564368585) (lf 14564368585)) (node (lf 113643749955257345633878072) (lf 9076743918260092289038) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 99517413499013) (lf 1144013272338382900) (lf 99517413499013) (lf 99517413499013)) (node (lf 178125984563269) (lf 8043735266125826129950) (lf 178125984563269) (lf 178125984563269)) (node (lf 8523604047) (lf 1157552657918656538) (lf 8523604047) (lf 8523604047)) (node (lf 3350935) (lf 9076545766473557393434) (lf 3350935) (lf 3350935)))) (node (node (node (lf 112710479093899) (lf 3408201) (lf 7748515307749944885286) (lf 112710479093899)) (node (lf 11879686289) (lf 7822194185559232315408) (lf 11879686289) (lf 11879686289)) (node (lf 114912858300559) (lf 9371900848231422787630) (lf 114912858300559) (lf 114912858300559)) (node (lf 1958123) (lf 1157559260625666158) (lf 1958123) (lf 1958123))) (node (node (lf 99516071190661) (lf 3424633) (lf 9076707919149887209540) (lf 99516071190661)) (node (lf 12282388647) (lf 9150548914451132366872) (lf 12282388647) (lf 12282388647)) (node (lf 117112149942421) (lf 9371864833728054919240) (lf 117112149942421) (lf 117112149942421)) (node (lf 68727597867093) (lf 7231817309306648477710) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 121506572230805) (lf 810737553727979550) (lf 121506572230805) (lf 121506572230805)) (node (lf 4228341815) (lf 7822347314543632957468) (lf 4228341815) (lf 4228341815)) (node (lf 104576584825608357357895706) (lf 1157559254048997388) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 69827243499579) (lf 6125057704176870785044) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 26940786663461) (lf 981894680869027912) (lf 26940786663461) (lf 26940786663461)) (node (lf 1753288) (lf 837761897989619752) (lf 1753288) (lf 1753288)) (node (lf 761945) (lf 17248337958) (lf 761945) (lf 761945)) (node (lf 3227925) (lf 8560172040397571784730) (lf 3227925) (lf 3227925)))) (node (node (node (lf 2080514063) (lf 3195219) (lf 9003083055948826001446) (lf 2080514063)) (node (lf 1089971177462849698) (lf 7822338300747308433424) (lf 1089971177462849698) (lf 1089971177462849698)) (node (lf 5436465225) (lf 9371864822732938641460) (lf 5436465225) (lf 5436465225)) (node (lf 128658162942124) (lf 6567707499954620760076) (lf 128658162942124) (lf 128658162942124))) (node (node (lf 14362591384) (lf 3359103) (lf 14362591384) (lf 14362591384)) (node (lf 12416639157) (lf 9150296715071022415900) (lf 12416639157) (lf 12416639157)) (node (lf 65427317907539) (lf 954875279510765644) (lf 65427317907539) (lf 65427317907539)) (node (lf 2023543) (lf 7748380186566983991310) (lf 2023543) (lf 2023543))) (node (node (lf 10551960982613844549658) (lf 783720904101576748) (lf 10551960982613844549658) (lf 10551960982613844549658)) (node (lf 17114325175) (lf 6862945487022662680606) (lf 17114325175) (lf 17114325175)) (node (lf 9224371956933029675210) (lf 1157555955648282638) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 14020102025499227422780) (lf 127553281785876) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 128104984289445) (lf 116559172304980) (lf 128104984289445) (lf 128104984289445)) (node (lf 128107132035269) (lf 9371927866530652176424) (lf 128107132035269) (lf 128107132035269)) (node (lf 2105561) (lf 13556596769) (lf 2105561) (lf 2105561)) (node (lf 3473693) (lf 7231871364596804927524) (lf 3473693) (lf 3473693)))))))
set_option maxRecDepth 524288 in
private def p40241 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x6a410f8c0f039209341a5821310461f143ff8e150dbe329407180e7157e2cdc0cb859f02b1488e308860b00921ec43d98cb30f6a32bc65a87a70bfe17e471381a9043e303c340824d0696084c225882309f61f1465288f90dbe165c3c04e278f621ecc6598cb5138e0ebc1d482c518f61b846ea8da7051a09fc7135221877e487e3048851243b239c452521b8f621ecc6598cb50f6a180c2fc83b30752088c33c86810c22198c325844f078a1bcc64fcca50dbe3852619c7b10f6a32bc30185f107660e84341823b08f630cc3468c9ea433002c0035217822203f290ac59f069a0554909c8010f8e23ec3c052078daa481a908c1a70dae0cbc141512f8c521b34897520f80820522906c7b50cbe19da905c32f028148260c28142a25710c489552078f621dac2bd87baa40b14541f052038082001a900c297036547fe3d885d30c0d47f62d2813502dd47ee1bb8139031d47e63228752963747e41a0833d163547e658a834b168d47de3d685270b6217a28fad1d3108d47ce8e88158a3e30e842f8818e826704cc00351ef8bd2463c47f8896a3db06741a98373076d47ae5d78580a2030eac1cd9100a3d300f400351e78a7e13d2620c5c723be31028f2c53f07ad478e2f885f3076d47861e285a7089d477e2d085a307ad477642283969883124c1f78606975f12e425d86d50b092e265d7808501062e225d7cbaf010231028edc6c70e4947663698280a3af1b3c39151d58f92228a8e9c7c311bd47462f487fd11ea22628e7c8f5104147360ce85ab00e605ba8e5c8f51111227e3e3889f0bd121e61a5859b042610d441288a110f1472641188c511f123fe48088fea38f106c2c051c5a06e156481951c38a8a1d428e0c31f155146fe44087f391ae1fca8dec31f1d4946ee18f9084a37318741ea51b78cc219fa8dac4ef05790b6e19582db0dae0a0a8d9c6490ea546c655a86e1156546be12e8355036a088a8d6c6cf0c2d46ae0da91a986aa0af28d3c6190c2d46961aa825d076d468e3308616a34320041cb919f8f8e212a8cecdf71bea0eda8cdcddb1bbe0eda8ccc3730661364e0d182af03da071a6c8cd911b260eda8cbc6d70c2d4656435888091df2254477518d869a46323c7c7a90b761e3a8c9c7910e5520ee480883aa323199430b518f8f521e3a8c6c7ab0b3e0e5c0ac884511ea1ff28c5c7af0d6246261cb88c3118a21228c3c8d711d546163148616911b240444647bd910a1bac3de88cea20b0ae40e448a7914e18226b8c2271ae1393630183b5076601b40624e338da244626e8c7b30bfe17e436e84fb0996339a40cc45122591eee3dd86650f62072c3da83b307421a8c352847704691efe3df8818981314540824bf7801e001a5f9c017000d2f4e3da87b10d4521ae46b886a8f771ec41d483a10cc21eec3b8876b0dae0cc2441c85111ce20a2417c3f307bd1eee2a58c09230a20bc3dd8882915713148b448839c9a38cc0e587b30bfe17e41d983af0c42189430c84f11cbe37441048e57098a078c5fa8bf3095a1b8444381b1102f1efc40b47bb9c0e17e42ff862109e218940e583a1076608dc2a587b1075e18641048e151bfa441426287bb17ee1a3c5e947bb8c1222ac3dd8883095a38542628dfc8f6f1ecc30488a511561edc3dd880f110606c4256828509821bda8c1c42d078520be417866123061b5c6fb51858bf217c460485810cc2188c8b151838f620ea41d0876d0c2e069c19851638f6a458a8c0c7b7101e06ca8bfc4c522fb12b48bdc3c322f3446c43e5177829a04a406c87f10fbb239c3ee5175829a04a28b9c0e9000d3276349868b193945c637086df22df09c48b6d15b095945ae44a8884a2cf459c30451698c1212b48b3c8ab22bf22f4441482f981219848af86c90d9e20bc7034cb187e2192a417c60d0bf217c42c0854b0f6a20bc33b842d083610f471b9109095e21f43db8851077e326e1f183dc905f17e42f8858122ce072c13483a1075e0bac2a5882f0f76215c3068c9b0f6a19dc216843d1c6613141e14c9b8c1a072c3da85ff0bf20ecc1d082370cee106c21e84f11bfa131464d482f8f6620bc441826f196212b28b3c2cd1c31459600c8006a2c710f433b5161883e001a8afc2690cc21ec41d483a106621db28aec4af04e6456e4428895106145660f181b0981319843d886d518121db28abc2cd2273182489c8272a2ab00540034cb18dc61b946584c9b993630a43468ca0a2a717fc2fc8017003613ea8a8c14d01b1453e1668272a29b22ac304514b83664526414914791ce203a8a2d141228744e43045141851e09c289fd10710d544f63d984e10de544ee3048271227322ac89bc8bd105d44d62169124a26718c472051318e0e31da897c7b305561bd2896d121083130261d483a10662069c30b8c091c1d44ae20b9129a23a0efa893c89510dd44968908416a24700548884c0983960e841d982370c42189430c9119220a0ebc1d981cb041238646008e150e5e382a600c7b50f661ec46048c010d162f5a890c7b910d5447e20b83c3223b21a488dc8e710a144663d987b10a2e1c8a88bc7b50f62319c63686890831445600486132221444e00491118076001a3dcc7b9221f22a4304510d8c22442e28a84bea21313f41f0510791ae22a2882ce0b03c6372a881c3b3074244060d28234a1ff0ecc1d781d50411) (ReplayFast.packedGroup 6 0x17e42f8881b018e20dc36e86df0dc2329463d84f101c6039c21e8abf166e065c2cf834d11121f043fe88f302aa1dfc08d85811956156c5edc55d1c7d22263d887b319660bf40cb9226906f0a643d887b319661ed46578cb50f4e222441b8b369113206c06382990f621ecc65987a711121cfc46e88e50f821f1c47987ed17b62afc653c197021d327e129848f0d652f6e3d88cb50f4e037406d8ca518f6165c537c3470f01222617e82f7157e036c63d481b86361ed441186770cf21ec42fc83b50752206c4448b3700e605c2444c2990f621ecc65987b5195e32d43d388378b3e0d343c0865511e60e3c17d82fd0f822f6c55f88bf0d6600bc2458c9690371ec43d98cb3196a17fc2fc86dd0dbe13d46524655869a167c39f878111ba179e47a88f286371ed441186770cf20a643d887b3196632bc65a87a70bf20ed41d4883717b60bec12885e7018e195440d873f11ba237c3e087c311e6230435985e1091e1e04537834d00da0c6a40dc7b10f6632cc2938515194d19562f380c7106e208c3da867705321ec43d98cb3196a17fc2fc86dd0dbe329427d83c50caa382a2f3c7b10f6632cc41b8bdb05f6129414c8cb50f4e327c4448e270f621ed465782510f6632cc17d82990f4e07ac40d881d0f861f1446087eb0d66179c245848f021e325c537802b157d389e3d387b1196a1ecc6598299094a20dc5ed82fb193e329441189c70a4e329c2598616993f1b7c29685970e7e13348e588dc911320dc3da88230cee10b433c820b05321ec43d98cb3196a329464a8da109c2137c72c8e310dc222241e14c958f661ed43264c338c124604452488990b6205c0d94859902a214644a8858906f1ed441186790f621ecc6598cb5138e0ebc44486170db246ac428429990461ec44e38299106e1884444c6cb0c2d20de41b87b10f6632cc3da8caf0c622f6c1d78823111219e48d587b10f6632cc4288cb4911320dc3d887b3196632d41d783a90c4a0af4428d22f18f520de14c87b10f6a32bc3d98cb30c5e325c3188bdb0c5a208c4e387a707660ebc1d483a10db209fc41b862504120b14016802f03b6031c5378abf0332094c24782fd0a6a043c3f487c30faa230405986af00fa1a0c11d48378f6a19e433b8027000e01848d742998f621ed465787b3196618bc64b88230532214433b8837078a2222469c8e111ed22263d88cb50f66327c65948378f621ecc6598cb50bfe17e441b485185321ec43d98cb3196a17fc2fc8623106f13c464f47ef8f921fba18dc171166d0a663d887b51046271c31086790cee10b441b86170d9a1ec43d98cb30f6a32bc3178c970c622f6c2ff802f157e14d417e802d14de123c12981990dba32d43d385f9076a0ea442886ed09e631ec0638347021e1f9c3f487c10f8620d447987d5108e0a643c0877b016a0e5c2cf859100920c6c59b8cab192a04dc0b748518f621ecc659853505fa1ed4657848f03321b743188bdb0c5e32d43d383af07521bf465281b50b2e0aec063810f0fce1fa43f687c10f861f1c444889b11ca134426685e90e760efc27f870f10a2239c46948378f6a1ec465787b3196618bc1f98c9690471ec43d98cb30f6a32bc4e383b3075e0e8432f8823186620dc316863117b608240ed9115047520de61983a910460ebc41b860b0f6618443308e270dea0aec331865f0f6a454c326864b0f62271c1d483a105060cdc01e921b804e001a8a9d2311cad30ce30587b30c22198441b88231c4e1bcc33187b119661ed465786030bf217c41d983a90446486c340844f23c2137464b857f0c5e32ac607ce5d1c82155c7254823906e1ec43d986110cc2198c32f8cb3196a271c1d783a90742489441186dd0dbe488c15f8ca522a60a0c19b8c99181e395c9018c32981f1ec465a87b31966208c36f8ca50dba488c91286630c161ed465786030c6218bc5ed8c0f192d48de6d5872f1b413266331860b0f6a1ecc301864d0c96303e0da91e10d01208e64c81a90cc61ec43da8caf196a1e9c024821f181e09341a582131042208c3e087c5117e23e43c085e10d5e48c688a8c329933489441b86630c22182c3d887b319661ed46578cb50f4e180c2fc83b5075205c459b859f069a1e0447987c1117e3854379923723c21a0464c81b5090e2f6c12886310d654896308860b0f621ecc6599231196920de30587b10f6632cc65a89c70f4e031c91281a9002e48ec63d81c90dc20d1c17b866f0536326441b859b0f8623dc3c0523ba44a48ac91186630c161ec43d98cb30f6a32bc65a86031c2a1b7c652923723c21a040da8bdb0c9a48e63188e0aa46f1ec43d98cb30f6a32bc64b92358c9648ce3178e0aa457184430587b305721bd2912c6110c161ec43d98cb3196a48ac912923198f61bd4917c6e11c2948ae33186110c161ed43d986030bf20ecc1d482230d02113c91584ef0de548ae9158e14a44b198c32f86110c161ec44e387b300224894379922b1cbe444461952258022198433187b1196a17e42f883a90742039c59b9225066e161464a8cab245b04843ae8dc4a457031c33086110f621ecc6598cb5138e0ebc1d483a10dbe1b846528c7b01c6039c15e8283157e2cdc19b819705fa14d42cf834d02360554914c7fd0f82489e3f3810ea44b1ec44e391e8a447488c00880c70c1601243d887b319661ed46578cb5138e)) (q (ReplayFast.packedGroup 6 0x16146c3926f99ae49b63ae8d30a4d7187432551f5a3ea0e5a934c3c509f5499e3f488e10fa91f2e69180e719151f1e02480090f6a1ec450a8d390f4e001c3e591d1018e2de40ca859f069a496c40087c711f61e043d887b51a721ecc69b86df0dc2348c0718c8a8f97002402487b50f6228542fc85f1076a0ecc1d783a90742001c01d803d007e47448f88b79179636cc167829901f234ac2de87cb023e04746988cd70b0a0cc43dd82df23351f2e3d887b51a720d342cf81950f4e0ea41d081570ff620043e587c7100623ec0bf877d06c61d5419b8cd6859f1ec43da8d39069a167c0ca87a70bf217c41b482cf02ae1fec40087cb0f8e200c47d817f0efa16dc3aa85851a610b3e1b487b10f661ed469b82f31a720d342cf87a70bf217c41d483a1023e04746988cd70b0a0cc43aa87bb04d21df416788f11073240441c4dc38f621ed469c834d0b3e0ed48f88bcb0f6634dc3d385f90be20ea41d08dc31b06047c08e81751a62335c2c283310eaa1eec134877d1bd623c416f87cb053220e417982ce9b671ec43da83b523e22f2c69c87b31a6e17fc2fc85f1075e0ea436e86df0dc2348c64584f5057e1b6428a8105097e0b7c13a858519ae1eec08e8db2a3a31ed402f805d0cf935960ca811f0b6e47440ab4d158f6a1ec430185f9076a0ecc1d4844f083e010c022841d1a6203140b791f11a2a2a245bc8bcb0106047c6b252658f4e23cc3c0526391421fb2930c043000d497e3da87b104661a9292ec65f0d45496e1a6815894df1b84537525985ee1cfa913c7b50f66188437986110cf12fae3da87b117d618bc9134beb8f6a1ec45f58cf4912f494c44b52578bd249563f488e111351f163e287d6a4a7240440152518276001a469c8d31115493e07b80eca49b197c352524b8c4648fa924c11115cd48fe00c83d6835b18840d65223821e454c0ac49eb9056235647488d4835b06b43d987b513d61bca411c3b507c203fc04c812d23e106b6260882300161ed41d983a9247e069433e8a812446082c14282b901c6088c1f1800700b200c40ee81aca48f07bc91252458f661ec436387230e4a1bd427e82c7050a490e255915b04dd490630183b507660f740198057011e031291cc7b30f6248e291fd23f055a2a0291fc7b5247e18344f5523fa47e1ecc15c86290de948fe91d811101fa1ed41da8621150219dc6258613222a45cc91ec03d23e148ee3d987b1075e0e8417586c72473147c391523182220402917c7b30c1e185437a48598f661b3415686f4835b37f46e581ad10b20f02913c635180948960d18629038d488e3da86030be20ecc1d4867d0c422a0433b920d0cc60ae4309822307ba0044888847a97d718c45f551cb8f66037406d86f6904713bc41151b59c8a155c733513f875e0ea48da82ba9a7f10141e94d078786341642c81b09a071f243ed4d018f6617fc2fc86f50dee1b2c2794cfd8a6a043a66fc61f0f6a1ecc0f8864c997f0bac64cc2cd053131fe90f83c2914b22943044bed8a4e1cfa340c609227e10520e0c7b30f62341c3da8d050cfa1a0463f81c10c4246bc326923917d9070634087b50cfa0ecc1d48cbf04461ec43d98d071a121b7c6808c7f0d021ed433e8d05036a07045f686770c6232647054cbf98fe1a043da867d0f621ecc6838d05189606d40e08bed0c62193472c4c7f8f621ecc6838d0918fe2a049174c4b8f6a2eee6ea867c96bb0efc566c859035d1a063da867d0092087c8e586811c2a2a063da87b30c421bd44f5c6110ced1a0602487b50cfa087c8e587b11a0a1e9c30185f107660e8434086210cee48343308663197e2d740348a810332094c24780b5222a1f6411d847b0f8e312c67e88c70d1a1aba340c0490f6a19f410f91cb1a061a043d889eb0f66341c6848d05076a0ebc1d48e591a7e0b143178631018e337c5f6802d005e001c5408acd007a00ec02e825305fa47c46e18d8316ba46340ba8bbaa3971ecc3d88d071a120ebc1d486dd0dc21b7c63f8d01058a031c07380e316ba2b340ca859f069a056429a82fd2451454e3fe88f50fcd340e3da867d00921ec468287a70c0617c41d983a10c5a186433b920d0cc2198c65f8b5d00d22a040cc8253091e1acc46387c70fb202c403e823b08f6312c0428cfc997f1ec468487a70bf217c41d483a1032a167c1a6878111f61f1c400815702360cdc2c28cbf0242340a71fc7c51185389e02c80068d031ed433e80091c4d19f6340860b0cf9389e0068dd587660ea41114cb38f6a1ecc326802f0c9532be3da87b31cb23754655c2030ca5238e3d987b10e491bf639f83eb11c6231443146f78dfa183437b4ca5843e19e264bc013000d31ee0048006966f0ecc1d78209157f003400349c78772222606384fa906f1f2440f48238f660ebc1d486270dfa1bcc1eb86cd0032006c15d481b8022001a399c03f000d1cc602280068a5b02d43ea87c30fd2043218dc061000d0a663d887b3196632d44e387a70bfe17e41d783a907420a6418d860d0c46189430c86210e4a34f472d8e590e661b7c3708731194a31ec27d80e7057a031c0718b3705062afc2cf834d021e1f9c3e087fd11e605543bf811b0eaa0cda18dc8230f621ecc65987b50bfe17e433b831b103614b42988535194a325c55f83c5022213ca40dc31b0f6a208c33b87b10f6632cc65a87a70bfe) (q (ReplayFast.packedGroup 6 0xea41d080c705520554199811b19ae1614936417b8f6a1ec469c87b31a6e0d3405587c111e6167c3d387810dbe348c054800d00b228541e28d15000d02a605587c111e61ec43da8d39069a167c3d98d370f4e02a469186df0f0102be31583d4815302ac3e088f30f621ed469c859f0f6634dc3d380a902f602bc5378c8a82f7003402c87b50f6228543d98d370c060ed41d98beb0ca6356c0a680351b7e480c06240af835202ac3e088f310421ec43da81bd036a07bc1018c15015e1ed43d88a15015a2cda057c7b10f6a34e41a680590c060ed41d980c51512012c125820e815b1ec43da8d39069a167c3d385f90be20ea41d08041008619e43bf86610b0a0cdc93740a9801a06a405587c1106a1ff43d887b51a720d342cf819500b228543d98d370c060ed41d983a90742496c0aa811b015e322c0548a89018a02b436e817b03de080c0be82a9166e022c1988dc3179505f63d987b10bfe17e41d783a9057e13d4713851705c61ca20bdc7b50f6600dc5f5865301c63682056c7b10f6a34e42cf80ab0f824992054c7b50f6202a402580ad182902be37082f7053502b600681b5006902ae3d887b5032a1ecc69b87e701562b9429a82fd021902ae46e80590f621ecc3da8d370f4e02bc695852701562a240be8111005200ac602865305f6356c6d0873d029a02b2055c7b10f661ed469b80af1a5602ac64583e70f860bec0bd8c048f871ec43da80ab191602bc6958111108a06543d887b51a720d343d388dd0f6634dc29383e7072e22641d783a902f61f0c006885f058a1b7439f47c381521ec43da8a15006a001c3d887b30f6a34dc2938d390b3e065402c87a70f862f2c2de85e9091207041f98d148f871ed43d885f1076a03d414c835f06ce335c639809723f505ee1da87b10f661ed469b852711321f4c69c859f032a28543d3802f004633d424685e923ee02cc2de8d3100fa2f2c92891f0815f1ec43da88451a720d340ca87b31a6e1e9c07b80f917960a641798369072e04443d887b50156322c402819500b21ecc69b8603076a0ecc05783e7151200a4062817d0ca601f46d08d5b029a05ea1f3c0590f6a1ec4127824b180a46bc60a40af8f6a1ec4015802f1512093c60240ab900a1f9c3d887b5032a01643d98d370c060ed41d987c315ca02ac2ed85271a5603dc07c8bcb05320da40c1807d018a2a243d887b50f6634dc055853119ea149c69587e70f862b9417b88451a720d340ca87a701ee03e45e5829906d20e5c127802f180902ae3d887b50f6634dc3f387c315ca0bdc69c86e1050a23743e9819500b228543d3873f07ce033c691885f000e02ac0be8a890f8e357c05780b48f8f01643da87b1091212340e08cf5078a3452057c0590f6a1ec41d983a90742093c1258245180a3054639802f19ea088c2469247015e01f411a417d805200ac5f540ab876a1ec43da87b31a6e1f9c3e18ae507ce0bdc69c86e10f4e237439d8845100a0d340ca80590c060ecc0a680ad1a5603dc07c8bcb05320da40bd839700fa02ac3e340ad913220143d887b51a72167c0ca80590f6634dc3d38603076a0ecc382829901ea2f2c2de85e902fa01f405687c7818a2a221f3c7b10f661ed469b82f71a721b843d388dd0e7e1f9c3e18ae5050a1f1c0888da707ce217e012802317d50f9e3d986f710be1ec43da8d371a8a0ee43138db3078a33d45f58029151212341f34db38f621ed40e083d3009a00ac5444d458c4234023e3c059022235123e1c2f7032a14d4064810a80b31ec43da8d390f6634dc02487c715ca065c29a82fd00b2322c91487b10f6a002450a91d1000d0b3e0cb859f0192496a02cc7b10f6a0ea43e185f9076a002450a805924e236cc003803d02da2de401f86dd24ea2f2c02482cf05be0a626e1c11d19ad36ce3e180090f621ed450a8db3000e1ec43da85f9076a0ea401d803d007e05b46e18b789b671f0c00487b10f6a285469c87b31a6e17fc2fc83b507521b7c69184fb000e448c01e803f02da36cc5bc4e27a46e369a423c7b30f620b8436987248f8700243d887b30f6a34dc3e38ae505fa14d40cb8049142a34e40638847000e043c3f387e90f821f0c3fe87d524b62de402e805700be305454481c10496122405a481d8fd6231440e4059a4f61ec43da8c0500121f1c50a83af075200c493e8059057618a471381c4a447065c911527d8f621ed493d8c05075e0ea402c82be908f1ec43da8d390b3e165c5bc80e71a45016606380090f621ed493a8bcb0f6634dc3e38ae505fa14d40cb8a151a721e9c1d483a10216001c3f4803d0f860cc44238cd706820d8c1cb824f04922a2402c8c14a4f71ec43da9275179649c43d98d370f8e2b9417e8535032e34e43d383af24f6031c93e91ab182a0d2c08580fd0fd207543e18c73108e0db41218396a4fb49ec0d686dd018e00243d887b30f6a34dc3e38ae505fa14d40cb8a151a72042c00387e700be1f045bc859f24cb0d34932527ba4e20ebc1d481ef0575476e3d987b123b549e63d984dd0d961bca93bc8e10fd148a65bc859f019248a492d52758f621ed491e8a1518f549ce4238396a47b0ed401d923ca4e31ed43d88a150012001c3da87b1076a0ecc1d0803b007a49c411a91f118e62f2c0408a8900b6016433e52718f621ed469c85f90be20ea41d0803b007a00fc6b587bb066e) (ReplayFast.packedGroup 6 0x65436e87a70e7e239445087ed02191bf6245862f0a621bf2410cda11c62131c725481b80221cca054c0a903711f068b0857e81531f043108859035a1ec450c86030bf202a4277844f24321ec41da85f90be20ea41d08043083e0114198818f02de33744108b7c81531f043d983b3075202a437b47fd8c36185a3e0c1ad00c200443b8c7b11432001a0dcc1ad012e004402486dd0ee2206c01f923d00be016c3e081b90ff92016314910483731ec41d483a10c3621641988cdd106a06e405647fd8f622f345be85f90be20ea41d088051b7e188491384210cc2047442c84e1066a160c3fe48058f622df43d98d3b00b217e42f883a9074218c43178c0b19f600bc07680eb0842198427082ad066a160c05687fc8f831b7402c87b115ca2c74520824d06960664247880511e61f043e980b495cb031c36e87a714f706541a68a8a903729ec40d80969517167c909925a94f7184c2104771818e1ec43d3811b007a056c40d8a1912b61dbe0ca9214812f1ecc04b87710ede06b453d862709de00643798615000d1dbe3b880970f6a1dbc33e4a81834e2a02544c51501fd1dbe53d87b3075e0ea43b78a81000e0f3400d82bb0ded2a061d783a903460aec917476f8c4e1ecc0d386cd0ede1bca14dc00f053529ee30185f9089e198c2104a6b8c4e49e23b8c09707660ea4310822303461dc452cc1a317e5237647d88019142200242fc6c70c2d1dc63b88006901b0fcc01b4771837e006c680476f879a001a329c6270c2d0f9e1f38b751692048c58143e78ee22eb408f8cd285370fcc1e941d18c42185a0dcc7b10d921dba0bdc6cb221502b66dc8e1f063e37da04bc6dd0f6217e41da83b307520e8414d816f03a2010c0bd80ad044618848978331106a2114406865307ce0f2c04b81b916ea2d2458181231b7106e61d483b30742088c8978331106a211431087b11042334c5d687fd023e49e46df81b90f850f9e1d483a1066217e41da816f00b21ed43d882250d520f9c46e8cc70d1a357442f8dc091bb17e41d483b502de0e8419883e70f6a1ec411286a900b236e40908d0f0d1a357442fc14d1b450f9e3da87b1044a1aa402c8b7d16ca2dd45a4868d07cd20361d483a10662010c41a884500fa1ec404c809b079620345be8b0316ea2d243ae81231b8921163d8817c906b1ec42fc85f10b0a160433086d50ed920361d483a1066220840ca87b10f4e33746698bad0b3e0d343c085b706da047c47e81810f931f2440648218f621dc46dc47fd8f62334c5d6811f1b7636f42ab8dc4815b0744021807d0bf20ea41da829b02de000436e87b50f66180c2f883a10842182c30886f30cfa19848f08585066e0f741ef808f0132026c1e587fd1aa6065402c82470f661ec43d3803301f20a64410848f009602cc60c8c170fb20d348cf80ac904301643d987b10f4e2a2c5468a7b05e618bc298865488431ed441041d185361ed40e8804701561084410c6210cf11ff602c87b30f621e9c5bd8a4116922c0c58d8199091e094c1b187fd1626201447987c1108a22fc1cb86b305fa18bc54f802f16a920163d88b7d0f4e17e42f887810ef616443aa858516e91ff631882fb0f97462435947c787e600d23e1c0590f661ec466d863117c11dc6090811d1791194e3da87b30c9a0f741f881b98c0617e422781ad189606e40da8d0083a30a6c00287b507660ea41d080470446198c3108677083a2f4c11d81d103de075a0e8c3a90766088c897923b05320a6c1d083310f62011c33187b50c4219dc20f8771083a2f4c11d85f9076a05bc0e883cb8f620f2c59541d183a2377a1f3c75d1cc50f2e3d88c7918da48b461f43678242371214dc00500b21ed43d987b10c0617e42f883b507660ea41d08045008203140bd8171053607042438a810c42312c33e91af0cee483489786110cc211ec11d83330c9a075c91d82990e4a0d9c0cc8253079601346a68d57059a35821e5c0590f661ec45bd8b7d16922c4c5b28b2b05e60d041af86310d1a462a1b3c0590f661ec45458a5914d618c40e68de885370ea42fc83b5008a05ec0b8860307660104062800500021ed43d985f10742113c3109279053647841e5867904460d9c89786f50d920f7c2bf8333028a03dc01943cb8c0617c432f847b07b90d9e37686210cde185a17bcde91cb60b34712429b8bf2180c310844f041f0fcc1ea417b8f66180c2fc83b3075206b422784ef0dee489c054c2b9044501663da87b10c0617e41da83b30752285402c80a916f205c40b7800b02f6472c0d680070082345406281bd87e600ca0bdc3a900b217e41da87b10f6a02a45bc8171001605ec0b78a151a72001c09991fd19ae34c43ae8e6702fb19843b8417b875201642fc83b50f621ed40548b7902e234e43d98d370dbe1b843e540e9844619e2056c2f306ce0e5a055c7b50cf902a63d887b500b20ecc1d480a90156088c60a40ab8f621ed469c859f032a02ac3e087fd075e02a43d387b31a6e23cc5378c8b07520d343c086dd058a031c92d86df1a4603a40bd8059142a180c1da83b30416012c54480c5000e02b41e58d1482f702a43da8059177502a605587c111e61ff43d887b51a720d342cf87b31a6e1e9c2ff85f90152189453787810efe322c36e86df1a4605ec33b866302fa0fcc27d417d8eaa1ec43da8d39069a167c0ca85f90be2)))) (q (q (ReplayFast.packedGroup 6 0x1fac64f862f0c6233ec605802f235e2b9c64782fd0a6a043c06380c902e22df227fce411c6210c46ad40ab81561014055861d09fd02ae3d887b31a76286402c80ab0e6a18bc3188cfb2436302a39ac0ab0f6228643f687350036001a3f6c0ab0f6228648b240ab804e01f43d887b31a7601641da85f9075200ec020816f16fa0654705862f0c6233ec605802d15ca00bc5468ae7091e0bf429a80b30fae23143f5810f019603245a48d27191e0f140da80aa8fd3188c1ea47db906a211237ec7b50f660fc49354531959a0f0211ec223089e19f2013c53107fa009a066c01123d1009e298823d01521ec43d98d3b00b217fc2fc83b3075e0ea401382c50e6a323c3188c0b04120fcc0178b5509f62b9c0668d26804f14c43d887b31a76016437e86311816016411e83b3075e009c1f987b1005a2a340638ae511e61ecc69d802f15ce14d417e87a70332043c3f688a1118e1abc3418209015228641d483a1000e1f6c87f82df10ba0af41ec882301d51f6e11d81da8dfb031c29887b124921ec43d98d3b0a6a0fcc47987b10f6634ec17e8d3d00b21e9c0878ae50fda228446386b28a6308f43d887b31a76016467d848b0c5e14c41f48863118a1fac37e8d3d0e6a031c3ed8ae705fa043a3edc7b1047a01643d98d3b19f618bc37e81110e6b02a472c8dcf0f620ebc1d48b128dfb01643d88cfb09161ecc69d85310c5e0fa443288a111ca08f405487b50f4e0ebc1d4864b0c3a1bf41628a4124b2323a37ec7b30f6a192c30e87b107be02a450c85ff0bf21454278800b022203b4920800685f7360c6bd872f1b0908f637e80c703521ec43d98d3b00b21f6c572823d005a00ac6058ae70c620bec46081970a6a2074087423d8fb60fcc4798ae50dfa031c05487b10f6634ec02c87a707660e845468199103e18c4605802f03de2b9c11e8deb05fa14d40878d830fda228446388df0d5d08f63d887db0f6634ec02c881f0c62302c0178ae703de2a340cc83f311e62b9437e80c70f4e0ecc1d087370e6a043c3f687e91142238446387d501661abc341823d18f2089c6ef481f8f622a340cc87db07e623cc57286fd018e06a43d98d3b00b21e9c43386830d62230c46488c5109e1fac40f88c1181600bc57382fd19f9230617d81ea90cf1f6c1fe86fd002e219c0f781110061219e72b8d7b0f620ecc1d088c11bd11f6e37e80170f621ecc69d80590f4e0ecc1d08cfb091618bc29883e910ca228446387db1af6219c546803504a607bc3588de911bf1a0c460c2271181219e3ed87b119f61bf400b8a19076a180c1d980c51656219c31588de965714541ef48df802e02bc1e9805b00da45cc0e4486780b21ec43d98d3b0c5e02a42ff85f91c6213c469387b114320eec5958d088fb71ed43d98caa8dfb06a405487b10f6634ec50c80590f6a0ed430183b30dfa2a34062800d0fb633ec3178caf10ce32ac46f48678c562cac1e947db81521ec43d98d3b00b20fcc1fe802d11be302c3188e588dfb02a43d887b31a7601641da85ff0bf20ea400686fd02e22df43ed83f307fa13ec46f8d271cb2369c6af80cf0c62012c6478c0b036a30623edc7b100b2123c3d98d3b0f4e33ec317853107d2219445088c7193d1bf602c848f04a606643d887b31a76012405a87db109e219c37e8cfb0c5e14c41f446fd81521ec43d98d3b00b217fc2fc83f307fa13ec6938b6511be39643188c0b005e1bf246fc7b10f6634ec05485ff0bf213ec6938b65075e0ea426488df0dc638bc7188c8f0e5e0afc71d86d922312d966d38d991c4e13147198d9c96ab02a43d887b31a760ebc1d48e271b4e0b146c68847191e0a3c6ca4b4981521ec41da85f9075e0ea40638171058a2df40648c8e966f1ed43d986190c992cae02d8006963b032c2cc922291e702a43d887b31a7601641da86030bfe17e41d985e30bc2123c2438a8d1a120314016802b00da01ac0248c0b15ce30645be82fb0692488c06588f2962736841628297191d2b9602c87b104a2094c605802d1519237e05487b10bfe17e41dc84cb11bd290605487b10f6634ec2ff85f9075e0ea416284fb191e1b8c69348f3818e237e27d8d26918308f463c485d8f62346402c8c790d1a1ec468c87b518f21aa40428d7e9043231c401c8a10fb114b6129848f016102a6054862d0c421b743d887b31a761ed43d3852d10422b9c17e85350e7e237c47088c1100618b402c87b10f4e327c5464821815218846594803805a193227fc7b309fd1bf63d88ae714320ed42ff85f9075247a40b68b7d0196349c2798515000e48f407f452d8f6602a431084ff8f6a192a054c3a9015217e41da84ff02e205b401e87b1143231ea27fc7b116fa06543d98d3b00b213fc17e85350dfa18bc3188cfb181600b404b8a8d0092094c247852c8dfb1ec43d98d3b09fe14d417e88f316f913fe27f87b116fa065405486dd0f6634ec02c87a715ce200c015802f012e2a34605804904a6123c31882fb016a1bf43ec8515114234b44728bec90071ec43d98d3b00b21ce69198cfa8dfb1ec42ff85f909e6208469344ff8f622df40ca80a90dba1ecc69d80590f4e0ee453583f319f6122c31785311b42392c37e83eb07120e3c17982fb05fa21744328861196a302c573890111422384014880311ca1f5454680f901ea1ce405a8d2d179a053427f817e91e7) (q (ReplayFast.packedGroup 6 0x12aa68bc01b039134568bd84aa9a23068c36491849a1f105488e83bc9a1b004c8f44d098dae0a02623c55908312c762ac84ae95171abc71f889a94df13bc313923e8f83168c3e043678a960d9a14ec355053929a60ca91f29203196c88b48f58d2629a2054c197015123a60ca8a8a8cab1eac32a48e78b263592470c0c71ba1235e2978b1c919b06548c648cb834e4862462c045188d043e297810e901b003c40648bd801e1f1a085c197021510d62ca8434903f1eac40f48b38f5a29ba450c19524b522563d991f891270c1c8d2484f8f6646ca39fc7ad0e7d1cf63d6873c82af06540ab4155832a05520acc19502b11e2e3d4878a8f1b1ea43c6473b8f5a1cea3bdc7ab0ef502d60cc80b48163066405846b38f5e1aca084c197021104360cb810c8efb1eac3be47818f561e023bcc7ab0ef11dfe3d5877e8d5f1ebc357483f909e20fa432c8a1112521064508864901722844054833908220ca3fcc8410ff11f9642087e48fef22543fb47e3912a1f8a3e7c8950f9d21ee462887a90ef231443b4827918a209a445c8e1111521864708860912323d4448487391ea21ca447c901111d22c645e88cc8feb22f43fa47e1917a1f823e6c8d70f9922b647488b29147239c465489d91ce22c2304c8ad0c1117a645185e8913722742f44899913617a2425c8990bd10e5e4258396909321241cb4c79834e001a0bfc19302fd06060c981808167066405941838326060a460c66918f1122e24588c090cf1ec44334cfd8f66470a44bc1a1112d208e0d08822815f006c0574cfb834e4762402c017100914b60cc852c8e73164c39c4c9f8f5e327a67ac00d248d33b60ce91fc99bb066c8fd4cd78932478216dc1a505b5331e18391aa998b005c6c9416d833a05b2062c1a1018905ae0ce816a82d306740b4416f833a05ba362c7b50d89075e0d281d699871b2c89e4cbf8cc6458a3a9c7b30ea50a0e0d3828283b306940ec41db834a076a3d2c7b10f491d463d987508e9f1ecc3a7474d8f661d323a5c7b30e9507160d181c4838f068c0e341c38346070a0e4c1a3039109fe0d3827e84fb069c13e4281834e0a020c7c19b031d1e8e3d887a28f431ec43d0479f8f621e7a65ac359239932ce0cd91f0909b0e5c2f491d51099210e4218396995f0e5c427884c96ab061405048eb807602dc03c48a988ee0f82442c609227222b4454889511ae22144758b55095d2dd60208b749957155c654c41911774654257423f8c12441c45d423984720e7411f46978cb21a5a649c4fd1719230e24785e9113a23144618c9e91df203c0d7486f8eca23bc4374b138cb2197472144ff8f6213fa573cae716522c4a639c7b30f6231ca647c0590f6a323a589c7b11625323e66187591a25322e0c2920e98f700248f44c798f6215f4367876a98e71b4c17187248047008c07e4c658f6633dc3ab8cec876b0ed430183b300120312630c72f0e19311e2bc842a97d72fac6134c3f8dbe317a5f5c7b30f6231543818c5091b322f446c48ed917a23b2070c00701c203fa5ebc0ad17752f562be87ba97a31ecc5ea8beb17ae18bc5e84c3b9bbe089c7074c39a29209c2615c01f013d203e304921d101d306614286f497b730645ed8dbc9833156c2ab8dba97ff1ecc3d880591a6a18c45ff4be197c2361a5a4cb4916520a645a487591951305e3da80591a5e1d646664c1591ae22ea3dcc6590f0a1ee2605c7850ec9301632e855d08311ee63b287b911d52f563da87b317a92fce68b8c510d1634425f6c62f18912fae3188633188d2f566378bd50c6a31125f0c3a1075e0bac6bf8d6b1b0a35d43c28c98979b06140824bcb94c61ed43d88cc30d16331a5ddc7b50f661ec461a8c3f187630e461187030d1239825c6d167095d2df601680a096f738641d983a1075e0ea48cd8cbf23392de661c875918e11a5e3c2869690c71ecc3d8886316f21c0c3808c2a96f31ec43d9886305321c146324b75830a029a45cc8e911712d961d783a105d60bdc14c48af915e18225aac7070ec92d2614c8c910eae324a594c75f0eba009a589cae71a1e1d646864ae78f623304663875719892b963d8802718da1d7461f4a698d1229a40418b8c959b1a246334a7d885a1a021b3c36714c71a4c346805886cf1ed41e5868918722ca43af83669493298c53e80891491299e5468a4f0112299a546c083010a2e2a520c55d11e7197489248df889619da087c19501960be408748c18f5e094431986b2912f097c06248678b921e92431cc2f2262318234ac6950c621c2a42ec1a705ba0a0c1bb80fc908b12642d186068d631ebc3584823894203120b8c19d02e10a761db829d0445207e1a6877e903b003c30e8d3e8fdb188c1e947eb8c460f5a3ecc5390b9a124c30347d78cbe1aaa21ac3bb090a10d23b8c5e9112e060a39cc195067e04840aa47358272001a085c5290215121e0cc804d0b3a0562055c6cb09c212f2054c2fd0a6a17a492a810a804f02a4004802700761dc2054c0ab0152121c006800b14823852243c5f90c0602ac243844f004e010c3b844ff8d9e1db2243c0590f62342424387b31a761ed41d983a90cfa088c31286770cc61cd454684ff005a080c39c44ff81561ec43d98d3b00b21ed4605864d0c6213fa39ac02700fa1ec43d98d3b00b21e9c1da85f90752066412980b30fb21f5c45088c5118e) (ReplayFast.packedGroup 6 0x315c53285930e6e16d4432855e97af2f5c72884c71b4d2f5e26284cb1b3923160db86d51a020bdc95385f9077217fc27888c51c2a131470348c58f6a1ec462f8c590d1231320dbcdaf1a020d9c30687b50c2219dc18d82f70cf218549268e65036e37544624bcb8a3e0f82462c6150c221b6c0f783a1075e0bac5e583a907420ccc4628bd69ccb0d9c1d483a11b5e0ccc680860d0f6a184433b831b0c2a49341d781d71cca0bac0068007008a10745eb516d8a3e0f7a732c615001a375628f8bcb07c136be30687b50c2219dc18d84411baa19e26d5c71f0a2a1b6a680c31b0c1a1ed43088677088234046d5867907660ea46d78e5383de088a6d7cc95254d36ae021846b014635c601683dc9a03075c30687b50c2219dc18d84410cf20ecc1d48223254e185464a8043157d32ce0ed87b50f660ecc1d7820907fa192a64ec6e11835308e72987851ca90d9e18d83670c1a1ed43088677083a308a64ac3b3075e0ea41d08d71233530ee73387851cc92b3670f87851c310d9e2fc86d70c1a1ed430886770636110495383a9074230ec022841f02de0cdc1b38ae71c3d0d9e3da8a6306ce2b341e54c3b8c1a1ed430886771847110433c861507660ea4003800d04450c6e1dc87b50c1a184433c86770c2a180c2fc831a97c3196c34047db86621f6a17bc3b90f6a183430886790cee185430185f905ee0c6e227807106350bde36386cb0d924a9c30687b50c2219dc22082f71ca645b472a42f78c1a1ed43088677088219e41d983a905ee088a3e0c3af07520aec68042f78c1a1ed4308867708821b1c36586cd0d924a9c33c842d0c2a49342f882f71afe48ec04b8be107c213f46a6800d18461f04088842b01fa01140218cb2984736bc3c28daa97c335fc91d841d08d62f8461d8c2317a20f644318e18984706dc0034bcb883a001a17bc2f71796337c04b8e5d0f0a396a5e5c3a907420ccc91d82991796308c61887591c3d2f2e14c87b5187632742358be097771a1430442f787520e8419982c703b60bdc64a81b7000e011420e80ad17962eea8b6c785012d34d63d987b1004e34d437086df22da09ba634c7b30f6231b46348c6b22e31d648b852a9918e498c08652a7a49a383a952c8a7115a18f2629c0fb0149237e31187b50c26237c07449059c7e2412074c7b507660ea40d1861301d130d662987b118aa26641d483a10eb21d5c61a8c4f066e4a8e09f8006a543298c3da87b30f6231bc3448c76a53f1984688529d8c4a19da94dc0cd0b0908f63da86030bf20ecc1d4823ca533198c01f8441084d21ee43d8904997f188c65f524d8f6a1ec4926529787660e843318bd304751e1e33184268e6f094c247834d0b3e065447d88c70efe1e0435786b30e6e1e1c1cb52958d421e92949c3050ea14a460cc889b11321f1493b80b3071e329a947c001018a098c01b528d82d605bc1ab80f0a51716a41a9816ea51316842c252878dae0aa4140528580360f4a0fcc1f903b14a0e11c823b04ae07626bcc381031d35de6bb8d790c0d4a0636a857b097918e63978638a4ff0dec93ec30305d549ee396870ca4f30f8c1ef52758bce4772938c2c703b112de26084b6a4df15ec8dc526d8af647ea935c5d5031d49961a78330a4b70d5412a83b6a4b31cbc31e41d3859a074a92ac4c50dd54926166826ea48f443c8948dde9b7713147ba42a38dae0a8c6dd5241865e322a91ec11101e148de24a83dca46707c40eb522fa21e1824435916b082a12ac22884fd07b548b6155827ea4531564887860910d645ac6b552279a562c726efc86b1bbd0ac61589224a43b187c10183fd0c9d4856255921387c613f41ef5131880a44c28fec515240a0f7c24983df23720fe48e551fb8a2a46e2441c88304e147e62309148a3ef1dcc3b6837f10cd47ce0048036a3e30c143a751e18626455a8ecc3f3165547562289204a3a3136c25e4d2d8e5e34b26bac3e31ae94736103874ea397158c2b78606a38700ec63c51b98daa12fa8d9c4ab110221f4435911b082a355c1de51ab8cca46128d2c1f905ae07628cfd195095946360fd81d6a31708b40fa81d682c3050c0ce81610c0d462626484aaa30b1b243fe5163880a46e28b0c4c1041f003c107515585fa21328a4c3ed07b944f61f883dca263003c8dc5129885a0a6a88ec3fd07b944664058396907b202c41e511787fa0f7a883c87b113544161f883de9cc710b426083d69cc3193c325830f0a761d3a72bc1111c87002c01b4e27851e09ba712c30301fd37ae08880369bbf10542288dd187e60f726e7c2c703ba07626e2c2851b871cbc3744dc19a3218226dfc0411b7b061404f4dbb864a0a026d9c1ef0389368e2ac91249b2b0c9c6ca4da188a21a026ccc29104dd365619683b69b2715240784d8d8c1a07226c3c7970d45112622483d69b0707bc0e14d7f83de075a6bdc2ad1a4535d669383dc9ad72c7420c8d2b89fa34aa6b2c55907ba0f7c22884fd0832465458e4d61a2d620526afc23303ad357623b83dc9ab7132414892429aaf0f8c22883dc9aa71b243b94d4d898e34526a2c28f229609ba69fc2df03b534f689484149a7700f48aa46538d92194a69cc72f114e23543864d378cca3442698c4c5095534be08880ec9a5b1c2431b87830d5a1a8a695c45107c134360d18d0c9a4f114420a4d238dae0cbc1404d19a2d6))) (q (ReplayFast.packedGroup 6 0xbec3db88a70e6e4a840ed86fd07660ebc45c886510c61a5c1ec8e49221e2f441048ddf085a4a12432c8d5115a2b340e687090f77484c31e47b787660ebc1d483a123351cde95087b50f661ec45f9471fa5421ecc30185f108f6325462843cb836e48e41e546e38aae12ba259c55717190f2e9268e0f0dfa382c0db862311be185c3308e1f058e0bec7018e19036e188c46f86170cc2195c2fc85f10f0a3854535912f0afe381c6e5855717fe07743db42fb836e188c46f86170cc2195c37e8e0b0796391c17d8e48879706dc31188df0c2e198432b83c71cd61cbc95091290d010f1e70c82fb8e5e1e1417bc70b04f323648a641b78c1a1ed43088677036e19e413c81d70752112c1d98e528533450c13741b7836e37f213cc1b71bfa4a9c30687b50c2219dc926843d04f21b5c14c42798c1a1ed43088677087a4a9c92682790d9e0a6614c865b1626392214cc60d0f6a184433b843d05f6380a13cc60d0f6a184433b86fd087a0bdc953827914c610b43d983af07420bac14c868b0d1e0f1c1e58e231bca3904166872f19590f2e953860d0f6a184433b842d04f20bdc21e86fd0532298c347868085f718343da86110cee4a9c13c8a6314f90a661d783a105d6298c02c8b6505321a1c17d83c78d02391a17dc72f0c124534453912711b222b438484fd07be0f8c31e81cd082a379217bc2f7036e37f436386c9254e1ed430686110cee112c566809685ef18343da86110cee06dc71b843d1c8a4a9c13c8a63085a2f8213cc7b50c1a184433c86770f661ec413c81db03ae0bec37e844b078e01640138c77012e0bdc72c83cb17d90f1e95383c709661b4c36b86cd187512ce30882fb254e185425986530d8e2b32259c60d0f6a184433b82fb089610f413c81d703b619e430a924d0c0617fc2fc85f10752331c1e583dd07be1b8c23d80f9096613d41e6920302de03aa371c00f0fd10f2e1f982fa878f0bec13c81d703b61ed430686110cf219dc3d986dd078e1b4c38f8cc707be0f141b38c75183e1b8c62e436786ce1cda1e3c6dd0c1a1ed4308867705f610f413c81db249a0f2c16f83c68e6f327462d43c78c2a180c2fc85f10db636ac90283df08f60f141e39203175d0f2e36e860d0f6a184433b82fb087a09e40ed82c703ae4a9c33c86d50dae331c70c86fd0f6a1ecc1e58c7118ea307c34287010e5e1b8c3048d191c950f2e37e842d0f660d9c1e5872f0dc239047258c1b0cb60f1491743cb8f660d9c3da8c6f18b61a141e2914d07be236427e870c86cf1b7c3dd42fb84f2076c16381d7036e4a9c3da860d0c2219e410586770f6617fc2fc82fb06ce38dc39b8e3b0f0a0f2c71e8c750daa1b5c2788cc718b61eee3728c1c8e6f38dc2ff85f91c661b3c369871f1c5e13c471e8e2107c2219420d8c690eae318c2538c5c87970d9c71b87850e5e38f471886d719be38846a28dcc86cf1b243638e3d0f0a38ea17dc27903ae076c0db87b50c1a184433c86770c2a1ecc3d885f90be20ea41d0802718ee0bdc71b86c90d9a1b2c04b844100e201cc8f483330afe0f2a17bc6dd0dc2308413b8cc684f306dc30687b50c2219dc3d987b10bfe17e417b802718ee0bec13c8e330d8e0d9c3d885f90be210f437e857f18da303c18dc7b30f6231dc39b805884f31ecc3d882f718ee01640db82791c761bf439b8e5a84f30bec3d987b105ee31dc02c81b70c1a1ed43088677063610f437e827916ca1cde31783f3189109e63d885f90be21b3436c857f18da09e48da8e5084f31ecc3d88c77004e1b843978c211cba09e4572431b8f661ec463b80270bfe17e418d86cd0db20d9e71b84f1187d0c6e6f083af07420bac64c8e2085f70bdc0db83af07421b3c36b82fb05d637847108c991c750bde0db92a70f6a1ecc2ff85f9075e0e8418d86c90daa1b3c36b82eb05f637847108e3b09e238dc16682f7185e1b7c61842fb8c1a1ed4308867708961bf421e86d70d9e1b24953842d0cf218549268e15075e0e8417582fb1bda37a439b8de485f71ecc1d983a90f76088c00d82fb1c46391c72082cd0e5e30ba17dc6030be23864901847b17d64a8422982fa863706dc953860d0f6a184433b842d06361b4c36683671c7a39ac733843d0dfa392472e87378cb61cbc950868086cf4a9c18d86d30db2308c0db860d0f6a184433b85f90be219643c28e3b087a391c2bf85570c12449c480431b836e180c2ff85f90be20ebc1d0831b247636ac1758e3307c20f7c1b387371bc2388471b886508d600746bb48659c5e17e42f88e2b0afe155c63447378c1a1ed430886770c2a493430185f90be20ea41d0843d078e11ec2bf9203066a2f6c61b87298eb231aa1b3c3f31c790c6e0db92a70f6a1ecc39484fd0a3e145439b8c2f185a30c43448367184e38f41ec86fd06363092394c1b70f661ec4431872907be0fcc71d4737836e4a9c30687b50c2219dc2fc85f109fa147c28a8c230e6e1e141b38e3b087a391c2bf855718d51cde6f88e6b059a38a21b3d2a7184606dc30687b50c2219dc2fc85f10f0a1d5c71d843d0afe12bc633916b17750c6e3178e5c85ef32843458c28836f0bdc1dc87b50c1a184433c86770f661ec43d385ff0bf20ea41d0831b081211041b38d011b5e06dc3aa86d509e2231420d841d08d605f47268331023629640b88bd718be316462d8c5d164a) (q (ReplayFast.packedGroup 6 0x277c3948333079a0cda3d3d20304751cde310875501d2009c3d985ff0bf20ecc1d483a117b61c7c19981a7079b1b3489788590de6185c279865f1a7608ec62583cd24051c7e59487b10e3d1ca63d88cb719e21d64677471f99761d5c65c468f920a1aba344c72f0e1103a665f80e91bf910862bc910a836f196430440e9836e009c33180e907660e8411d804308d60f741f0842708560f8c27e842d0a960efc42b915f0372481470340e98f6a1ec407443b587c645b20dbc02707660e842108027252e06dc1da866317a6397c32c8cbf1c6e010c213842d07ba0f8c91043b58cc61a241da86cb0c2a1d541ee868f0bf217c4021842b0b06480c0c2802180420282347c66317a6009c1d983a104751a2601383b307421086234846b047506de33187b51c2a18842108677088206dc70f43b58cc61ed43108677088210841d983a900ca088a0dbc3b30752344411140e988d21a8a013c0e9004e188470a4027a49a383c1da80270cc606dc3d883b3075e0ea41d086890cb2386470f88e30eda1dac460919917aa211c8cd4689836e009c1da8cbf0d121ecc3d8860922d6386471987231c0e13f46984689a47238ea1dac027197e37f49268e0f0dba03a430c8027197e198c0db87b30f6217fc2fc83b50cb2387c705876b0aee1cbc2788e07098a34943478c5a876b009c452914d113a23641da86890e5e1cdc2358c9503b6075c16381dd0e161a2c31c468981d2186470543b581d2186470586ff0f661ec4397873718ee2b343d98c75076a1b740138cbf0cc606dc3da87b10bfe17e43b58577083613c433e8c5b04161b9461943b5836e009c33180651b9503a60138663036e1ed430b8677088203a217dc4c51b8106e626284a8835b196c033c4310d01009e3d881b7004e19843b6876b0bf217c40dc8581027a0bec033823d007a06b4953924d0f6a180c00491e90c1e19dc33c806d013e11ec64a89990637269c34489a0837306b4013866107660ebc1d483a1240e466a0d6c7b1004e19840db876d05f6019c11e83a9034a076c00491e905be4662013c0271c3d019e0138625036e068c30b86611c3d01960d186250c2d009e92680271c1d01660d18c96804f06b40dc8065004e34fc64a4027804e180c92685f10372019423d831b035a069c03387850eaa1ed42fc80590d1231c43ab8c670afe04f471988f51b090166301924d0be206e4032847b035a069c3aa82fb186a31ec02c431b8f0a1d542fc85f106360ed43448ae71c321bf6719857e876b1ed45bc431b94c61a2c64741b9804e1d543da83a907420cdc41a81b916521d5c66a868b187906e660b868b063630da032c1ad034e0bec020800700ca36f2013c1ad034e1d5417d924d07520e840dc8337004e0ed490186fd00cb01643da80648dfb1d541d083a903720cdc92680271b7e0ed630185f108f64812033c603076603141da91e8804f1d541d083a903720cdc0d6806704ea17e42f8857f034e0bec0138041000e0f1e0048059801a08f2013d24d0c0617c423d83e10e6e009c02c87b10f4e0b7c07c80fb192a2aec5c78c6d184231540cb85350b82164445984810383179c42540678bf21d542f8857f035a0e841d481b9066e01640d382fb036e49343d8860303b609fc033847b192a1c7c6368c5518f6113c1e381c1166e2f64205913280cf06140209203185603f2032c06500ce19f21e3c7b50c0617e422791af0cf90d9e64f88210a5906e69268b13036e1ecc3d88e03037238cc3918e0709fa12ca0dcc1ad036e0a0c70c82fb1bfa01649268b13036e1ed43d982c70372385431086f30982453430488d910a21c2c1e083e3246906e61638e1905f6380c9268b130eaa06dc3da87b3078e382c30c864b07c61bf41b38e070aae06e21b3c36709751bf66fe84c10797487c1e0436789fa09e438741b98dba37f43d885ff0bf217c42bf8e0709e2131468f41ad8eaa0bec92683af07520e841998367159a2dec0d681db1c2a35fc11e82bd03710d9e1d083a9075e0ecc8ce8e030eaa0ccc0db87b30f6217e42f88e3311c61c8c2bf8e07058e13f42ab8c1722ba12bc443883304de0a1418d8d351c2a188437a431b8d161ca20dcc6030be20ebc1d082eb034a075c0dc92050a2a11ec1ef803b243506e6013875507520e8419987b30f62180c2ff85f90be213c42bf836714c62b9c23d8c8b015a2f6c66941ad836e1ecc31086f30796025c0d681a30636185a0d6d23b012e06dc3d986210dea1bcc3e08cb3002206b40dc80e300da00c21e5c7b3036e188437981a50c2e025c18d87c1035a19bc0dc431b8bfe17e4686922b106a05ec27942fb875e0e8418d83cb0dfe1bf43db82c705d6075c953878505f6385431181b70f6a1ecc37986f5012e44fc0da844b0cf91ede92681db1c1e0f2c37e86ff06361e145bd46fd836e188c46f86170cc2195c37e42fb87961bfc17d46fda48e39221e5c1b70c46237c30b8661079648e473543cb9c3206dc31188df0c2e195c3d987b11c661c8c27e8e030966381a18dc6fd1c160f2c3d987b1036e1c9470c92a70796076c0db862311be185c33086fd07660ebc3db886306361e147338df1225e375c10481e318021c0c5e7486387964a9c3db87b30f6206dc39281db0c46237c30b8661192a2b3470a9123012d1ede3d987b1036e1c940ed862311be185c33086570e5e) (ReplayFast.packedGroup 6 0x1f6214ec0270539224e0138c408c0f009c44943b7804e47b219dc0270c0d0ce601383b685870ce41cc833a85830b0c1d182c091df253c4fc8121139d23ae0d3861691c71c1466d48e1898245a2394c729178d237e08f8b46918b214446748c1a2d6233a45cc83304e1219668283c080eb02dc03a4863899245a242cc3710f19211e2628d14906b0a4414c4821858e13f46ad481996b22ee408e8cbc8fb72bac5c2812117051f1e25885808f8302dc01947b783ba18f23dac8ad11aa18f46e7870c8f67006c0e24279a21e21ac13c47b189fa20641f047a780822d5239bc51f05d51ca6668811d16e51c7e16f80fc8dfb00244754697a28e06c2318c6e10c07203c0d845ff8ab212b22fcc4c5078109e68ea841881d309e407445f1a26e09ba209d121082513fe008815b01e50f3602180a6878f1d5c5d643b3834a185a1d7c6ff0f150ea600c83d2874300340f78036847b00346d940e98f0a1c22056c8a31149025e1f18b2a804f03a470180ad08a20f1c04b8e1f0cba009c3068a7d2419009e04b8e1f0cba02b41e38477004e440c32f845101d21ed41d983af07520e8430b80650c46188411e8dcb1c2a22bc340910f102e10b4435867d0832082c2ae92011b7203346c84097812e0f8c01383df015a0f1c23b91030cbe03a43d885f90be20f3439b800909fe1dac8f485150b0113fe1e3865f079a1cdc0048027015a11dc881860d0e3e001a1e6c7a7078f0f1c04b83e30e5210b41e68da101590f3632d8e0e878f009c34b80ad0c0603a42f8847b01360f1c00340ad9936025e3da87b3015a188c6588096877b0a5c0d84097812e382a056c0971c1602b4216863119be18643da87b30c9a07741e686570cf2082c1de8dfc879b02b421692211bf90ef65ae8dca815b1ecc3da86190c9a18c466f81dd0cfa19dc105865711de372a04bc0e91c06025c2ff87c10f8e13fc1de862d004e1ed437e80ad1042387c1e690ff1c6618943db8679235e1f6a410c7c709fe0ef43da87b30f621c9430686d10cf2387c13483cd198e1f6e70a8e070f66155c3ed8ccf0dc23342056c6fd012e17fc3e087c709fe09a41de87b50f661ec470a80ad0e4a183436886791c3e2ca45a48e0704d61f6c66383cc8fb71ecc3d88c85190e45c464440ad8f8209a404b85ff0f8e13fc05686fd004e0ecc1d087db03aa322c11a47db8f82025c2ff87c709fe1bf41e68e1e8dfb025c2ff87c10f8e13fc07485f90be21bf23e3c2690f661ec41d483a106260ccc19886cf0ed61c8c392854b0af613f4163915d1c0d1f0604b8c7307660ebc1d483a1233917fe04b80e9004e1ecc3d885f90be20ecc1d483a10c22197c3308725046e075442383331c3e1bf41e643bd81d2009c3d987b107660ea41d086210d8e476c39186f309820ef432f8661046e075442383330bfe0f3471492451c6639522ffc5f90be212c42bf43bd8c421b1c4108c730f661b1c37984c11c0e49146fb409781d21ecc3d885f90be220d425280970cc20ef431086c90eda1dac37986f50626152c2c084c1050a0cbc8b78df6877b1f0441a80970cc2129407487b30f6217fc2fc83a90742386470a872f077a196c70788590f4e13c46fe8737098a27f46928ce707b20f1c3188d1d0e0e328c8f482df0fb51e9e42c86610f6a188c33c867708ee0ea41d9844b0446006c01383a1046a39340f787c6877b385433080270f6a0ecc1d483a110c619e433b842d077a237c225822300361a0489284510ab221643d38db8877b38546fe84c5243e0ef2431c6231bfa13141e54097812e387a41ac097106a387a42cc7b50f62497241ace070cc21b543d8876d07520e843b5857b0662069c30b86230e6e481c2f883b3075e466c41a8e0f24be063c16f8c08906b009c1d983a10d06444c11d48218c42330c54086168f870b1c142827e8f8303a470144b78cbe185a1e6c3cd096d1c7e3da867900c219da318c0270f6a1ec41d983a1046e08d432f86308d2f1ed43d883b30742184c0d29103046e18c623b86a2878f03a41e344b78f862ca45ff43cd8f6a1ecc1e68b290eae335466c863117bd0f3660b83cd0c622ff43ac8bdc879b1ecc6998759199d025e1e68755004e0ecc1d08e19096e385438f823b046e383c0d28acd2226025a11fc23f0d2d1c7e310920d085a1ec432f87b50d4611440748e030cba1a0225bc0e91c0619743da87b10e5e1c7c3c28e0f0cbe1a8c22883d901d2380c32e87b5221e4534340886b116210b420c86770a961d5c2ab860d0dce12dc703471f8e5e0ecc1d783a90742453445388d9115a1c2c31e82c703ba07640e7919a879b1d543d987b1079a1c7c32f8e0f1c322b343978cf88e3f1c7c6fe871f079a1d5407487b30f6217e42f883b3075e0ea41d08e190e6e1cbc4f08cf911c2319494d8d908f6f1ed43128ca48e6f03a43da86030bf2113c94e823c8e3f0f34074862307ba0f7c228871e8e53188c3da83b3075219f494287ed002a088a38fc7550f661ec42fc85f11c06386432e872f221e33dc67c886b18ca1d5c209857f096210b41e743cd9c2a1d54074802707660ea41d08621079a29ac3658cc31502185c32f823b0e521c7c199912f222a08f2394c3cd0d9618846618a810c2e197c1ef87b30de612c43aa87b119e22b3470743cd804e18843aa80e90f6617fc2fc85f107660ea41d0857f0e6e))))) (q (q (q (ReplayFast.packedGroup 6 0x1dcc0be86cf180120fe41f88fc989f066c0ce81451b6d08fe32c823e950706840cd8bbd150602046274e478cbe1ad43524e458da2144c25f4e418cbe469a71ec6d311d538ee12986ae91bb1e0446e81569517094c2478a8a9c6f14d48aa470f8f0a1c3a719c663007e110421448bb9176105a710c2cd05312f262ab9124878f0f1c3ae875917910f1e1e38ba491cb1fbc6818e208e7f239439f4e318bd2340c05948598b8621625b8c175190914b6296848f04a621341cb814f24c6329a296c2530a5902a6129853505fa0d34054852d82f205dc1cb880324c62dc2054c34d0b3e123c129853505fa21342f481751a0614b40a680a89c5f274c0cd8ba5033a0dc41b483e71c563242711d263100614cc7114b958c02066c17c82f517022e54378884e9c5318041d6819b121223f43c586ff0e9e1b747144db38c0217cc1d6839f0e2e1d446d9874e9c3f066c4b3819d06be0d945cc8cc39c560f9a3c4c2f9049e0e5c66188031c3d1ac60cd819d023a259c71583e70342293c247833f0c020eb40c8875123e237f45e3817d0c5a1b74734877d11f223ec71f889f0f121ac2715c6010be60eb41cf87190ea236cc8f84e298efa2f1a711c48d1c43329c70fc14d0169386693b8ca69987093c6614b678de22d9a70ac6430071383e0cd819d024604843ae8b009c1706840cd8a4504a62e9a703c19b033a2ea408f8b4491bf066c0ce88de9c0706840cd8a45091e120c5d38699173d2dce0cd819d033e2a4c08f8aa896e314b40a68ca6862f06840c8819d033e2d045b98b71147e2a645b78317063a1eac17e8253091e32bc46486ae978b2dc408e8bc49bfb04742cf8bc69bef066c0ce819f1562047454c483981661f1442442d1908620e41684df185e237b688c81829bd3147c17481029bcb066c0ce875f0eb21ca25d5c19b033a1d5c46fc8df175521be32d831f0aba30143c2886e9bc3169c6efcc6b0675375e2d18d529bab0f741f083e309fa31926e6cdcd1ed2131c8124dcd898a13247b14dcb86460a026dfc1950332064c518802b15e536f63f981269b7316940b74db38f4246ac3d24dafa3e603126d5c0731855369e18586f10ea513a627184e9067536861ef849307c1225e1aa82ba8d53225c24b84a30d51074636381d09b3b10a4248842a9b2b19846a94d85915a20426c1c4950d8935de31584df247d351600092089a6b175c3d04d33898a370a224c01508912f5e1b981c917ae4892692c3ef07a92e0e24886d513fa1b548dc8b830979347e26384ac9a3b1f844094d198f0e171c214483d86c60c8441e81809a0b0c4c8b74d018d8e1caa39bc3ad03360e7c0cf80fd0e6e03fa67cc039006600341044cf7862609c2678c009006506e62628c63037133be27e80fe99cf131c8be4cdf83ba194266ec1a1033611ac0504cdba29609c266cc28d04e133560cd819f15111906320820899a71d0437a4cc3994e49dc9394cbf870e0e249114cbb869a1df265cc20b036532ce366827e996306840cf81dd007132b616380fc8ed31da43d14c3d892e30f2652c30705fe0762651c60d0c2232861aa867e993b004c10f81c88f8f16842e287c69937156c2574c99808206146458141192f16940b84c95806200dc2508896991f09fc1a7828299130bfc31281c6990f00dc018853909420cea358c253091e1ac2642c2fd0a6a043463bd267016531d617e873a98e71b6463a828306ee063c2888c7298eb1b641be80fb031e31ce2e584be98df156c2564c6d83b6076413f828306ea095c18382a7067131ae29f853707bd31a62f585f708f5086e10e82170671085610a821b0671319e2628c658956318e8bc83c08e430dfc2e787210f49317e42888b498bb010c235842698b7309491b86c498b3096c5c68c2507b9315e61286c5094600d262ac53b0e95314617281da989b1f9442d4c4b838e08f40ec837b05fe009a624c62b038d0e860188823074131061c285d7031d06ee0dd81d6987f18a442f4c3d84b202540624c3b86fe1e8261ac3dd07c22fb62e28bec986310c41df4c2f8ba235e2616c557095930ae2d58170985316a40b848c1895a23046e14c27801a08040e34c25893e1b1260ec00d03de3072611c5450ea5308611981da983f169c19d4c1d838a0d540e34c1b8a3e040260bc00d1b05303e2e987a29803174c94a4bff861a03f25fec5c70b9a12fa5f9c5772371219e390886697db14e44224beb88a610625efc30525261d4c38a81d097b7168c2274bd988760fbc19d4bd786022f4a5eac5d50bae1aaa5e9c25d06a20ce25e8c4cb07812f3e2568bbb8fca221a5dcc1a1033e00345dc471f8336067c38f4bb983de00c25d7c4f1100a13ca5d6c601034217ec0cf8031001e002c2794b8f8db212ea5c6c4950d3a096c3624b858016188c26f923f07aa12ec25e84030b8a21125c1c53716f7173419d4b798f221c8a5b2c57708512d5636b827e96931c6c8f84b478a761d4259bc5170da212ea427c30f109d2ca68e782109627167c0288ae782ae23743bf4ae58b9e0dfc39087a08f0f10f43c34acd8a72151c08046418c82185a55dc00b001205c2540c163002203aa53ed153194d29ae2e88cdc94cb15243a94a638d6a1a9a4fec5a30b4e12f24f0c661234d009e013925a920b009c8fe4161804e0582480c027239523d60138d94908b009c42247d9804e) (ReplayFast.packedGroup 6 0x38dc59a8e2b172d05463aa85f3073e066c0ce8c4f0e5202a45a0875907ce1e843d1868312a618041d681510d3e074418b87530e22469a17ac19d01522d041a087ab0426066c57d8363033e2a644a98c4f0c020eb40c8877f11e223ec47e88ff195e0bc417e82f5166a2e5c5988e2b07ce170c3c5889f0dfe14bc5b3874e842706740548b4103362bec1b1819f1532068451f8953189e18040c885e50bc21224247848310322dbc5b086750cd61ca458d81510efe23f465782f905e20bf45878b35172e19145ef4151989e17cc0cd819d073e1d543ac814f87ce1a643d140a9989e066c0548df7023a0544109814f07120c7470f8b970a6a1ca46fe881f078f23dc93b810c8427066c62780a9023a1eac5e341518342066c62780a9023a293c2f9819d073e092c12282530fb62e2c5b7866d02a21a6c43c41518336313c054811d0e5205f41e38e1c829f066c62780a9023a259c19f8df7032206740a785db0bbe14a429785350a662f045df8b97176636cc5ca83e7195e3794714414f8336313c054811d12ce37dc0ce814f05e20bf45cc8b971c560f9c3948dfd1bca207c47d88f111fe05442dd8bc10e3639443588b6e82a306840cd8c4f015204745278191113e123c3c58b6f0dfe39420a7c1a10336313c054811d149e0cfc6fb8191109232bc8ee83971c7e23f49318e2304261e240a88455109a053c6534455989e02a408e819b17022ecc0d08a4f067e18141d885d908aa1abc5b786470d8a1ca43bf83c70d321a6c5468bbc88ab01f40cd8c4f015204742f9819d0c0a0e7c3418455177a11ec33183d9178216ec1f388798f461e94296c6cf0ee505460c880a9067e47741098caf11fa212471f87c50342066c627811d149e17cc0ce839f02a202c42ec804b009a1f6c40c86750e522dbc3bf8e3b0eaa0f1c34187a2842706840cd8c4f01520474527833f033a1224247881916de19d43ed804b1651054e47d878082a3212442687c502a602c2054c19f1582084c5cb85350f5a02a472d81a114e2066c5d28c4f032205446668253091e2dc4296415183362e944e98c4f0be6067430283b1073e05441b8836d07ce30dc34d86c50cab1e8c3d284878d9e27820a8c19f1582084c5cb85350f5a02a40a88e5b032218141d884870c5a1b1432a8caf11fa1ca4412c59f0f0119560cf8ac104262e5c29a87ad02a2396c0d08a7103362e946278191033a092c1228c11186e19d434d8729197a0f9c2cf87810912170c0e044878caa3342109c0a902a2396c0d08a71033e313c30083ad032238bc1098d410ea618b43e58ccd112a3852109cc4f1c5e02a40a88e5b034229c40cf8ac103362e944e98191033a18846ca8e5507ce1ea41098ccd04a614b465785df11fa1e0466842138c42274c72940a982a2396c0d08a71033e2b040cd8ba513a6313c0c8819d07220bc417e82f516662e5c63e8e2b07ce170c05486f10e5233242cf852f01961e0447488fb0096013444f8c111032123c33a8ccc8153067c56082fd172e0be45ee838f0c020eb444a8ccd01521ca20a8c15119a105e636a861682a3068453881511822012c125819f1582167c2438b970a6a0bf40bc80c7197e23320bcc487172e1b7c66486e118fa067c56082fd02f2068453881511822012c12586dd1cb6313c30083ad074e17ec16284fb03520f141098cb71c462092243c6dd034229c40a88c11049602a466687ab1cb6067c5608c4f0c020eb40c887531c5e22543218bdd196e0be4711839682f31b740d08a7102a2304412580a9199a18041d68cbd02f22e5c3a988950c8632c45ee4179834229c424481511822012c12586dd1cb6067c560819b174a313c30083ad074e17ec37086df0a6a0bf463e8cc902f2031c16284fb03520ee443c41798b3e1eac466817914d1054636e8e5b034229c40cf8ac10c020eb41d387290b3e05441c7824f04a62f7466688950cea2e5c65e86e10a6a013463e81b5058a031c91141518e52167c0d08a7103362e942f986050152333433a8cbd091201340a887c510ee02c4219807d0102020c2048c3719820b3e34e847a82a3068453887290152333433a8cbd009a19b43398e5b033e2b0430083ad074e17ec3ff8487059e031c0658c7d057e332427a86d911d502a62cf87ab1cb60684538819f1582066c5d289d3189e18041d68191033a02a42478b970ea638bc3168c9f118e232471f8803195e05441788bdd1666213c7158cb707ce14cc2e1889a9cb70d346684e598f0212240e047cb84a6123c3e54e558be60e7c3d187a10d8e12da726c5910ef121ce244804d109621cc2194c91989e2f0c6ca86dd033606744a38c9107ce066c0ce8af106e216dc0d08a370c020eb40cf88df175616443bc88f111f223fc71f878b0dfe1d443168c9f1c9a2d0a5e1cd950dba313c30083ad0342066c0ce819f0242048c518893b19220f9c3af85b506ca2c041a0877b11e223e447f8e3f0f161bfc3a8862d193e393457e4b6f833606745b7811d1785394e6678e5082a30be405a8151195d394630083ad0ea206840cf8e4d8c8a3852667c60507621b1c3a084b70d8932462f9839f0f461e845e2c65f03a12e5e6278b97199d1ca6627819b033a1ca25cbc19b033a2f12599cc4f033606746488b97023e2cca3dec28f0f7a12aa725c62308960a6a3dac72f0f69392633087729b6f)) (q (ReplayFast.packedGroup 6 0x84e2c888de83d3093c0bbc1771c6105d60d0819d146e06442f08489167619d458d88df195e23f43bf41518212313c0548b7305fa14d430081a1033606742fd8a4515e2164c0a883e705e22eac244848f173a2e9c33a87db02fa0d240258d6311ae488c2258889174105460cd817516fe068452281090152313c2f9839f02a212242478e03173a2e9c3d287a30cd614b20a8cb7303360684522824f033a2bc42c982fd0a6a1eb40c888e511fa17a42aa815082eb066c4b081a1148a313c0ce8605076205d4705824b048a1f6c5c38675173a122417882950d361b120bac0a9033606745788593034229140848c4f16e60bf429a87ad032205d41f385b503d22e6c1098bab05e212242478483173a2e9c5cf8675171a1f6c46f8b8706921dfc1b7927485e3313c054819b033a0f9c5d585b515e2164c0848b730a6a1eb40c8889f11f60542109c19b034229140c8862d0c8e0bc20f4c48d03d105d6054819b033a2bc42c98961034229140848c4f16e60bf429a87ad032205d4109862d052a0bc64618ba6852b17cc1cf86b50ca9084e0cd819d15e2068452281910c0a0ec41098ba70d8a380c0f44213832207ae24781e991ca17a20bac19b189e02a45b981090be60e7c2ee85b30b622e7c5d1817503aa2e9c0f487a50f461c7472441e98336067457881a1148a0bf429a86831c76239446441d58c0a0ec434c86c482eb066c2d88ba30bba25842f9839f0c5a05d43598ba70d6a1e943d1871d13c105d60cd8555033a2bc42c988bf0bce054640f88de821302a46278601075a06840cd8191033a067c084811f0b260484522896115522ea40ba81d5109e1d4c44a8b9b0c5a05445d38e0b0a661ebc64f88c71c46227c17885b519862cca0eac1750152313c084811f033604845d489610b26067430283b10dba18846ca8e5507ce237c2da8bab069a1e0447888ff03aa0e2c705878d0c8a1a0c36241d58dba042462780a90242047c0cd8ba911be0d342c9878111f238fc47888ff033a18846ca89611caa0f9c5d585b502ea06845228601075a07541c4878b0dfe1d44316864502a21acc5d341d58dba042462780a90242047c0cd8ba911be0d342c9878111fa23ec0ce86211b2a258472a83e70f5205d40c88caf03aa0dac59941d58f5218840cd819f155225840d08a450c020eb40c883b1073e388c6578b9b06de19245c3875103aa1b1c25b823682eb02a46278109023e066c0908ba9033e2aa44b08593033a2dfc0ba86dd0c42365472a83e711be2eac1a6878111ee49dc0878ba10de22e440648dad01562eb20bacc4f01520424090819f0336047c0d08a45049e2ea44b08601075a06743a7875302a205d405a804b009a1f6c5ce866f234e1c54389810282eb066c0d08a45075a18043a981510c5a067c554824f05f217ec3ea880324ee2184463810f0d662e845d38643173614cc1f589c7194d0546247848d174e190c5cd41098152313c30083ad0342067417a8c9104261d4c0a881e916e628dc0848175091e12345a18643167105d60d0819d146e2c14127831d016504260d0819d146e2c1412782f903362bc41d686010ea618b40c883a702ea0e3c5a187af193e1f2c46388c924c620dc08481eb018e06a414a82c516590e3e321916c863b06840ce8a37160a093c1d686010ea618b40cf8803118e1acc70a8b4283d30eb430080a919221d4c3168c4f0342066c0ce819f02462ba40f48e1515f907a60cd819f033a313c0548123151e0684518824f05f2123c64f88c71192200c41b80b3003a07a20a8cc4f01520bd41d6860119221d4c3168151109e0c740d0819b033a28dc5788b4304a6123c64f88c7100601fc059431d875a18040548c910ea618b462781a1033606740cf812314622a3c57e8af3091e327c2998317918e21041f442f583360674703812315fd084e0548601075a32443a74151815218041d6819d02a22d14648889482a302a46278601075a066c0ce812315fe2f0c44a40a9989e18041d681a1033a02a44a98b41147e084c125824f04a62c645878b6f0ce605445cb88950c8a333c3a841518152084c0ce838f033e2a6429a810d0152084c394819d034228fc1258b19189e2d041298b6f0cea2d642cd8489071a0e540cd8afb03221f9c93b85e711321dfc2e0815116c105de0bb92570219084e109819d01522d04627819b15f60d8c0d08a3f05ea176418b831d07ce115405987d1072e23fc1d7439785ea0c5c0ce80a916821ca41a087ab03362bec1b1819f153218041d681910fa6200c2f383970ef60bf436e874f172d11560cd819d01522bec0d08a3f07620e7c03e8081164e08ec054819d03362bec0d08a3f01062d840408b27189e0c741f382f5062e084c5a086830d3a21643478b6e863b06740cd80a915f6068451f85f3073e0c745b0845501022c9c3508c010f46176e3678e4888ab02a40ce872905ea066c2ec8b4106821eac57d8363033e2a644a981911be22cd47158b9705fa37b218ec19d01521ca417a819b0bb22d041a087ab04262bec1b1819f1532068451f89530322020c6f88b351c562e5c17e8838862f1ca40cd819d01522d044a98c4f0be60e7c3aa87590eee0f9c3d187a10cbe074470942f5833a02a45a0872906821eac109819b15f60d8c0cf8a99034228fc4a98c4f03220bd43ac83e702a22d8404185c11be2) (q (ReplayFast.packedGroup 6 0x99c03c4b3f8856109c2e285a30b052cf615e835701d92cee008853d0a7203b402b803296730c2c3a94805900a3c2259acca506712cce0a5812896630d3c15e4b2d8ab22062594c1dd03612c9e0b280ec8c07078c3014b1f85c6484258dc37306712c661fb8032962b0dcc5604b138c1a2bf2587c3fb07bd2c161a9816c95fb141457dcc6b09752bd67848af38cb63c3a576c42b1b3a2dea574c2d717fe0762560c37503b52a362f585ed09f52a2e0fb81d894e31834305876a94c712ec53184be94d707ec0ec4a69833e06740754a6589220f72531c5a109f529160d885f18be2204a51fc3830f4528de11082190671231e40b8833118d271e14788c691d313f488b48e590fa18d68a3911b114606c41e086350dd1237e2ac841691af0c4c8a048c9902a20c4463c1b103ba49c413748c385be09fa45fc63f0e4d22ce1fb83dc908321041ef48a187f2225628583de911320540d848798b42169c214487388d20f82433c28f249121862349204895345ec25448598a7a03c22c6cc35085515de2bb858d170610aa407c65d101d213e2a283de909b168419d4849802248f2420c4fd1b8120e62288bca906f49e41e044f987fa45b227bc4f90bea13da40fc513097520668cf8416900b197478a48038aae19748b447e789fa0b1c39687268fb711a45e547d3851e3c423e5c31f0ab645723e0c58301511e2618f855b22dd1dee23483dd07c2109c5f6842a8eef14f41ed476f88d24a62394c25b04691c76213842b085a152c8be4715a2d231fc389c54b085a10a2388c20b00f51ac60cb8df0874307bc1d040e98cb203a234ec1991515058601e81608d1f18a45eb43ed87da2f62337c1a3175d084e24882128cdb0c04644466b887a346232ac665235919261a58b128c5f00243e045e98f561dba178c62305e1053e187814e8bcb123c71d45e18b3e32ea2eec627003213bc1ea45db8db212fa2ecc53518e9164e32f8a628b1b19a45b2458986fe219a2c3c6cf232515563678b788913167c40f44558b3e2282084c62502110fae1ac8daa87d315046d343e7808633721d7c62519390e5e1c28d34871f1514427438d862229921c5c53b16910e2636c8282870f18ac94243618db20a0218ec1a310090bd624b80c485e310f414d425385be094c14acca504fd094e16f827f05060d3c16242138bee17f424983d307a2189c27a41eb8b1217ac2c341e9845a076a0eac111246229ac07e417785d2076a0bac6d305c609fa0a8c2550469053e2a088948213004c10f81c4816b124c21340a98be6066c0ce839f189e02a405a81210246053c1f38e0f021217642ee85b315ee2c041a0877f11f238fc0a887a30bb61e920a8c19d0342066c51886830d3238ec57e410983360674627814f07ce042405480b50242067c0918a8f0a6a068451887ad0be606441cf8151070e0d84576817716021dfc47d889f0912123c2418af515fa2bdc335869b1b6e1e8a0a8c19b033a313c08480a9016a04840cf8123151e14d43d6815103aa1f6c19e817511fa066c0ce877f160107560ce81a1033628c40c881770bd212242478af50cea2bf20bbc19b033a05d20a8cc4f015202d4090819b033a048c0a881758b222c020a8cc4f033a066c05480b5024604845808109189e02a405a81210336067c0ce8123151e0bf429a81a114621eb40c883410efe32bc47d82530496227c57e87db091219d457a414f8212313c05480b50242066c0cf819d02462a3c17e8535034228c43d681910ebe16d41b28b010b220d043bf88fb11fa227c6578489091e092c57a8afd0cea1f6a05ac0a90336067462780b50c4236540a7811f12c239541f385b5034229142c986dd02122dcc29a87ad032205442448873113e157447d877911bd05460548c4f029e047c0cd819d016a18846ca89611caa0f9c2da81a1148a164c0848b7305fa14d43d68b9d02a219d433587db0692012c91180c91722235c30b86ed174105460cd81a1148a06445d38e0b03d5053e0cd819d189e02d43108d95128e39541f380a915e216dc0d08a370dba04245b982fd0a6a1eb40c8814f02a22d0c0ba838d04962c5433a8b3b1cb2237a0bac19d03222dcc0d08a3703362bc42db815116860dc40ba817682a3094c2478176829f313c10980a8816b313c054814f02a2047c0ce858f1676163459f81a1146e02d45a1810916e601fc0d0819d146e123c12982fd0a6a18042fd80b30faa200c93b88c7194e327c063862f09f60f1459c414f834206740548c4f02a2047c51b80b51686123c12985b702122dcc17e85350f5a06440bb40b5834206740548c4f02a2047c51b85b702122dcc17e85350f5a17cc0cd8191073e084c0a78b0503aa17a444f8d030fde23ec14a8b15049602d459d81e911be2c6c3aa8757109a0f9c1b687a30d362c7a14ac213033a2dcc17e8535075a0e9c46f88b3165a06d416280c7194d02d60d0819d146e092c02780b483d3084c0ce867516361dfc46f41d58152313c0a8811f033a053c58281a1146e04245b982fd0f5a066c2448483091a2cec59e8b390cea191c58a81d504960f9c1b88175975605d20a7cc4f0152047c10981a1033a28dc2db810916e60bf429a87ad0be6066c0c8839f03d2120c59e88df052a1d543ab814e852b047c0ce81a1146e06445b985b7042607a42448b3b11be19d458d83c70efd) (ReplayFast.packedGroup 6 0x2d1294ec6130932127c3078676a53706940034de5898a3792615c227211903962358bae80df01bc0728c2a9fcf002c76846b186d21ac26b5c0451ad52cee29b8b3a8d3b1ebc34e4cd388123f9a2bbc6690aed29ee3d58a7a8c37186c66947418c361d025d0c01717414a5e0d28c7a8cd7198c33541bd801e06f2629c04518a52ebe0228baea52b01147d847778a8e1dda942c309057949d60ad80ea987f068c61f52738d92198431083b2a4e317b42c0526786a20cc255fc1a3157d498e1fe86509897187c625525f834a19a48c2525ba0120ae47bd5257801a071a92ac8c71a051f9e262828f0dd212ac3f3826e8e27221c42d8712a49b00445935247834a49821f3c04307cd334e3638cd2a48b1ad4325523b83de042291cc29123b546061059180a46f082c33f4c538cd2314a5d7c669175d48d608c833a90771bec37982850e5a09bc4f5870c864320ec1905233832a065c069522f898e200a915c107006d3d367a6865b1e711d0636387410de538de89b8e3704e1489e2189124a43f080c08452158ab242b2816c65d22993fce819865920593f9e7f3865d1fe5436e32d865d21b54836216867ea0e3173c3cf4d6b8cc641c2438c559110e21c46b55209803a3c12903d1671a3d47f632d908ca3eb1ad432751f38cba22ba899c6f5184e44ca8f6c01d1e15476e2658dc2a3ab38c46cc51cb8cb642c28dfc01d1dd546d618082eaa3670e143d244b38cba12ca8cfc65d2451466e2ac91938cb645a28bdc03722f300cc8b8c2630411302e32c8c0aa2bb142c587470f8cb21c3a8adc2911a65455636489e09be313146f88d02a2a70074786514ba37e45d2729ce531b2944be263912f084d450e263846b18ba44be215842d0a9644ba89fc01d1db944ce2a08750a25f45ec68f507b906641ea894c31f18de456c8a751238b0202a2890d04d0cb2411a88cc28d04de20cc7034bbb977612aa5c0cb811a3d2f765ee826ea22b2f7406b5103a16e196485840ef8c0203ba87fd0a30cba42da077c5fb09e203ba870d0ad0cb2429a7f3c65b0cb23f9a83dc4c51a0541c622d8467067610fc2b48428a0ab0a145d486f8969313145a45025851e39a27d4c28d1c0e205c4198bad0f63073c13744b38aae1ec42594f758eba4952631c65d0aae22aa3e0c4c518c6324219ac39f0bf60e9c19a87c09ed315648394f1f85221e22778c7a50ed53b268fa873a9d7f415400e8f1e9cd7173c3d145f18be22eb2734c8c7115d399e23583e09ccb431436490c09cbf42b436490a899a33344391470fa29a23643874b3597722cd23e4d18f03061f244844dd5898e375272ec6692359396e36b91909cb3157420b4c1d8cd2465a59acc1d1afe07bc11e81d9038e09541bd8b349cab11dc88e4c4ba46607c46254e538ed639461bc87a49c571bec3798b4786162d1a705d003003a3bc20bbce0b02ee38ac5e585d51af11dee333877a9c930c7c8ab4e3b863e40520bcc66902f138de14286fa9c6320a44518dc29c5f131c6874e2b9796382c04e81769c53147c4544e23877a387e40b8e069c3b183428f87268d430e0c3508c0e9c2b0b5c5454e0f89fa326a705c2e90a3e45b40ec802f0205381e2638d029c07007476d4dfd803a3b425b7c0bf06710e3e1ef838f0e4d11162228b6e9bef0a5c2658b7b88622dea0b1c163067137c640b8833138d37b632d88ae9bcb132c7be4dcf88ea118c19d4db78a3211d41f04db396ca1822644c28d191135d62ac8d749b5b10c41e14dab9abe3ea26bac65b1ae92e9666e8ba49b4f196c229912c9aaf0efc6ab86809aeb357c8b59227225935c62ac8419232a347a6b1c5191ac311cc1f04d5f8cb61822629c57d085129c63c88a709843188483840ef833e0e9c0ce83ad057a03ba119c8a908ee08cc6108d5f1ae2314a687d1b309fa0f7c1f083e308a2343a6a0c3fd1ac934d68b588da9a331424587458d850a0a621f3c3e70b19340e443885b169133762638b589083131c4208cbc8e270f0c38984ac90830f8c4204cd18e4e0dfc6074ccf8a120f7a2c6cc5d08d61632666c4c90959332618287529987188c312901c991322bc14c881719112ece5d988ae99831884832426d9b9e09b265fc6250c4240ba65ec4c7079532ee0ca819701a132de310861920f532c63128621202120fe41f8320993b222c2664c91898a17fa5bdcb7b22a132266e78bac98fb18943118fa298eb18843119024989f132c31a4c4d8c423b2261bc6231d7d3046310862321c1300631090b297bf1864857488f911e1dfa5eec7dd10512f6613182f497af00c44118036977f131c5df4b998c4a2e623f7c7ef11f92f1e3108f749787188484e4bc1851e0a347c1488f91e2223c2af4bbf898a3e0a5dec8ad0c6d2ece40b8bac975f15f42154bad851a06c25d5c2ff05752ea6396863c974f152c3b94ba5851a23225d1d15b095d2e8610082af03852e7e14281b0973b14342aa4b9b83ba00c25ccc6230c3240825cbc2e903b12e56263828d1a0d2e3614b84c917192e466b083bc971b035c68e83bc971722bc5c3c81707792e0e26383c097032eec06b4b7f852e132c06b8b7b989a0f0a5bcc4cb18fd2dce12c833896e314dc2794b6f889a0cea5b3c5c725112d9642891271aea0efa5b0c81516b321448b58b49a42a0f025a2c45b084d2d0e28a9116918b23143744b4184c2)))) (q (q (ReplayFast.packedGroup 6 0x40f421687e71172410c27e840503463fec4da8887115e12bc46f81b1102644dc13883130ec2365482648df834a10b43f388b9208613f46a688df1ed926d63f381a5085a22e482184fd03463fec6a68f6d102e06c446fc1dd000637aa45cc405034a069c81e81a31ff6185400184bd0156130426e8f6d207e0a341e18d0710b607743f2922b01ad1f9e27e842d034a376c24c853906761f9c26083c5207e0f0c42b915f0956144482147e7834a00143098ddb0fb210ac82084990a720cec2e784fd080a069c81e86150c1e12f482186fb0ed60a148268557095e284450788870eb222e23decb1d232a237a388c00502b6050a202c1a51bb6069c81e81a31ff61854001860f000a184c8248c330e22101427e85390fce40fc4da9043137e0f5c5f687bd09923db46509141106245ac2578de12082155c58e904d1f621dac3b985cf064e0cec2d580ed250a03ca6f0cbed08761f642154ca18f7a06946ed84050e22000c3f3903f0c1e26fc1eb8bed0a72069c81e81a31ff6412414786150c260c4c65089b7141e1dcc36f904d141a1d641858a110e2e1d3a663c5cf0ee932860d28ddb080a1c4400187e7207e183c4df83d717da2dfc18989b5208614e461986150c261dcc826875f0aae286482085cf08760cea5bfc3130c2a06943098b7e8f7b06946ed84050e22000c3f3903f0c1e26fc1eb8bed034e40f44da904309fa41240d18ffb0c2a184c25587bd13f2221c419914106262dfe3ae8773209926fe0d289b520861f9c81f840509fa1c4426083c509562dfc43e49b5834a1f9c81f84050e22069c81e81a31ff641241478ddb0c2a000c30780050c2623bc1e284b109ae137c21487d9058241044d889b7081626ba477c3d717da12f23f3c711080a14e427e83e3186606948248ddb034e068c30a80030c1e184c63390430fce130426584bd1eda17145f6833b0b4a03b4079830919420af23f3c1a503463fec0d3903d20921c441f1840509fa319c821828f0782216c42b8817106622c40d986eb11de450420284b1034a069c81e81a31ff6412414786150c260c4c3b9904d0eba26dc3f382c091df082c2028711034a376c30a860f0c2612f45f6867e8fcf0c4c0d281a7207a1854002861301ce12c40a387731bc1101638883e3034a068c7fd9049034e40f41478405207e23bc82184c518ca0f0442d88571066457c45887e70dd123be0d181a711de0b040d28c331bb6185425d84bf09b61354071833b135b172c07f48ef834a068c7fd8405207e1c441f18c332092069c81e828f1bb618544da88ef098214fc1e0885b10ae20cc8af88b10dd21cb43f39043097e168419d85c9137e1c8c380904a8fcf06940d18ffb034e40f414786150fce09bc382904a91df06940d3903d03463fec1478615097626cc2629042880b06940d3903d03463fec824828f0c2a101425d904311de0b047b684c9136523be2028003247a1014477879d0c2a12ec0d381a3198e000c3888c33034a376c30a80050c260d5c1a780ed0a8e0cec2e485cb0eda050433581ea91df069430a84bb2086069c81e81a31ff6412414780050c2623bc4d689b711ae0af41ab834f028e1dcc4e98de19f620c7c82649ad894e26b2477c1a5034e40f40d18ffb20920a3c4d988ef198f235c15e48ef834a00141ab834f028e23bc7d849ad834a069c81e81a31ff641241478005136a235c15e8357069e25440a389d102423ec246bc2ff061204023cec0030c1e111c1eb44058e2206940d3903d03463fec824828f0006183c0028613078a10148ef84eb0b52135c43c82c1208641044db855916fe3ec441488d7028d1016388853f098230cc0d281a31ff641240d3903d051e376c30a833b080a411466382c7135a20a489b88a3229a1ba46e1872d20961c8c3ce87932241331e0d287111bb630cc29f833b0c2a041491885cb097e479a5bfc1a503463fec82481a7207a0a3c307861316fd26b60d281a7207a068c7138ffa8e2306946198ddb0006183c388903f07be307c2e683dc8e230f7c0d281a7207a068c7fd9049051e331c4d689b30772183c30984fd0a6e1c4482184f10956169c43e8b7fa30219fa388c1a5034e40f40d18ffb20920a3c66389ad136637848228c330006183c0028613096226dc3888033006e07740d88d07102610b445884290dd2410439684310816192c74b89b1016e1ad42e6847a8e2306940d3903d03463fec824828f136614dc1dc861500060014309810702223db427d80d70b5227f443c8b7f0fc24104409843103661c4474b49ad834a069c81e81a31ff641241478cc7135a30cc6ed86150006130426284cb0776410c7b689af097612f407889fd0b8a48d2663c1a3034e0b040d29049254240fc08881a3034e0b040d28de1208a40f47fd9049051e000c3078613006e07746638207057a0d5c07684c1241a341a950c1a503463fec0d3903d051e000c30783d50982038c26f8037208607740d88815102645ac89b84ab09fa4a826f0cde107b94a860d281a7207a068c7fd828f04de0b1c9184c1f87aa0f4c29b8c1e9bc330cc0d290491bb6069c81e81a31ff6000c30783df09fa173428a9043254240fc1ea8de107a54a8614784c511ca12aa619d29d034a41241ee81a5254241040d18ffb034e40f4147860f0c26124424a867b041630cc32d8461208d4a8600286130872) (q (ReplayFast.packedGroup 6 0x26d2441c1a503463fec0d3903d051a1c2426088830fc244dc06c88b904e1220e0d280050c261d84214902d20810ace0d28883209a1c240d18ffb034e40f41598f6d051a26dc3b084c10c26183c33f820b06aa225c0d9839b102a0ccc3f189d301b222e60a589be9107101438481a503463fec0d3903d05663db414689b70982184c6ed86150006354c3b58313069e45bc15d90430612235c18384d90b9e321a159c2870ec2279c38481a5000a184c2149041080a376c30a860f09de40fc2188e97110641346ca86f50cfe1dac1598379146d220e0d284050e12138482184c1000a184c3b0842910064102384c287080a185430786f2850f1d840d281a7207a000c307870907c60a1c1eb903f11720a1449689e713d20efc5bf8882925b22e418581a500061d84307828707ae40fc3848545000a184c21490411bb6069c0d184311d2e19fc33b8219112e190c24f8c250ea2358c19d85ad82ca16b245cc615050e183c37d8404850f069400286130ec210a482084050dba069c81e81a31ff6130437888b913ce27a44d78591051a0a1c1448f6d09de138481f90431a2a155c2ac877d11ee23ec93b880102aa252c06e810b125922e620286f109821c242a283e3034a00143098761085241046ed860f11723db427684ef09c240fc82184311d2e319433f867709fa0864321849f184a358419d48b98982069400286130ec210a482084051bb6069c81e81a31ff6185414689b7137a102c5bf89b11172410c2ab855904e220c441487e3228e036432481b2917312fc26c87d88e13069400286130ec210a482084051bb6069c81e81a31ff6185430783df0a761c2482184bd015622e426c86f11eda0a344db8677081626c42e687e7892a0cea384c3df09fa06943b0860f0e5a00143098429208210140d3903d0c2a45b482587e70aae41345d584ab09821bec3b58773050a1e0c189870913d609c25d5c1a5000a184c3b0842920821f9c2ab904d22da412c1ef84fd0e5a185443f88d50e121e0c3b547e7834a069c81e83df09fa068c7fd80030ec2183c1e9903f000a184c2149041080a1b7425789e713be21f41dd8431228e27e474b86f10cfe283c4db820b051a06bc53d81dd12a601a401a4761834a376c21687610fce2eac6f09181232b48348ca5181834a460482087610c2a12fc8218bab034e40f40028613020a03fc18182eb06fe0dcc0a487751f6241342ac831f13a548362ea83e09bc310140d281a70e9237828c0c761085a10148c0920d0e8a3782906c0050c2610ac6ce81a50fce376c9065181800a184c2158d9d0ec206945d587e7034e10b42028ddb230248346f0cde1022a04026f0cc33080a06940d3903d0c2a183c163826f106221443798405034a13042718de0a30346043a4c7490a92040407f922b86fa0baa8c0c33b252617540824bab8fce069430a8761080a376c002861317561c8c3a1918120823674215920d88ce0cea8c0c6151756184c3b586150ec246040d284bf208641342ab8a0e986710140d281a7207a068c7fd86150c1e0a1414686f909ce3db25d5d1810fce069430a8761097e410c2028ddb0c1e069c0d18a07141e129c4ff920d13b230cc82687931b420cec3a184e70dea1c9c1a78baaa41b460450787e7034a18543b084bf208610146ed860f000a184c0d381a306261dcc82689bf0aae48ac82087431b3a47fc21551818fce1d8420281a51bb6069c81e86150c1e001430981a323020c4c5bf8773209a26fc18f87591f6228440a483970bae4834915c6f50de61c9c1ab82ff01ce0aea8c0c7e7034a18543b084bf2086376c0028613230227443b989d3094e41342ab8757139e41044ed8d9d085631ac8ff5181834a30cc82686150c261dac1bc87e70ec2101430781a7230248ac17582ff060a1bd2915c379080a185430781a70346041408085d724561bd4379834f0612038c15d522b834a376c30786130a920c4419d87510932126c3278bd30cf146060d28c33209a1854309876b0fce1d8421684051bb61e4c8c08727241b1d0c8cacda10675460620281a5034e40f40d186150c1e0b1c16c871904e61bd43798831069e0aec260885109de37861e1903e98671d840d380050eaa0b0c619814306a632861998373020930ce0d3875505861f9c0d28615080a376c307861306ee0ccc1a783510df61bd42a086790936062419d4a6585860ccc1bb8142937f06940d3903d000a0c4c18f89b5828e3ec23f3c5a70b56000c0d286150ec212fc821879d207e1f9c4fc84c71a5e3db23f3c1a5087e41040d187610b4e1e7481f860f0c2a101437986fb06160a142d581a7207a12fc821842d0dba184c2ab8559209a3ec46a9832706260aec13880c7106221441e184a712a217a45034761885a069430a87610b56169c4fe87e7087e41023f3c60f0c2a101437986fb06160a140d281a7207a410c27e8003000a068c3f3831304e220c48b58b1d1f62050c1a7924f05751f9e0d28405000a184c6a98147209a3ec432e87bc8ec313f42168405034a069c81e81a31ff6185430787e71172410c3b08285051a3db42ee903f1a2a130437d48df8a76173c532833a8ec306940d3903d085a1f9c45c904309fa1014001860f000a184c3b0903f0bba0f547b684c1095621f444387dd10660364138814b0626051c7d8831f1aa641323b0c1a5034e) (ReplayFast.packedGroup 6 0x176c63d80fb028a0d5c61447f19b1e04fc1428cbb0fbe1fcc0cb8195032636d4093854b0bb6364c07d80f9151e0d5c5b8413f832a064c1b08313027e36d409287f10fba372c58285a52229372e6c786d920ea03ec6e550759b1e1b640cb819503262a3c07c8dcb89761304919413f86c2069c6e591c9027e04f483a8006a393065c0ca81930bb603e48e2c0fb151d460605e833a9b970d8436c8dcb034e04dc6c985a9157705c455d91e8a22b16a46c949b589b226d283ac197032a06640c98a8f003e28c2835c00b254540b690c8d8e9f770db40c04fb7808203ac1ac8e3696370bfc58d4c6d8d9a31b27d2c4c9052244546cc4bcf89922f3c8a84f738cc236543b685c90b4216027b4c4c9077a48048a880d90dd609241a582112392122278fc4c91e3d08c61188c50992b002c0888c949c6f03ac07885a902dd37ae36682809bc337847d78fa70aae3e926f0d1c50aba156c8154c49803631226eed0811f7615748374dbb9b7641dc7dc855d20d536ee6dd855b0aae3eda6ddcf691f81364e36c84bc9b1b168c20d85849b0f033c53d4cdb99b6417c83284c91edd336e66d8dbb1ee5336e26584c720e9336636c827e9873128c3624c338da60a0a5d5cd8d05012dc62d4816c968b16ac0b749eb81b605b24dfc26701891a3e3478280936b1b2c25e492d86f6096c19c48838a8a1d2a407c6c90df61bcc2a2830b0ea11d862398d86880b005c1fe82031bd50ace30c9244850f124424a867683d700143098439084d02d60f58da1034a101481f81eb0bde0a1c05a85a10982001430984fd0962410c5b88d15056610b45a2857e880b07ac05a8405000613bc26e86f9842645220f2c1e503610b46083810083d706946ed8287016a04c43b08287016a16840d28ddb1bbd04c62d085370b8a0cea05ac2870a9606946ed8883026213f42e280b5208612bc43e914703d61be419d41eb850e152c09884fd034a02d482184af10fa451c16881eb03463fec307880f036207744df480f850e152c09884fd034a02d482184af10fa451c16881eb1bb6068c7fd860f0c26127c4da40b5850e04c42e28883034a376c0028613101e158419d892d17da02d2496c1a503463fec3078ddb026207ac0d3903d050e203c2bc8fb1000a15dc826831f04e220a48a381b103ba44dc44185c50ac20cec168864f229a1aec890480f834a376c4418287026217144968fb10aca0cec0d18ffb0c1e07ac309880f036606c410581dd13d62fb45bfc49f0cf527ae168860f137f1afc327480f834a4104143892d1f6215ec407904c936b06cc0d8820b03ba19ec5f6864e925b0694307861502620a1c2e28405034e40f408d892d209a161418f8e3710261be2496c1a50c1e18546ed813105a2220c14384050c2624042e286bf0cf21bec33b8bed088a46bc32742d1834a04c41688515208523be24b83dc91af23bc1ea42d1880a185430782d10de50c5608882ba85a307ac0d281a7207a0a1c2a5813109fa12bc443883304de09c443e914706be0c4c0d281a31ff64114098888303d610140d3903d0c2a183c30986fb06161d4437f87170eda413418a81b1034a37646ee81a31ff607940f382d08df307ac14381a503463fec2d1892c8263220c0f58287034a376c0d18ffb0c2a000c30784bb208604c437c8da107be0cec42291df11ae40fc0d988171c0e04447b646f98ec20a1a098c287135a0a1c00186f901da16940d286150976220c6ed80050c260cec09888b9084e21144c3c49d006522e600184930e3b125c0194131850e169409885808df3069430a84bb20861c7437c81a711060a1c6ed81a30c1e184c7b688971172261c2d1833b093619e24c3c0030c1e06941eb88d7207e131c4c348b9935a0a1a37cc615080a183c45c86f9060a040245cc2ff0201220e20286150c1e220c3794131826203fa441c405034a069c384c53b0ad31d0c3a441eb880a06940d3903d03463fec0018285051a3db40f58c3309ce364a0f5c1a503d60a1c3848ddb110615a419d80050c2610e46b584268e13220c0d2870903463fec0d3903d051a3db41428287080a185430786fb0b4213842c14883850e1f9e2e287618b8e0f820f5c1eb0e1206940d18ffb034e40f41468f6d050e10143b085a109c215fa3b0c2850e3b101427fc6150c1e1bea0f5c1a50e124134820865d03463fec38e903f034e40f41468f6d050a0a1c2a586150b8a1d8425d81eb221e13fc4358e97082f10c420b4761834a0a1c0d18ffb034e40f41468f6d0a96101426084e122d2410a38ec1a5034e40f40d18ffb051a3db414284050c2a183c27786fa8e1306940d18ffb034e40f41468f6d050a101430a860f0df60ace143854b080a06946ed80030c1e001430984c10b4213bc27084e7207e410c8be842d0cfe19dc159904108623a5c110870906761604251815b00ed1c2614381a70c2a184c2e285c90b9615d43b6919902090ace38e85730fcd0a1e20286150c1e0a1c60c81a5000a184c3b0842920820acc202870911063db427090430aae41340d3903d03463fec30a87730626235c66d4883834a220c826840511720c4c6ca48b991721f8c41881a503463fec0d38cd9207922e60d281a31ff6069c81e828d0e12130406c88b9187206940d18ffb034e40f41468761125b06cc46bc60f0c2648da45cc14b0566069400283130242))) (q (ReplayFast.packedGroup 6 0x2ec26a412786b20ce412e81268387086c18e415b824a3724314923303221f8c418826f050a086c0e44125851a2f7491940d5815638140008003001e00248168df91a9e48cc3f087e510ae0f0c2188dff0cc61c4a061c0ab1c0a065c1638e1101860004001800d205a37247d284c9052e37cc06a82e31c2d030e70880ab1c0a064406184c1099213146c78df9022203c407682ff06ae458c70481251c2e0b8c17382bd067218ac0fe80310277097c0e241258222065c0cc81930dfe1d343978ab3145a24dc07d921915be015c67684a715c1030e0928dd91c2202ac7028197032a06440c9813b05c60b5416e8e1702b6030c14281c301aa363c15482a51b920ce4131803707c608f407d8aad01ce2a3a11ec285222e20347048df903c6219206ac197032a03543f187dd119e21f46e184ab11d238220e1c197032a044407c8d8f01aa1f8c467882c82b702ac0ca81990326056c08880f5022a28c40e18a4a82b702ac0cb8195033200cc50d8a270a7e16a40de84f0818704ec1718e1705ba0b5470880ab1c0a06440ad8dc9047a0f2407880eb125216a41db833902de030c13180370a7e47c419d818916050ede0ca8193074a0edc0ae8d091b6a386c637855b0a5b36f444043c99c2238140cb81951b1e0a5c5c68abd152207742d491e7006d08f670880ab032a064c08880f5022a363c14b8aef1726070e2d484f482b70b7416a82e3032a06440c981c306720a8c0ad823d022203d40148af9189213da11ec197032a064c0758a8f152a03ec1cb84f7152e2a7c624870104061d3454d415b876e0d645d5413b9c220b1c6f9815b1b1e044411e828502760b1c7088df30156056c6c78111047a0a14075828f1b9219b407885a9024a37640c8837d0a5a00cc018853f03fa13c419c83c906b20722296c52d14b1070e12f8263038524a65408b6e847b0b1c7088df3015638140ad8d8f022204946ec826f106220a48b588a3095612b427e823d1c2e20b66e191171c1108f607f8197032a066411e80eb01da286c49191730a5b022c26a423d8a9608f42968c8b09a914b62a58db50ab2156c6ff8e1b0cd214b211ec12f06a646620adc197032a056a092ce11015638140cb8195058e0b7c16b82e905ca37cc0928d8f0992056e6cc8291027320c43f180d4824b385c6f981a51c22065c0ca8191022204e409284fd01fe486488b83df07c236847048cfd07f6175404c872f0676063c0af8a9a824b049425541399c22064426084c501e203b46fc8357057a0ce431581ef047a049e12f8030824b064443f888711aa20cc630826f1c120a3c6258dc88157049409380ab1be604e46c78291051a38446e481a319ea00346ec815b0e6b480c26ac01d1ad9056e09280ab1be604e46c7828d1b9200340d18007024e0a447088629184e07249128197032a06640c9815b09aa28c40148a8e89ab0d6402e816882b706441be821a8273049409380ab1be6002c08880f101d6136c2708e11051e37240d18a59027204ec1be815b02de444c02b805d031e00c45d081fd23c5056e0058359027f18940e4413b81e22bfc07f4139825a2a22092c2c7015637cc09c8d8f024e09bc41887f70276386c0058197032a064c088892901d62a9c90c812d1b6a0c7c092413b858e02ac6f981391b1e002c09381970332064c088892901d62a9c50f92190116015c07d812d17e6011a093c0ab1be60b1c14281271b1e04e65ee8cba824f065c0ca8193018e049c088813f01ce248c547902d01f604e409d926f15262a6470d875d153904fe05581270222002c17f928101da386c1ab800b01da065c0c98b37027e06949158924827f056c0cb8193000e04cc0968ced15522ac43ae8ab4824f0a140558df3032a064c1638db5027e038c06d84d50a96049c3f9882d04dd13566da8df3032a064c25e84b90daa03ec1618e1b063e2bc209fc0ab1be636d41428197032a064c163813f151e03ec13788310fee0494093831f0a9646e470d413f815637cc06380e706ae466409f85a51b72135407d85cb097647ac30a881a89ab065c0cc8193124a1cd209fcdb5032e064c25e84b90daa03ec8e08e1a815704fc05584d5053e0a9458081111b96039c6dc8d929b97065c0ca81910332064c5478a1b06fa31cc05d83389603069c0cb81950326444c6398b0102222a3a580c1a7018e065c0cc819301b61cd226ac13f001648f409f80ab16020d841b984e11c2213542ed8aff87162bfa614c1111c6d1cd650e8057205913561b0873516e213540cb81910332064c1a980dd066e2874060890096e3002c36f473586c2002c39a4b0186c2002c36c81a701f631cc25d91130e6b4a2c36fc11101d502ae09f800b034e1b7c1b0906b0156176c6c98e1107161cd457fc19503262c0c06e8aef16021b8457f4b03832e064c8d88aa68dbf04fc36c819703260ab413a8e11157615ec70d8b711606039c06d84bb155a2ad41c586df15652c0e0cb819503262a3c5788b0101c61d6425d8ae516052dc600581a724a12aee13a85db1b26039c07d81448fe30d5c0b8413f827e1b640d38197032a064c3f88b710976364c07c8565157647125b8cd8f034e04fc1428cbb0fe231ec6a787df0f9a06540c8819916e215e42b885651bfe014c02a820b085a10c46fc800f09a619f43f6849f06752aee1ab8aba96e31fc409f8275034e) (q (ReplayFast.packedGroup 6 0x6840cd83b1073e08dc6be8041013d01fe2f983a70bf60e7c3ef40618e6e00f42f983a70bf60e7c03f806100821d3436c80650cc21d4e19b858501511d3601e807f00c201041cf83a70be617ec2c080a9066e06fe36b807080c301846b7407f80c20ec41cf8683046e06840cd809f1add01c6330806480c317cc302868300fa11ec1d8839f046e335439b806100e201fc44881bf065e00746f18de70aae37ba0dfc01d1bc6379c2ac8db080ff17cc2fd8581065e15fa038c5f30bf602a4684857e80c300f40d0819f037e06d4018403d834206741d383b1044601840388623002a00f2038c06107620e9c11181a1033a01fc3a6803d80ee001401e80710cc21d4c30b48918342066c5338a828ea701c42f985fb0ea61b542c081608e9b0ec41d38009044514c6001861680ff01841d883a7044606840ce874d07620e9c3108dfb0446082c1d681a1033606741cf819f000200f401d88911c2635bc29880ed1b220b1403f45318342067c260853080ff0a5c2658b9300fe29b2298c0330342067c1f18b9b0a6122462f985fb1ace33542c08161003a1c7c6e3474d801201da038c5f30bf616143a6406187620e9c111806100e24a6c1d681a10762067c019882d80620ff410447df8662448a3e7c471046d1f360d0819f00651d3605486010be6066c1d38605073e1d320b0c6010be6066c1d38605073e02a40b083308ea718042f9819b074e18142fd839f0dae1b642bf80a90e9b058419b44e589ca13ac19d473581f200da389c6cd245907b60f681d88d53157c0ed8381067107f66e1904a827718ac00d81fd027600e2347c431223d186e61e80388abf076412b81da89cf14f42a184ba89ab14ec59c43eb85be09f21e4c39d0736190c24f8751064b1d4c5e286c4862f0dec1ba839b07320b1415d86cd05050b9e1be810085af0c94684423d8816163c0c8c84b1122157a0b4c633062e122a0b1c18f0bd605ba09cc12d031d04d60b4800b1c6d04ce4958006824b0d6411140e786f62dca06ac25f0445030e4b08006816f01ac5a240ab82664a2a02ac4a3137d014e0cc81930156381406180b70982014c08880f901ea363c2638df9001e189c1ea83d707c600ac6df890f149a16ac00384a700be293c09a816a80a7030c05b84c1032e06540cc8193058e035400580f1050a0ab46f9826f10621f3c0738925143a001c1738d4f00aa014c216820b0c421fac6fc83bb08622aac6ff84a10cc6010c4df867a81cf0b1c0558e050186035405b84c1001603c41568df3050a09bc41888510572372415b82ff01da06441be81270672039c6fc8a4503ba00dc01883e3017e099c1df8d4f085a10c46ff86210cc619ea073c00b01da189c2ee83d70802100c07340d58156381406180b70982065c0ca81911b1e131c6fc800f0c4e0f541eb8401080603541be80fb01ce2a5c2538a990b962112073c197032206642d5833b03124a34035890b02c600c206ac197032a06640c98a8f143a16ac03583eb005a1fc40e28aa315422a9c0d58dc8816f02dc6a780ab1c0a03540ca819901ce069c16f8dd9024a04446c792330fbe1f843ee87cd10fa12b40038055003a45346b6840f008637fa092c0e705be37640d380ab1c0a035409280fb000e00746b68185008622a46da8dff23363832092c197032a06440cc819301fe2ab45478a1d0a6e16a400e8d6d0a364602073c1391b9202dc0558e0501aa030c0c882c71be604946c78111079203c407585a909ce13bc6fc80e705ae0b9411e8e37067207cc01b803107c61284632833b09fa062407f423d8322035407382d7058e37cc0558e05027237240928d8f02220f2407582e5024e030c07884ef1bf21354418827309ce16a40ae8db5063e386c11e80fb232908f607f84fd1a2a10b40e1c621236d039e16380ab1c0a039c6f981391b9204946c780c301aa04441e480f109de37e405b8dd9038608f430d82eb07460c0471b803707c6208c632818519dd186e0cb819307320df471b89250e6913560558b591c090f261638df301563814142826f106221448b584ab09fa0f7c41783e3078237e209cc0d50186065c0ca8191058e0edc6f983c9050a0ae413781391b1d0f260c880c301aa0edc05b866d0c52068c6a780e7032a066467a81c905d6082c1bd837d06fe001c1e48d8f2466014c3e687de8793376405b80e701aa065c0c981111f6e070c5528d6d0d52089c70643b78d9a0aac34740b7816e37cc16f8dd9034e03541db4163832e06640c98033143a486c63d9113007e36d40c78dff0b96156451540b781aa030c0cb81950322066416380b705ae0b941e48dc9024a363c08880bf0062286c0f98162879307bc3148215038902de06a82c71bb202dc0888d8f024a37240d183b7a222135205bc0e71bb209a406a81c3016e1352173c197032a064c4928a8f00ae48620e1c1970332064c50e803102b70df48da40e781aa030c16382e305d20b641738df31bb2056c6c780e70386135205fc0bf12520adc19c41c38222065c0cc80b70076242c90c40e7832237640ad8d8f0222065c0ca819903860adc19c801d1ada02ec51380e71435070e0c88111038637246ec8197032603c427684e7047a186c704820903c600dc0188aa10942208c0c6833a847b044407581970332064c1d28e37047a098c4858033143a04b490d423d8062) (ReplayFast.packedGroup 6 0x4321acc57b24222aec691413587c236842e3833a80bb000408880eb00ba0d6409a4a5b800a4642527c18501fd2936902910b0a2a1f3c45085c7146e36842b2833a9497044407f41f783e607dc19c43ff89220ffc1e94a438b9a0f4c2488904946f12ec5b384be89bb1b2c26e88d694630ff401a47c787460c1c71b417d8baa024c24b8c41031e35e41cc839b073a0df41bb80c52462002c0888a3100ae00fc59d80ed0f8e11ec19d84ed0a2a147c1ec81db02fa00dc51b8e47041128ee2ab912c946f002c07582a90db62492518c497018a2964088800b1462232c0b280eb01da13b415e4a318222002c285833b11df0fdc4778b18945719a41f348d791ae12ea50ec28304fe2c541a7833891bf183488585150d0900f601e88de876f00f41db492d807a31b246bc03d11ad039e01e80e6920b00f460f44e5807a1392480c03d125923d601e8aec826300f409848bb807a2c6a449c03d1bbd1aa601e86a8824f00f409340bf807a02fa222c03d0889224601e8d6a909b00f46e74577807a15da3bdc03d0ef5211601e8a3689d300f4274482d807a30d210ac03d0429086e01e821a904300f46434819807a2fb23efc03d17091f6601e8bd287db00f41f64027807a009a3e7c03d12091f3601e89008f6f00f447a47b3807a21123a9c03d0fb10a7601e829c8e9b00f44494737807a47fa303c03d0c0d0cee01e833a867300f419c4689898a2062342c03d07c2171c6d084bb1626213231cc8db116a1cbc34486850c7218dc0ee83e303b20f7c16384fd18c11a2639788db116a1a2438584fd058e0f7c0ec83e30f6d190623486408e3f00f421e86230fd60f3c00083f10ef6190633b867f04c23092302c46b0f0d17ee32e8557117517ce1718c328763196c6d140a586f602921d6c62b0f650e9e311843d0f0e00041e9439f887a0cde331867684f70ab471b41a18cba32aa0cfc00b25350676308867e8337069c60e41618c4212da09fc1a7240503be1478a448153451c1de407f898e3192030c4530cb6311a01ec0ef0f9e00f403081611aa9018638f8ddb00fe018401d8a3a80ff1c7c01e8d49143a018438f8001066e1f3c054819b033e03f466a83b1075a04fc13d81a703421d343e680310cc21902030c03d18f200246a8403d8f9e02a40d0819b074e0ec41cf803d00c20cc438f807f013e1f7c11b407f874e1f3c054839f007a0184198871f033e04fc1d681a10762000441687cc80c3066c0ce8060807b22446b7819f03360cdc07f87cf015228c407e827b07620e7c38f8235034e17ec3028049089e00f42f9807f08f60f647208820827f2ee419b803d0f9e02a40cd819f01fa003439b8275027d0cde3e780a9073e0e9c3a98045066e28ac0cd819f01fa000413d871f075a06841d88a43006201c41044a438cd2069c8d347538f9e02a40cd839f033a0e9c0a183370cd210ac23487cf01520e7c1d3819b033a28ac0a183370cd2067c07e827b0ea617cc7784a2b8f9e02a40cd819d074e0e7c1988a2b02851f3e0d0819b07620e7c518871f1496290c021809f0f9e0282521ca310e3e290a524cb17009a297a03fc1a10336067403f8a49149a30340258b20949b02040428bb6949728c438f85f3033606742fd8cd50b0215fc90580411487376c51dc01d1add28d6311867e946337d4077ccd501dd28b6146915094570e9c1cf8045066117c614685f0944f00040194a1f887a1fb249bc1a517ed20861d681a10762067c67c4601800600ca19ac66103a103be0778269066a1cda27ac00b01d903be50f8269033a067c27a80ef003203b453484c1050a066c0cf80fd01fe0b1c27e924289eb287c13486010bf613d441089371b1228ac6d28269074e0eb415f81a1033e362c1478a27098a06f46cb49379b4a09a41d383ad057e066c0cf873701fa03fc49b82c709fa0e2c6d48a2d1b160a3c6f8826f1b2e20ac46a8c611b3e29141f8861d19bd28b66d4819b033a28b425584af098a152c6cb8143003618ac022803d039128b60cd819d10fe221c46a883318c209cc6cf831303e2187c0a08001038d20861348821051a0a446e98a2b97721cda410ca1f0342066c0cf882101fa03fc16384fd04de20c48b584ab098e06f471a48218336067c07e882101fd289e0cd819d165e2e4c08f811d22dd287e0cd819f195a287c1348891144e0cd69398334944f38b41348601075a06840ce83a70bf6067c72784f101de366c15f8d990522132c4188b2f14da21441e183c1009a0f8c6788d5881df18042fd84f1033a067c076801701dd22460cf81a103790cd619a819b033a0e9c1cf8891066601140a043358be60cd250fc2690e6d1d4e0cd819f0ea5287600e8d4280ff06840cd807f143a287c0288a430112296a50fc1a10336067451a8089146128760cd819d009e020c0268aea80ff2874026807e943b06840ce8a5d00a228ea4dfc6cf00e124de0cd819f1bd11d362f9819b033a17ec3a6857f00c301040a1403d807a2ee4030475385c603f203fc19b033a2c8c0408af680c301843a6803d0ea601fc494c6d500e11d4e01e8061037e1d362f983a70bf60e7c3a9406180c200f40cd819f0e6e24dc3a689250db224a407e4937803a376a494c625034617cc2fd8e5b124a15fc13d80a8924b197c03248918be60e9c2fd839f066615fc05447df8342066c23b80a08e9b)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x51c2fa85eb088a3a4203ac155069622642d1861501c6183c26886f3061617ac2c581a70346140403a815305760e642ec875d0eb2259c5088363023a1e840ab87170ff6280c92985bd02fd17660d381a30c2a038c30784d10de60c2c280807502a60aec1cc8155069621d444c85a3127217ac2c589d312c21d5c2db811f13b6055c3d087fb0dfe1c5c44689d1094e148c281415389a21b740a941599f8e155c7e4407589a21b7403a8153818e29ea03ac50102aa001443a88990b4624e40a3861501c6183c26886f306161b7418485eb0b16069c0d182bb0732063c2ec80750696054c001800502ae05642f080cb0265054e1a581528bb317ac00288751132168c49c8147034e068c30a80e30c1e1344379830b05760e640c7815506961b74184858b01ee01d42ec88dc82a720040a945d9834e068c30a80e30c1e1344379830b05760e6439c850102aa0d2c3d5800510ea22642d18939028e27f42f089d313a21d5c2ae855b0a46276c2ec8ec48bc3069c8de450182aa0d2c00288751132168c49c81470c2a038c30784d10de60c2c36e83090bd6162c0d381a30bc223c447d888d1002055c0ac80c701960aec1cc850113a604744b3818f1d6a01d6001800500e9140600180050242047c09980c301ee27442d884a70a4614020aac8990b4621d4184898d02aa248a49cc005034e24e20aac309131a21d449f834d1132168c4c5861501c6183c26886f306161b742c580050c26069c0d187551bae1dac2f0834f06f223ec15d83311002031c0aa8142924700140d38923130624e61a78a649247262c49f80050626239e090875d028e3f4a44cc30914cd225e65781e10592291243ac3090b56299a268c3090c1e184c26887818b5619fa378c185028113460d381a301c6134416045d9800a184c2a5842b0bee17ac3d184710d3203140c789d5122a2584247804b11cd16b60908fce89a3000c69743c7929e0eec4a5433f800600c2026c04b009a2612184c33f06aa038c00181a703460b048d483ab06122c9c111433f86aa038c30a860f034e068c379830b057613442a5833f0b5a08f219fc3550bea17ac0d1833f088a088a19fc33f0cea038c0d381a306aa185430786f306160aec26880c7078e17d42f584450bb11abe00180348bb3097412a825f032a1b742c5800314f627fc50989210f5e123c44b8a070bb20f6401a45d9934a248450980050c261a9c4f980a3010a1a3473c433f8cea16ac268854b0dba0d542fa85eb0346111421f80d504460e741208255067d13462ec84d10b56168c4a944d1834e068c1aa861501c6183c379830b0576031c36e83c70b16000c002823d02ca01dc076894f129600ac26889488bb3069c0d183550c2a038c30786f306160aec06386dd078e162c0018005029603b42ec8a0f13fe168c4f4823d00ee00ac4f184d18a560eec21a84d1111621d211ec60f0c26068c11e45d994f60f1e1aa85eb0b16183c30981a70346012406a8223073a09041d5873904aa098415e80c70dba19dc2d585a3087e0cfc1e38a0b141e24744cf834d0bd2123c3c0811b11f20cc471f8dd70d5e1a0c34587a314210f1e1aa8049235e068c06a8223073a090412a8261034e0eac15e86dd0c26183c33b85ab0b4610fc19f819501c61ce400180ed0c2a27f4063858b000a0f1c2f4897d13fe24844d28a13091e1ebc2ec89c5039a1bc40a1889701ee281a44bc5b1094e148c64e88988de318544fe81a50c26069c1988dd71b7517664d28921000a03e407a8a07013e050c4b484a701023b821e3c61513fa000c0028613034e046c090811f0662030c6eb80f512710cfe2fb85eb12a62564486894112aa29b42478e4d11f21f1471f86af0d061a344a6847b00fa02ca071c60f0c26068c2d380e30092297c1aa823d8cee098411140e38b4229a42d485a70c26001443c80030c1e069c0d180e30cfe19dc36e84ed0de2225c1aa826107360bb4183830905fe088c03b823d12a62564491895714da14d41e38e4c847b1b742fb85eb0b1618540028613034e065449985d913d2283c50b87ad0a6a0cfc19883330236050c3aa823d0ed50cfe4e2897d141e06542c581a5000a184c0d18d53028e276449c8de11b760cfc1af815703be46822ecc6dd0bd6162c30981a7069a1e0447b88fb23a620040ab811b0662354c49c89c3141a176437f87030f42284249cc11b034a04846dd89c1039e25ba499c003000a069c4998939069a1e0447d880102ae046c09083310265038e0d181a70582038c06385a10b52169c309800510f2000c307867f0cee0d548d4826107360bb4185822300ee2a0c5478a7d126624e422a880111f612243aa875d066604ca547c1a7141a285c22a880111f612243aa875d0666275a53ec1950bee17ac2c58615000a184c0d387ad0a6a29f44f48a0f151e1d543b587730662046c0a1823d847a2a244f94a8f834e0ccc4ec833f244529f653e8454950717dc2f5858b0c2a001430981a712a625644a5892312ae1eac0cb853514da2a0c47b877f0682251c19883330236050c3b5823d129a2a26049869908f508f62d9847d04792a0e29a8e1894db069c3aa875d0666251a534c615034e068c8e889b50581299e309860f0cfd297e309860f0b4e19fa39cc1a703460e941d582ba82ab069c39c81551306046c1bb926491df000c4774a5d85fa) (ReplayFast.packedGroup 6 0x126c32540c985ce063a03ac60f0c2601d42d380c902aa19fa064c0750b42032430a8613034e068c3b9814f02ae0a4c090855d200a38ec4e9412180ea16844da84db0c26001443c81210192069c0d190171eca0a44817429380ea16840a789b509b618543098773024203240d381a320363dac148903a841b276c349899282af01d42d0814f136a136c00285a9028e048406481a703463e847d582911ea50556309800500ea21e42d485a70b4204842fb85eb0b161854001860f034e0d441068677047a1d543b5804900ee0de4198811b028605545448157129a25644a5840b0b660d1c447415782aa01d42d381210b160d140ab87ff100221dc47d848913d227cc205847d0865055603a85a90b4204842c58a0f12a60d1c573414f8c26001403a88790b5216840648615034e068c0a38773029e274c0aa9005063e3e7a03ac61500ea183c37d81210192000c30981a70346401480882910a023d82110cdcd203e40d42658f6682ab069c0d1901b1c763eba0a7c615000a184c0d181470ee6378208fc01d1e2d038e14b8e7e819301d42fb85eb0006183c0028613034e048422b88790b4e16a42d080c9018e13b427284db01d6038c1479087210a422433b867f04c2047c2ac85571f86424c0a381170f6d047e309860f0cfe19dc1308293051e02d40d38953141e279c3708431141a3a940a78311044225e48ce81df02a9038e06390a9213a42cc07190c90aae279c218856481c7184c307867f0cee098430a87730ed60d441bc811e8193115c2d085a90b4e184c00288790982048405a80750bee17ac30a860f0cee19fc13080c9051a0a3c5e08f7b0dea13a426c8f791efa13fc11e80490aca15642ab8f551f0e051c3db830f0e8e038c0f18f7e8acb254c53d8a0e89ff001430983510442354c0a38e7d1f0e3d54218865d16590326309860f08ae169c090867f0b42001443c84c10c2a069c7bb9087052e423c26c90891006424c3b983510c26115c2d08615034e001443c908702420a5c84784d92112130403a880321261dcc3b583790c1e1bd42d3867f0cee09842d480b506720c3c18887470192422c0f1893c88af04840d3845709fe2f0484782971eed13fe03a84fe88af01d4001860f0c261402090c0750006183c309812108ae1406079816502ce16ac11e867e88af01d409086150c1e140437d84568a0301d409089b30bee17d430a80030c1e069c28084bd11ae1f342b282c3135616b42658f551f0e0c7c7bb45ad834e154e84290a1063e3f12280c075024226cc3ce84d19bca425c2648f78824301d430786130b4e16a42d0894309a2048433f44d1936e250c4de8615000a184c4d5877311cd115e30a8457216627f428084bd0b521342280c1a7211e01d42fb85f50f9a159416190c91f9e0c7c4d544d180ea250c30780050c26168433f89b7024226ac0a385ac88af01d430a860f000a184c22b88790b4e16a42d090a90cfe250c4db855702421dcc864445780ea26cc3ce8349977e427218ccf59051a3f6218acf99051a4352090c6150c26069c1a8820d0ed60de409040cf8346097406743098346033e1a882228193162c3078613052e0324067892f0b4e168433f8933009208f2090c33102360482106c005034e29920bfc47d0816115a0aac35d1199054e0d28255046d048603a89af137a0d342c58755064e1924244898111f608f4400804902ad047e08b833881c725f42f4893c80eb21d444c861309a201d46eb81a7069e185407180030346183c379830b1a5e0aea03ac8990b4621d40718003034e01d40a9820d023e1d744a98121063e05346978f76824322642d180e302a6083408f875d13f221d44a980051272051c30a89fd09a21b747e484470bd2131c7e2411f841a21d444c85a302aa24e403a815302fe048400281470c2a27f4071860f09a21bcc4e989470096245408f843f02b1047e4e98003000a184c2ae855b029a047c0618c41072e024c38b8719085604040888f92841b21d444c85a302aa24e403a8005028e18544fe80031fa60c542c5815502a60d2c26886dd0efa23f400288751132168c49c814700ea3f4c3d58285034e068c05a8e1b2126405418c820d112d0486002814712b628444ed81210eba3f4a0bfc15310ea22642d1893902fe1d643ab89d282ff05540a9834b0f5601d400288751132168c49c81470c2a27f4071860f09a21bcc18586dd0612162c001877d11e223f447f8fd302fe0c564e989470096053408f89150186001430990b71f0e15640be842b215905fe30a860f0de6069430981a703460d9405a8e1b2126405485b820d02fe32bc4a981e10cf2012c4bc891d0c8a45c20bfc3650c2a183c2da81210f16253c16684a71075054e00288751132168c49c814712b22764507812102a628643af8fd282a7038c4ff88990b46283c00288751272051c30a89fd13b225640908fc9094e281c30784d10de60c2c2f581a703461c5c57287a1072e0e6418a80fc80eb001443a88990b4624e40a381550c2a27f4071860f09a21bcc2f5858b00ea25644ff89d9141e0d2409081571f92054c3fd8553094e1d7c9298a0714321c5c3d0839706ba05fc4b4407590ea22642d1893901c6140403a89cf13f204843ae81528a0321d444c85a3127217d42f5894712a61d742228eb486c7485485b4153800a21d444c85a31272)) (q (ReplayFast.packedGroup 6 0x12940cb8195042624143138e11099202fa0b2c02d105e37e20b1c195032615642968b1c817f2eec069402d80a600b49188d8f098e296c3f08857106d00b6533840509fa00b46c784c71776296a016c51f1c2e146c6e48053032e044400580fd017e382401681d91042376427681e301e22adc15682cd1be500b6029811101fa002c28d850b02c6061401680330c5e098c04587c725360822016c00b032e06540cc83f7005a0cec50d890b02ca16ac9308d4f144610c46ff416380a6044407e800b0a36142c0cb8195033205f41fb802d0676286c0b3816502be058c3e3839d05ca08220bec00b022200cc13183dd0a36142c24b817d05ea0cec03a91e8817f002c08883fd223a00cc01b809302fa081410382f5030e02fa533c4051b92014c70884c514d213f4285851f0956319443e83e30fba451c52d8d8f0222002c07e8033006e299c0ee8205223a06c4049817d050a49d417a4a6980a6065c91891171b1e38245c681dd03c607646ec4405880a363c52d87e10fba215c43e8a6916923842534c4051b1e131c00681a30c522cd46ec801d1ada444c9308d4f1b5a37fa202c1a3001a001c029840524620444285851f01fa299c15c831d01d604b402e4a679c2e38241dc84a5032e0654708874b098a1cbc56c8a9b14cb16a42784a5f855a32ca52dc4c7246508be1178c5091870aa44614a598b8a161250bc49d0cf5283e36a919085a7156c2ae90a283db0b4c0f64a0d8cb62faa469c17309fa0412449c5130efb12fc3b4c4bb07c236842e385a111251a7e30883e10e56174c1bc869f0ed113363be88d3099922ee1a788ba9407171c248833a93fb15143a743ff8c3a003c88b91310536447429b85a70b9a0ffc19d49f5898a319c14783c11a06215c41988b104de1c1437447d986e607240e383010fb127be334865293cf146c23383da93cb0a44718924881af0a5c255887d0fba451c06b83bd020e077440649cf889620724e1c399074a08d21f8d105227a0fc44dbc5cd027526d636686270df51fae71992990b8e110400a8a1f0c46084c3f5853f23be0cea4d9c72f25490af617f82eb07320af213bc27504ee47da4d7c3dd07c20fbc37043d3886234f209dc01907a60f5424884e480b70f1408881bd0276127402d80c509ca146c4d7498d996a16ac52c8d1700be26324d7c0190222292c019818d017a13924c6c35702dd1d9e2b387670676127c35142e598a20b941c080fc92cf044407880ed194a259a4c5c111001612f425d80f101da14441ab85a5057a0c1c4104983967a03c24b3c3570579231646283c292c319748644959874a0eac15e49578016044407680f102ba04b415e82ff01f9254e2188d56928f147c1748101071a1c9a4a1c0ad0dd124f694680ec8d0b183434284be92730f846d0873680e301c411149338f221994352492f98f605b222cc47f08b124b62e180890d261f22491c32b0eea0dfc141491d87320e9411d48fd8b8e11ea478c3830f410f3e1e7860d0979109621184250c1600041eb48e787e620bc00788dd8a362412466ca5b0ef51d86234842b0846296c21f84390ce20f841ee8761076f14e419d4395876e1c4a1c8d29107220e5444fcc77194d1f563ea87c524ee226c1c8810c904b1b2c27084ba869b0d3441241c1832a167c0e084888c8f09943238c249133190c67e48978e8a0cea447c1930906020c2e08770833b18840ce86f290f3351490148758b4e213e24c833a90771524188874e88b316e422c482d832e14d444f47ff8a1e26b40bd47fb844e3c523e6c2df12591e760e481c704fa2b043ec47598da612da3a3c6b524b9134e269833a8e53367428a8467097221e444947198c3247d2388c54509260cea2ecc99913e21a2c4fa430f800600c42508036860b01d4001830f060a0c442ec85ef104204022ecc311060a04043888311060a1762388c311060a14ec08046e18a360cea324c5cf0ed506ae4b581ab12fd176603a85d90675178608085d98ba203f2208c1a5034e0c0420845bd84ca01d40d281a30a7a0c3419d86bb041116ce0d281a7236916b63d782511085036e0d381a301b60aea280c10501fe0dcc93e44db8a360f82206c7290d450d162d68345105e427a1a2c40d0b5a140485a84db07c60d14452911b07820efc26384311f0a3acc1f092290b8e17543888fd0881b16b426d80751b4210322d6c4db00ea162e29c851b0acb0fdc19d450180ea18540ab850115fa0cea280c5151b4113fe27283d489b70f7405a801d1e26115e03a83df0a162132208c37f05d50d1e12b8234868b0d1432d90c307be142c26d4345868a196c8618075068e171c249840d87f60cea1a3c0750c1e184c1f0882d0b8a14e419d86b70ced0d162088345216a196c861865d219601d422b84db068e279c20689ef092611cc19d434789b601d430a861309320d1c19d44db80ea0f7c1ee85cd08fb118419d44578c2a000c3078c6b13f2349484f84c5218e1bcc29d884e8823196c861865d219602d403a840f0822115c23e833b0a1622a426cc01d1e2511f623089e509320f7222bc6150c260d1e3cb876a868b19748fd90ca85cf06940d380ff24fe0412149c6150976171425e41578c2a143c1f085c7097d05560d181a500ea000c0028029061a0454104833b04ba124403c414f8c2a183c0d381a30de60b02090c60f0932) (q (ReplayFast.packedGroup 6 0x375c2e48a030e2e1ecc1ed412f8a46179a01ec0b704aa24cc12f825d04320e7436486210de61bfc330867714760d5418586dd042e04bc0b98617099e38f403a80c70662113c08d8491093214bc38d803d01fa036c400452f82e6001404f8a05133a27744f6891b12ee1a3431980811e8504be10b86210cc219dc05b8219073a28ec1aa86c90c421bcc18586610dba185c2678e3d00ea031c198844f02364a0424c87970bd214bc38b8965025e2542297c11b0dba242c29781370ef11e5e03a8a0712d200f429742178d92188437987430cc213f43cb82170c2e01d449c4217947602dc1aa86c90c421bcc1858217065e0aec0639281023609543a186610dfe19dc36e890b0a5e15ac09b8a030c2e1de4400c8010bd227cc50c892d134920064ad8941125a25323bcc9690bd224ea2cbc5970ef1179e3d585970bcd1e5e05b839d0c4219843a4ce3d24cd17d62fa85fd089d1ce618586c9067222ec1bc890b0e561d442fa92708d83098436245e79096179c3bc45e38bd6168c72945698706009a298c8970d8914be33086c90eda242c2d185cb027a16020fac5a30b8a0cea05bc1c30cc2188433c849b0d921bcc51d852f1216168c05b87450c860cec0fa85cb0b8a0412266c5dd015e0aea05bc1c30a5e242c2d18a3b0cc21b243b6834f016e1294310867909361bcc18585310c2e133c0d38569099914be0e186610c4219e424d86c90de628ec29785a30b920cec29d87430c2e177e0d381a50e9114be0e186610c4219e424d830b0d9236541a7837906721b0435c852f1ca61d0c22a40b783861984310867909361b243798a3b0616185c03a80b7121636541bc834f06721b0435c852f06761d0c729452f8bda1e5a05bc6210d92198430b8075034a069c05b84fd0a62070c33c849b0de628ec185852f0eda0d3c2678569066246641bb81048ad315d409b833b0a9203b2266c49b0662133455083750fad14be27e86c90cc218840e1867909361bcc2e48569067513362d185c7238d09d62dc847f0f56070205bc1c30cc2188433c849b0d921bcc51d830b016e13342d18275067617243b6834f099f198431086c9099d09d633086210d921bcc51d86dd0eaa14842a4853b0a5e0d5c30b89f704ea24c406589508a5f28ec36486210de6198405b830b099f4a7c40644cd8616198431086c9121636541bc834f06721ce430b40b783861984310867909361b243798a3b06160adc2668521016e242c6ca837906721b043cb8455867601d430b40b7899a148451d82b7018e070c33086210cf2126c36486f30b460cec2e280b713ee185a05bc49b0a42168c19d85730b8a172c2ba8a030bc6177c36486dd0eaa14ac29789890ef223dc47c88fb11161f1440084cf0772113c0248455153e27ac05b8ab9155e2b445148083049602c254fc9510c2d26261858ceb140e46b444c44cd94760adc0638989018e070c33086210cf2126c36486f30dba1d5454f85a3067614ec2664aa18d8a0e741984a9f94760adc06386610c4219e436486f306161b743aa890b1b2a0de419c86b90f4a1c5c266498983861984310867909361b243798a3b061617b44c4890b0f361e5c36083389313198431086c90dba1d542e284cd8c2e09d64fb8a0713120d2c2cb84cc83eb198436481f50aea17243b68275069e46620fac30b0c4217b44858d9506fe1e4c13a88bb25260bac36081f50c9d287e2e3856708b60cea3c3c01909be1b6446b469f834e0b8c36985f30d3e185a06fc27d01be31e2153c00b24050a8615082a7067119ae21e862323ca287a1d4c623087a1e1c33583a8953b010c3bd4a9b90a245ac5a44a998ab6452c63743a9a47e0ea424984e480b300fc02c4167802e059a54bc01100260aea09dc46708b60064272813b07da0f5a513c111144d1376000862709b91e3e383878e95270ddc0814a9183b608222cec423084e01142c145958b2a16742cb859916b516762ca8b570b3e33fa2cac5950b3616745b547978f261e5c3a883ab0d8924b61b6892c951f15242a2803691370994104443588fe1ea42df8434862315241888750886b1654295889b10ee10d2268d00b20221314803434989a20d24859478f86d61e3a544c5bb0f520dac3838e3923dd2a0e3d485bb0e0e47ba037c35700dd239e36c82df11cd29f629c853b056529b62e7890a94d3126c19d4a67852e370c0f18b8711a1296e21b833a94771b2431086fa94474a1c15487d916a90fa62a083e9252609fa4dbc5c70b96029a497c6f319461bda485c6c90cc21daa098c42302620f821c4c38919b123be22d914891cf09fc1c4c389106f0d3c58a855f106d0b5e15282d689af143c26b833a815b02b46e14837994a0ce2406c8eb05751fc6170921081b303640a58cf7028d1e76286851d06751c9e30687270dde09fa317c45f084d14b61ef802f03b111f626084b8880b0f5417ac60d0975084e43c8c8b06a605c20bec65d1475059e66282df05521e720b2c4fd2461058e1ab892f0fe102fe239847c80a720bc4db83dc805b02fc0168053020100b605f802d1bf213f428d8053001e0fcc1ff80fd101a06f41318165000e059c0458db5185e063c0b181db073637fc104803f070e1274947416782ca06f44068263030a34ec17a8dd082cb183c47788e6817f04440b2851b005a37e46e8802d1bf20fcc00784fd1b1e) (ReplayFast.packedGroup 6 0xdde0d381a3250901361bb804d13090f1e30786130ced0e4e0d281a706fa49f21c8c37d0b6502160d2838101090e0e12e867a809b0ddc026893e86ef0e0c025837687072434027894a86ef245c026c04d00a224421b3c003061a00ca187c30106060c3a195c5fd0e9e0caa0a7c1a50c26125c0a786a684af095c353834d892219ea0bfc17f0b1e441a196c465000a184c05184a30d4d0cae35d860f080e192a042c257046d020e041895d010a243a041c0890106244a190c305034a068c322889a8637000c251849f006901a66d08068850f183c3098286829f096411a406980d2041208cc119029d0c460d28005046e08e412c80a08617000c0d281a322f501a6712806906fe01d40d281a705d603fc3c982508433086419d42bb834e0aec05a42f9800a02f404f42bb98563c1213bc143066109d64ed870113ad0956190884284a3045419d4219822a03fa034c0690209065625186a280d301a430a861301fe0c0c0658775032a03fa10bca091402129c508419587be151c09ac0750269032e0d281a7019505a60d281a70a0104f60d2845d08be08e2087c54901fd01a68eb861500ea184c3b580ff0a9201a450183e082171764081c31b0d261a3450a40b78fa63c12034c60f0c26475c18286150eda1cac1b980690cfd01de0d381a3166101c6232833a80d30d44422823c804f1b2451d86210cc21bcc18580b706aa009c130833902060cac1bc890b00d2171c24a8617034a01d4384833a80d3009c51d80b704c21b2431086f306160d5419c810311760ddc085807709460cac26683791216198406d86750dba185c26787d700e201d40638c39009201a429887410b2a17140878949129e25044a6895b128a25441e3847f0a561a4c544410f832a29ec4ff89e313e627a421a8a18821728ec05b83550d921884379830b004e098419c810306f2198406d86430fae3092081c6610c421b243b6812f0f2a1e6408187450d7e1152081c6c50bfa1d4206dc38306ea1db203bc6c90c421bcc51d830b016e0d54013867500e60014001823d00ee036c07e40738c421b248d140278d92188433080270c2d01b62e58377027a063a01ec5cf1ca1009e33086210cee1b24379803d0e8a1d0408181c1147602dc039810f0c5a0d5418586dd000a06940b484cf0c9e031c24c833b0b5e04bc013859300da028c076810b13e6284c49089c5134a021409bc1cd0d1a3c02036c1a300da0352097c7730b921db2085c755026e23e471f810b1232327c4f8410b8eaa04dc47c8e3f11ee49dc085812f04a2085a097c955140a247c4fd8195090604ba085c355196a036c3db8241042e24d450282f90215085e24086b2826f39342cb834d13f204dc4a740738e8a18b433086210cee0d5418586c90dba181c30b84cf235e031c024806d088a01cc3cd876d004e086453d8941121a253410b8954843327cc5098921134a085e042836682071b2403a8e41020507062488a030e6e242a087c6c90c421bcc01e87450cc2043c30b81698cc2188433b80750c9e126440c8a6d0675043e01e862d0d92188433086dd0eaa185c4b9897712fa25d44bd84810b7204bc2cb839311f238fc35941038cc21b242f140ed84ee47dc065c37305d5009e1ba8026807b19843108677147602dc1aa86c90de60c2c36e8755007a1d441888b47101e17f42f68521042e15a410c841b01da11045d78cb50a46032c8d782750d0646cc3d2837f0205032e65a832d02d2065c12a81c10576043c2dc847f0bce032c543410f96c6043c68940cb832e16e42f38b7718e21664065808507210aee5b68d29021f043c3f7848883832a145b48d211a36342c24687ab0381095617c92a9091505a612a848d02d22a5456b8adb15aa2b3c3d781c18b7207020b4c48d033205a45718add05762b4a0b4c48d02d10cb665a844f04aa2b145658ac715922b0c0cc832c8a47097c06283390086123e1c280a6889f0ecc0cb8cb5089e123c1c282eb0201123e2478ce514ea33846748c4317621ebc2cf8522891f1664065848f14f233cc6718c45176a1eac291c36d111d123e3d7848f14c229cc523848106da022453b81970b721dc2247c25105f22e24247889e889f28e45a88b4b169e2d4c1968b4c88371b24310866111d50cb624782bb8b7204ba13ac41b04ea29445f48be517ce2f8c2cf82ba84eb09d4196848d0f560d340e088f91c7e17945fc85b917dd09d652a8a5304ea295a20dcb09160e28cc5858b0d162216e423f81990bcd0cb65fa8bfb17e2300c2cc82bb8b721a7212aca29143628945108275145d0866310803d101e28ec36486f306220c2c3a886610cee08643b9841b11d603b651d80b706aa1b2431086f3061613342fa821f152e01cc07682ba8433085c36486210de628ec185803d0ea217b45a383790f4a177c0b042178d92188437980b7007a203c188821704ba097c01c42178d9228ec31086f3061602dc330803d168e1db41888355067222ec5494137826e32d201ec6610c4219dc51d80b706aa1b243798743042e00f410c844500e1086651d86c90c421bcc18580b70cc219dc3a18217007a0d5419c87950eda0cb4485856f0b8a1ce210bc439087e0cec2b98793121500f605b839d0d92188437987430cc219dc01e844708860cec3c9876d121615d43a4403d8d92188437987430cc219dc01e87730eda)))) (q (q (ReplayFast.packedGroup 6 0x1e6406241218d4a1254355411d822601ea062c04d0106183c30986b7069a1a8a058c07906ea1aaa03dc07b00d701a40018734809b047405883ab073601341818301074601a41c5808300ea183c309812100d619ec36286510ea64472035c1a5046e11fc0348075000600140d38137014e03146d7882100d6206413b8078826f01d40018753006d0486058804d06060c0419f411d81620c3c02640b180d20134390808300ea06940d380b1073a0bac28e80f90a1a0cec001860f0c261b0c03b867b093200ca058c04d0c2a184c058833906e61db2067c5c3030502c60d2804d034e0e6417580690a3a01d4286833b0a2e03e430a86130ed61db419385810162127424c86008163069402681a705d601a428e80750a1a0cec07c80050c26109c3a984970c0101ee23f80fc809b01d4034804d00f61734041847f024a183c30984950cf50206088817080f711fc034804d0b9a01d42488124809b020c23f806900ea183c0d280050c26013411c831101420dd403c812500ef128c50b404d810611fc00281a70346029c026811b010201dc067897f12ba26644c8891303260da42e084830496060440492530f8a02c4025894101fa01ec4c7834305de210c6c08d73051e35a2067c081009a2ebc23f80830eaa033c1898005014e05440a940cf800a029c0a9813702360504067807b01f9033e4d589b112be033c4c0407b86ae0dda03bc06900ea01dc03c807a819f170419e883c80ef11fc026808102360c9c03b82ed060a0474067812082a33c4400280a705762bd48a2411d800a11fc053808103463bac03b830501020134002847f014e020c09b897f12ba26644c8811d134606ac1a185c10f5a0c343588926826f1f4c15d412188fe020c4c789b112be26a44c089bb03260da42e082430f5a3eec9298843069626f203bc081009a046c002847f014e020c0d280770f6e098c133812102a23c440a9828f137226c44d4813712d9054e0d18eea82a325fc4ae89991322263c4b589a103260da42e082ef068616b492981808243069c0d18eed057606ac4c7411d810625fc1208249049a1edc4b589a1040e30e2040c47f010201a403a812f00f5013623f806900ea013403c811d010201ee03d83dc823b001423f80a7034e3c14026800508fe029c03a8f0f024205444ae899104d6263c76e811d128203f41ab89ea82a311fc03484fd000a184c0d381a31e223bac76e828f02a21a4457a8963136215dc213812305820ea4785842d1e0e13142544151816a068c7758299114a073434b41218346264c4e686911e22451477540cf86ee03f203dc53909420cea03cc0690c2a184c2e28cc6809b11fc04180690c1e184c067812f0cf60014053800300f201ec02a8081009a39ba03cc075000600140d38353160a0cc40b7839b00f201dc251833b0a6e2162067c12f019e11fc0348075024a069c0d1849d0932126c085837908aa0cc409086af074a0e8c54840cf819e0f72092c33b0a7a03f2067c08308fe033c1d28353024a0542067c0690a7211fc0418075034e0cc41cd839d00ee033c0a9816d078a21d40ab84f082db11fc041815101ba03f20a9c005010601d400180f301e205bc0a9802b00f1054e1f1800508fe029c03484fd0c2a01ac40c844b010212f424440cf8a72001405384fd00ea184c0b68151085a126440c9269067623d41498153019e02020a9cee315ea3cdc3de8f3a82a30014053800300f6208c040804d1cf1033e01580fc8107020c06780c100d201d40978500819f01a400180cf0a7a14e401940d5860203f2038c0a108f201c2067c08300ea000c002812f0676033c24d8b41093e1adc35f80d506ce315a06ac0cf0006020c0028075025e0cec24d81a503462d0435b86bf0412315a067c12f0106183c30984450ced020e23f80750c2a06940028613010619d409780cf02a6035419d828701421a9c06d815082a703540a9412580d214e4092412f80d2185430985c50c91033e06a823d010604940018153006a068c041867500d2185430781a50c260c34067825d025e1db41118209073211543254153810601d430a861304be12741848152847b020c06a812500ea18540018613006600dc24e80cf02a704bc19d412580d201d430a861309322064324833a81ab020c33a80690c1e14ec29e85390c96000c0d1830b00660e8c06a4083834611fc03480750c2a001430983c704c208f4184812507320e8c09787730eda054c04184a300aa0cec053853d0d32162407e41538d36054a041c6130c2a1db43b9812f00d201d40028083084e0a1c34c833b0a121e92041c47f000a027c0a0806900ea000c0d281a70346160428b82eb0f4a1adc35a833b152214f45eb40818106258c48c8081133112267a58f2d18ce3cea23fc06900ea000c30786130ba211fc244848b00aa133424e8676891711fc03485d100ea133c291848b00d1148e03a80690ba211fc24b8500899b0cec29e84cc8a03142c19d44cf81820cea266c0c504c62082244c47f012601a4244848b8a720f72244c47f00d2174403a80bd067511fe03480f708fe1802240c06900ea183c3098027038619e429b8a6888ff01a42e880750a724a7419d44558e2e1e92227c46307b901a66d0807500d21106587833a886b151c1ef441b844e02d2203c1a5034e48aa034c0690c2a184c2e585d70ed5) (q (ReplayFast.packedGroup 6 0x219428680e289a7183426084c5103e3ae21afc6230c420f940b8835f1d7a134c46f8eb889a73adc75d8a9b1d763adc26288cf1b860a1414b8e7f094a0c3a1afc62107ca0d7c0f184d507ca0d7c0f184d311be188c2a08545098a2a6c29588cf0016188c31081e71b85150629585410a8b119474d4541898a2a6c39788cf0dd20a5c2328e7a8a571194751435f89a6237c311862107ca0d7c2958ec10a82388c74245419d821314286c00b02221434142886507c614ba295c52b0a8114be2978e568a83188c7534531803a39ca295ca9b0a47183440a88b511b606c43e1827689ab119475044d391be188c31083e5186e313476584d509a614ac2328e9d0a4614be1ee860f2432289c0478bd88a573b2c2328e571d3a148e74184f58996299a269cecb0e5e18b41f188830c7a22d445b8851102e0f0426981b1005e1b9460344d583c6119474e44d383620ef41428e830016143224cc11109e910ce2b6856109a62e3a207c2e309dd0f9630c8eac871f34c469a8c6082e3188c753817106bf18847584341850a0c3e00581e48423002c24c41e7850a07962678c6b09e216a436f417182721864756828f02e207740f181e51c4e20ac41488d50c6a313c26084c50422237c0f342118c1a3a7425d848b09fa318475141e58c323ab409c817103ba0a3c31082c703b2079431a84c504210796163887d0c323ab409c817103c607740ec88df1d3a07945a4417182720a3c30c8ead0c1a06c440988b1068213046e1830f0d0a1294258851702e10d0646f861902720a3c522860d0c1601943108269061e13141c78210861f1864756813906be0f9414781b1102644dc8a08313116220548b58851102e0f0c6e186e90dd60d04318875b0b361dfc47c8877086637b420784ad1d963b341878ec6871f132c2628e830016259a1afc28f036220544288811115a291416386210c32183443285f9098208441af84fd097607641c792591d950d7e14781b1102a21442fc88df0c3218841478a4503622044108860d0f6a251c7654211858e237c74e82cd09de3b2a0f3ce8303ae13540cf41e582720a3c30c8ead10b6214440b8833036206cc0f291411c4e078c0f3833d06be08448e788c91a96351c8ee41398c1a182c0328e94806f0444513803704c6022c104839b060e04e4075451d801a4a6a286c0f101d631ac5324509844a2dd2277cc1b071a387226ac1110119133e005923c811b000401b8031011a096441144cd8cba3aa20b8d10b1d95051e156817080df00041978d2318a615f40378146895301142bb428195361822055c0010c1e183415480f1050202ac07544a1809a195224cc60f2405122e28986848913130491e44819c3e2eb223fc0090e65119616f829488ab131c2ac917c8487183c306817505c6090a12fc25f04fd10462928a8287e3188437d867f0982460a1f7c1f703ad0bde39782f6852b157c306829514390926029824884871e442c3865504861c9214fc2d706720a7c16a8b5487933674214843f06750f1e237833a87030c4c1c043c588da0cea06bc82f09fa035a1d6c01d20b50e8600e8f2081af132406b439f87de333a1c3c2cd0be10e06306860b174e12b21bcc5cd0df211ea1bbc51f105d0da600e903e81df0b3407740e781ce00c21a6c56b14e10d2e46388d0868f15646d343439aea426a19fc625200d0cae5c88ccc861f1834305830e864f0b340f180ee864b10b4596431b803a3caa187c7910ed90c262b0833a85df1304013834885270134364816085071bd437d8541252509de39787bb18c109ae28f8bcb14960444133c5d50191097e41b828284bb00747834257813249aa126c3a3074a2264321832484971d7441f877e8493003c41783f30df22372121c6ef09a90906315898c832f065c3ea423d9ee6009a103c6690ec106ae26489e4832b19745e440d58cc203520c9c00d07410606310892e80a70fcc029417189de26d20b6c5450791033e1b880ce82cf18741f841578cc61c7a0a9c623073d05460218604829f171c6c64137801a2cd2097c6d1112504962d18a02805b00b470241218d921bd206ac6c91ca502c6225821f0161031662c81d681630eb431583870cfa19fc32f864681070b7c080407b82ce183446140798dae248c778406ba4c2001c019803f251d01a61c0837b01f90136026806900d61714536406b809a020c240404d80d6013423f807b00f21e4420880fc80f311fc035807b01aa0134034847f00d601e403d812f016214ec07e8b9d019502c603a80050c260cec0388121034a02c2038c465032a01c203dc07900d6013423f806900ea069400286130a7a01ec0148071025e16f435280b186ea0d1a03dc06b009a020c23f806900ea173c3cc879100f60cea03cc069024a01e429c853d08fe01ac02680b101fa06940d1830114fa082203cc07900ea031419d412588fe01e4035804d010601a403a87990f2216cc03d81248163098c300407b8c1e184c03d86bd04ad01ee2d98bff034a068c195820880d704bc034806b0a7201d4041860f0c260cec24c8b7e80d7013403d86b9016201ac026847f00d201d43098125023b17342e786a2816301ec1ce811d009901ee026806900ea01ec29e80b1073204bc19d811d800600d418d80bd029d02c6034807b0a7a013403a8613023a0ce43cc8137067617340584137809a) (ReplayFast.packedGroup 6 0x7d6169804d06c5053e0268075000a184c215814f0b062cfc4d6414f8c260014215842700ea000c2b6814f06761ecc4c3414f8c260014215856d0b0d04f60268075000a184c2098441027a08940fa82bb029e109c35386ab0936172419d85870b05053e09e81f505761104209804d00ea00142e3814f0b06161c21441f58826184c1f341eb800a26da09ec13d000a104c30981eb084e07d4220813d00ea01342e285070b0507ae02681a7058607ac220813d00ea17142c18993089e104a09ec04d034e0b0c0f589930882104c03a861507c2171c09e858315f60cea0f5c1eb07c207ac02684410b8e185403a87690b0507ae22084130aee013403a86150006183c0d385c50b0612c446b854103d6053c3a983bb089f04f422741eb809a110420980750b8a160c0f5844f8a0e0cea1ddc99713360eec4ca4441882615dc02681a70586110422744618a9203f2227c613000a10ac02680750c2a06941f3887308ce0f7c15d82390e22267c4c98cd10ebe1e7c4d34441882600143098d9d0aee01340d382c300ea06941f3877b0f3a1102209c577009a069c16186150b1616642098a370c2a12f429b804d00ea0694722884d017e110683882bb0472269c4cf875f1325104e2c585990b2e15dc0d38075034a162422087530826113c230859a8827069c2bb85970b12162c2cc807508821d4c4ef804d0586274c25f84510b2a000c30789050676150429b89f90776104a220c4bf00ea368422044bf8b1616642cb8577034e18540d285cd097e162423a84730b370aec11c899e8b33013403a85c70b09162e03a83dd0b160f822cbc1a7210d16560d3865d210d16262ab855d1fad161e30a84e70a0e160606480fe8aef01340d39092836b06940da437586ea08da287c4c51285135e3918cc90e55128e3318a3488bb003c14d8dd107e620bc307845b01f201aa1e2c667084611741e243a7892a127c1d3448b863e09c21e3c45f078d0bd628a801909be0bd41eb4227a086089c78544698946028a21fc6d90ef910a63338427085211741844439809a283a202c01909be1012212c5a30b4e12e220fc4df09710fe625f84b90d962a321e7c3f90a1e1414126845b07b2135c18483ce87f345242878505049a135c184842487cb005439940f3966603ca16ec4010675094e0269184849b10ec52d423583c60e1a111c04503ea198c0228891084d07d6331843f087207d447a42078c321afc73041f78b8a173421141d5808618ba0e3c4430802003c3f641b58d960582010d203008200820cec3e3136505b602686232345037e0c280fd0082322c0a0827d01be0d5c64b403384fa069c00581112432485c0ea808b006504c66d083e507bd01fe1f985dc80a311a41f0850b0a360f743ed8051093e0cec27e877b008a00141f1876f03ee081c245866707f210fc21181310a9616940ab8d2f00fe3de4257887f11021fcc0b6909f213214ac84e416d82c21b342a98fc522ea3a9a03fc48b08d20f84285851b07ba1f6c028849f0676199c21f84230b4a04c4697854b0d722a743b7805509fa1dec022800507c607dc10381b902da0674111807f1f0505b627e83e303721ae425289250c4a04dc33f823502da071c14281b50062041c1268253072a3e0a129cba31eaa3ddc138831f1f0d09362638b80838f18940e386f7005e0b72111c49f0c421bdc33f824d0445067623483e10a16146c1ee87db00a2127c19d8667087e04c435c83f90ede2d1c129819d0302088a129c48b08d20f84285851b07ba1f6c028849f0676199c21f84230b4a04c469786b90ede081c54e82c1083e0e646518253046907de23481f707ba21cc29c86670846146c2a241f790c22a740fb8625026e3c2c2b4c01d20850d467a0801d20ed0b7636d806905ba1f5c62080fc83ef15a4430877b008a21cc2e282070b0616942d0857707720fe41a8848b153a1f6c6978581046207dc0eb818f0a19160670590af069242cc85a8f7d14ce410a20fc207091611a43338a9d0fb634bc02886b9044619fc3068465046a0e6c16e835b858a09fa1a8c2070ef6011443088730b8a160c23485770b42169420f848b0cce2a741a8867f0c1a0d6c6478ae50d5611944e1435b85860d6c69782c086a31dec10388730b8a11a40028667153a0d442c086170ce61f6c028435186aa0d441d2839919f609f416f82348b03081c43085770fb61b6a2bbc2070ef6011443088730b8a160c2d085f708d20f7429c841f007e001433386210cee19fc35c8223049a06022bac1d9005e03f2028c20708d2199c35386a300a223c211ac7a1046a1aaa2b4c8610ad10c262b683088ad3081c23486670ad2108c43985c50b3a16840ab90968ad311a421f83e10a1613522a2c43f08720cea2a0d1bb1f8914ae46a88ad1a59081e295860d08d20f744398539040e15cc2b385648a5711a41ee88730a72199c466852b084610fc26a452b88d20f7443985390cce15cc3b3450d845a2ba419c44d587ba0f8428d884e89a70074794448b80021dea1fcc4690cce186435a80510cee10e421f83dd07cb0fe419d40518cce0474439404f855a37aa025c04b147a013c5ab404b8096014453f435f8c7e308a09cc13901c705c41f2862106be038c75d86210c5a103a071c35f0c420f943168171081e188c310862d0c1a3adc269848b128e45b474c83e303c6))) (q (ReplayFast.packedGroup 6 0x185415d868b0d0e0244051858307be124c388833b19a214fc05e82168147024c03481eb0ba611bc0ac8a10812313f4014812300d2184c304916b095e0f9c0ac408981120244049c069009a01d430a861307ce21342828a368123022404280690c260f9c2cc815914150226042802900d2001430980a70d4e27c403882bb0142040a042c08501460f82042c09300d211dc03480910112021405180750676045403a804d0c2a33440808407075604c46c140a380d201d404880890a01024e034809101120014053809300ea0cec29c8456812701d410c408980d200140388475014d02160348089031a0c84034809100ea000c0424091800a1254234408980d201d400280a7109a14ec0874085951e0cea014c029010a38a40344029810a01a409e804d034e0b0c03a86150c26068c014839713b602244c98bd5065a1aac1b7833b08e2024c2908599122a274c0cc82450122270407d840713a228dc176830505fe37844eb8275014626aa048c04d034e0b0c014839713b6021430980890d5601a4238859913a616d44c98093122a09140cc807517aa0cb419d852106de1a943d48683027a06940d180b5059a0b240e6918f12de240c484832104ca474c65789d70e7a1cec316828b04120c1c4d54089809a069c161802900d202744e68091122a120c03e8003000a02241c98407072204cc182896f13ae093c6424089809a069c161802900d202744e6839713b60214341807d00ea270404480b306762b344e4850b13a21e3c43d8458816701340d382c300520e5c4ed836b00d202744e68091122a120c0cc85bf010a184c35187a90d0601f4002849f0936272421389cb081a274c2c7817f082214cc4e880f7125502260148071831a01a2014c04d034e0b0c03889db005223c42e782e6805301340d382c300e2276c00280030186021403480751326029c04f82f908e211e434c87370b3230ec4ea852113a6091c2db804d034e0b0c4e0899306da0214341806900fa04f400180050306201c4049277104e08a416481cd12de00a4086813280e300140348071014e021423b806880e3001402681a70586000c061806900fa069404480711382033c403927706f60b9c17580f9060a04cc4eb853514b901c6002804d034e0b0c00180c306e2170c3c180850d0601a403e80750c261c1c38180cf13a2275c405853b120e01c419d85c5029d0226002804d034e0b0c00180c306e2170c042868300d201f43e44085810a02241f040a1809a00143d18a3f091d02260428069009a01d430a80890142334439586a10ba6303c1c282f908c20cea050c04d034e0b0c04289d10112270405e89db0e0e02cc050806900ea03d41e381f481eb02142a48100817b174c3cf40b3809a0d741b58c0f13b5028602681a7058602244eb80a1125602144e889c10e0a0bcc2938069027a01d4082809d0126264c48a8199016607d412280a3078e26ac2a181188167068c80940a38f5a0a3c1448ec881430214168408980d2000c044809306fa03d405085b30061028602681a7058602144e88003000a022407a81330a5201a404e899306fa303c4ed836f0b76024c48a82450baa01f403a86150dfe334438889c9091a02cc3e8819711fe22343c58503094a153c2c189d28113021407f811500d201d44264085816a01340d382c3010a173c4ed806900fa001400185d10186033c40589070b9a028c4c9831106f627041b885c513a616bc09e82cd01121e2a042c06900ea142c19d80bd009a069c161818b0146264c034807500060014050808501ee20820c5c0750a16104a051c06900ea001411280a301f6029c3a9845681470894034804d034e0b0c051892b0a7a03dc03a8005014e0be42e6833a814701340d382c313820894034813d00ea041c07e85e1031639ac285833b014607542c282cd13a607d428b815883eb0d1485541d5809a069c16189db044a01a403a81a5014616144e98ddd041a1a2c4e6849513a9028e002861303aa117c24e80a2824704f40268fc9063e42da034c12300d201d40fa825104ce03fa128c5cd0a0107d609188b900d1048e091913f0169048e09e8069009a069c16180b50776048c2cc81f513a60c7c113c01d1e29048e1dd813d00d201d42148363044e0c7c128804d1e2a01a40d285d508da08e415d841b02462572113c069077610a41b180b5009a069c1618075034a274c215833b08da08e44c982270ab61fec8624227834a089c858442b8a7a10d21b1c5c706c510a60268075000a184c2f785831b390eee03480750c2a139c1dd8413850e0cea1ddc61517f901a626d806900ea0f743bb856486c7013403a86150b06139c19d414f809a069c16189d30f1a02263ab89d880d301340d382c300060014309814f01120eec03486ab06c62734061820d081a274c86290a70aba3f32206c04d00ea172c2c24069834a184c11c806908190d8e1dd814f0c260d8c35582ba8777013462080ff15ca03f21b1c13d009a02d4209831f215a3c543fd83ba8113053c09e804d0c2605cc07f80fd05a62b941b186ab01120aec091831f08273f1c76e841b0775048e05a804d1fa61fec091899e8777114c4cc4363834a184c11c89c3220224043514089809a069c16189cd0c26264c355820d01123c3a169c04d00ea296215dc13d009a3f3418f90c482b301340fa81591fa5) (q (ReplayFast.packedGroup 6 0x6bc0018ff90aae19747df914d0c12457c8938d1f082e3d6c7478011222207320d7c0fb048a3f1c0d784b31f81098e0be845122121b8a08ec7470b260f8408e88f0835f098c07d82451f8e0a1c7e9865d0aae18248938417229a457c68f88a5113a446c8a3827507c60efc2168fcb03c645640d7863b050a082c35682890c4205fc308867a84eb09d41ef428982160f2c7468f5909822122091c0030245058600186cd02c10a1e7e38fd304ff1974133d14d22be099a13ac4fd0dc5099e47486e284c703ec12284a51f8e3e746f080031f5e19748a6860922be449c68f84171ea63a1c00891111c05095e32e88aa848b03ec1228fad1fda3f1c7fc865d1f7e2d0c7f7825703c622bc40b9159175a0a3c7ad8515104a3fd212bc0a71fb509462188c7e849f10c45bc424581f63f1c1228fb1049e3e7c7e482c704063f2c0f188a7115a23540f582770d963f3a127cf9f1f963f247e991f3102e45641428cd903ca0892122c0fb0489091e5a18fc8848b3ec47e382030c122d0c00e8ee116ca10c474582178006444a101c65d1fa507ae0518fc883cb1b2c05140fb9f8a3f440f580fb04063e7c7e380731f6207947e586d70006078c7e7821702160a5c1f18f55023248620f5c661048a3f2400181ea848b1b547e4407180e20f7a0eac00303a908961128fce84330a3c710420381f6080c10c8fd0847f078c0b7421984323ec2114c4c5051e34cc5ac88ce84333f147e38f9f043208940398fce84331b5c5aa8285042f000c7e591591026205c4588ded1a663f340b08fce8407080c7f6820d8daa028a101c0fb0006198410682031f710836039820d0cc2085c10c82259f860c9c7e54219814e3f2210bc00304063faa039c00300e5083600186611f4e080e36a81eb91be185a07dc0fb1fa1073600e8ee481f707340c58fc701f607ac7f18fa31f6a3f8400186191cb63f5416688671056235488b83fd09fa49ec15941eb831607347cf81eb1f6107d64748d1483d7000c4f086d703cb3f3c83d81e481f7000c32d80fb1fc63e8c7da914d226e219c7ea81d58dae278207dc00313c21b5c32d81d5229a44dc0f58fb31f7a0a3c07d8e2683d7196c8a691370dae07967e788671f8507561408faa839b1f3c7e441a789920a448ea41a5894a188c12441a380060a548cb40cf8982033a0ccc4c1004d065e07e8c2f0201062e001915483071b4c170825e82ff22bc45283cb102e22742609055036105be262828f16b222220b4c4c1099d053e0fd814e82b31b34141827e82ab075c0ec8225058e08fc695870e829f0ff438c414983ba075c0ec8225058e1a520a1c2851c6d04f600783f307be1be428c8904826b147c207869e80b7000c315829b041e016c90c410f87e6043a044c00301124862099c00d0406447490f921d1462023c02a4119944e046472b4131801a0aa40f24123a432043e5138e57021e046613183010411043e00192190016043691892170a3600da085c5f918be4962081c00d072903ee17d87050a1d03de00187fc81431b6431482ab05061c4a045c0170552028202bc0030016292c088921924620df401882bd05d6022c07583ab00ae2f5a07ac5cb1495033e142923c8197137c4c540c3a4b236140d840b589823712059c6cb0ed205ea038c07107b9029e36c80a38a2a1df2050ccd90fb20d82049ce4310761942048c4c10a960012044c51f179609ac04c8a4a810b48c4525837d04ae0f82040c2af184d01d60ee89b280d30cec05f88b280bf000c23f404d88060b7201ac003066900a62d5805f02dd001628a84b88007000c1fb80348007000c1f08075000a14f43704005800600a400280fb07c100a6002802900ea06242808100800b00a40268005034e02040a1814906a601a2040c07501fe00d42e283b680d30ccc1b980fc806b0f74001c069010200d403a8003010a173429d871d067502161ef8069806a01d43a980690e21020603a80350a9202042e68412810300d42a48075050e0cec034c08500d20d4c01480050312171c0a14069805201340d381891942021201ad15d012200a403a803503120cec24b86010d5e0c34307809100ea00a401a818906761254325849709221abc0d281a30412183c3098382806b024403a803500d2021419d849701121aba01ac091005201d4001860f000a024c04281410676125424b864b006a024403a81a50346082418583a502aa0202049c091009a01d430781a5034e068c04985cd0676125424b864b0d5e08241ce83a50665024e03a8615020a032c39182870e6d024601480750c2a1d4c249915d0e6e0cec391818902d20212044c49706cd021601480050b8e17540a440718a0a2132034c04d034e0e6c1d18332805301c40348029013a01d4042875301fe151c426408580d2115c014c3dd011202d401481e3223a0212014c09100d20014014818d16f900a604880290bda01d426a402992e20014309842712e602442f68029027a0134049831f0141024e0498fc6814342b4049c40b12f20b4c09a409180ea0f748ae8564811300a409e804d034638ec7cf4085805204f40268fcb063e42fa038c02900d2001430980850112029c353807105760284085408980d211d40268089012601d42c1899f00520224049812300d201d44268c6b1336129c285899c811301a423b80290126048c044804d00ea) (ReplayFast.packedGroup 6 0xfde0cd833d803a3c2219ac6190cc20754129833507fe0cf4783907b1e210fb68478c912109024e1438092864b1b5c0b6413d89820c92029c053027908f618980e38d9208f2049c0e309a6038c29880e30336046c00e8f270ab2024c79581e307ee3cbc19583ed1da50fde01382930982464c79640938cc2075430c82531e2e0cd4797828f1e622f3c0778ed303ba024a071c0e30236066c1f6c0470609038e0cd801d01c63b5c73b8f351bee01cc79e40e3803a066c07183ed1ce239d4736828d0ab2347c43e8887228e20cc1fb43ed803a0fb400e8f191daa0a3426391510fc21f8c409883107ef1ec40d840e383360fdc73a8e6d0ab2131c071832d232639e21fbc3f707db15642188ce70ab245fc1f68ed8880f0a5c5e743f783363c221f8c4c7098a3e6218acf99062a45421f6c19922f909ee16b827a87d701447e6406f808a01ba126cc53049a2eba1f2c04503690936233824d07da2252037c06f000d0f5e028900e878f13040138220833728ac0cd43bb898e4542121c24309410ede260802709a1066e0cd91be81e7130425380f28757009c758439d944e0c121cdc28501850e0e0058382867b3c4c78288671e21045628581150b01066e515833d03960e6c31681e3003a066c783837107e63c4409180d71da1066e3168a2b00e63c4454d816f1e0a066c29181351e250e6e5158669003a3c3412983ff07fa45b47888f071e262a6c418886703aa3c12155c00b1e263c44155810a87070b5c1568c2886ef17ac2b380d4867b083451591ec8663010c18242b389820aca18cd161100509d628d83da84bf131c128425787c6048a12ac33d04a9080e4529147004e13041f48c7f0dea10b41428cb9038506d60078006831f0b7c12f418188ca091201ac28704ae3e7c01a8fc482ab11341c14035836a0cc401a8fc702aa080c1cd8fd3073a0c64118819502fa10b422883dd07c20f8c28d83cb0f42063c260925d0fae2ba444c81810a1905560da8331006a3f1c0aa82031fa60ddc0b082030aae1824428916b04ea347c1f185f91f06044416f81971a7d055610182331fa63f447e6855702aa1ee445281dd0626451c0d8828507d50e767e682030c122d9421891271f8639a45ac8285051a13041ce8557141a3b721cece9110923d721cdc2030c1245ac5b2843116b2131c1318e9100223d721c4c2a504f90dde452914705be34fc0ec928303ba2c541bb4331836a00d493981a306610e1602e867e86633f0c6f88fce8633182454d860916ca10c47ec8e8d16b239a4260828510920c62049c3fd012506d60da825782ee00d2123c661047a18841989267069e19e41f886f50d5a214c3968bbc836b06d47e441a38cc20b7c0d141b5848e08340da80351f8e3fe432e8fad070a3f6c734828f051a3fd47ad86cb0c4213847158824836b083412380351f8e3e7c12b8fe51fbe19740da8fd50146145490286cb08a23f8c896872f051e152c23e8942836b10fc1c484fd058e1c3c69c8fe1036a3f8a12bc035041a3f1c7cf8385040622bc40b860910a2028c28a8b2b0d960f8c7e7825717a23f347aa8233046235840c78a4a87230024003438591ce00d2136c815106209b40d84383817e13521bbc1b105c70a1413e426b83f6498a12bcfd31f9e3f0c0aa828f165108fe16f8a6a806b00d47d841eb8896492a07dc35d227d00d601a837701f505fe15d813482cb1b3c0b6403581f63f1c01a81eb07060e440bf823f1f463f947ef8fd51fc619740f18bb3051e059211fcfc704ae0e147ee8ff1047e3fda0bfc03507220e0c07d8fc70d8e05fc7d18fe51fbe3f5432e81e3114a2ecc44e8f5704d645b417183e3175105fe07d81eb006a0e0c7e38f9f070a3f1c7f881e30d8e45b41f186210622334c0bf4393914a451c5cf8174872303ec1c183910269095e2528fc71f5e378412b8faa87230aec07d41658c120a647ab916b058e05943714385907205f21c1c4f901f50df614784c522dd0b8e5e5851f19a10b4636982e30a3e45b445f869e83d703ec7e486d103d500d601a8fc48593186416e426b9c5209aa15dc51f05c61c9c34f4035857603ec164803505a10d7e32d8fcc85b3147c8b684ef0aaa0b641af4035806a04d47e78fcb047e3f0a008c01106b9000e00183e48043000c0104371800627ba1b7c0030e6501ae001806a86db000c8b241638006058a153c003054d084e001821286d7000c40d436780061d621b1c00310f10d86001873086bb000c88843458006498219ac00323590cce001885e865b000c72d4179800605e2193c0031cb90c860018bc48623000c25b430b80063902182c0032431074600181d08603000c8d542f9800631ea179c00313c10bb6001921a85cf000c90140e180060382170c0030ca5033600180cc800f000c00342dd8006185a169c4c1098a009c7e742d19f463f1c168801d1db62d6428f88a91b550b4626084c5004e3eaa164c0fb05760b247d380031fd2078c3678661006a185c7f581351fae0a3c52282c709dd0b2607d86cf01450aee15d80fa857b147c8b6863f0aa90aee0018486856744d41eb42af8a2212e2155c3e30219033e0678802821b046408642198cba086214ac62704890a260018623096d03ee07d82878c460916007882f07e6290c1ee41cd8e32473415940fb81f63f120d7c285099d03ee07d8fc7048a))))) (q (q (q (ReplayFast.packedGroup 6 0xc14177403b80fe00c484c8431007642e47148d5d217a0f8c4fa8073217500ee018807f0336196c1d880b7006a0a9c7bf402d8076078c024802904d212940cd8755212a00f40168f7b05de2eb468e840c807b066c0f1802904d21294018807f0eaa072c09183050222002c1f18041011242ac166810b148a397c8548285048e0e6471b403b8062066c852402980760594014403b807600a4018807f03364244843908b03c6070401e88a5228e0ef4039908e807b1d5432b91fd115211dc6ae82e109fa0084112803d211d07060cd908700fe00c40e5818a835b101c1f98d5d001e0fcc0e387ed0fd210b422383b1218213a427181c104e9062e0da83f3001e01040878d5d006a3e041d880bb885a1fb201dc325005300ec0149085018e1294018807f0336425484c81ad03c6062c177829303c245a201dc07f033602ec01d820a84270b9c0128a4e8417421c8b68bcb1c520f8c22891fd07a6095205dc029006201fc0cd80bb098e421c848908b14ce423c14991fd04a209520d6c54b0ab2490401a410d87d2306205dc4c7006201fc05d810d0286085c2638eb314ce01cc7584143842e3ab2086c4c7018e01fc0cd8049086245f42ac81ac817700c40cd90ab214a299c03990a8805300a405d803b210902ee01490851ef200c403f81cb2132427c0f1909900220b5c005811102460b9c13d8e3707c60e6c84e4029805204347bb80bb00fd0436014803b806205fa014c03b00fe050c0148255005201fc0cd810d054e00d2086c4310ab245fc8be84c1004e423a014c07f054e00a203cd229006900a6014803100fe072c0088eb31d5a048c1c181e307c6042c758402980fe0a9c218819b006a15648be917f098210c402482d70dae00c40e5800b07060c1485d810d022234bc0f1866107c6217449e8db900522d7414f85eb00f2082c35c867c828700ec7bb8143012601fa0a1c07f033601240a181ad80e200d20a1c431094a1564177917c8077066c01d909481770a9c044403b80fe066c01d80350082050c18280ba828701040248305035900ee03f819b1ef6050c182803b1d51050e08d80490062066c843821310a2050a109c0490062066c0e5838302460f8c2fc90a8828720541829087214a000416b91590222050a0f0c65b213500f614b81e1231100c601e807f054e01fc01e8031250215ec10b83630b52084a018c031007a01fc0e7c041036900860c28020835b01c47c44031806201fc153803c8323169c2794031832201fc018826f212e012472a911d08a2073a018c191006201fc01e81ad012609dc12a4289842e3a9a13bc0b70cb60be472a8eae835b06b48428e55223a0ff488b909b08a213f432d8ca9030a45b42a5920f23c2427a0d6c431035a131c1e1885510b621ac4198277051a1ec45ca42779caa44748fe8d26835b395488e8f8108a206b20c8c031007a066c3aa811b005902ee1c88e80805b00b484a9087214638040c88f7a806301fc01880ba84df085c75540bb80fe00f417c80708127085c73e4071865e348c020818519320d5c905403d87fe024c03f80bb1caa0ff488b90970daa01c428985630cc21dac01e8772840b0a345bd40bb81761f3c88e845100fe085c72a8093039f472c0338eaa8177024c0cd87cf2145024e1ff8093033600d403f8e5501760d0c2ac828901ef430410b917f08623aba05dc6c91a82195c07b40938336425403f819b042e3aa4049819b006a01fc102911d07fa073c05d8304839f09a41f88b591a0620c43f2831502de073c7134205840a1b2407b8657016e3dea102c305223a0ff405dc08f144d00c600586d70222217414f8205017600c20c5cf7906564272049c19b006a01fc04981d50315077e218917e8317077c2ac818b211e45fc2188255842e3a920f0c87d0fba451c4518f6883bf0ffc842409383aa421a03fc01d012601fc0b28f1280ff09dc0ef801d01261bfc1348f0d03c603bc207807f1e21077e1ff8092836722bc0d98298816f0a345d981cf0531024e00e83f703be3c1c0cd8093006a02dc9368f0a816f066c049803505f209dc13481cb1cde3c3421881e3172a3b4409183e3077e216c42888171abe45647878293016d077e00e8f0703be1f3c78541df84ee066c049803505f23ea420d8ed08367205c0e781b083230a342638191102a20c45d681b303c2077c12a419190a245ac1e183c109560644256425584de09c41658254832316c42c78525090a064220dc305223a0ff4209ca2717b2395a13bc277241110462638dac84ef066c0498035065e17cc208801d0336024c01a9211058e348c142841322a6078c0d88811115a2354789829304ee3c42209c19b012600d4691828515ea180c786441183aa4822049c20d0125103e7828f0d1da208d4789440d9ef628b4754440b89fa292a19ac20917ad0aee1d289591c6d0aae36a910b0a2a044414d856f01910a6e28a8a4a8513196c6a04243858e234a049c09323d90306004911d222e28c42e680c108f504f685781e30dae072c14982892166090c85a8123061e0f8c1cd4135853604f410740938126007419a83f71c96066c09a8f070ab23c3478282ab1e223244262828f11c90aae013829309822bd48b441359e0e156409a420391c2009a09ac19b03963c340f1839104063c4409a832b05563b42101c6d70c420a4c15d8af50405) (q (ReplayFast.packedGroup 6 0x1d431282b3114a0244340889d1e623cbc795842d0e5e09da155c4e709f501b631286d50a2a442c937856f0b02139c155806d23b2298a036c6610f9e1b54181806c8557145493782aa860703b4141406d8daa01b2170c6d90a2a2e3c531853f16550b7646f808a85b319b49154075841a01d216bc65d21410b3e32e90be80eb029c03a42cb8cb6197486242bd8cba405210cc65d219501d60f280748203102415e40978cb6197481c4075825e0b2c059807505663c8c78e8f251dda3c840f1865d012e26ca03ac2cb0166072c28a91d9003a040477b8ef31dea3be4166865d106a01d4767410181662cac1f1821903c6040414781b11022451c45688a524b219747a841019e5e04047a7421981663d1c7a482191e890b2e05981cb081214545269205220a184422882bf01ba00d416590db225a02442ae90d0859702cc90284090a2a368423d85d518120b1c00e82bd2272024418f8f32857f481445085150c321ad405f84250ced0af632e8f4c85670074059422d867208b41f740b3814e02ca14fc5470b010a662188db284f70a3c05640b3841a02ca13ad10f182a1cbc3c280e9029213f493c9258816702cc109809123b24212109c65d212502ce0598213048e09d48ec90a084eb19740f291d9200e409484e42138166091c10942558c4a04da109c1e50202084c42880910cb643248628b2b240a457423983e300d20efc5e883c108623e1c2608eb502224932123c8df026d084e4188815202a271c86440b3825e08340598b4304aa07941098275048e1cbc091920508a22cac1f180a30c22237c4538681115a10b413bc6370d5a19da13ad06704db18ac12242579ac2160212ad07d0cba003400381e523b2418428a80a3165648141f184511a7a10b42188e9f1a1a0ebc084808504970c1c65182be844b0a4c831406d8a2a442c604926f188201b43b640b3841a04bc05990830202476483341018cba0242059c213016619748ec9068816702cc457883304262d0c0f282550496089412382c10e5e040212ad1d91ffd092e8ec904e820314541478e27058e30240808397071a32343838c82848f4764832422591be14541128019080a107c3a683e0844b01d483242138122048e32e904c80eb048c02b83e300e90246304912710a214541ef920507c611441e08091083105c621881708267003409980068417164412541158bda0452103c2bd05b107e61fa820683c30a5c62741c7861a1f1a0e1c7292409031e063874a8383198c1e441ad892a0b3a0ccc7ad1059062e21e84a282e3197472c4163835200a2076c2ff01d902ce8ec80b2828b0a3c46440b39686029c28a83e107be02cc22883e3208a42fc84c90bb0cba0f4c756908b201a10241479297006a0c7c602912704d904f632e865b210103be32380c481bb293436885151b42481488288fd08f600140c483f9181203fc18180dd05d60dcc0a240c78e9e47c40fc407f8052402a01dc45107c60f4a018c463229100a6018819b018e42940638029006201fc85786d50286476488585152132152c01d9226818f083406381e301de09a4014803100fe066c0e5813d059a2914142828f1efa0a9c7be90b300220444005812307e61b2471b83e3212e0e64123413d805201fc0cd90b5021e00d408d80c7005202247be410f8a3e084c8b640c7841a031c014819b2145031e10680ef046a00a403f819b018e00d402090b51c522f2c8b6826f036a472c22883e307a6425a063c1e3175a20543f18235051a031c85a826f22da45441f982ee821b195c16e40ef841a00a4844807f021e03bc014819b2162357423b819900fe35740148e29006204f4014803100fe42bc0f1826f07e6043484b410f8336043c01a926d0336043c01a80ef0052422403f8041005200c4691832f215e06146458171028215ac0b1410f841a043c0778029211201fc0f18029006205fc85a81711efa09bc086909707e6188c0e3800f07aa130453390b309d211d413a410d9efa1b5c1dc8df708620bbc8598c011a0e04340134171805200c40bf90b503c6196c0e580732166095c4d9410f81de196c014803100fe42bc36a8515221612ec2a584c102864764347909881df00a40cd90a3014e421a049c4c11a0900f62ac802d856645a2014c07f005a06d40148217007a00c41f98d5d021e03bc0498eaf0cb602da077c19b00fe00b40da8041006a00c40e580ef0315043e0e5810e81df15640d6403d805200b401e81e30062066c0da81cb07e6043c8b68f7b070e42aa01ec07f006200b40cd90a5036a010401a81cb007a043c7bf403d8ab206b40a1403b8cb622a485c402d807600b4753821700fd00ee01d81e3005a00a403f8481007a0044049403d8052078c03f84811cfa00c40cd81cb060a048c02083e301123acc0b882cd0216198452283ab050a335c1c2403b80fe00c40a1802d805200b401d81e300fe00f40e0909b1c523574454909f07f6146c077838700d242747bc84ed004d0706014802d03c60124018807f0336072c32d8bb303663de4142828f001604441828123054e017484e80f119ae070a01ec07f005a066c218803d1aba22a423b83e309fa0efc42b915f163a06660108034807b00a4016803b03c610c45ca807f033600f47c0800b05ce00d42ac8165a2fa066407b403d8862129403f819b0cb60ec463f80350082) (ReplayFast.packedGroup 6 0x24600290b680af009403a82d7245100960128091004a346436782f300ad02462508321040d015e367851f179631a449c807309ad009601283fd1142015c18081cc80af009488e91170a3611ec03981f8804b024408980570132009403980a505ba3bb2052c11b20263fec808900d059a06ac1c78f6109fa044412b40998236009408a8e15046208b43328559000a0a4c802875120264044806809903be0a4474a80a51ec1015e08980910166058c0128559052640f4825904500ae4122059c1131c2a08c41168091004a199408d8115000a0a4c059855907da422c847887d03be078475280a51eed02ce70a8231045a199470a8115000a02cc002834903672f0492a41138122009408992290cb6403a089c11323fa48a2089c1630ab2044c0d981c7098a324414788ab10fa196c31a9078838f3c0c6d3907e8367058c101817b8cb6411a097c43122f9044e6f892290cb601cc8604025a10a009480340e18576044c19a4025804a058c070903e8227071c5eb40e19c2a45743a88559000a0a4c84e828f213e426404cc72f118200ae05384c1012d0096002802b02c6009483183471df900960b185591c2a0094914865b21ce43a4871828f118213042648f8f012f04440058982804b00949144091800a4224002900b0122058c04c811b000a04543a590b502c600148218005215e3854118822d0cca046c0028115012e0a3c39780a701670c140528046814f13dc1a482c119010296004811113062a0427885a10b4e0d3c65187728133026404fc0052085026604b80052396409204bc00521650246002809100fe49cc801409182c60014939904280eb001484b4057898a0a3c460402ba046407c1a38eee804b196c9398224800b029c0488005025e1454012801f013e3f1c002812f041a00ac01280910a2a22a404f8057001a01d4820908721c202cc8554057800a04bc106802b004a024428a88a9222e027c8ec80570132029404b90d7202e435486984f51f11025e04b903121ea43dc87d828f0cb206ca04bc0b3012e038432c90f1046a3e5a070cf9b046a43ca059c2cd01c2455a015c09f000a14540978025003e00aa052d07320a204f418f81e52275027e28a8e670009026686f905d21ba433480e82351f1502460538005041a14544548091013100ae10686cb02f612ec51b928907b606343ff8c09022600ac05282ea813300148ec8515025e02cc0e5801f1152083404c8fd521b643442ae82788133001428a812f0166072c04c801f830a01041738a4f179a044c00f82eb06f6027a04cc0050a2a22a409780b3041a476404c409d9f2243ac872823520510266165855322ae427a048c2cb0121009628a83df07c2001404c800705da00940eb809d01fd026628a83df07c2001404c809b01fe00bc0eb429f826e40fa13bc163200d09ae09182330595092e9398eb0848f133475a408d83f6463407c808c812f025c7f941c38862488209ec13d0385079613b9000838741bc32c907281c30c7c07041ad8a56214a0adc2cf214903be15e900881bb258485440c3924a3fea05ec61904d5028633183e6812b42b414c8eb4811b025401c408b801a35fc0f7808d000d01b68038f7919124212002c00500da02f436c80dd018604bc28a88df02b6442c07f8b8f011602842b082aa817b01b405e81ad1dba01b402880bd1e1e02f40ad80ef1e09056e099800481df01b405e851517e6237c78a8659063e44e48a682c70fea30240b9812b0a9648140ad910d083a190459540bd817a03bc03681ad003a3ec20d6c579008a056e88681c2817b04bc05e80ef05b102f607780bd003a412a05ec15b02360b0c07781ad003a01b40289047209a1e14890851507c2079423380bd0b02332c41d88e3227106b618f82b282f300341b0415b80da05e4312800480db056c0368f0882130ebc125810882b70074036904101df091c00240e1a1f220d47cd40dd91de0f3c21985da800b476400240c38db2108463940a38cc60b22002c0a700da00140289087000a01440368f09000a028c03680512011028e002806d014601440ad40a3800a2d0c05186110a2a0f7c1f18d6103ca481446f812f00da014485590a9214a0a3c06181dd22ba01a40eb8425035a19da002c0dd01c2000428a800481c3000428a80a31b422cac902861108ce070c2bc829f061100160518da1240a03bc23d80050baa03841fc40ef896a0f846d088fc81bb03740778f0485bb00747fe40ef81ba03bc16cc01d2079037607780dd057f3bac00e8ffa81bb03bc06e8f0f003a411a06ec0ef01ba083415f8f150cb20d840978efb1dba392478942bf81de037415f812f000e1964457801d10664a5418f8271051a015c7b642bf81de0834159c01d20990a6e4fe864c81df0374003851511be2cac9029117083a03bc19b414590a2051213bc28d1ee1056e00e904081bb0834036851507be0f846d083e311fa12e426090950782214485381b7215901d646f81370a2a0a6c16c923080af145414d9231104a056c02b406d825e01b403a82dd23b2040c170406d816609dc03a81cb00da07948ec82b304ee040405981cb08120c0c7968f331e623c5c7978785059a0bdc79580dd240a0afc76f4303856609dc0808090857f11444374277825e476415980750c4a10e418886cb0cbe10244028515240a0f7c15f845107c6))) (q (ReplayFast.packedGroup 6 0x1416b8bc3213e426c84c8293051e1cbc463915d11a2031c6e180a709820432033c02500ce024c17c81390532049e00290671982189431086191ffe418413d84c119b604364ab830480cf1894033810d016b0be409c8299000a2e648138c75229a18844588127060a0c3c05a8956824f08847b1811b852202b2086c2f901ef04e414c90251785019e0128e15006a35fc0f781d906f60b1c28e80f7008d00ee01280670076024c00291cb1ac6346400290ff23960d34034403b8c4a00d400282f9005e417c74e916d00762f2a017d16d172e0ba40178c1a80cf019c3128109800a402a049c6250069019e0128005035200d417c813900ce0f8c84b9043180205146184067804a06a401a809300ce18641ef8025035200d417c800521fe300485a8bdf05260a3c3978c550a5e029a033c2f900ce114408483dc80cf0be40028139115e019c40b883320be271c6084093800a472c01281a9006a0be4049810987c600143048851027230c482f90251821024e01281a9006a0be41ee84510a5e001434081390862417c6448f8c804b0a1c0128093210d040670a800b02221264172893d024e1e02071ca6501d5032626380c1863e2a62059c2850775029600580f28127030401280a5016642540648093004a046c094900901c642a4080808902123dec78f90ac82131b3c0864101801a001c04980252156050c0aa40e3a012003432b80e3215a0ccc18f90ab229e0b3489488310f96131c3fb8f7b24b603ca071c6571a210326049802501820294059909502c643841888163023642b418f855b06fa42a436390ab059a44643e58f7b09fa292c0888d6111520322059c0a50182009484a813d0126009432b811b20820ecc70a915d1be242a472f86c9063e156c8708233046202cc1238047060a3dec263828d22ed029605281090126009408080e282ab024c012811b2156021416681a71ef5038e452911b023642a40718155215645b404483e317063dea0aac005047a455a052c0a50182009409e4087810e026209ed041026e4022052c025012602940b1810901c7046c856831f0ab6455c8558089240e3dea060c0c1004a024c84a813d01c5050e16684fd071d04f60b186190c4242a4262816f051e078c3c490f28253402409990a482030a0404940c1804a024c08081290182189480040c1a0ba04f4060906d184213141478a9b0c6a1e24418887d028641ca09ec60d027a308417984c5051e2a6c8368635106221f40a1c381228104a609480e3804a038a094c093004a0424089cdf10c4242a2084c025212904060528093004a330c3048a9b197d03de10a858d182d038e31290088183183418540a58126009482090951cd21824644828516b205a47bd4093804a023600290a2804b0a1c012406588a62f82014c3f307be0f740da809b011e076c07c81bc804b009403280290266023423b8d5d11520f8c27e8b1d10fe21f488d8093042e48a432b8c31048e04e40a18d3709423ac42958eb281272c7443f8133035248a432b82d721320cfc69b84a1213a14ac84f408d80ca1564012808d042e48a432d82cb1d5e10c40b2402980ca156401280291aba22a411983e309fa2c7443e911b0126085c91481b9077e0f0421884c10756091a049d22905ae09dc81f402980ca009404680932452196c165900f0052411a049c5592452196c165927301ed02361a18065804a0014046813300ca11dc6ae88a90cbe0f8c27e8075012643fc13790af137e0a4c21890b5216606b41df40939aba0f8c00281c304dd0236012800500ca357411983e3212e024c002808d2015024e87f807f20850236002809f02c60234895855d216d0196012806500e90236002826e810f445c1fe911d011a29aa032c0052396001414c826e80af03e41f040258236009400680650252189409b8155000e044c0438057137e029202bc2850c4a04dc09992290cba024c02b83a1098a324443e88a32122370c84540579a6e015a049c2850ab2414c82c80e302e6415a043c625026e48a432d8ebe80cb0094006811b0252001c04389bf24520b2c6b1865700ca30fc68c8047011211140844087823600940068155000e044c09480c1245205ec043811b001a001c08982850ab204cc00e8f111e2605cc7864087800a04cc08d800d000e044c0498d37010d024e32d82850ab2046c04990c3218205cc85c4093850a024c00e810082f70a142ac813302f6038c824904b208a05ce26288c081c7197469b904c8127009c04980e282ab03041b48f06829f197432d90fc8253001478580c1000a15a2089c3af008d030612a8024814b467c02bc3ad1e4900960128057014a084c91440a5800a4222043c01d1009015e02b8025014a021c9148805010e48a400e8122810f00147058087018219742ae831f179645b422883e3083244ac434886d22361fd489b88ed078204a424591411b0e1d8a043c0050182197418f80871dfe455c79f4087863e157432e8086818300141a840a5804a015c05280c10ab2405432e831f1aca21c43fc8833025609cc0b982c70ae903068cf92290236045470a86571be20b2c06e82310c4202cc02383051f0e131c1028246816721140aa867e814b02940028f0a814b0294048865d063e021e8a6912d0fea021c09540a58aba024204cd11707fa44740a78a6b03f6463407c80c10c35) (q (ReplayFast.packedGroup 6 0x1417c90a3208204f40f7808b0c52076408390a9058e3e94033c1111ef5015e143801f2012007c0128fc700ae0234033806d010a024c85584f92149024e0f184811ef502160368163059a02140499117223213f47cd870f1f2e395400e8ed481270b3488c8f94810b08d47bd406d801601a6173833c80cf007c84a405780ce015c00f90952082402400f80251f8e2e947bd800b1be242a404d865707661b2403690e080cf007c02b90952082044c8044057803e023201dc00f07e60014417837907b9007e143801e80570be401a401f80ae00ac00f806705f201a401d800d010a001a01dc06900ae019c00f802b05f2024c32e8247086202740ad911709fa353401d8f86813b0af432e82f903c612047c38305010b0074042409385f21824893801d010a0c1404980b7098e200c80a40939f0e39f42ab8416810b010478a80931cdd01a6002805700ce0be400f8eab21fe0a62033c01f00ae00ac0128067006a3f4c04e819508623a22033c005004a3f2200fc02b004a01a4033801f001a04cc003804122a5019e0338fca80d3015c0158025003e0034003806905f2010404280b5003a39bc57986251a6e12847888f13098a2a6c39781df059a20c446788db0dd21b9c385827305160d9410540b58c12214400e89531cdd0216002800d000e01048f6406980ae007c006800700560094034809d010a011c744835f086222a416980f6810b00940158057003e01a404e860910a2021474484111ea90216012802b00ae007c034914d226e003400381110112021427e82fb1b8213040788285057249247fa409d801a03ea034c0051f91007e0158057004a00d4002807f05f2058c0e58069078e01d4087801f09fa34542188e9480eb00740b18eea80d3058c00582e7237d015e02b802b016a015c015806900ea13e4087831a80eb030c16b805700d2030c01580c700ea027481482672041027604e80752132445c88e84fd08a2068465490eb1d863e442a5854d0aa20b341468d5b003a49249218f33105620c4261836311aa1f8c893814b0e1a105406882fd085e066439f40c785f2015a04ec0cd00764262034c0c300ae00ac0348075003a031a034c02b00ae030c16b914d22be01d43168069060a0274371801d09fa401c0e580b7003e3b4a063cbcb021e11440be8f32818700ac02b8277016b003400380698082097202bc0251f8900ee00582e7083500ae02b802b0076030c05a82f9013e3a5c21880c71df6010418280690cb609ac2509046818f10c403290470942038a061c0570056030c17c80c7013e033c084410d8aae04ba084ce971eda411421884c703e903de27e8d14819f0be400582e708364112063c2f9013e031c0678e9701c7024c82640cf813e0be48258e971eda10c426383c318fe215c32d88b1208e0a4c91c9048818f0be48258e9708620654826800b000a01cc8248a9b119e079c69940c3805602d60128fb080cf04cc01a4057a07e00ae01d8057005600bc033409b801639a4304828509122d62033c087026e019c8068067004a04dc01a82f901360af405a409b80ce009409b8035000a0be404d80b50cae0ecc364822116b2233c8098f612472404205ac2991d29026e0128035000a002c182901324e640442688a9b0e5e233c374828522ba04440718956812719740534067974a019c04986570cba0ecc04a86c91f0d02565df81b28127019c0128137006a0be40498095014e322473e409385f237c404940679be2009409b803505f2002c033809b01ba01b4165409b81360252053c557086244ac90985fa8137002c0678e6880cf0014182800b1be20be409b87550126195c32d83b31cca1b248ae8e150222255c11884f10b4e16a4033822c81270a64125402b805e015c01d802a80db38540888231045a057415b80ea8057021c0128137006a401c09b806d0cae0ecc002909f05ae4264364909d051e1cbc46388d122ba38546e180c7005501b609b806d1cd2002c1828285022203c407584c1025a102c6e04057805e00ec09b810900ea04dc012803500ae009401a800505f2024c218808721fe42d4857927321660a3c04d8f7d0696476a04dc005060a42cc14788c710b60f0c2608956812700147554067994603aa02bc2f9000a0a64755403b804a00ec02b802f00cd01a67178f6c80cf024c81f80670cb634648238d6300d20d34091406785f204e42188d190c16026c68784c1098a2d946af80671ac601a40af849880cf074483f40578076019c02b80a70cb6030a053c03b00ce015c01280a7016a085c0498211013502d67da8fff00822afa053c03b00ce015c10b8025035200d41088127013704e42188d0f098a131c5e34057804a08cc02b80350422026c32d900f0252426a04dc217016a029a02bc2170a3a35fc0f7808b0136015c0ec40b5853204e2053c025014e31f4020851d0169029e10b80f680cf00ec033865b014e030e81f810d0c1a030c823410d8c1a196c091904720960bcc149904504524122053c025010e024c053810d010e32c454d88cf028632c43129013201a456c7b0414399621b740028625202640341a08d32821b00940498087014e04a408683048253197400281291c0e340c1778f868253231c3108bc0821b021c0128093014e06a408684c10c42255a086cd03118e0a140028621061d029e19f81a90cb6) (ReplayFast.packedGroup 6 0x144062908d211602744578609221e229c3318c1511aa205c54d908f03a242443c28b590292130426381b1035e3dda062d085048a0fcc313852f211e035c7bb40c180ae00bc84940bf808a0c1205ed15f012b0c7c2ad8c9b01a209ca02bc057012a00e688b861903f629ac1fe80f90072193c02f8054812b0144002802f018202548818c891efa002c0cf866306c239a481282851802031204ac0bd00a203040178095213643145d28df11f02017c860800b033e0d841f5831f0ab6022486188850cae039a04ac0bf01e619643048e6916b20a1426084cf012a032c8ae8e150ea21bda079c05f1be22e9402880c11f0e4324005819f06c2198c073c6210766040437680c580ba19e205fd0a10cb232247bc800b0c1245ac88787f319123de4734828506c23f142a08c6f01e6326a05ec057016a01440608152810b02fc4d7407d80a20192017c07d010a01940179273211d00be84280e7017a0144846908b018a00bc84840e7800a2a6c84440c58c72182203ec07d010a015c1eb803b017a0c1402f900d008a05dc045901307c649cc8038005201640442688a9b0c720f2a042c005018901f602b807d010a039c0028f7d1ef249cc04a40e7817a00bc1468085000a231c468927305de039c84c909f1b864272073c005012a03ec8594085800a021203ec00500fa0316032808580a2031203ec00500fa0214032805f1d4e37c41254085810a0dac7554087943e070203ec00501ce021c14788c711a21b7403280bd213200bc70a807d213d039e002810900ca19a4028800b0092044c01781111c2a0b9409383a50abe07cc07383ee824f1b2411d833903b60adc8fb835301d5044e0328305008a002c8ae8111011638541f18983098213c463285eb09fa1602084c0fb24e642ca07dc28f118e234436e8065017a42bc0178e15216a01f603e8dc281bf010c84340db800a008e01181a3004602e65158064812f15640ef407d8982025c177402983161b040a94023804602e401480110466042407d8035010a060c85b90b121463aac85a855d00fa42cc027831301bd01f6520914d114e10c446c88ad212e09d40b390ae805302e401180290466042401a8113013601f4914855b05be297c45590a880fb01f485640298172044c11980db006a026c01492292129042608480228227008c1988064821f006401641098016491a07dc14f21de196487640dfa1621ee485a40b9854e008a04ec6592125026e16590e08047008c7be82330212008c881900b1a7e0b7c117822b03b2033c0ee8b8b2165023e05090a2804708cc08480db004600d4047807d1ef5023e08480db004600d4119807d21c242b42ad88630f9a42a2011c023021101f6165922880c70a6c327403b800a00ec3418063017201fc801403b8076043c03e90090cb63d840478e95042e46fa047c25f200d01f63418063021e00ec047807d0cb602e47ff80fb1ebe3ba42298d7104a200d417c8e9280fb023c03e865b01363ffc07d825101bd023e341809d0346400201dc683021e00ec341809d0172018c36b81b507fe0fcc417824507ba189c04788bd037a0c3410480f9074a0d6a04dc6830135043e341806303363fec05cc68300c6026e0d1809c80c7402c08982bf0136018c05c8409006a37847b09015021e48bc803410f9ec2218c8088627026902e6031809b1ec240548048f9f0ab60544903900680d30b440bf406380c640542ab8f610812043c80981cf200e347c440918718160c4c0344063813a044c804846b00c602e2089c1270226102404d8079013a008e09f82df030a008c0ec41138226049e04e811b85be34fc9418b15062e09f2089c09d2012036e1f38611031d02760028065013a066c06d8ffb2016019405e8113201a401c177927316b2404431c802f2025044e80388411ec102f605e911724be0e2c53540db85e20192062c15107e619a412483dd0c1a24dc20e845d03b6036c94140c1818a099462d409d800a401404e901500ca0bc4805900700be3d8426380c11d29027604e8f9e82130284032409d813a0096204802481f73d7c2638ffe813b03ec03282bf013602747b0900b1082401a07dc1cf014240ac7b2901d098e40cc5ac81b681ef11ac6ea40e38aae23cc731916881bf3ba410b8e9281a3090c09540cf854232ca065c66303a102e60c283cd0f4e096411b832906f6037a031c2e7030a01141e687a700c602e41ba8140818f06d426e800f09be04440658499127a18342d5923e818700fc1d487ea816b10f440e409d808a24da04dd0150cb2403a034cc8b008206143f38068810f01cc84e40698afe16940a0401f881209a400f406580d2421c012c08704da01a40328087004a00d4007809d000d021e0348065010e0034003809b013b0104904409b80d200947e1408780d2019401280350136021c8428431032a40140b1909281370be47524087800a433c17c80052032058c86c865d05323ae2032c28700ca01a412a903c80cb009401a82f900d20194842903d1d4a08cc21891fd1b6501960128035012601a48029085207a3c1401782f900d23a9421880872122422c0328195211a424c039908f098a1cbc4628e1504620a1414b822d1eee05745b84093800a02168448069803e00947e38057010a0034034408580ae009400f80851f8d0236264811a8117104c1ee40858352)))) (q (q (ReplayFast.packedGroup 6 0x2162ad8fc680a718940328133010a014c1f98151041e001401491ed003a23bc7898f0d13ce0b342748f11034e3b42055c9e709d10216032800d01560d1404240ab80ca02ac0bc8065005202e46fe80050052003419380b100a204cc00e8f131e1a0b340d38f11022a009c1bb84f281630d148f640af868a00c2055c02900ca003405583451bf902ae0328663000a05e400e83e71e0e3c5478580c91db9027602191428043357423b8020812f17d40c8407991420312014c0050051017616b9094805300a404b82a9002e015c63c836b022202ac0e44029812e005c1a291ed00520ae418e809700af0c14022805c808f13c449e4029812e00a400b8019008e4214849809d00f2457c8a6805100ad01e663783611f85011e04b8059012e00a400c804700ce00a400c90a1229a0c1402280bd1f89019e0288108808f01e432b80970032189400b8345060a019c02391af0cf2015451380510c8d01e604b80190052005c0578079229a44dc458827101623dd445540b1803a0d1478840af868a089a04bc017012e0e54032409780ca0064098408185123c1a014c929016200a4040801700ca00741a28f1a805302c40578081137e00a484780cb002e4824003835d01be025c75240cb9f86031e05f806481870d1490440af8162009405740b18c4a02c2057c081002e0064057862501620d1486640af8102005c05782a9072a006406640b1802e288a057c019023d0206134801701020d140324081810247b2044c431027100a633082530051021600e8e6e8103005c099808500b60d841a280070032022408a8081050a0ae426c9249003a20a478681131e21021602d801700320d1412e40818222005c02e80f101d616a43374079850a019e31280810222189400b81c9075e03ac078821d043638dc2d484f10a6e061c07f40298c4a1b2415c9133004d006601480190daa1f7a00cc62300ce09b4014816300f201fc00c865b200a0cb480740198052058c0cd80a700320b9c01a803d00f300a40b1819b2011019e13680290336016e1348064809b23bc3348157087a13942b98422808f32540e24029809a02c4014804d008e137c6bb82a704821262023c029009a137c0578047005201343158d7701e6144402d404d805201343118786809b01340148217054e031a026c0190052137c3f482f5087a07ac023c067009a011c2b882ae808f011c1b6405b8032137c02d8405083e100c184405b880210dc1e84037806e046490b402980b6072c01483ff00f2030c065407980520192018c01d01a100b6311810e8053019c311801902ce00b421e866b066e0e9c19d80290cc60382016c167028e03ec0338019010a026c01690b7215e42cc85881e3003a3c2c01890b50e5e1e144d980e905ee0f8c27e82c70fda1fa40828443020100b60a380850136059c8a6915f01f6188c00c80f503c6038c08e807905ce00d408d855b098200b43f490a9033a42aa03cc09b215a0b9c03c411d83c6026c1c940e38136188c00c833d01c6089a07ac09b0c46006485f80e3214903860fb80f5078900c66db839f00620cea042c62300ce006404240cb819600641a283e50222038208dc5ff18de42b2087c019010a13ac2244101831a1392042d1f9010a31ac69240fb814e00641a280fb201612cc80440fb81de188c81b9033014e006401682e71bc103e670788a881e7006421d8437009a13fa073c0512161036e3308676805f064c0174053800a014a067c0db005d008e011802e806f000401b40cd800a0c3a053ceeb003a00bc7fd40678c46019a041c6b50cbe0472033c44709d648fa01cc6230cba155c087402f81f200bc01c8067201500be08d80f3007200bc07380a701de08c416f8e150106157c11684fd019e0c8c13e82a51b9a3702053c039094a046c07380ef1bc2324c017808385be14b404140398072019e473802e807300bc3e6811b00ce039c851803900ce046c87f80fb05320be47554039805e0b7c69f819700ce046c87f80fb216600e48578111114a07847be4067814e019c07d802f01e6068c09582df046207a40678c63024d029e033811b005e060c8554067805e03ec08d80f301ce019c06680350f9a029c6318a9b0252233c16f82311c2a08b4699832305c5029e4b090c9014e0be475840cd82021f3406641018ab2318c8bf81df1d6a10b423282311c2a197c422867e819b25849144067805e03ec08d80f301ce42b416f823103d234fc0ec80cf03ba42a42628067019a3dec5b083bc819b0b7c11881e9019e42a40ec81dd02020334852810b07c6022c1824067806a065c2ad832b00cd04ae0c190ca825308fc85f41278306431a08dc05101e5044e4518d3282030b7c11891a50201042684d8659214104068c581010671026610c90aa807300e404c40fb81f603e484b410186460e2207dc0fb096603cc02880f9212903ee07390a101f3060401740f3805e34fc16f8a8b123a03cc08d402982a60e9c01440e7834600ba068cf0f0cb23c5204ed089098a423a02bc09d211900ee147848a805f015c8028057005e00ec03280d1017e001480583d71f3e38ec07340f38d52485a073cf9f0ab605dc3dc901281a3015c01790148077015c01d83d700c902f63fa91370179032e21e8a6e818b224411183e08183017c032405780ca00e4017805701820194002908900be) (q (ReplayFast.packedGroup 6 0x14e0068052805f00bc19a406f8006410202bc0a90135015634b809a80970ad4090404781aa00d2013c0070069008626380ce8003008400080e500c9000602b8087004240f4000802100ca2ebc68c8890800300840328005010e009c02a804b18a610b4068808700aa01cc8248027008e3dbc833800100f2418202ac021018d01060c480fc804f093403280218dae05b4037832f00420be49438359004e058c74a83b72012039c803402780420d641979287004640fc013802106b20cbc943802300de410402082f91a46484404486d70cc21dcc3b680f50cee0dfc130829c804f00841ac832f250e008c6bd90490cc2009a020c02106b20cbc94380231af6198421680412092009e011806f20821b5c1978ba7004d01060b183b701a2401a013c0232086036481f402185f2348c90882ff004e18943308621058a0d541ab80f1004613dc197813900e219c401080410de1008602b805500960082038c66101e2009c312802301e6348c90882ff0c420b141aa806f0dae0cbc33e85f5024a17cc0768071138603aa013c66101e2348c90882ff00de1b5c19781bf01e61db41bf82f901ea0d5414e8261058a036c04b802681eb19fc33c849b17b503ce33086d7065e1dca078c6d7065e15ec3b940eb8cca1a9a065d041086203ac06881950196131c82685591eda3ec46bd8064816b02d482080f11eda0ffc81f84c701cd02d607980b5207d03ce02480a100ee337420d8f6c81e303c40b3903e81e34104078801f207903c682084310c5a001482181d5209a155c08680d90982412465b86cd055a1bea077c4c501cd033600290430992001482180cd09fa022c417903e81d74124074c4c501a1023606a904080030004046403d800200f2073c00104a1038e000829881c300041e540ad800202b206fc001082d037600089b281b3000434440d5800248a2069c001115503460008c7e819f00048b440cd80023702065c00122490326000914c818b000488740c380021d9205cc001227102de00091568163000465e4063800222ba009c61f0026018c12d81ba809b1194026409d8002229a03ac0750bfd026e00088a48133131c045cb5900ed01fe54d80778002182203ac00122cd019e000871480bb000405b4057800e01d2026c1ef24ad012e260802719b500c6311813b009900860258a49182500060008031000e066c02d80010062001c0cd816320120004018800702c6029c0cd865b201e401436b80050526357403f816d20220f8c80387c1004100c6002803080a30444005839d1cae01ac03b91af00ad00c601890ff216e1964073403180ba000432b805107ce00c202ec05d0002001c04d80ef00ca058406e801d100a01a472a8d5d0132056c1f181e302150176033828700b9019e178806680030004043c255019d011e254824d20bd0006000805100020a1c81f9041024600148218029008e3a5c21883c310ae457c45885ff1f6241040918087208a07540324087a082048c143903f00520a4c03290491a462c7c14281fc808f41040918001050e40fc002904300520a4c032821705f2412436b81d51f623244492904510fa029c0f086351eda0a140664001a08e196c820800105e240fa000c09f0772411c32d904122421294000800b068a011c014c4c1098a009c8244001a08e196c820912100020d1411c865b20820d147b684a507720bbc02f83611d2e3ec40a68115005217ac233808680533db432d904100be3a5c1b08fb1029a12941dc82ef0cae151401484230ace021e279816b16be1a4459240299a06116c02f8e9706c23ec40a683450fca034c083858107b201aa000cf6d2242411c32d90410cae0004897808b08ce00a408a80868053119c037857d18a6224481e842d1a3200a406a90488117411c32d90410cae02747b6404780be0c1405f8115008e21f488d83c107c6022a023c111001612ac25684fd0a96292c2c085d70bd6242c02340ab80463fea03ec1171c6d002600390150186357400283f3216e42840048051018601f472a90bf03c635741f180b90156042c05840c3818a030c00440c5803a0a1c79940c3803a014403280051e8202e479c4009803a3c5403e80091d6902e600e80b902c2432205cc431108e13f44548f148163058487c407f800e01fa02cc62700b102ae03490fa801300248e14021804200d2042c55701090166477820f07e602aa029c201056100a614884cb078645fc42d854b0fca20cc06c400780520164003805280b3001c014800d0185014e02c8052815f0be4773402980ca001e0df80068027187c0ff81c504c2018a003c1030052001c002801301620bc41a4800d015e00341a29169003a05e478a855b1db902c60028013220642cc0148f7d000e0bc4331909716f210b462e91ec80270144003c1030172001c009835d0679001e05880b92152001485180291ef6131c85686251d52003409990a5000e0a0404d8367153642ac467872f003a1b9c784875b00822a647e340b98206031400980b900520014136834910060d7411340c584da001401480b9069202c406290c91d6a077c2ac801d1fa63c54020800d18f1031632e8557185a2204435841711563ac205cc005016243fc85980b91d5600a47be90b3043e2de4216801d0dfa3c2a05cc029000a093c7be40b184da42840818005212e00a41a488032129) (ReplayFast.packedGroup 6 0xe9401740198142004a00ac0050352008c0008003001e007400981631e2a0d1407b800b1f0d004e001800f00260192001c003000a0a1c0d480230002058c850800f09664252001c005050e06a4011800104ba00141438003210a06a401180010086232c7bc846b223a42640f1805500ae01a4142909d17860562001c005001e06a401182870002058c02d8063019201743fc87bf1066457c00e8011002a010c23583051ef23e1c7bf80951796078c0018f850a12074a00ac0050352008c000800f003a03248af806310661fe402e81631fce3c541b080951db9004600281a90046000488e83fd08d6116c7f38dfd022201aa007c0050352008c0008011003e3c2c0b190b7001e073c0a883f31f92428c05d8a408023001400f8f0b00123aac84b800501c6023a004c0050036001400480150352008c000801906ba37f40028011001200541ae81a9004600040b1801f1e1a3c540f180571e22189c1b783191e11007e00281a9004600740004011939e002600280090352008c000801f0022017484240118042002400883b5016100260028021002206a4011800102c600a485080c905f2457c7e2855b193613f4015805f001100ae0028fc50352008c0008163018a461c0318833214242142a0803b0172030c84e82c70f063402014c029005600140d480230002007410b8ed0805700140d480230002058c01080c922be018c41987f905f20dac01a801d042e3c5404a8f048053008402f8012803706a4011801b0001008602f8093003f01a4008c0050352008c00080110037085c8f64011800a06a4011800102c6004400e82171e29004600d805f000a06a40118001002600448559087016e0c7c0154011802600140d48023000248bc00e801f1eee0044782401b800a06a40118001009200740404013800a06a401180010772006c04c801300da013a00dc005077206a4011800102c6005c26380e7245e3ad400e8075042e02ba009cf7b002e3de2001c043060a006c7aa4001813e000c000904d09664104331804505e240fc04380bf1ed9000e0029043000640f47d88013017a0322009d04d002640fc014808a8027004c820837100624122009c1a90812011a001c021002600e404f8e971eda198c001803f00990086009809f0072008482482f10cc6026c88d836b02723a6c2fc83e300a1008636680130146004c52f82ad0d9a198c31080588027004c01c802d1d2d004e820809f207e004c01980208073010482480cd0082412401e904d013e3db4064915f00c2410401c801280c30bc481f84c518de02fc7d84041813e02d4366862100823db40a382ad14be40fc01b866300b338f41414041813e03248af803d209a010433182632081010604f80b50c4203243f0803d209a38f40ac82850082200c8a89041252a0164026c087207d010626084c7041e40fa01ec03d013e01dc36b8040806300c40668f6c808305b454d903e806741040d485590aae00cc01a403d80e64122016c005208601dc893802d208e00f417c8fb0807b00541ae8efb00c201ba016c03d005a3db201ec0050106410a01bc0050196410a019c0012099006e263866300cd005e00980070036002400b8f6102c63e1c062855710d6037c17c8e7c802f005c00980091af600cc00e800b05ce3c52019c01300120be400d8557018a21ac06f801d00160b9c73740178026001c00d8009002e3de47b08f8302c6318c7c34017800e0be400b8033200e058c13f90a08067001c01b800701de3a540b18c631d69005e00b82f9000e00cc01bd0111d62058c218803c806701dc4288007039617e41f18305022204640208036802f001c803909d2132078c02a8285002e05d484f40178016072c00390072132078c06e83e3022200cc16a91791cad004e00280131ef2025c81f4013800a006c00480171eda008c3e68bbf00263e1c086923b1cf9004e00287cd1f06008c0f682db0fe2348c15183391f0a0a1400980ad1efd005e00282f9002e008c0658e96802f0be41548d230552005c218804d1d2d005e00b8395007b065407490c88037001484b90a30012001417c80e31d5500260028009003601e401e804f212e428c7be90432162001c80580c502c621ac85b8c0502e2114c75580111e15013e01e801b00f201ec820807120123dec84a8163018a01dc85687f322d6021425784ad01a642a4156804f0626029203dc01b01aa01e201ec08900370014011801b00f63df200dc08d013a03547aa4009800a00240488023003618ac046809d1efa00f47aa409d800a025e03d8022811b0014046802281230024044c0790112410400c8f7a811303540028f7d0032410a03cc0271f610026002800900f202ac0449041011b01ec7bd4089800a002403c80ab011200147be807b2085022600280ab01aa3ec403d8f5480f300140d48023006a02348214009800e00d403c80070012401c80480e31d2900260b1807722d603144358089015203e40044089800a425c8518eab02e2024203cc005000e00d40448163018a027443580970152428c0488c0508a200141f084fd07ba0f8c03490b50cbe058403c90b30a5642ba054c01d01aa3c2204bc00500223dec06a8f7c8113029c0088f6080eb131c03a4087898e019a03ec3a300f9020e06b82952091004e0f8801280f32f2c041404b8c52012a038c0072081))) (q (ReplayFast.packedGroup 3 0x3ec46489040800b0014006800b068a0004038808d00c90036004809900050016004800b06ba0b9c00280d51d110016071800280030014005800900060ee400080ab014e0d14173835d2012009c74a8431004a115400b400b8012000c000800b001a02647b04009800a0004805800704aa410a001c0050002000c805826d212d000e0d280030002401c003829e8007069419f8001800a004c001800f0352008c000801d001202640084009800a005400180c922be018c40b81a900460004007801d002600647869159050a198c00484c7010e31bc0228edc8013001400981a9004600040048dfd1fce02fc088807d1c6e) (q (ReplayFast.packedGroup 2 0xdc05a80c500ee018c3f987e322d620cc1b081151f6202548268669001e41243148053187e1d4402580111eda02cc0904011857230a2007c00300fe0022006c001000e002c0048003072a4124262800d1d2e00dc07080cd07c63db4312866300a100360018001000e002c1ca904900ee45ac00482f900be) (ReplayFast.packedGroup 1 0x104aa0004003800d0006030474b400380120004003800d207a001400580030092)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40241 : (runProg 6 (evenMask 217) (s40241,get4 s40241 0) p40241).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H3_R1.H1 := by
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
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
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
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
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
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
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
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
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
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
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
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
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1478 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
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
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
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
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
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
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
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
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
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
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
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
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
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
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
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
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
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
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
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
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3114 := (m.upC 60 0 [61, 52, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3146 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3164 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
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
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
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
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 44] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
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
  have Z4494 := (m.poolC true [26, 44] [16] 1 0 (by decide))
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
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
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
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 62] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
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
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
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
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6049 := (m.poolC false [5, 18] [15] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 18] [63] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6053 := (m.poolC false [5, 20] [15] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 24] [63] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [63] 0 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6121 := (m.poolC false [6, 20] [15] 0 0 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6127 := (m.poolC false [6, 24] [63] 0 0 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6159 := (m.poolC false [6, 57] [63] 0 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6185 := (m.poolC false [9, 20] [15] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 24] [63] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [15] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [63] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [15] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 60] [63] 0 1 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6301 := (m.poolC false [12, 20] [15] 0 0 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6353 := (m.poolC false [17, 20] [15] 0 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6401 := (m.poolC false [18, 20] [15] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6403 := (m.poolC false [18, 20] [63] 0 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6449 := (m.poolC false [20, 24] [15] 0 0 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6453 := (m.poolC false [20, 33] [15] 0 0 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6461 := (m.poolC false [20, 36] [15] 0 0 (by decide))
  have Z6463 := (m.poolC false [20, 36] [63] 0 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6465 := (m.poolC false [20, 40] [15] 0 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6469 := (m.poolC false [20, 51] [15] 0 0 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6477 := (m.poolC false [20, 54] [15] 0 0 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6481 := (m.poolC false [20, 57] [15] 0 0 (by decide))
  have Z6482 := (m.poolC false [20, 57] [15] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6485 := (m.poolC false [20, 58] [15] 0 0 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6489 := (m.poolC false [20, 60] [15] 0 0 (by decide))
  have Z6490 := (m.poolC false [20, 60] [15] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 58] [15] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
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
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  intro h3 h9 h21 h50 h51 h57 h68 h73 h75 h85 h99 h115 h118 h126
  have u3 := posOk (f:=f) (i:=3) ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mpr h3)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u3 (R u1 Z3 1) 3)
  have u5 := (R u3 (R u1 Z8 1) 3)
  have u17 := (R u3 (R u1 Z10 1) 3)
  have u33 := (R u3 (R u1 Z11 1) 3)
  have u67 := (R u3 Z88 3)
  have u4 := (R u68 Z141 68)
  have u11 := (R u75 Z512 75)
  have u32 := Z1625
  have u96 := Z1626
  have u35 := (R u99 Z1765 99)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u54 := (R u118 Z2734 118)
  have u97 := (R u113 (R u99 (R u65 Z1701 65) 99) 113)
  have good : Claims4 f s40241 := ⟨⟨⟨⟨⟨⟨(R u65 Z20 65),Z3456,Z7493,(R u65 Z20 65)⟩,⟨(R u68 Z1029 68),Z4670,(R u68 Z1029 68),(R u68 Z1029 68)⟩,⟨(R u68 Z1857 68),Z5412,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u112 Z2483 112),(R (R Z6463 u21 21) u85 85),(R u112 Z2483 112),(R u112 Z2483 112)⟩⟩,⟨⟨Z308,Z3701,Z7629,Z308⟩,⟨(R Z1305 u73 73),Z4875,(R Z1305 u73 73),(R Z1305 u73 73)⟩,⟨(R u48 Z2038 48),Z5635,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R (R u118 Z2786 118) u126 126),Z6909,(R (R u118 Z2786 118) u126 126),(R (R u118 Z2786 118) u126 126)⟩⟩,⟨⟨(R u75 (R (R Z562 u67 67) u73 73) 75),Z3881,(R u75 (R (R Z562 u67 67) u73 73) 75),(R u75 (R (R Z562 u67 67) u73 73) 75)⟩,⟨(R u96 Z1444 96),(R Z5071 u126 126),(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R (R Z2211 u11 11) u35 35),Z5801,(R (R Z2211 u11 11) u35 35),(R (R Z2211 u11 11) u35 35)⟩,⟨Z3005,Z7103,Z3005,Z3005⟩⟩,⟨⟨Z748,Z4318,Z748,Z748⟩,⟨(R u96 Z1606 96),Z5203,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨Z2343,Z6159,Z2343,Z2343⟩,⟨(R Z3184 u54 54),(R (R Z7234 u21 21) u85 85),(R Z3184 u54 54),(R Z3184 u54 54)⟩⟩⟩,⟨⟨⟨(R u68 Z180 68),Z3528,Z7525,(R u68 Z180 68)⟩,⟨(R u118 Z1141 118),Z4741,(R u118 Z1141 118),(R u118 Z1141 118)⟩,⟨Z1907,Z5520,Z1907,Z1907⟩,⟨(R u118 (R u113 Z2553 113) 118),Z6496,(R u118 (R u113 Z2553 113) 118),(R u118 (R u113 Z2553 113) 118)⟩⟩,⟨⟨(R Z348 u67 67),Z3763,(R (R Z7651 u21 21) u85 85),(R Z348 u67 67)⟩,⟨Z1337,Z4921,Z1337,Z1337⟩,⟨(R u112 Z2074 112),Z5689,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z2833,Z6968,Z2833,Z2833⟩⟩,⟨⟨Z628,(R Z4042 u126 126),Z628,Z628⟩,⟨(R Z1490 u21 21),Z5106,(R Z1490 u21 21),(R Z1490 u21 21)⟩,⟨Z2242,(R Z5848 u126 126),Z2242,Z2242⟩,⟨Z3044,Z7125,Z3044,Z3044⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4406,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u96 Z1647 96),Z5261,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2375 112),Z6212,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3260,Z7400,Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3613,(R (R Z7570 u21 21) u85 85),(R u65 Z231 65)⟩,⟨Z1201,Z4767,Z1201,Z1201⟩,⟨(R u118 Z1960 118),Z5543,(R u118 Z1960 118),(R u118 Z1960 118)⟩,⟨Z2670,Z6608,Z2670,Z2670⟩⟩,⟨⟨(R u68 Z392 68),Z3828,(R (R Z7682 u21 21) u85 85),(R u68 Z392 68)⟩,⟨Z1357,Z5007,Z1357,Z1357⟩,⟨Z2136,Z5727,Z2136,Z2136⟩,⟨(R u118 Z2879 118),Z6999,(R u118 Z2879 118),(R u118 Z2879 118)⟩⟩,⟨⟨(R Z665 u73 73),Z4134,(R Z665 u73 73),(R Z665 u73 73)⟩,⟨(R u32 Z1523 32),Z5143,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u112 Z2280 112),Z5943,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3080,Z7157,Z3080,Z3080⟩⟩,⟨⟨Z927,Z4470,Z927,Z927⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),Z5298,(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨(R u48 Z2410 48),Z6336,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3331,Z7422,Z3331,Z3331⟩⟩⟩,⟨⟨⟨Z283,Z3654,Z7591,Z283⟩,⟨(R u96 Z1242 96),Z4816,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u99 Z2009 99),Z5574,(R u99 Z2009 99),(R u99 Z2009 99)⟩,⟨(R u118 (R u113 Z2712 113) 118),Z6696,(R u118 (R u113 Z2712 113) 118),(R u118 (R u113 Z2712 113) 118)⟩⟩,⟨⟨Z500,Z3861,Z7751,Z500⟩,⟨Z1401,Z5048,Z1401,Z1401⟩,⟨Z2172,Z5761,Z2172,Z2172⟩,⟨Z2959,Z7075,Z2959,Z2959⟩⟩,⟨⟨Z706,Z4210,Z706,Z706⟩,⟨(R u32 Z1574 32),Z5167,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨Z2326,Z6096,Z2326,Z2326⟩,⟨Z3125,(R (R Z7203 u21 21) u85 85),Z3125,Z3125⟩⟩,⟨⟨Z991,Z4578,Z991,Z991⟩,⟨(R (R u99 (R (R Z1817 u67 67) u97 97) 99) u115 115),Z5372,(R (R u99 (R (R Z1817 u67 67) u97 97) 99) u115 115),(R (R u99 (R (R Z1817 u67 67) u97 97) 99) u115 115)⟩,⟨(R u48 Z2462 48),Z6412,(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3417,Z7449,Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3464,(R (R Z7504 u21 21) u85 85),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1037,Z4690,Z1037,Z1037⟩,⟨Z1871,Z5416,Z1871,Z1871⟩,⟨(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),(R (R Z6469 u21 21) u85 85),(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57)⟩⟩,⟨⟨Z320,Z3708,(R (R Z7636 u21 21) u85 85),Z320⟩,⟨Z1312,Z4900,Z1312,Z1312⟩,⟨(R u48 Z2045 48),Z5646,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2795,(R (R Z6934 u21 21) u85 85),Z2795,Z2795⟩⟩,⟨⟨(R (R Z586 u4 4) u11 11),Z3886,(R (R Z586 u4 4) u11 11),(R (R Z586 u4 4) u11 11)⟩,⟨(R u96 Z1451 96),Z5080,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u99 Z2223 99),(R Z5816 u126 126),(R u99 Z2223 99),(R u99 Z2223 99)⟩,⟨(R (R Z3020 u51 51) u57 57),(R (R Z7110 u21 21) u85 85),(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩⟩,⟨⟨(R u75 Z763 75),Z4346,(R u75 Z763 75),(R u75 Z763 75)⟩,⟨(R u32 Z1628 32),Z5225,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨Z2347,Z6174,Z2347,Z2347⟩,⟨Z3228,Z7240,Z3228,Z3228⟩⟩⟩,⟨⟨⟨(R u68 Z184 68),Z3553,Z7530,(R u68 Z184 68)⟩,⟨Z1173,Z4745,Z1173,Z1173⟩,⟨(R Z1922 u97 97),Z5525,(R Z1922 u97 97),(R Z1922 u97 97)⟩,⟨(R u113 Z2557 113),Z6532,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z353,Z3769,(R (R Z7664 u21 21) u85 85),Z353⟩,⟨Z1341,Z4926,Z1341,Z1341⟩,⟨(R (R Z2105 u9 9) u33 33),(R Z5700 u126 126),(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨(R Z2838 u115 115),(R (R Z6974 u21 21) u85 85),(R Z2838 u115 115),(R Z2838 u115 115)⟩⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z4070,(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,⟨Z1504,Z5111,Z1504,Z1504⟩,⟨(R u48 Z2249 48),(R Z5858 u126 126),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R Z3050 u115 115),Z7130,(R Z3050 u115 115),(R Z3050 u115 115)⟩⟩,⟨⟨Z883,Z4422,Z883,Z883⟩,⟨(R u96 Z1651 96),Z5265,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2387 112),Z6226,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨(R u48 (R u32 Z3274 32) 48),Z7407,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩⟩,⟨⟨⟨Z247,Z3617,(R (R Z7575 u21 21) u85 85),Z247⟩,⟨(R u32 Z1212 32),Z4775,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z1968,Z5550,Z1968,Z1968⟩,⟨Z2674,Z6628,Z2674,Z2674⟩⟩,⟨⟨Z471,Z3832,(R (R Z7686 u21 21) u85 85),Z471⟩,⟨Z1362,Z5017,Z1362,Z1362⟩,⟨Z2146,Z5733,Z2146,Z2146⟩,⟨(R u113 Z2924 113),Z7019,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R Z670 u73 73),Z4150,(R Z670 u73 73),(R Z670 u73 73)⟩,⟨(R u32 Z1533 32),Z5147,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u112 Z2287 112),Z6050,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3094,Z7162,Z3094,Z3094⟩⟩,⟨⟨Z934,Z4514,Z934,Z934⟩,⟨Z1752,Z5306,Z1752,Z1752⟩,⟨(R u112 Z2430 112),(R (R Z6353 u21 21) u85 85),(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3339,(R (R Z7427 u21 21) u85 85),Z3339,Z3339⟩⟩⟩,⟨⟨⟨Z287,Z3661,Z7596,Z287⟩,⟨Z1254,Z4822,Z1254,Z1254⟩,⟨(R u99 Z2015 99),Z5578,(R u99 Z2015 99),(R u99 Z2015 99)⟩,⟨(R u113 Z2724 113),Z6710,(R u113 Z2724 113),(R u113 Z2724 113)⟩⟩,⟨⟨Z505,Z3868,Z7764,Z505⟩,⟨(R u75 Z1406 75),Z5057,(R u75 Z1406 75),(R u75 Z1406 75)⟩,⟨Z2179,(R Z5772 u126 126),Z2179,Z2179⟩,⟨(R (R Z2970 u50 50) u57 57),Z7082,(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨Z718,(R Z4246 u126 126),Z718,Z718⟩,⟨(R u32 Z1578 32),Z5174,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2330,Z6115,Z2330,Z2330⟩,⟨Z3146,Z7212,Z3146,Z3146⟩⟩,⟨⟨(R Z1014 u4 4),(R Z4614 u126 126),(R Z1014 u4 4),(R Z1014 u4 4)⟩,⟨(R (R Z1843 u4 4) u35 35),(R Z5380 u126 126),(R (R Z1843 u4 4) u35 35),(R (R Z1843 u4 4) u35 35)⟩,⟨(R u48 Z2471 48),Z6428,(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3434,Z7468,Z3434,Z3434⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z66 65),Z3489,(R (R Z7509 u21 21) u85 85),(R u65 Z66 65)⟩,⟨(R (R Z1119 u21 21) u54 54),Z4706,(R (R Z1119 u21 21) u54 54),(R (R Z1119 u21 21) u54 54)⟩,⟨Z1885,Z5459,Z1885,Z1885⟩,⟨(R u113 Z2515 113),(R (R Z6481 u21 21) u85 85),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z334,Z3735,(R (R Z7641 u21 21) u85 85),Z334⟩,⟨Z1317,Z4908,Z1317,Z1317⟩,⟨(R u112 Z2058 112),Z5658,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2803,Z6945,Z2803,Z2803⟩⟩,⟨⟨(R u75 (R u68 Z593 68) 75),Z3990,(R u75 (R u68 Z593 68) 75),(R u75 (R u68 Z593 68) 75)⟩,⟨(R u96 Z1458 96),(R Z5086 u126 126),(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u75 Z2228 75),Z5832,(R u75 Z2228 75),(R u75 Z2228 75)⟩,⟨Z3026,(R (R Z7115 u21 21) u85 85),Z3026,Z3026⟩⟩,⟨⟨Z777,Z4374,Z777,Z777⟩,⟨(R u32 Z1638 32),Z5236,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u48 Z2351 48),(R (R Z6186 u21 21) u85 85),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3248,Z7256,Z3248,Z3248⟩⟩⟩,⟨⟨⟨(R u68 (R Z188 u67 67) 68),Z3560,Z7544,(R u68 (R Z188 u67 67) 68)⟩,⟨Z1192,Z4751,Z1192,Z1192⟩,⟨Z1931,(R Z5530 u126 126),Z1931,Z1931⟩,⟨Z2646,Z6548,Z2646,Z2646⟩⟩,⟨⟨Z377,Z3793,(R (R Z7669 u21 21) u85 85),Z377⟩,⟨Z1348,Z4932,Z1348,Z1348⟩,⟨Z2110,(R Z5705 u126 126),Z2110,Z2110⟩,⟨Z2865,(R (R Z6979 u21 21) u85 85),Z2865,Z2865⟩⟩,⟨⟨Z648,Z4098,Z648,Z648⟩,⟨(R Z1513 u85 85),Z5122,(R Z1513 u85 85),(R Z1513 u85 85)⟩,⟨(R u48 Z2259 48),Z5865,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3055,Z7135,Z3055,Z3055⟩⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z4438,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨(R u96 Z1655 96),Z5270,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u48 Z2402 48),Z6298,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨(R u112 (R u96 Z3300 96) 112),(R (R Z7411 u21 21) u85 85),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩⟩,⟨⟨⟨Z267,Z3632,Z7580,Z267⟩,⟨(R u32 Z1219 32),Z4789,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z1977,Z5563,Z1977,Z1977⟩,⟨(R Z2678 u115 115),Z6644,(R Z2678 u115 115),(R Z2678 u115 115)⟩⟩,⟨⟨(R (R Z480 u2 2) u9 9),Z3849,Z7696,(R (R Z480 u2 2) u9 9)⟩,⟨(R Z1385 u11 11),Z5030,(R Z1385 u11 11),(R Z1385 u11 11)⟩,⟨Z2162,(R Z5745 u126 126),Z2162,Z2162⟩,⟨(R u113 Z2933 113),(R (R Z7041 u21 21) u85 85),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z679,Z4166,Z679,Z679⟩,⟨(R u96 Z1547 96),Z5153,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2306,(R (R Z6054 u21 21) u85 85),Z2306,Z2306⟩,⟨Z3103,Z7172,Z3103,Z3103⟩⟩,⟨⟨(R u3 Z953 3),Z4530,(R u3 Z953 3),(R u3 Z953 3)⟩,⟨(R Z1760 u97 97),Z5330,(R Z1760 u97 97),(R Z1760 u97 97)⟩,⟨(R u112 Z2434 112),Z6388,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3392,(R (R Z7432 u21 21) u85 85),Z3392,Z3392⟩⟩⟩,⟨⟨⟨Z292,Z3670,Z7609,Z292⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z4854,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨Z2019,(R Z5582 u126 126),Z2019,Z2019⟩,⟨(R u118 Z2772 118),Z6890,(R u118 Z2772 118),(R u118 Z2772 118)⟩⟩,⟨⟨(R Z509 u73 73),Z3873,Z7804,(R Z509 u73 73)⟩,⟨(R u32 Z1419 32),Z5062,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2183,Z5782,Z2183,Z2183⟩,⟨Z2988,Z7088,Z2988,Z2988⟩⟩,⟨⟨Z723,Z4278,Z723,Z723⟩,⟨(R u32 Z1582 32),Z5184,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨Z2334,(R (R Z6124 u21 21) u85 85),Z2334,Z2334⟩,⟨(R Z3155 u126 126),Z7219,(R Z3155 u126 126),(R Z3155 u126 126)⟩⟩,⟨⟨Z1019,Z4634,Z1019,Z1019⟩,⟨(R u99 Z1847 99),(R Z5395 u126 126),(R u99 Z1847 99),(R u99 Z1847 99)⟩,⟨(R u112 Z2475 112),Z6448,(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3441,Z7478,Z3441,Z3441⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z70 65),Z3506,Z7515,(R u65 Z70 65)⟩,⟨(R u118 Z1137 118),(R Z4730 u126 126),(R u118 Z1137 118),(R u118 Z1137 118)⟩,⟨(R (R Z1897 u5 5) u33 33),(R Z5508 u126 126),(R (R Z1897 u5 5) u33 33),(R (R Z1897 u5 5) u33 33)⟩,⟨(R u118 (R u113 Z2549 113) 118),(R (R Z6488 u21 21) u85 85),(R u118 (R u113 Z2549 113) 118),(R u118 (R u113 Z2549 113) 118)⟩⟩,⟨⟨Z341,Z3759,(R (R Z7646 u21 21) u85 85),Z341⟩,⟨Z1330,Z4916,Z1330,Z1330⟩,⟨(R u112 Z2067 112),Z5679,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z2821,Z6960,Z2821,Z2821⟩⟩,⟨⟨(R u68 Z606 68),Z4018,(R u68 Z606 68),(R u68 Z606 68)⟩,⟨Z1478,Z5097,Z1478,Z1478⟩,⟨(R u99 Z2232 99),(R Z5837 u126 126),(R u99 Z2232 99),(R u99 Z2232 99)⟩,⟨Z3032,Z7120,Z3032,Z3032⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4390,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u96 Z1643 96),Z5253,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2361 48),Z6196,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3252,Z7269,Z3252,Z3252⟩⟩⟩,⟨⟨⟨(R u68 (R Z192 u67 67) 68),Z3572,Z7563,(R u68 (R Z192 u67 67) 68)⟩,⟨(R Z1197 u85 85),Z4758,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R u118 Z1953 118),Z5538,(R u118 Z1953 118),(R u118 Z1953 118)⟩,⟨(R (R Z2650 u50 50) u51 51),Z6561,(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩⟩,⟨⟨Z382,Z3820,(R (R Z7674 u21 21) u85 85),Z382⟩,⟨Z1353,Z4960,Z1353,Z1353⟩,⟨(R (R Z2131 u73 73) u97 97),(R Z5715 u126 126),(R (R Z2131 u73 73) u97 97),(R (R Z2131 u73 73) u97 97)⟩,⟨(R u118 Z2870 118),Z6985,(R u118 Z2870 118),(R u118 Z2870 118)⟩⟩,⟨⟨Z658,(R Z4114 u126 126),Z658,Z658⟩,⟨(R Z1517 u85 85),Z5138,(R Z1517 u85 85),(R Z1517 u85 85)⟩,⟨(R u112 Z2273 112),(R Z5871 u126 126),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3073,Z7151,Z3073,Z3073⟩⟩,⟨⟨Z922,Z4454,Z922,Z922⟩,⟨Z1712,Z5280,Z1712,Z1712⟩,⟨(R u48 Z2406 48),(R (R Z6304 u21 21) u85 85),(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3322,Z7416,Z3322,Z3322⟩⟩⟩,⟨⟨⟨Z276,Z3639,Z7586,Z276⟩,⟨(R u96 Z1235 96),Z4798,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R Z2002 u35 35),Z5568,(R Z2002 u35 35),(R Z2002 u35 35)⟩,⟨(R u49 Z2692 49),Z6664,(R u49 Z2692 49),(R u49 Z2692 49)⟩⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z3855,Z7717,(R (R Z484 u2 2) u9 9)⟩,⟨(R u75 Z1396 75),Z5039,(R u75 Z1396 75),(R u75 Z1396 75)⟩,⟨Z2168,(R Z5750 u126 126),Z2168,Z2168⟩,⟨(R u113 Z2939 113),Z7050,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z697,(R Z4182 u126 126),Z697,Z697⟩,⟨(R u96 Z1559 96),Z5160,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2313,Z6074,Z2313,Z2313⟩,⟨Z3109,Z7199,Z3109,Z3109⟩⟩,⟨⟨(R (R Z986 u67 67) u115 115),(R Z4546 u126 126),(R (R Z986 u67 67) u115 115),(R (R Z986 u67 67) u115 115)⟩,⟨(R u99 Z1796 99),Z5339,(R u99 Z1796 99),(R u99 Z1796 99)⟩,⟨(R u48 Z2456 48),(R (R Z6401 u21 21) u85 85),(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3397,Z7441,Z3397,Z3397⟩⟩⟩,⟨⟨⟨Z296,Z3677,Z7619,Z296⟩,⟨Z1287,Z4864,Z1287,Z1287⟩,⟨Z2023,(R Z5586 u126 126),Z2023,Z2023⟩,⟨(R (R u118 Z2782 118) u126 126),Z6897,(R (R u118 Z2782 118) u126 126),(R (R u118 Z2782 118) u126 126)⟩⟩,⟨⟨(R u75 Z548 75),Z3877,Z7816,(R u75 Z548 75)⟩,⟨(R u32 Z1430 32),Z5066,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2187,Z5787,Z2187,Z2187⟩,⟨Z2996,Z7094,Z2996,Z2996⟩⟩,⟨⟨Z740,Z4294,Z740,Z740⟩,⟨(R u96 Z1602 96),Z5189,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨Z2339,Z6132,Z2339,Z2339⟩,⟨(R Z3179 u54 54),(R (R Z7228 u21 21) u85 85),(R Z3179 u54 54),(R Z3179 u54 54)⟩⟩,⟨⟨Z1024,Z4654,Z1024,Z1024⟩,⟨(R u99 Z1852 99),Z5404,(R u99 Z1852 99),(R u99 Z1852 99)⟩,⟨(R u112 Z2479 112),(R (R Z6453 u21 21) u85 85),(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3449,Z7488,Z3449,Z3449⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3460,Z7494,(R u65 Z22 65)⟩,⟨(R u68 Z1031 68),Z4674,(R u68 Z1031 68),(R u68 Z1031 68)⟩,⟨(R u68 Z1859 68),(R Z5413 u126 126),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u112 Z2484 112),(R (R Z6464 u21 21) u85 85),(R u112 Z2484 112),(R u112 Z2484 112)⟩⟩,⟨⟨Z309,Z3703,Z7632,Z309⟩,⟨(R Z1306 u73 73),Z4878,(R Z1306 u73 73),(R Z1306 u73 73)⟩,⟨(R u48 Z2039 48),Z5640,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2787,Z6910,Z2787,Z2787⟩⟩,⟨⟨(R u75 (R Z563 u67 67) 75),Z3883,(R u75 (R Z563 u67 67) 75),(R u75 (R Z563 u67 67) 75)⟩,⟨(R u96 Z1445 96),Z5072,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R Z2212 u11 11),Z5810,(R Z2212 u11 11),(R Z2212 u11 11)⟩,⟨Z3006,Z7104,Z3006,Z3006⟩⟩,⟨⟨(R Z749 u11 11),Z4326,(R Z749 u11 11),(R Z749 u11 11)⟩,⟨(R u96 Z1607 96),Z5211,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨Z2344,Z6160,Z2344,Z2344⟩,⟨Z3211,(R (R Z7235 u21 21) u85 85),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u68 Z181 68),Z3531,Z7527,(R u68 Z181 68)⟩,⟨(R Z1142 u85 85),Z4742,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R Z1918 u97 97),Z5521,(R Z1918 u97 97),(R Z1918 u97 97)⟩,⟨(R u118 (R u113 Z2554 113) 118),Z6504,(R u118 (R u113 Z2554 113) 118),(R u118 (R u113 Z2554 113) 118)⟩⟩,⟨⟨(R Z349 u67 67),Z3764,(R (R Z7660 u21 21) u85 85),(R Z349 u67 67)⟩,⟨Z1338,Z4922,Z1338,Z1338⟩,⟨(R u112 Z2076 112),Z5690,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R Z2834 u115 115),Z6969,(R Z2834 u115 115),(R Z2834 u115 115)⟩⟩,⟨⟨Z634,Z4050,Z634,Z634⟩,⟨Z1498,Z5107,Z1498,Z1498⟩,⟨(R u48 Z2243 48),Z5849,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨(R Z3046 u115 115),Z7126,(R Z3046 u115 115),(R Z3046 u115 115)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4410,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u96 Z1648 96),Z5262,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2376 112),Z6220,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3261,Z7401,Z3261,Z3261⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3614,(R (R Z7571 u21 21) u85 85),(R u65 Z233 65)⟩,⟨(R u32 Z1203 32),Z4769,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R u118 Z1962 118),Z5544,(R u118 Z1962 118),(R u118 Z1962 118)⟩,⟨Z2671,Z6616,Z2671,Z2671⟩⟩,⟨⟨(R u68 Z398 68),Z3829,(R (R Z7683 u21 21) u85 85),(R u68 Z398 68)⟩,⟨Z1358,Z5013,Z1358,Z1358⟩,⟨Z2140,Z5728,Z2140,Z2140⟩,⟨(R u118 Z2882 118),Z7000,(R u118 Z2882 118),(R u118 Z2882 118)⟩⟩,⟨⟨(R Z666 u73 73),Z4138,(R Z666 u73 73),(R Z666 u73 73)⟩,⟨(R u32 Z1530 32),Z5144,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u112 Z2281 112),Z6030,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3081,Z7159,Z3081,Z3081⟩⟩,⟨⟨Z930,Z4494,Z930,Z930⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),Z5303,(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨(R u48 Z2411 48),Z6340,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3333,(R (R Z7423 u21 21) u85 85),Z3333,Z3333⟩⟩⟩,⟨⟨⟨Z284,Z3656,Z7593,Z284⟩,⟨(R u96 Z1244 96),Z4817,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u99 Z2010 99),(R Z5575 u126 126),(R u99 Z2010 99),(R u99 Z2010 99)⟩,⟨(R u118 (R u113 Z2713 113) 118),Z6700,(R u118 (R u113 Z2713 113) 118),(R u118 (R u113 Z2713 113) 118)⟩⟩,⟨⟨Z501,Z3862,Z7755,Z501⟩,⟨(R u75 Z1402 75),(R Z5052 u126 126),(R u75 Z1402 75),(R u75 Z1402 75)⟩,⟨Z2176,Z5764,Z2176,Z2176⟩,⟨Z2962,Z7078,Z2962,Z2962⟩⟩,⟨⟨Z714,Z4222,Z714,Z714⟩,⟨(R u32 Z1575 32),Z5168,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2327,Z6098,Z2327,Z2327⟩,⟨(R Z3130 u57 57),Z7205,(R Z3130 u57 57),(R Z3130 u57 57)⟩⟩,⟨⟨Z993,(R Z4582 u126 126),Z993,Z993⟩,⟨Z1818,Z5374,Z1818,Z1818⟩,⟨(R u48 Z2465 48),Z6418,(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3418,Z7450,Z3418,Z3418⟩⟩⟩⟩,⟨⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3465,(R (R Z7505 u21 21) u85 85),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1095,Z4694,Z1095,Z1095⟩,⟨Z1873,(R Z5417 u126 126),Z1873,Z1873⟩,⟨(R u113 Z2507 113),(R (R Z6472 u21 21) u85 85),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z328,Z3710,(R (R Z7637 u21 21) u85 85),Z328⟩,⟨Z1314,Z4902,Z1314,Z1314⟩,⟨(R u48 Z2047 48),Z5649,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2796,Z6939,Z2796,Z2796⟩⟩,⟨⟨(R Z588 u11 11),Z3974,(R Z588 u11 11),(R Z588 u11 11)⟩,⟨(R u96 Z1452 96),Z5081,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u99 (R u75 Z2224 75) 99),Z5819,(R u99 (R u75 Z2224 75) 99),(R u99 (R u75 Z2224 75) 99)⟩,⟨(R (R Z3021 u51 51) u57 57),(R (R Z7111 u21 21) u85 85),(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩⟩,⟨⟨(R u75 Z767 75),Z4350,(R u75 Z767 75),(R u75 Z767 75)⟩,⟨(R u32 Z1629 32),Z5230,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨Z2348,Z6178,Z2348,Z2348⟩,⟨Z3234,Z7249,Z3234,Z3234⟩⟩⟩,⟨⟨⟨(R u68 Z185 68),Z3555,Z7539,(R u68 Z185 68)⟩,⟨Z1180,Z4746,Z1180,Z1180⟩,⟨(R Z1923 u97 97),Z5526,(R Z1923 u97 97),(R Z1923 u97 97)⟩,⟨(R u113 Z2558 113),Z6540,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z356,Z3771,(R (R Z7665 u21 21) u85 85),Z356⟩,⟨Z1342,Z4927,Z1342,Z1342⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),Z5701,(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨(R Z2839 u115 115),(R (R Z6975 u21 21) u85 85),(R Z2839 u115 115),(R Z2839 u115 115)⟩⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z4078,(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,⟨Z1505,Z5114,Z1505,Z1505⟩,⟨(R u48 Z2253 48),Z5859,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨(R Z3051 u115 115),Z7131,(R Z3051 u115 115),(R Z3051 u115 115)⟩⟩,⟨⟨Z894,Z4426,Z894,Z894⟩,⟨(R u96 Z1652 96),(R Z5266 u126 126),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2389 112),Z6228,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨(R u48 (R u32 Z3280 32) 48),Z7408,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩⟩,⟨⟨⟨Z261,Z3618,(R (R Z7576 u21 21) u85 85),Z261⟩,⟨(R u32 Z1215 32),Z4777,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u118 Z1969 118),Z5558,(R u118 Z1969 118),(R u118 Z1969 118)⟩,⟨(R Z2675 u115 115),Z6632,(R Z2675 u115 115),(R Z2675 u115 115)⟩⟩,⟨⟨Z472,Z3842,(R (R Z7687 u21 21) u85 85),Z472⟩,⟨Z1371,(R Z5019 u126 126),Z1371,Z1371⟩,⟨Z2156,Z5742,Z2156,Z2156⟩,⟨(R u113 Z2927 113),Z7020,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z671,Z4154,Z671,Z671⟩,⟨(R u32 Z1534 32),Z5149,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2295,Z6051,Z2295,Z2295⟩,⟨Z3099,Z7167,Z3099,Z3099⟩⟩,⟨⟨Z936,Z4518,Z936,Z936⟩,⟨Z1755,Z5309,Z1755,Z1755⟩,⟨(R u112 Z2431 112),(R (R Z6356 u21 21) u85 85),(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3341,(R (R Z7428 u21 21) u85 85),Z3341,Z3341⟩⟩⟩,⟨⟨⟨Z288,Z3665,Z7605,Z288⟩,⟨Z1255,Z4825,Z1255,Z1255⟩,⟨(R u99 Z2016 99),(R Z5579 u126 126),(R u99 Z2016 99),(R u99 Z2016 99)⟩,⟨(R u118 Z2763 118),Z6712,(R u118 Z2763 118),(R u118 Z2763 118)⟩⟩,⟨⟨(R Z506 u73 73),Z3869,Z7768,(R Z506 u73 73)⟩,⟨Z1408,Z5058,Z1408,Z1408⟩,⟨Z2180,(R Z5777 u126 126),Z2180,Z2180⟩,⟨(R (R Z2971 u50 50) u57 57),(R (R Z7083 u21 21) u85 85),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨Z719,Z4258,Z719,Z719⟩,⟨(R u32 Z1579 32),(R Z5176 u126 126),(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨Z2331,Z6120,Z2331,Z2331⟩,⟨(R Z3152 u126 126),Z7214,(R Z3152 u126 126),(R Z3152 u126 126)⟩⟩,⟨⟨(R Z1015 u4 4),Z4618,(R Z1015 u4 4),(R Z1015 u4 4)⟩,⟨(R Z1844 u4 4),Z5381,(R Z1844 u4 4),(R Z1844 u4 4)⟩,⟨(R u112 Z2472 112),Z6440,(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3436,Z7471,Z3436,Z3436⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z3493,(R (R Z7510 u21 21) u85 85),(R u65 Z67 65)⟩,⟨(R Z1121 u54 54),(R Z4714 u126 126),(R Z1121 u54 54),(R Z1121 u54 54)⟩,⟨(R Z1892 u33 33),Z5474,(R Z1892 u33 33),(R Z1892 u33 33)⟩,⟨(R u113 Z2517 113),(R (R Z6482 u21 21) u85 85),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z335,Z3739,(R (R Z7642 u21 21) u85 85),Z335⟩,⟨Z1322,Z4910,Z1322,Z1322⟩,⟨(R u112 Z2061 112),(R Z5661 u126 126),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2807,Z6946,Z2807,Z2807⟩⟩,⟨⟨(R u75 (R u68 Z599 68) 75),Z3994,(R u75 (R u68 Z599 68) 75),(R u75 (R u68 Z599 68) 75)⟩,⟨Z1466,Z5087,Z1466,Z1466⟩,⟨(R u99 Z2229 99),(R Z5833 u126 126),(R u99 Z2229 99),(R u99 Z2229 99)⟩,⟨Z3028,(R (R Z7116 u21 21) u85 85),Z3028,Z3028⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4378,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u32 Z1639 32),Z5240,(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨(R u48 Z2352 48),(R (R Z6188 u21 21) u85 85),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3249,Z7265,Z3249,Z3249⟩⟩⟩,⟨⟨⟨(R u68 (R Z189 u67 67) 68),Z3561,Z7545,(R u68 (R Z189 u67 67) 68)⟩,⟨Z1193,Z4752,Z1193,Z1193⟩,⟨(R Z1948 u54 54),Z5531,(R Z1948 u54 54),(R Z1948 u54 54)⟩,⟨Z2647,Z6556,Z2647,Z2647⟩⟩,⟨⟨(R Z378 u4 4),Z3794,(R (R Z7670 u21 21) u85 85),(R Z378 u4 4)⟩,⟨Z1349,Z4934,Z1349,Z1349⟩,⟨Z2112,Z5706,Z2112,Z2112⟩,⟨(R Z2866 u54 54),(R (R Z6980 u21 21) u85 85),(R Z2866 u54 54),(R Z2866 u54 54)⟩⟩,⟨⟨Z652,Z4102,Z652,Z652⟩,⟨(R Z1514 u85 85),Z5127,(R Z1514 u85 85),(R Z1514 u85 85)⟩,⟨(R u48 Z2260 48),(R Z5866 u126 126),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3056,Z7136,Z3056,Z3056⟩⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z4442,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨(R u96 Z1656 96),Z5272,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u48 Z2403 48),Z6300,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨(R u112 (R u96 Z3309 96) 112),Z7412,(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩⟩,⟨⟨⟨(R (R Z268 u2 2) u5 5),Z3633,Z7582,(R (R Z268 u2 2) u5 5)⟩,⟨(R u32 Z1221 32),Z4791,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z1993,(R Z5564 u126 126),Z1993,Z1993⟩,⟨(R Z2679 u115 115),Z6648,(R Z2679 u115 115),(R Z2679 u115 115)⟩⟩,⟨⟨(R (R Z481 u2 2) u9 9),Z3850,Z7706,(R (R Z481 u2 2) u9 9)⟩,⟨Z1388,Z5032,Z1388,Z1388⟩,⟨Z2164,Z5746,Z2164,Z2164⟩,⟨(R u113 Z2934 113),Z7043,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z680,Z4170,Z680,Z680⟩,⟨(R u96 Z1548 96),(R Z5155 u126 126),(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2307,(R (R Z6056 u21 21) u85 85),Z2307,Z2307⟩,⟨Z3104,Z7188,Z3104,Z3104⟩⟩,⟨⟨(R (R Z958 u17 17) u51 51),Z4534,(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨(R Z1761 u97 97),Z5333,(R Z1761 u97 97),(R Z1761 u97 97)⟩,⟨(R u112 Z2435 112),Z6390,(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3393,(R (R Z7433 u21 21) u85 85),Z3393,Z3393⟩⟩⟩,⟨⟨⟨Z293,Z3672,Z7611,Z293⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z4860,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨(R u99 Z2020 99),Z5583,(R u99 Z2020 99),(R u99 Z2020 99)⟩,⟨(R u118 Z2773 118),Z6891,(R u118 Z2773 118),(R u118 Z2773 118)⟩⟩,⟨⟨(R Z510 u73 73),Z3874,Z7807,(R Z510 u73 73)⟩,⟨(R u32 Z1420 32),Z5063,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2184,(R Z5784 u126 126),Z2184,Z2184⟩,⟨(R Z2993 u126 126),Z7089,(R Z2993 u126 126),(R Z2993 u126 126)⟩⟩,⟨⟨Z724,Z4282,Z724,Z724⟩,⟨(R u96 Z1599 96),(R Z5185 u126 126),(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨Z2335,Z6127,Z2335,Z2335⟩,⟨(R Z3156 u126 126),Z7220,(R Z3156 u126 126),(R Z3156 u126 126)⟩⟩,⟨⟨(R u68 Z1021 68),(R Z4642 u126 126),(R u68 Z1021 68),(R u68 Z1021 68)⟩,⟨(R u99 (R u68 Z1848 68) 99),Z5400,(R u99 (R u68 Z1848 68) 99),(R u99 (R u68 Z1848 68) 99)⟩,⟨(R u112 Z2476 112),(R (R Z6449 u21 21) u85 85),(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3445,Z7485,Z3445,Z3445⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),Z3510,Z7521,(R u65 Z71 65)⟩,⟨Z1138,Z4733,Z1138,Z1138⟩,⟨Z1899,Z5514,Z1899,Z1899⟩,⟨(R u113 Z2550 113),(R (R Z6489 u21 21) u85 85),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z342,Z3760,(R (R Z7648 u21 21) u85 85),Z342⟩,⟨Z1333,Z4918,Z1333,Z1333⟩,⟨(R u112 Z2070 112),Z5680,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z2822,Z6961,Z2822,Z2822⟩⟩,⟨⟨Z618,Z4026,Z618,Z618⟩,⟨Z1479,(R Z5100 u126 126),Z1479,Z1479⟩,⟨(R u99 (R u75 Z2233 75) 99),Z5839,(R u99 (R u75 Z2233 75) 99),(R u99 (R u75 Z2233 75) 99)⟩,⟨Z3035,Z7121,Z3035,Z3035⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4394,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u96 Z1644 96),Z5258,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2362 48),Z6206,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3253,Z7271,Z3253,Z3253⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3589,Z7565,(R u65 Z221 65)⟩,⟨(R Z1198 u85 85),Z4760,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨Z1955,Z5539,Z1955,Z1955⟩,⟨(R (R Z2651 u50 50) u51 51),Z6564,(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩⟩,⟨⟨(R u68 Z385 68),Z3821,(R (R Z7675 u21 21) u85 85),(R u68 Z385 68)⟩,⟨Z1354,Z4978,Z1354,Z1354⟩,⟨(R (R Z2133 u73 73) u97 97),Z5716,(R (R Z2133 u73 73) u97 97),(R (R Z2133 u73 73) u97 97)⟩,⟨Z2872,Z6989,Z2872,Z2872⟩⟩,⟨⟨Z659,Z4122,Z659,Z659⟩,⟨(R Z1518 u85 85),Z5139,(R Z1518 u85 85),(R Z1518 u85 85)⟩,⟨(R u112 Z2274 112),(R Z5872 u126 126),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3075,Z7154,Z3075,Z3075⟩⟩,⟨⟨Z923,Z4458,Z923,Z923⟩,⟨Z1723,Z5284,Z1723,Z1723⟩,⟨(R u48 Z2407 48),Z6320,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3324,Z7419,Z3324,Z3324⟩⟩⟩,⟨⟨⟨Z277,Z3641,Z7587,Z277⟩,⟨(R u96 Z1236 96),Z4799,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u99 Z2004 99),Z5569,(R u99 Z2004 99),(R u99 Z2004 99)⟩,⟨(R u49 Z2693 49),Z6668,(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨Z497,Z3856,Z7729,Z497⟩,⟨Z1397,(R Z5040 u126 126),Z1397,Z1397⟩,⟨Z2169,Z5751,Z2169,Z2169⟩,⟨Z2942,Z7068,Z2942,Z2942⟩⟩,⟨⟨Z702,Z4186,Z702,Z702⟩,⟨(R Z1570 u126 126),(R Z5163 u126 126),(R Z1570 u126 126),(R Z1570 u126 126)⟩,⟨Z2314,Z6080,Z2314,Z2314⟩,⟨Z3114,Z7200,Z3114,Z3114⟩⟩,⟨⟨(R (R Z988 u67 67) u115 115),Z4550,(R (R Z988 u67 67) u115 115),(R (R Z988 u67 67) u115 115)⟩,⟨(R (R u99 (R Z1812 u97 97) 99) u115 115),Z5362,(R (R u99 (R Z1812 u97 97) 99) u115 115),(R (R u99 (R Z1812 u97 97) 99) u115 115)⟩,⟨(R u48 Z2457 48),(R (R Z6402 u21 21) u85 85),(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3399,Z7442,Z3399,Z3399⟩⟩⟩,⟨⟨⟨Z298,Z3684,Z7620,Z298⟩,⟨Z1293,Z4867,Z1293,Z1293⟩,⟨Z2027,Z5597,Z2027,Z2027⟩,⟨(R u118 Z2783 118),Z6904,(R u118 Z2783 118),(R u118 Z2783 118)⟩⟩,⟨⟨(R u75 Z557 75),Z3878,Z7817,(R u75 Z557 75)⟩,⟨(R u32 Z1431 32),Z5068,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2188,(R Z5788 u126 126),Z2188,Z2188⟩,⟨(R Z2997 u126 126),(R (R Z7095 u21 21) u85 85),(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨(R Z745 u11 11),Z4298,(R Z745 u11 11),(R Z745 u11 11)⟩,⟨(R u96 Z1603 96),Z5191,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨Z2340,Z6148,Z2340,Z2340⟩,⟨(R Z3180 u54 54),(R (R Z7230 u21 21) u85 85),(R Z3180 u54 54),(R Z3180 u54 54)⟩⟩,⟨⟨(R u68 Z1025 68),Z4658,(R u68 Z1025 68),(R u68 Z1025 68)⟩,⟨(R u99 (R u68 Z1853 68) 99),(R Z5406 u126 126),(R u99 (R u68 Z1853 68) 99),(R u99 (R u68 Z1853 68) 99)⟩,⟨(R u112 Z2480 112),(R (R Z6454 u21 21) u85 85),(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3451,(R (R Z7489 u21 21) u85 85),Z3451,Z3451⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z29 65),Z3462,(R (R Z7501 u21 21) u85 85),(R u65 Z29 65)⟩,⟨(R u68 Z1034 68),Z4678,(R u68 Z1034 68),(R u68 Z1034 68)⟩,⟨(R u68 Z1860 68),Z5414,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u112 Z2485 112),(R (R Z6465 u21 21) u85 85),(R u112 Z2485 112),(R u112 Z2485 112)⟩⟩,⟨⟨Z310,Z3704,(R (R Z7633 u21 21) u85 85),Z310⟩,⟨Z1307,Z4885,Z1307,Z1307⟩,⟨(R u48 Z2041 48),Z5644,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z2789,Z6915,Z2789,Z2789⟩⟩,⟨⟨(R u75 (R (R Z564 u67 67) u73 73) 75),Z3884,(R u75 (R (R Z564 u67 67) u73 73) 75),(R u75 (R (R Z564 u67 67) u73 73) 75)⟩,⟨(R u96 Z1446 96),Z5077,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u99 Z2217 99),Z5813,(R u99 Z2217 99),(R u99 Z2217 99)⟩,⟨Z3009,(R (R Z7107 u21 21) u85 85),Z3009,Z3009⟩⟩,⟨⟨(R u75 Z761 75),Z4334,(R u75 Z761 75),(R u75 Z761 75)⟩,⟨(R u96 Z1608 96),Z5217,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨Z2345,Z6164,Z2345,Z2345⟩,⟨Z3222,(R (R Z7236 u21 21) u85 85),Z3222,Z3222⟩⟩⟩,⟨⟨⟨(R u68 Z182 68),Z3533,Z7528,(R u68 Z182 68)⟩,⟨Z1148,Z4743,Z1148,Z1148⟩,⟨(R Z1919 u97 97),Z5522,(R Z1919 u97 97),(R Z1919 u97 97)⟩,⟨(R u118 (R u113 Z2555 113) 118),Z6512,(R u118 (R u113 Z2555 113) 118),(R u118 (R u113 Z2555 113) 118)⟩⟩,⟨⟨(R Z351 u67 67),Z3765,(R (R Z7661 u21 21) u85 85),(R Z351 u67 67)⟩,⟨Z1339,Z4923,Z1339,Z1339⟩,⟨Z2083,Z5692,Z2083,Z2083⟩,⟨(R Z2835 u115 115),(R (R Z6971 u21 21) u85 85),(R Z2835 u115 115),(R Z2835 u115 115)⟩⟩,⟨⟨(R (R Z639 u5 5) u9 9),Z4054,(R (R Z639 u5 5) u9 9),(R (R Z639 u5 5) u9 9)⟩,⟨Z1499,Z5108,Z1499,Z1499⟩,⟨(R u48 Z2247 48),Z5851,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨(R Z3047 u115 115),Z7127,(R Z3047 u115 115),(R Z3047 u115 115)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4414 u126 126),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u96 Z1649 96),Z5263,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2378 112),Z6222,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3262,Z7403,Z3262,Z3262⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3615,(R (R Z7572 u21 21) u85 85),(R u65 Z238 65)⟩,⟨(R u32 Z1209 32),Z4773,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u118 Z1966 118),Z5547,(R u118 Z1966 118),(R u118 Z1966 118)⟩,⟨Z2672,Z6620,Z2672,Z2672⟩⟩,⟨⟨Z403,Z3830,(R (R Z7684 u21 21) u85 85),Z403⟩,⟨Z1359,Z5014,Z1359,Z1359⟩,⟨Z2144,(R Z5730 u126 126),Z2144,Z2144⟩,⟨Z2891,Z7009,Z2891,Z2891⟩⟩,⟨⟨(R Z667 u73 73),Z4142,(R Z667 u73 73),(R Z667 u73 73)⟩,⟨(R u32 Z1531 32),Z5145,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u112 Z2285 112),Z6036,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3092,Z7160,Z3092,Z3092⟩⟩,⟨⟨Z932,(R Z4506 u126 126),Z932,Z932⟩,⟨Z1749,Z5304,Z1749,Z1749⟩,⟨(R u112 Z2428 112),Z6348,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3335,(R (R Z7424 u21 21) u85 85),Z3335,Z3335⟩⟩⟩,⟨⟨⟨Z285,Z3658,Z7594,Z285⟩,⟨(R u96 Z1245 96),Z4819,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2013,Z5576,Z2013,Z2013⟩,⟨(R u113 Z2718 113),Z6704,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z502,Z3863,Z7758,Z502⟩,⟨(R u75 Z1403 75),Z5053,(R u75 Z1403 75),(R u75 Z1403 75)⟩,⟨Z2177,Z5770,Z2177,Z2177⟩,⟨Z2965,Z7080,Z2965,Z2965⟩⟩,⟨⟨Z715,Z4230,Z715,Z715⟩,⟨(R u32 Z1576 32),Z5171,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2328,Z6112,Z2328,Z2328⟩,⟨(R Z3131 u57 57),Z7207,(R Z3131 u57 57),(R Z3131 u57 57)⟩⟩,⟨⟨Z1002,Z4590,Z1002,Z1002⟩,⟨Z1830,Z5376,Z1830,Z1830⟩,⟨(R u48 Z2468 48),Z6420,(R u48 Z2468 48),(R u48 Z2468 48)⟩,⟨Z3420,Z7452,Z3420,Z3420⟩⟩⟩⟩,⟨⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3467,(R (R Z7506 u21 21) u85 85),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1107,Z4698,Z1107,Z1107⟩,⟨Z1874,Z5422,Z1874,Z1874⟩,⟨(R u113 Z2508 113),(R (R Z6477 u21 21) u85 85),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z329,Z3716,(R (R Z7639 u21 21) u85 85),Z329⟩,⟨Z1315,(R Z4903 u126 126),Z1315,Z1315⟩,⟨(R u48 Z2048 48),Z5651,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2797,Z6943,Z2797,Z2797⟩⟩,⟨⟨(R (R Z590 u4 4) u11 11),Z3978,(R (R Z590 u4 4) u11 11),(R (R Z590 u4 4) u11 11)⟩,⟨(R u96 Z1456 96),Z5082,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u75 Z2225 75),(R Z5830 u126 126),(R u75 Z2225 75),(R u75 Z2225 75)⟩,⟨(R (R Z3023 u51 51) u57 57),(R (R Z7112 u21 21) u85 85),(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨(R u75 Z768 75),(R Z4362 u126 126),(R u75 Z768 75),(R u75 Z768 75)⟩,⟨(R u32 Z1633 32),Z5231,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u48 Z2349 48),Z6180,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3235,Z7250,Z3235,Z3235⟩⟩⟩,⟨⟨⟨(R u68 Z186 68),Z3557,Z7542,(R u68 Z186 68)⟩,⟨Z1181,Z4748,Z1181,Z1181⟩,⟨Z1924,Z5528,Z1924,Z1924⟩,⟨Z2628,Z6542,Z2628,Z2628⟩⟩,⟨⟨Z357,Z3773,(R (R Z7666 u21 21) u85 85),Z357⟩,⟨Z1343,Z4930,Z1343,Z1343⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),Z5702,(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨Z2840,(R (R Z6976 u21 21) u85 85),Z2840,Z2840⟩⟩,⟨⟨Z646,Z4086,Z646,Z646⟩,⟨Z1508,Z5116,Z1508,Z1508⟩,⟨(R u48 Z2254 48),(R Z5862 u126 126),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3052,Z7133,Z3052,Z3052⟩⟩,⟨⟨(R (R Z904 u2 2) u17 17),Z4430,(R (R Z904 u2 2) u17 17),(R (R Z904 u2 2) u17 17)⟩,⟨(R u96 Z1653 96),Z5267,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R Z2399 u126 126),Z6230,(R Z2399 u126 126),(R Z2399 u126 126)⟩,⟨(R u48 (R u32 Z3283 32) 48),Z7409,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩⟩,⟨⟨⟨Z262,Z3619,(R (R Z7577 u21 21) u85 85),Z262⟩,⟨(R u32 Z1216 32),Z4778,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u118 Z1970 118),Z5559,(R u118 Z1970 118),(R u118 Z1970 118)⟩,⟨(R Z2676 u115 115),Z6640,(R Z2676 u115 115),(R Z2676 u115 115)⟩⟩,⟨⟨Z475,Z3847,Z7689,Z475⟩,⟨Z1375,Z5028,Z1375,Z1375⟩,⟨Z2159,Z5743,Z2159,Z2159⟩,⟨(R u113 Z2928 113),Z7021,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z676,Z4158,Z676,Z676⟩,⟨(R u32 Z1535 32),Z5150,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2300,Z6052,Z2300,Z2300⟩,⟨Z3100,Z7169,Z3100,Z3100⟩⟩,⟨⟨Z941,Z4522,Z941,Z941⟩,⟨Z1756,(R Z5312 u126 126),Z1756,Z1756⟩,⟨(R u112 Z2432 112),Z6364,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3375,(R (R Z7430 u21 21) u85 85),Z3375,Z3375⟩⟩⟩,⟨⟨⟨Z289,Z3666,Z7606,Z289⟩,⟨(R (R Z1275 u9 9) u17 17),Z4831,(R (R Z1275 u9 9) u17 17),(R (R Z1275 u9 9) u17 17)⟩,⟨Z2017,Z5580,Z2017,Z2017⟩,⟨(R u118 Z2764 118),Z6884,(R u118 Z2764 118),(R u118 Z2764 118)⟩⟩,⟨⟨(R Z507 u73 73),Z3870,Z7799,(R Z507 u73 73)⟩,⟨Z1413,Z5059,Z1413,Z1413⟩,⟨Z2181,Z5780,Z2181,Z2181⟩,⟨Z2982,Z7084,Z2982,Z2982⟩⟩,⟨⟨Z720,Z4262,Z720,Z720⟩,⟨(R u32 Z1580 32),Z5179,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨Z2332,(R (R Z6121 u21 21) u85 85),Z2332,Z2332⟩,⟨(R Z3153 u126 126),(R (R Z7215 u21 21) u85 85),(R Z3153 u126 126),(R Z3153 u126 126)⟩⟩,⟨⟨Z1017,Z4626,Z1017,Z1017⟩,⟨(R u99 Z1845 99),Z5389,(R u99 Z1845 99),(R u99 Z1845 99)⟩,⟨(R u112 Z2473 112),Z6444,(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3437,Z7472,Z3437,Z3437⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z3495,(R (R Z7511 u21 21) u85 85),(R u65 Z68 65)⟩,⟨Z1133,Z4718,Z1133,Z1133⟩,⟨(R (R Z1894 u5 5) u33 33),Z5505,(R (R Z1894 u5 5) u33 33),(R (R Z1894 u5 5) u33 33)⟩,⟨(R u113 Z2519 113),(R (R Z6484 u21 21) u85 85),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z336,Z3756,(R (R Z7644 u21 21) u85 85),Z336⟩,⟨Z1324,Z4914,Z1324,Z1324⟩,⟨(R u112 Z2064 112),Z5662,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R Z2809 u51 51),(R (R Z6947 u21 21) u85 85),(R Z2809 u51 51),(R Z2809 u51 51)⟩⟩,⟨⟨(R u75 (R u68 Z600 68) 75),Z4006,(R u75 (R u68 Z600 68) 75),(R u75 (R u68 Z600 68) 75)⟩,⟨Z1473,Z5091,Z1473,Z1473⟩,⟨(R u99 (R u75 Z2230 75) 99),Z5834,(R u99 (R u75 Z2230 75) 99),(R u99 (R u75 Z2230 75) 99)⟩,⟨Z3029,(R (R Z7117 u21 21) u85 85),Z3029,Z3029⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4382,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u32 Z1640 32),Z5242,(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨(R u48 Z2359 48),Z6192,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3250,Z7266,Z3250,Z3250⟩⟩⟩,⟨⟨⟨(R u68 (R Z190 u67 67) 68),Z3564,Z7549,(R u68 (R Z190 u67 67) 68)⟩,⟨(R Z1195 u85 85),Z4754,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R Z1950 u54 54),Z5534,(R Z1950 u54 54),(R Z1950 u54 54)⟩,⟨Z2648,Z6558,Z2648,Z2648⟩⟩,⟨⟨(R Z379 u4 4),Z3799,(R (R Z7671 u21 21) u85 85),(R Z379 u4 4)⟩,⟨Z1351,(R Z4935 u126 126),Z1351,Z1351⟩,⟨Z2121,(R Z5707 u126 126),Z2121,Z2121⟩,⟨(R u118 Z2867 118),(R (R Z6981 u21 21) u85 85),(R u118 Z2867 118),(R u118 Z2867 118)⟩⟩,⟨⟨Z653,Z4106,Z653,Z653⟩,⟨Z1515,Z5133,Z1515,Z1515⟩,⟨(R u48 Z2261 48),Z5867,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3066,Z7145,Z3066,Z3066⟩⟩,⟨⟨Z920,Z4446,Z920,Z920⟩,⟨(R u96 Z1657 96),Z5273,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u48 Z2404 48),(R (R Z6301 u21 21) u85 85),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨(R u112 (R u96 Z3310 96) 112),Z7413,(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩⟩,⟨⟨⟨(R (R Z269 u2 2) u5 5),Z3635,Z7584,(R (R Z269 u2 2) u5 5)⟩,⟨(R u96 Z1229 96),Z4793,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z1997,Z5565,Z1997,Z1997⟩,⟨Z2680,Z6652,Z2680,Z2680⟩⟩,⟨⟨(R Z482 u9 9),Z3852,Z7709,(R Z482 u9 9)⟩,⟨(R u75 Z1389 75),Z5036,(R u75 Z1389 75),(R u75 Z1389 75)⟩,⟨Z2166,(R Z5748 u126 126),Z2166,Z2166⟩,⟨(R u113 Z2936 113),Z7045,(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨Z694,Z4174,Z694,Z694⟩,⟨(R u96 Z1556 96),Z5156,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2311,Z6058,Z2311,Z2311⟩,⟨Z3105,(R (R Z7190 u21 21) u85 85),Z3105,Z3105⟩⟩,⟨⟨Z967,Z4538,Z967,Z967⟩,⟨(R Z1762 u97 97),Z5336,(R Z1762 u97 97),(R Z1762 u97 97)⟩,⟨(R u112 Z2436 112),Z6392,(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3394,Z7434,Z3394,Z3394⟩⟩⟩,⟨⟨⟨Z294,Z3674,Z7615,Z294⟩,⟨Z1281,Z4861,Z1281,Z1281⟩,⟨(R u99 Z2021 99),(R Z5584 u126 126),(R u99 Z2021 99),(R u99 Z2021 99)⟩,⟨(R u118 Z2776 118),Z6893,(R u118 Z2776 118),(R u118 Z2776 118)⟩⟩,⟨⟨(R u75 Z544 75),Z3875,Z7813,(R u75 Z544 75)⟩,⟨(R u32 Z1425 32),Z5064,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2185,Z5785,Z2185,Z2185⟩,⟨(R Z2994 u126 126),Z7092,(R Z2994 u126 126),(R Z2994 u126 126)⟩⟩,⟨⟨Z738,Z4286,Z738,Z738⟩,⟨(R u96 Z1600 96),Z5186,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨Z2337,Z6128,Z2337,Z2337⟩,⟨Z3157,Z7224,Z3157,Z3157⟩⟩,⟨⟨Z1022,Z4646,Z1022,Z1022⟩,⟨(R u99 Z1850 99),(R Z5401 u126 126),(R u99 Z1850 99),(R u99 Z1850 99)⟩,⟨(R u112 Z2477 112),(R (R Z6450 u21 21) u85 85),(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3446,Z7486,Z3446,Z3446⟩⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z100 1) 3),Z3512,Z7523,(R u3 (R u1 Z100 1) 3)⟩,⟨(R u118 Z1139 118),Z4734,(R u118 Z1139 118),(R u118 Z1139 118)⟩,⟨Z1901,Z5518,Z1901,Z1901⟩,⟨(R u113 Z2551 113),(R (R Z6490 u21 21) u85 85),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z346,Z3761,(R (R Z7649 u21 21) u85 85),Z346⟩,⟨Z1335,(R Z4919 u126 126),Z1335,Z1335⟩,⟨(R u112 Z2071 112),Z5683,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z2823,Z6964,Z2823,Z2823⟩⟩,⟨⟨Z621,Z4030,Z621,Z621⟩,⟨Z1482,Z5101,Z1482,Z1482⟩,⟨(R u75 Z2234 75),Z5840,(R u75 Z2234 75),(R u75 Z2234 75)⟩,⟨Z3037,Z7122,Z3037,Z3037⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4398,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u96 Z1645 96),Z5259,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2363 48),Z6208,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3254,Z7398,Z3254,Z3254⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3595,(R (R Z7567 u21 21) u85 85),(R u65 Z225 65)⟩,⟨Z1199,Z4761,Z1199,Z1199⟩,⟨(R u118 Z1956 118),(R Z5540 u126 126),(R u118 Z1956 118),(R u118 Z1956 118)⟩,⟨(R (R Z2652 u50 50) u51 51),Z6568,(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩⟩,⟨⟨(R u68 Z386 68),Z3823,(R (R Z7676 u21 21) u85 85),(R u68 Z386 68)⟩,⟨Z1355,Z4984,Z1355,Z1355⟩,⟨(R (R Z2134 u73 73) u97 97),Z5720,(R (R Z2134 u73 73) u97 97),(R (R Z2134 u73 73) u97 97)⟩,⟨Z2876,Z6990,Z2876,Z2876⟩⟩,⟨⟨Z660,Z4126,Z660,Z660⟩,⟨(R u32 Z1521 32),Z5140,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u112 Z2275 112),Z5930,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3077,Z7155,Z3077,Z3077⟩⟩,⟨⟨Z924,(R Z4462 u126 126),Z924,Z924⟩,⟨(R (R Z1733 u33 33) u50 50),Z5287,(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u48 Z2408 48),Z6324,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3326,Z7420,Z3326,Z3326⟩⟩⟩,⟨⟨⟨Z281,Z3652,Z7589,Z281⟩,⟨(R u96 Z1238 96),Z4805,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2006,(R Z5570 u126 126),Z2006,Z2006⟩,⟨(R u49 Z2698 49),Z6672,(R u49 Z2698 49),(R u49 Z2698 49)⟩⟩,⟨⟨Z498,Z3859,Z7742,Z498⟩,⟨(R u75 Z1398 75),Z5043,(R u75 Z1398 75),(R u75 Z1398 75)⟩,⟨Z2170,(R Z5752 u126 126),Z2170,Z2170⟩,⟨Z2946,(R (R Z7070 u21 21) u85 85),Z2946,Z2946⟩⟩,⟨⟨Z703,Z4198,Z703,Z703⟩,⟨Z1572,Z5164,Z1572,Z1572⟩,⟨Z2315,Z6088,Z2315,Z2315⟩,⟨Z3115,Z7201,Z3115,Z3115⟩⟩,⟨⟨Z989,Z4566,Z989,Z989⟩,⟨(R (R u99 (R (R Z1814 u67 67) u97 97) 99) u115 115),Z5368,(R (R u99 (R (R Z1814 u67 67) u97 97) 99) u115 115),(R (R u99 (R (R Z1814 u67 67) u97 97) 99) u115 115)⟩,⟨(R u48 Z2458 48),(R (R Z6403 u21 21) u85 85),(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3412,Z7443,Z3412,Z3412⟩⟩⟩,⟨⟨⟨Z300,Z3697,Z7622,Z300⟩,⟨(R Z1301 u73 73),Z4868,(R Z1301 u73 73),(R Z1301 u73 73)⟩,⟨(R u48 Z2032 48),Z5603,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R (R u118 Z2784 118) u126 126),(R (R Z6905 u21 21) u85 85),(R (R u118 Z2784 118) u126 126),(R (R u118 Z2784 118) u126 126)⟩⟩,⟨⟨(R u75 (R (R Z559 u67 67) u73 73) 75),Z3879,Z7829,(R u75 (R (R Z559 u67 67) u73 73) 75)⟩,⟨(R u32 Z1432 32),Z5069,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2189,Z5795,Z2189,Z2189⟩,⟨(R Z2998 u126 126),Z7097,(R Z2998 u126 126),(R Z2998 u126 126)⟩⟩,⟨⟨(R Z746 u11 11),(R Z4306 u126 126),(R Z746 u11 11),(R Z746 u11 11)⟩,⟨(R u96 Z1604 96),(R Z5192 u126 126),(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨Z2341,Z6154,Z2341,Z2341⟩,⟨Z3181,(R (R Z7231 u21 21) u85 85),Z3181,Z3181⟩⟩,⟨⟨(R u68 Z1027 68),Z4662,(R u68 Z1027 68),(R u68 Z1027 68)⟩,⟨(R u99 (R u68 Z1854 68) 99),(R Z5410 u126 126),(R u99 (R u68 Z1854 68) 99),(R u99 (R u68 Z1854 68) 99)⟩,⟨(R u112 Z2481 112),(R (R Z6456 u21 21) u85 85),(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3452,Z7490,Z3452,Z3452⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u73 73) u97 97),Z3463,(R (R Z7502 u21 21) u85 85),(R (R (R (R u65 Z34 65) u67 67) u73 73) u97 97)⟩,⟨(R u68 Z1035 68),(R Z4686 u126 126),(R u68 Z1035 68),(R u68 Z1035 68)⟩,⟨(R u68 Z1863 68),(R Z5415 u126 126),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u112 Z2487 112),(R (R Z6468 u21 21) u85 85),(R u112 Z2487 112),(R u112 Z2487 112)⟩⟩,⟨⟨(R u3 Z318 3),Z3706,(R (R Z7635 u21 21) u85 85),(R u3 Z318 3)⟩,⟨Z1309,(R Z4899 u126 126),Z1309,Z1309⟩,⟨(R u48 Z2044 48),(R Z5645 u126 126),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z2791,Z6932,Z2791,Z2791⟩⟩,⟨⟨Z565,Z3885,Z565,Z565⟩,⟨(R u96 Z1450 96),Z5078,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u75 Z2219 75),Z5815,(R u75 Z2219 75),(R u75 Z2219 75)⟩,⟨Z3018,(R (R Z7108 u21 21) u85 85),Z3018,Z3018⟩⟩,⟨⟨(R u75 Z762 75),Z4342,(R u75 Z762 75),(R u75 Z762 75)⟩,⟨(R u32 Z1627 32),Z5224,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨Z2346,Z6168,Z2346,Z2346⟩,⟨Z3226,(R (R Z7237 u21 21) u85 85),Z3226,Z3226⟩⟩⟩,⟨⟨⟨(R u68 Z183 68),Z3540,Z7529,(R u68 Z183 68)⟩,⟨Z1167,Z4744,Z1167,Z1167⟩,⟨(R Z1920 u97 97),Z5524,(R Z1920 u97 97),(R Z1920 u97 97)⟩,⟨(R u113 Z2556 113),Z6524,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R Z352 u67 67),Z3767,(R (R Z7663 u21 21) u85 85),(R Z352 u67 67)⟩,⟨Z1340,Z4924,Z1340,Z1340⟩,⟨Z2084,Z5697,Z2084,Z2084⟩,⟨(R Z2836 u115 115),(R (R Z6972 u21 21) u85 85),(R Z2836 u115 115),(R Z2836 u115 115)⟩⟩,⟨⟨(R (R Z640 u5 5) u9 9),Z4066,(R (R Z640 u5 5) u9 9),(R (R Z640 u5 5) u9 9)⟩,⟨Z1502,Z5110,Z1502,Z1502⟩,⟨(R u48 Z2248 48),(R Z5852 u126 126),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R Z3049 u115 115),Z7129,(R Z3049 u115 115),(R Z3049 u115 115)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4418,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u96 Z1650 96),Z5264,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2385 112),Z6224,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3264,Z7404,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R Z244 u85 85),Z3616,(R (R Z7574 u21 21) u85 85),(R Z244 u85 85)⟩,⟨(R u32 Z1210 32),Z4774,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u118 Z1967 118),Z5548,(R u118 Z1967 118),(R u118 Z1967 118)⟩,⟨Z2673,Z6624,Z2673,Z2673⟩⟩,⟨⟨Z459,Z3831,(R (R Z7685 u21 21) u85 85),Z459⟩,⟨Z1360,Z5015,Z1360,Z1360⟩,⟨Z2145,Z5731,Z2145,Z2145⟩,⟨(R u113 Z2921 113),Z7018,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z669 u73 73),Z4146,(R Z669 u73 73),(R Z669 u73 73)⟩,⟨(R u32 Z1532 32),(R Z5146 u126 126),(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u112 Z2286 112),Z6049,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3093,Z7161,Z3093,Z3093⟩⟩,⟨⟨Z933,Z4510,Z933,Z933⟩,⟨Z1751,(R Z5305 u126 126),Z1751,Z1751⟩,⟨(R u112 Z2429 112),Z6350,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3337,(R (R Z7426 u21 21) u85 85),Z3337,Z3337⟩⟩⟩,⟨⟨⟨Z286,Z3660,Z7595,Z286⟩,⟨(R u96 Z1247 96),Z4821,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u99 Z2014 99),Z5577,(R u99 Z2014 99),(R u99 Z2014 99)⟩,⟨(R u113 Z2719 113),Z6708,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z504,Z3866,Z7763,Z504⟩,⟨(R u75 Z1405 75),(R Z5056 u126 126),(R u75 Z1405 75),(R u75 Z1405 75)⟩,⟨Z2178,Z5771,Z2178,Z2178⟩,⟨(R (R Z2967 u50 50) u57 57),Z7081,(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩⟩,⟨⟨Z716,Z4234,Z716,Z716⟩,⟨(R u32 Z1577 32),Z5173,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨Z2329,Z6114,Z2329,Z2329⟩,⟨Z3143,Z7208,Z3143,Z3143⟩⟩,⟨⟨Z1004,Z4602,Z1004,Z1004⟩,⟨(R (R Z1840 u4 4) u35 35),Z5378,(R (R Z1840 u4 4) u35 35),(R (R Z1840 u4 4) u35 35)⟩,⟨(R u48 Z2469 48),Z6422,(R u48 Z2469 48),(R u48 Z2469 48)⟩,⟨Z3433,Z7467,Z3433,Z3433⟩⟩⟩⟩,⟨⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3488,(R (R Z7508 u21 21) u85 85),(R u68 (R u65 Z65 65) 68)⟩,⟨(R Z1116 u21 21),(R Z4702 u126 126),(R Z1116 u21 21),(R Z1116 u21 21)⟩,⟨Z1879,Z5453,Z1879,Z1879⟩,⟨(R u113 Z2510 113),(R (R Z6480 u21 21) u85 85),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z330,Z3733,(R (R Z7640 u21 21) u85 85),Z330⟩,⟨Z1316,Z4904,Z1316,Z1316⟩,⟨(R u48 Z2050 48),(R Z5652 u126 126),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2802,Z6944,Z2802,Z2802⟩⟩,⟨⟨(R Z591 u4 4),Z3982,(R Z591 u4 4),(R Z591 u4 4)⟩,⟨(R u96 Z1457 96),Z5083,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u99 Z2226 99),Z5831,(R u99 Z2226 99),(R u99 Z2226 99)⟩,⟨(R (R Z3025 u51 51) u57 57),(R (R Z7114 u21 21) u85 85),(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨Z774,Z4370,Z774,Z774⟩,⟨(R u32 Z1636 32),Z5234,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u48 Z2350 48),(R (R Z6185 u21 21) u85 85),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3236,Z7253,Z3236,Z3236⟩⟩⟩,⟨⟨⟨(R u68 Z187 68),Z3559,Z7543,(R u68 Z187 68)⟩,⟨Z1191,(R Z4749 u126 126),Z1191,Z1191⟩,⟨Z1928,Z5529,Z1928,Z1928⟩,⟨Z2645,Z6544,Z2645,Z2645⟩⟩,⟨⟨(R Z375 u4 4),Z3774,(R (R Z7667 u21 21) u85 85),(R Z375 u4 4)⟩,⟨Z1347,Z4931,Z1347,Z1347⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),Z5704,(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨(R Z2864 u54 54),(R (R Z6978 u21 21) u85 85),(R Z2864 u54 54),(R Z2864 u54 54)⟩⟩,⟨⟨Z647,Z4094,Z647,Z647⟩,⟨Z1511,Z5120,Z1511,Z1511⟩,⟨(R u48 Z2255 48),(R Z5864 u126 126),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3054,Z7134,Z3054,Z3054⟩⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z4434,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨(R u96 Z1654 96),Z5269,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨Z2401,Z6232,Z2401,Z2401⟩,⟨(R u48 (R u32 Z3284 32) 48),Z7410,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩⟩,⟨⟨⟨Z263,Z3620,Z7578,Z263⟩,⟨(R u32 Z1218 32),Z4779,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z1972,Z5561,Z1972,Z1972⟩,⟨(R Z2677 u115 115),Z6642,(R Z2677 u115 115),(R Z2677 u115 115)⟩⟩,⟨⟨Z478,Z3848,Z7690,Z478⟩,⟨(R Z1381 u11 11),Z5029,(R Z1381 u11 11),(R Z1381 u11 11)⟩,⟨Z2161,Z5744,Z2161,Z2161⟩,⟨(R u113 Z2930 113),Z7039,(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨Z678,Z4162,Z678,Z678⟩,⟨(R u96 Z1546 96),Z5151,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2301,(R (R Z6053 u21 21) u85 85),Z2301,Z2301⟩,⟨Z3101,Z7171,Z3101,Z3101⟩⟩,⟨⟨(R u3 Z944 3),Z4526,(R u3 Z944 3),(R u3 Z944 3)⟩,⟨(R Z1759 u97 97),Z5328,(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨(R u112 Z2433 112),Z6380,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3378,(R (R Z7431 u21 21) u85 85),Z3378,Z3378⟩⟩⟩,⟨⟨⟨Z291,Z3668,Z7608,Z291⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z4848,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨Z2018,Z5581,Z2018,Z2018⟩,⟨(R u118 Z2770 118),(R (R Z6889 u21 21) u85 85),(R u118 Z2770 118),(R u118 Z2770 118)⟩⟩,⟨⟨(R Z508 u73 73),Z3871,Z7802,(R Z508 u73 73)⟩,⟨(R u32 Z1414 32),Z5060,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2182,(R Z5781 u126 126),Z2182,Z2182⟩,⟨Z2987,Z7085,Z2987,Z2987⟩⟩,⟨⟨Z721,Z4270,Z721,Z721⟩,⟨(R u32 Z1581 32),Z5183,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨Z2333,(R (R Z6122 u21 21) u85 85),Z2333,Z2333⟩,⟨(R Z3154 u126 126),Z7217,(R Z3154 u126 126),(R Z3154 u126 126)⟩⟩,⟨⟨(R u68 Z1018 68),Z4630,(R u68 Z1018 68),(R u68 Z1018 68)⟩,⟨(R u99 Z1846 99),Z5393,(R u99 Z1846 99),(R u99 Z1846 99)⟩,⟨(R u112 Z2474 112),Z6446,(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3439,Z7477,Z3439,Z3439⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z69 65),Z3496,Z7514,(R u65 Z69 65)⟩,⟨(R u118 Z1134 118),(R Z4722 u126 126),(R u118 Z1134 118),(R u118 Z1134 118)⟩,⟨(R (R Z1896 u5 5) u33 33),Z5507,(R (R Z1896 u5 5) u33 33),(R (R Z1896 u5 5) u33 33)⟩,⟨(R (R u113 (R Z2521 u97 97) 113) u115 115),(R (R Z6485 u21 21) u85 85),(R (R u113 (R Z2521 u97 97) 113) u115 115),(R (R u113 (R Z2521 u97 97) 113) u115 115)⟩⟩,⟨⟨Z340,Z3758,(R (R Z7645 u21 21) u85 85),Z340⟩,⟨Z1327,Z4915,Z1327,Z1327⟩,⟨(R u112 Z2065 112),Z5671,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R Z2813 u51 51),(R (R Z6959 u21 21) u85 85),(R Z2813 u51 51),(R Z2813 u51 51)⟩⟩,⟨⟨(R u68 Z605 68),Z4014,(R u68 Z605 68),(R u68 Z605 68)⟩,⟨Z1476,Z5095,Z1476,Z1476⟩,⟨(R u75 Z2231 75),Z5836,(R u75 Z2231 75),(R u75 Z2231 75)⟩,⟨Z3031,Z7118,Z3031,Z3031⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4386,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u32 Z1642 32),Z5247,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2360 48),Z6194,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3251,Z7268,Z3251,Z3251⟩⟩⟩,⟨⟨⟨(R u68 (R Z191 u67 67) 68),Z3566,Z7551,(R u68 (R Z191 u67 67) 68)⟩,⟨(R Z1196 u85 85),Z4757,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨Z1951,Z5537,Z1951,Z1951⟩,⟨(R (R Z2649 u50 50) u51 51),Z6560,(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩⟩,⟨⟨(R u68 Z380 68),Z3800,(R (R Z7672 u21 21) u85 85),(R u68 Z380 68)⟩,⟨Z1352,Z4940,Z1352,Z1352⟩,⟨(R Z2130 u97 97),Z5712,(R Z2130 u97 97),(R Z2130 u97 97)⟩,⟨(R u118 Z2869 118),Z6982,(R u118 Z2869 118),(R u118 Z2869 118)⟩⟩,⟨⟨Z654,Z4110,Z654,Z654⟩,⟨(R Z1516 u85 85),Z5137,(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨(R u112 Z2269 112),Z5870,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3067,Z7148,Z3067,Z3067⟩⟩,⟨⟨Z921,Z4450,Z921,Z921⟩,⟨(R u96 Z1658 96),Z5277,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u48 Z2405 48),(R (R Z6302 u21 21) u85 85),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3318,Z7415,Z3318,Z3318⟩⟩⟩,⟨⟨⟨Z275,Z3637,Z7585,Z275⟩,⟨(R u96 Z1232 96),(R Z4797 u126 126),(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2001,Z5567,Z2001,Z2001⟩,⟨Z2681,Z6660,Z2681,Z2681⟩⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z3854,Z7710,(R (R Z483 u2 2) u9 9)⟩,⟨(R u75 Z1394 75),Z5038,(R u75 Z1394 75),(R u75 Z1394 75)⟩,⟨Z2167,Z5749,Z2167,Z2167⟩,⟨(R u113 Z2937 113),Z7046,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z695,Z4178,Z695,Z695⟩,⟨(R u96 Z1557 96),Z5158,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2312,Z6060,Z2312,Z2312⟩,⟨Z3108,Z7192,Z3108,Z3108⟩⟩,⟨⟨(R (R Z985 u67 67) u115 115),Z4542,(R (R Z985 u67 67) u115 115),(R (R Z985 u67 67) u115 115)⟩,⟨(R Z1763 u97 97),Z5337,(R Z1763 u97 97),(R Z1763 u97 97)⟩,⟨(R u112 Z2437 112),Z6400,(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3395,Z7437,Z3395,Z3395⟩⟩⟩,⟨⟨⟨Z295,Z3675,Z7617,Z295⟩,⟨Z1284,Z4862,Z1284,Z1284⟩,⟨(R u99 Z2022 99),Z5585,(R u99 Z2022 99),(R u99 Z2022 99)⟩,⟨(R (R u118 Z2781 118) u126 126),Z6894,(R (R u118 Z2781 118) u126 126),(R (R u118 Z2781 118) u126 126)⟩⟩,⟨⟨(R u75 Z545 75),Z3876,Z7815,(R u75 Z545 75)⟩,⟨(R u32 Z1426 32),Z5065,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2186,(R Z5786 u126 126),Z2186,Z2186⟩,⟨(R Z2995 u126 126),Z7093,(R Z2995 u126 126),(R Z2995 u126 126)⟩⟩,⟨⟨Z739,Z4290,Z739,Z739⟩,⟨(R u96 Z1601 96),(R Z5188 u126 126),(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨Z2338,Z6130,Z2338,Z2338⟩,⟨Z3164,(R (R Z7227 u21 21) u85 85),Z3164,Z3164⟩⟩,⟨⟨(R u68 Z1023 68),Z4650,(R u68 Z1023 68),(R u68 Z1023 68)⟩,⟨(R u99 (R u68 Z1851 68) 99),Z5402,(R u99 (R u68 Z1851 68) 99),(R u99 (R u68 Z1851 68) 99)⟩,⟨(R u112 Z2478 112),(R (R Z6452 u21 21) u85 85),(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3447,Z7487,Z3447,Z3447⟩⟩⟩⟩,⟨⟨⟨⟨(R u68 Z178 68),Z3515,Z7524,(R u68 Z178 68)⟩,⟨(R u118 Z1140 118),Z4738,(R u118 Z1140 118),(R u118 Z1140 118)⟩,⟨Z1906,(R Z5519 u126 126),Z1906,Z1906⟩,⟨(R u113 Z2552 113),(R (R Z6492 u21 21) u85 85),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R Z347 u67 67),Z3762,(R (R Z7650 u21 21) u85 85),(R Z347 u67 67)⟩,⟨Z1336,Z4920,Z1336,Z1336⟩,⟨(R u112 Z2073 112),Z5686,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z2827,Z6965,Z2827,Z2827⟩⟩,⟨⟨Z622,Z4034,Z622,Z622⟩,⟨Z1485,Z5104,Z1485,Z1485⟩,⟨(R u99 (R u75 Z2235 75) 99),Z5846,(R u99 (R u75 Z2235 75) 99),(R u99 (R u75 Z2235 75) 99)⟩,⟨Z3041,Z7124,Z3041,Z3041⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4402,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u96 Z1646 96),Z5260,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2364 48),Z6210,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3258,(R (R Z7399 u21 21) u85 85),Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3596,(R (R Z7568 u21 21) u85 85),(R u65 Z227 65)⟩,⟨(R Z1200 u85 85),Z4763,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u118 Z1958 118),Z5541,(R u118 Z1958 118),(R u118 Z1958 118)⟩,⟨Z2668,Z6604,Z2668,Z2668⟩⟩,⟨⟨(R u68 Z391 68),Z3827,(R (R Z7677 u21 21) u85 85),(R u68 Z391 68)⟩,⟨Z1356,Z5001,Z1356,Z1356⟩,⟨(R (R Z2135 u73 73) u97 97),Z5724,(R (R Z2135 u73 73) u97 97),(R (R Z2135 u73 73) u97 97)⟩,⟨(R u118 Z2878 118),Z6994,(R u118 Z2878 118),(R u118 Z2878 118)⟩⟩,⟨⟨Z664,Z4130,Z664,Z664⟩,⟨(R u32 Z1522 32),Z5141,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u112 Z2279 112),Z5942,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3078,Z7156,Z3078,Z3078⟩⟩,⟨⟨Z926,Z4466,Z926,Z926⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),Z5293,(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨(R u48 Z2409 48),Z6328,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3328,Z7421,Z3328,Z3328⟩⟩⟩,⟨⟨⟨Z282,Z3653,Z7590,Z282⟩,⟨(R u96 Z1241 96),Z4806,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2007,Z5571,Z2007,Z2007⟩,⟨(R u118 (R u113 Z2708 113) 118),Z6692,(R u118 (R u113 Z2708 113) 118),(R u118 (R u113 Z2708 113) 118)⟩⟩,⟨⟨Z499,Z3860,Z7746,Z499⟩,⟨(R u75 Z1400 75),Z5044,(R u75 Z1400 75),(R u75 Z1400 75)⟩,⟨Z2171,Z5760,Z2171,Z2171⟩,⟨Z2958,Z7072,Z2958,Z2958⟩⟩,⟨⟨Z704,Z4202,Z704,Z704⟩,⟨(R u32 Z1573 32),Z5165,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2319,Z6092,Z2319,Z2319⟩,⟨Z3121,Z7202,Z3121,Z3121⟩⟩,⟨⟨Z990,Z4570,Z990,Z990⟩,⟨(R (R u99 (R (R Z1815 u67 67) u97 97) 99) u115 115),(R Z5371 u126 126),(R (R u99 (R (R Z1815 u67 67) u97 97) 99) u115 115),(R (R u99 (R (R Z1815 u67 67) u97 97) 99) u115 115)⟩,⟨(R u48 Z2461 48),(R (R Z6404 u21 21) u85 85),(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3415,Z7447,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u3 Z305 3),Z3699,Z7627,(R u3 Z305 3)⟩,⟨(R Z1304 u73 73),Z4869,(R Z1304 u73 73),(R Z1304 u73 73)⟩,⟨(R u48 Z2035 48),Z5624,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R (R u118 Z2785 118) u126 126),Z6906,(R (R u118 Z2785 118) u126 126),(R (R u118 Z2785 118) u126 126)⟩⟩,⟨⟨(R u75 (R (R Z560 u67 67) u73 73) 75),Z3880,(R u75 (R (R Z560 u67 67) u73 73) 75),(R u75 (R (R Z560 u67 67) u73 73) 75)⟩,⟨(R u96 Z1440 96),Z5070,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2201,(R Z5800 u126 126),Z2201,Z2201⟩,⟨Z2999,Z7100,Z2999,Z2999⟩⟩,⟨⟨(R Z747 u11 11),Z4314,(R Z747 u11 11),(R Z747 u11 11)⟩,⟨(R u96 Z1605 96),Z5197,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨Z2342,Z6156,Z2342,Z2342⟩,⟨(R Z3182 u54 54),(R (R Z7232 u21 21) u85 85),(R Z3182 u54 54),(R Z3182 u54 54)⟩⟩,⟨⟨Z1028,(R Z4666 u126 126),Z1028,Z1028⟩,⟨Z1856,Z5411,Z1856,Z1856⟩,⟨(R u112 Z2482 112),(R (R Z6461 u21 21) u85 85),(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3455,Z7491,Z3455,Z3455⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40241 ok40241)
