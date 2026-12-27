import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1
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
private def s34271 : Store4 := (node (node (node (node (node (node (lf 1204363) (lf 3490145) (lf 9224254832549881741348) (lf 1204363)) (node (lf 3288719401) (lf 9371783751342576058408) (lf 3288719401) (lf 3288719401)) (node (lf 8707854109071898132676) (lf 17248141326) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 62129856700463) (lf 8707664920497642422284) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 927837191354310794) (lf 5829873768000938803216) (lf 13154238532) (lf 927837191354310794)) (node (lf 105015642841239) (lf 8855274920576303972398) (lf 105015642841239) (lf 105015642841239)) (node (lf 64327135158341) (lf 17248239642) (lf 64327135158341) (lf 64327135158341)) (node (lf 16577650871) (lf 747680004065902612) (lf 16577650871) (lf 16577650871))) (node (node (lf 50031738724379) (lf 8855355973274968883224) (lf 1098986069003452484) (lf 50031738724379)) (node (lf 4228341807) (lf 8855419040162426601526) (lf 4228341807) (lf 4228341807)) (node (lf 67626206978075) (lf 17248977012) (lf 67626206978075) (lf 67626206978075)) (node (lf 1056893) (lf 945853783786012692) (lf 1056893) (lf 1056893))) (node (node (lf 270365) (lf 8043735265026314502172) (lf 270365) (lf 270365)) (node (lf 44535120453701) (lf 9298140911126400680014) (lf 44535120453701) (lf 44535120453701)) (node (lf 1056849) (lf 141303082762348) (lf 1056849) (lf 1056849)) (node (lf 3522857) (lf 882787997719232534) (lf 3522857) (lf 3522857)))) (node (node (node (lf 109962438312080) (lf 3309935) (lf 97867675353126) (lf 109962438312080)) (node (lf 16174686377) (lf 9372026945722454507560) (lf 16174686377) (lf 16174686377)) (node (lf 114912858300615) (lf 141298250317844) (lf 114912858300615) (lf 114912858300615)) (node (lf 132507057856721) (lf 909805195020632078) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 14161436819) (lf 9371720687753653223440) (lf 134153975529546) (lf 14161436819)) (node (lf 3825639449) (lf 9298086850338686091310) (lf 3825639449) (lf 3825639449)) (node (lf 990910679573217476) (lf 1157533966891794468) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 9445854497302812229816) (lf 801725399422943252) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 120407194820747) (lf 7600770212876601507868) (lf 120407194820747) (lf 120407194820747)) (node (lf 516153) (lf 9298086856935755857978) (lf 516153) (lf 516153)) (node (lf 138003407790235) (lf 1157533969039278148) (lf 138003407790235) (lf 138003407790235)) (node (lf 3383707) (lf 1126008766681628692) (lf 3383707) (lf 3383707))) (node (node (lf 1368103) (lf 8043555122140730982430) (lf 1368103) (lf 1368103)) (node (lf 128107132035269) (lf 9372026971011221946454) (lf 128107132035269) (lf 128107132035269)) (node (lf 9445732885817342951584) (lf 639588114242846732) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3375425) (lf 6567788572444494970906) (lf 3375425) (lf 3375425)))) (node (node (node (lf 95118293049483) (lf 3408249) (lf 7748515307749944885286) (lf 95118293049483)) (node (lf 64325255864371) (lf 8855355984270085161004) (lf 64325255864371) (lf 64325255864371)) (node (lf 5436448785) (lf 141302814277652) (lf 5436448785) (lf 5436448785)) (node (lf 1126035163149123762) (lf 91268994875406) (lf 1126035163149123762) (lf 1126035163149123762))) (node (node (lf 47832447049751) (lf 9298275985030361579536) (lf 135255768875116) (lf 47832447049751)) (node (lf 33539064487963) (lf 9372026949020989390894) (lf 33539064487963) (lf 33539064487963)) (node (lf 135804250415303) (lf 1157540564095877158) (lf 135804250415303) (lf 135804250415303)) (node (lf 2072701) (lf 945846087204503572) (lf 2072701) (lf 2072701))) (node (node (lf 85837127663781805736280084) (lf 9371720694350722990108) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1515697) (lf 9372080998813587701818) (lf 1515697) (lf 1515697)) (node (lf 14832853197) (lf 1062958374515998790) (lf 14832853197) (lf 14832853197)) (node (lf 3227927) (lf 137447141654548) (lf 3227927) (lf 3227927))) (node (node (lf 101716168335525) (lf 7896044219945569435678) (lf 101716168335525) (lf 101716168335525)) (node (lf 120410282221707) (lf 141300398063649) (lf 120410282221707) (lf 120410282221707)) (node (lf 136355549880488) (lf 1107962482066096140) (lf 136355549880488) (lf 136355549880488)) (node (lf 3424585) (lf 7231925402294775332890) (lf 3424585) (lf 3424585)))) (node (node (node (lf 43433863667727) (lf 3473789) (lf 9224434977634488516646) (lf 43433863667727)) (node (lf 9002857885867424759972) (lf 9150395804158429397038) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1522266157846528083) (lf 909815645481811990) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 2023543) (lf 7231925395697705566222) (lf 2023543) (lf 2023543))) (node (node (lf 819742003801809042) (lf 6641539518842936737816) (lf 9076707909254282559538) (lf 819742003801809042)) (node (lf 4094124061) (lf 9298140896832749518900) (lf 4094124061) (lf 4094124061)) (node (lf 8120901717) (lf 17248600134) (lf 8120901717) (lf 8120901717)) (node (lf 69827243729007) (lf 1107976775717404692) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 52228882882575) (lf 7379535384781250838556) (lf 52228882882575) (lf 52228882882575)) (node (lf 14228717765) (lf 9298113888429124780108) (lf 14228717765) (lf 14228717765)) (node (lf 14967070935) (lf 1157560357721391178) (lf 14967070935) (lf 14967070935)) (node (lf 3473693) (lf 7748380190965030502422) (lf 3473693) (lf 3473693))) (node (node (lf 130303739076749) (lf 9371900839435329765406) (lf 130303739076749) (lf 130303739076749)) (node (lf 114912724082885) (lf 945844441829752844) (lf 114912724082885) (lf 114912724082885)) (node (lf 13429734148749316948012) (lf 9076545758776975998988) (lf 13429734148749316948012) (lf 13429734148749316948012)) (node (lf 3277139) (lf 11006754852) (lf 3277139) (lf 3277139))))) (node (node (node (node (lf 565261) (lf 3195235) (lf 9002902910864219226148) (lf 565261)) (node (lf 7583703085) (lf 8043681228427855724584) (lf 7583703085) (lf 7583703085)) (node (lf 1695823) (lf 945844441963970574) (lf 1695823) (lf 1695823)) (node (lf 13503584177088541573198) (lf 8707745985290935238668) (lf 13503584177088541573198) (lf 13503584177088541573198))) (node (node (lf 10035389081661512728588) (lf 7600761199080276983824) (lf 111063962566726) (lf 10035389081661512728588)) (node (lf 135802505322647) (lf 7600959373956556062766) (lf 135802505322647) (lf 135802505322647)) (node (lf 64327672045637) (lf 1157552657918656538) (lf 64327672045637) (lf 64327672045637)) (node (lf 66528440393833) (lf 891795194289242132) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 1270064576834273307) (lf 9371927857734559154200) (lf 909835983762571334) (lf 1270064576834273307)) (node (lf 4228309023) (lf 9298239977124063477814) (lf 4228309023) (lf 4228309023)) (node (lf 50033349713947) (lf 16778215457) (lf 50033349713947) (lf 50033349713947)) (node (lf 2105597) (lf 1107983372787269652) (lf 2105597) (lf 2105597))) (node (node (lf 1319069) (lf 8855419025868775440412) (lf 1319069) (lf 1319069)) (node (lf 57730333745223) (lf 9372026966613175435342) (lf 57730333745223) (lf 57730333745223)) (node (lf 1827025) (lf 1126029660020228204) (lf 1827025) (lf 1827025)) (node (lf 3162419) (lf 1044917584304865302) (lf 3162419) (lf 3162419)))) (node (node (node (lf 10403045515) (lf 3482023) (lf 115459861659686) (lf 10403045515)) (node (lf 168228903354419) (lf 9297942734051098345516) (lf 168228903354419) (lf 168228903354419)) (node (lf 113813078204559) (lf 1318932) (lf 113813078204559) (lf 113813078204559)) (node (lf 1153054011328954544) (lf 1107963581577723918) (lf 1153054011328954544) (lf 1153054011328954544))) (node (node (lf 46731190542357) (lf 8855220860888101011472) (lf 129756465823826) (lf 46731190542357)) (node (lf 8120639513) (lf 9150539919346505515054) (lf 8120639513) (lf 8120639513)) (node (lf 48934106587159) (lf 1157554857613033508) (lf 48934106587159) (lf 48934106587159)) (node (lf 69827377979499) (lf 945840589646282772) (lf 69827377979499) (lf 69827377979499))) (node (node (lf 8043618172539944263826) (lf 8855148809891132719132) (lf 8043618172539944263826) (lf 8043618172539944263826)) (node (lf 466993) (lf 8855401027962940342330) (lf 466993) (lf 466993)) (node (lf 9224371956933029609626) (lf 1157552660737228868) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3375377) (lf 1107996566926999572) (lf 3375377) (lf 3375377))) (node (node (lf 161631833538599) (lf 7600842271570151194654) (lf 161631833538599) (lf 161631833538599)) (node (lf 15638012101) (lf 9150666044325327929434) (lf 15638012101) (lf 15638012101)) (node (lf 66528037642281) (lf 693631310173995020) (lf 66528037642281) (lf 66528037642281)) (node (lf 3506497) (lf 9224119719063502241818) (lf 3506497) (lf 3506497)))) (node (node (node (lf 112710479126669) (lf 3506553) (lf 9224254833649393369126) (lf 112710479126669)) (node (lf 64324987412517) (lf 9371900847131911159852) (lf 64324987412517) (lf 64324987412517)) (node (lf 14027448525) (lf 134151224066068) (lf 14027448525) (lf 14027448525)) (node (lf 66528305913909) (lf 9076545759876487626766) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 10256777044239291973655) (lf 6641530511643681980440) (lf 16778215534) (lf 10256777044239291973655)) (node (lf 67624193450035) (lf 9371765743541136310324) (lf 67624193450035) (lf 67624193450035)) (node (lf 135804116164759) (lf 1157559255793827878) (lf 135804116164759) (lf 135804116164759)) (node (lf 68727329366109) (lf 1098968476816801812) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 990879889489084556) (lf 8043564128240474112028) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 2105521) (lf 9371864833728054919240) (lf 2105521) (lf 2105521)) (node (lf 16980353237) (lf 1098987171535028294) (lf 16980353237) (lf 16980353237)) (node (lf 3408153) (lf 6051225692985136201750) (lf 3408153) (lf 3408153))) (node (node (lf 11879653541) (lf 9297996769550045495326) (lf 11879653541) (lf 11879653541)) (node (lf 119860459298954) (lf 141303753916449) (lf 119860459298954) (lf 119860459298954)) (node (lf 7449976939) (lf 84671790792716) (lf 7449976939) (lf 7449976939)) (node (lf 3195211) (lf 91270471270436) (lf 3195211) (lf 3195211)))) (node (node (node (lf 96216999387275) (lf 3383707) (lf 115460666966066) (lf 96216999387275)) (node (lf 31339772796967) (lf 7600878309163263246382) (lf 31339772796967) (lf 31339772796967)) (node (lf 120410953392339) (lf 1062938032812687382) (lf 120410953392339) (lf 120410953392339)) (node (lf 69826975031351) (lf 7748515294555805351950) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 963870386419851410) (lf 9371657641756916432920) (lf 1125997771565678642) (lf 963870386419851410)) (node (lf 4094009373) (lf 9372080995515052818484) (lf 4094009373) (lf 4094009373)) (node (lf 8120901657) (lf 14093533217) (lf 8120901657) (lf 8120901657)) (node (lf 69827243663423) (lf 13288128532) (lf 69827243663423) (lf 69827243663423))) (node (node (lf 86441664369572614550798358) (lf 8043618171436002656284) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 1468220762757857351) (lf 9150666036628746534988) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 17114587351) (lf 115459526344786) (lf 17114587351) (lf 17114587351)) (node (lf 3490079) (lf 108861718052886) (lf 3490079) (lf 3490079))) (node (node (lf 8707709976289488437388) (lf 9298140884738121613342) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 130305886871749) (lf 141296640311308) (lf 130305886871749) (lf 130305886871749)) (node (lf 132507057627309) (lf 108861046964236) (lf 132507057627309) (lf 132507057627309)) (node (lf 3424597) (lf 7231925407792333471780) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 11342651537) (lf 3342691) (lf 8707809048879858073636) (lf 11342651537)) (node (lf 11879702701) (lf 9150512894450206359592) (lf 11879702701) (lf 11879702701)) (node (lf 43435743043599) (lf 141296774529038) (lf 43435743043599) (lf 43435743043599)) (node (lf 1974385) (lf 9002920912068589207564) (lf 1974385) (lf 1974385))) (node (node (lf 9731956877) (lf 6862900443329807499280) (lf 13288456262) (lf 9731956877)) (node (lf 9076653869361651925142) (lf 9371846805035894243374) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 102762974726248130400632852) (lf 1157559254988521498) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 66528305946681) (lf 1062931982679457812) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 120407194837147) (lf 9372080980121890029592) (lf 9224434995226674561094) (lf 120407194837147)) (node (lf 8523341855) (lf 9372080996614564446262) (lf 8523341855) (lf 8523341855)) (node (lf 121510733439179) (lf 891810593559330866) (lf 121510733439179) (lf 121510733439179)) (node (lf 3252619) (lf 1062957271447273492) (lf 3252619) (lf 3252619))) (node (node (lf 29140078370853) (lf 9298239962830412316700) (lf 29140078370853) (lf 29140078370853)) (node (lf 114912455614661) (lf 9371927890719907987540) (lf 114912455614661) (lf 114912455614661)) (node (lf 1810641) (lf 141303753916526) (lf 1810641) (lf 1810641)) (node (lf 3326259) (lf 9224480004834669281302) (lf 3326259) (lf 3326259)))) (node (node (node (lf 1155085) (lf 3277173) (lf 134151559610406) (lf 1155085)) (node (lf 100617462112403) (lf 8855247897879028072492) (lf 100617462112403) (lf 100617462112403)) (node (lf 8191291231262545068174) (lf 141300398063636) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 2007251) (lf 9076473702282449567758) (lf 2007251) (lf 2007251))) (node (node (lf 3557007381) (lf 9371783738148436525072) (lf 137453047332946) (lf 3557007381)) (node (lf 16711622839) (lf 9298122879135705120814) (lf 16711622839) (lf 16711622839)) (node (lf 65426781003847) (lf 11141390374) (lf 65426781003847) (lf 65426781003847)) (node (lf 69827243499579) (lf 1098962979258581012) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 1286173) (lf 6862945485923151052828) (lf 1286173) (lf 1286173)) (node (lf 1564861) (lf 9150566947541339553850) (lf 1564861) (lf 1564861)) (node (lf 6241869853) (lf 1098986072023400516) (lf 6241869853) (lf 6241869853)) (node (lf 3490065) (lf 115456103563284) (lf 3490065) (lf 3490065))) (node (node (lf 12215189671) (lf 7822230222052832739358) (lf 12215189671) (lf 12215189671)) (node (lf 1663051) (lf 9372063002007264231514) (lf 1663051) (lf 1663051)) (node (lf 1621361844068098088) (lf 801717702841499660) (lf 1621361844068098088) (lf 1621361844068098088)) (node (lf 3162439) (lf 111061009776666) (lf 3162439) (lf 3162439)))) (node (node (node (lf 918820095555379338) (lf 3244411) (lf 909818391576526886) (lf 918820095555379338)) (node (lf 93091568025198314593337380) (lf 9371927868729675431980) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14027432137) (lf 137449758998548) (lf 14027432137) (lf 14027432137)) (node (lf 1675405039931916340) (lf 111060204470286) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 118207768879251) (lf 7822122132363240767512) (lf 7305793456577180106802) (lf 118207768879251)) (node (lf 855787295844221082) (lf 8855355988668131672116) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 9076798002144061571270) (lf 11945787425) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 114852675792889672658288700) (lf 801731996492808212) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1302559) (lf 7822230220953321111580) (lf 1302559) (lf 1302559)) (node (lf 46734412161093) (lf 8855401035659521736776) (lf 46734412161093) (lf 46734412161093)) (node (lf 6376087631) (lf 1157540566511796298) (lf 6376087631) (lf 6376087631)) (node (lf 3522841) (lf 6125057705276382412822) (lf 3522841) (lf 3522841))) (node (node (lf 8560118009301034123428) (lf 8043699237328807100446) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 59928551710789) (lf 88520081440780) (lf 59928551710789) (lf 59928551710789)) (node (lf 7449960523) (lf 7305649320498383061004) (lf 7449960523) (lf 7449960523)) (node (lf 3342667) (lf 9224119724561060380708) (lf 3342667) (lf 3342667)))) (node (node (node (lf 96217938911371) (lf 3539327) (lf 134152364916786) (lf 96217938911371)) (node (lf 65424633258023) (lf 9150404811357684154414) (lf 65424633258023) (lf 65424633258023)) (node (lf 14295916691) (lf 1157559254720086038) (lf 14295916691) (lf 14295916691)) (node (lf 1684415537855774774) (lf 9002920913168100835342) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 84628054252200188107210772) (lf 9371720692151699734552) (lf 9224281871739832057924) (lf 84628054252200188107210772)) (node (lf 12685107373) (lf 7527172402059630149686) (lf 12685107373) (lf 12685107373)) (node (lf 16711885015) (lf 17248878696) (lf 16711885015) (lf 16711885015)) (node (lf 115457138711704186097745982) (lf 15838576660) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 122606218076311) (lf 9371783744745506291740) (lf 122606218076311) (lf 122606218076311)) (node (lf 179226167328839) (lf 9372062994310682837068) (lf 179226167328839) (lf 179226167328839)) (node (lf 17114587295) (lf 1126015366369067090) (lf 17114587295) (lf 17114587295)) (node (lf 3227943) (lf 10067230742) (lf 3227943) (lf 3227943))) (node (node (lf 91277957943850287122137102) (lf 9372026940224896368670) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 130305886871693) (lf 88520215658510) (lf 130305886871693) (lf 130305886871693)) (node (lf 131957301805228) (lf 129751768203276) (lf 131957301805228) (lf 131957301805228)) (node (lf 3211609) (lf 801730901007810596) (lf 3211609) (lf 3211609))))) (node (node (node (node (lf 11275534480) (lf 3244397) (lf 1062939679395774500) (lf 11275534480)) (node (lf 11879686313) (lf 8855419032465845207080) (lf 11879686313) (lf 11879686313)) (node (lf 52232104501263) (lf 141297310679060) (lf 52232104501263) (lf 52232104501263)) (node (lf 62129722499121) (lf 738668406630416398) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 12013723795) (lf 9371657637358869921808) (lf 115462277578826) (lf 12013723795)) (node (lf 3825655861) (lf 7822347324439237607470) (lf 3825655861) (lf 3825655861)) (node (lf 134704470319301) (lf 11006148641) (lf 134704470319301) (lf 134704470319301)) (node (lf 113643749955257345633878072) (lf 1125982378402168852) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 120407060603019) (lf 6715326497336932417564) (lf 1098993765584846930) (lf 120407060603019)) (node (lf 12819292335) (lf 9298077849736501100602) (lf 12819292335) (lf 12819292335)) (node (lf 138003676356811) (lf 1157554858552557618) (lf 138003676356811) (lf 138003676356811)) (node (lf 3449251) (lf 945864778902454292) (lf 3449251) (lf 3449251))) (node (node (lf 98967590600869) (lf 6862945487022662680606) (lf 98967590600869) (lf 98967590600869)) (node (lf 128107132035271) (lf 9298140915524447191126) (lf 128107132035271) (lf 128107132035271)) (node (lf 2105561) (lf 1157560360539963508) (lf 2105561) (lf 2105561)) (node (lf 3424567) (lf 7305649328194964455450) (lf 3424567) (lf 3424567)))) (node (node (node (lf 42334217707533) (lf 3277175) (lf 7305712385186817523750) (lf 42334217707533)) (node (lf 12550856883) (lf 8043618180232095678508) (lf 12550856883) (lf 12550856883)) (node (lf 7583965263) (lf 141300800765972) (lf 7583965263) (lf 7583965263)) (node (lf 2023603) (lf 7231817309306648477710) (lf 2023603) (lf 2023603))) (node (node (lf 1237015) (lf 9371900831738748370960) (lf 135255500439656) (lf 1237015)) (node (lf 12416524441) (lf 9298140893534214635566) (lf 12416524441) (lf 12416524441)) (node (lf 65427317907479) (lf 1157532867514368038) (lf 65427317907479) (lf 65427317907479)) (node (lf 13946297033705294348346) (lf 801730896981164052) (lf 13946297033705294348346) (lf 13946297033705294348346))) (node (node (lf 33537051025421) (lf 7527046286976412385308) (lf 33537051025421) (lf 33537051025421)) (node (lf 2105535) (lf 9298239979323086733370) (lf 2105535) (lf 2105535)) (node (lf 8389369933) (lf 909835987185123398) (lf 8389369933) (lf 8389369933)) (node (lf 3227925) (lf 1126027458379579412) (lf 3227925) (lf 3227925))) (node (node (lf 57727112241189) (lf 9371765731446508404766) (lf 57727112241189) (lf 57727112241189)) (node (lf 1486246157188956235) (lf 9372081028500401651824) (lf 1486246157188956235) (lf 1486246157188956235)) (node (lf 136905372803241) (lf 945832893064839180) (lf 136905372803241) (lf 136905372803241)) (node (lf 3293511) (lf 10335666202) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1171471) (lf 3375485) (lf 9076743931454231822374) (lf 1171471)) (node (lf 134702322573477) (lf 9372062976718496792620) (lf 134702322573477) (lf 134702322573477)) (node (lf 14027399313) (lf 10066599958) (lf 14027399313) (lf 14027399313)) (node (lf 139104933028021) (lf 9530359822) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 100615985488019) (lf 9150287705672744402968) (lf 9076680887656518287410) (lf 100615985488019)) (node (lf 1126003273486450842) (lf 8855392017465150701620) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 5973401685) (lf 13154656324) (lf 5973401685) (lf 5973401685)) (node (lf 139105067180253) (lf 945847186716147732) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 34636696870927) (lf 6863008536317934354460) (lf 34636696870927) (lf 34636696870927)) (node (lf 1459212463857270853) (lf 9372026963314640552008) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 6376054815) (lf 141300801060938) (lf 6376054815) (lf 6376054815)) (node (lf 3326235) (lf 7305649325995941199894) (lf 3326235) (lf 3326235))) (node (node (lf 11068532865974057410572) (lf 8043708244528061857822) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 44535388872717) (lf 10805673996) (lf 44535388872717) (lf 44535388872717)) (node (lf 68727060930605) (lf 6567788564747913576460) (lf 68727060930605) (lf 68727060930605)) (node (lf 3359055) (lf 111061680865316) (lf 3359055) (lf 3359055)))) (node (node (node (lf 783713206245908618) (lf 7822104113566684741648) (lf 111063828348996) (lf 783713206245908618)) (node (lf 93696104730989123407757334) (lf 7600896323561772761134) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 981902380739747986) (lf 738678859909857306) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 140204444672215) (lf 9224317870850037137422) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 972878685320454294) (lf 7896026202248525037592) (lf 9076743947946906239044) (lf 972878685320454294)) (node (lf 16980091061) (lf 9371873831031705026614) (lf 16980091061) (lf 16980091061)) (node (lf 14564368537) (lf 1319022) (lf 14564368537) (lf 14564368537)) (node (lf 1153061709118423230) (lf 16778215444) (lf 1153061709118423230) (lf 1153061709118423230))) (node (node (lf 8191210140627843104910) (lf 9298077833243826683932) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 13826064583) (lf 8043744299713359953998) (lf 13826064583) (lf 13826064583)) (node (lf 761937) (lf 1157559260223012968) (lf 761937) (lf 761937)) (node (lf 3408169) (lf 7231925400095752077334) (lf 3408169) (lf 3408169))) (node (node (lf 96768768655502) (lf 9150368779262130241576) (lf 96768768655502) (lf 96768768655502)) (node (lf 130306960629957) (lf 1157515273717448718) (lf 130306960629957) (lf 130306960629957)) (node (lf 62129856929871) (lf 137448349712396) (lf 62129856929871) (lf 62129856929871)) (node (lf 3375457) (lf 8560172045895129923620) (lf 3375457) (lf 3375457)))))) (node (node (node (node (node (lf 1196170) (lf 3514795) (lf 7748524313849688014884) (lf 1196170)) (node (lf 3288719377) (lf 7527172394363048755240) (lf 3288719377) (lf 3288719377)) (node (lf 8117504253868195217548) (lf 891801246435426318) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 69826438324303) (lf 801717706868277260) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 1187857) (lf 6641530507245635469328) (lf 134153572876356) (lf 1187857)) (node (lf 100617327796375) (lf 9150422825756193669166) (lf 100617327796375) (lf 100617327796375)) (node (lf 46734814781461) (lf 1157532866709061658) (lf 46734814781461) (lf 46734814781461)) (node (lf 140204310192311) (lf 10066509844) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 50031738740763) (lf 9298077831044803428376) (lf 1107993268392411204) (lf 50031738740763)) (node (lf 4228341791) (lf 9298140897932261146678) (lf 4228341791) (lf 4228341791)) (node (lf 52232909905995) (lf 16509747233) (lf 52232909905995) (lf 52232909905995)) (node (lf 1056889) (lf 1044932977064558612) (lf 1056889) (lf 1056889))) (node (node (lf 270361) (lf 9371900838335818137628) (lf 270361) (lf 270361)) (node (lf 48933166964805) (lf 9371927887421373104206) (lf 48933166964805) (lf 48933166964805)) (node (lf 106390194915959185433296928) (lf 1157559260491448428) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3391789) (lf 9076680872263355498518) (lf 3391789) (lf 3391789)))) (node (node (node (lf 9597722763) (lf 3408241) (lf 107763280150566) (lf 9597722763)) (node (lf 16174686353) (lf 9372080988917983051816) (lf 16174686353) (lf 16174686353)) (node (lf 114912858300559) (lf 91270269943828) (lf 114912858300559) (lf 114912858300559)) (node (lf 1153054011597586640) (lf 1044913185855012878) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 945853788618670227) (lf 6715398548333900709904) (lf 135253487173706) (lf 945853788618670227)) (node (lf 8120639541) (lf 9371873826633658515502) (lf 8120639541) (lf 8120639541)) (node (lf 1098999269854716114) (lf 909817295487451172) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 9445854497302006923448) (lf 882790193923571732) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 120409073901723) (lf 7822131141761518780444) (lf 120409073901723) (lf 120409073901723)) (node (lf 516145) (lf 9371873833230728282170) (lf 516145) (lf 516145)) (node (lf 9224371956933029675210) (lf 1157536168062566468) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3211535) (lf 945866977925742612) (lf 3211535) (lf 3211535))) (node (node (lf 30239724216359) (lf 9371720695450234617886) (lf 30239724216359) (lf 30239724216359)) (node (lf 14027399365) (lf 9298276023513268551766) (lf 14027399365) (lf 14027399365)) (node (lf 2900074) (lf 78074720927756) (lf 2900074) (lf 2900074)) (node (lf 3408193) (lf 7231871359099246788634) (lf 3408193) (lf 3408193)))) (node (node (node (lf 112710479093899) (lf 3424633) (lf 8707745999584586399782) (lf 112710479093899)) (node (lf 33538661834789) (lf 9371864818334892130348) (lf 33538661834789) (lf 33538661834789)) (node (lf 7583965257) (lf 141303082745876) (lf 7583965257) (lf 7583965257)) (node (lf 2007157) (lf 7231871352502177021966) (lf 2007157) (lf 2007157))) (node (node (lf 1252030385236410391) (lf 9372080975723843518480) (lf 137454792163436) (lf 1252030385236410391)) (node (lf 67624059232307) (lf 9298276001523035996206) (lf 67624059232307) (lf 67624059232307)) (node (lf 122609976631495) (lf 1157552658723962918) (lf 122609976631495) (lf 122609976631495)) (node (lf 68727732084845) (lf 1044925280483049492) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 85837127663781805736280076) (lf 6862972507520915324956) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1515681) (lf 8855355999663247949896) (lf 1515681) (lf 1515681)) (node (lf 16980353243) (lf 1157554859894734918) (lf 16980353243) (lf 16980353243)) (node (lf 3277079) (lf 1108019656671526932) (lf 3277079) (lf 3277079))) (node (node (lf 11342766245) (lf 8043618172535514284062) (lf 11342766245) (lf 11342766245)) (node (lf 119860593524939) (lf 141300800765985) (lf 119860593524939) (lf 119860593524939)) (node (lf 131957033337000) (lf 1125976880844013580) (lf 131957033337000) (lf 131957033337000)) (node (lf 3457353) (lf 9224173762259030786074) (lf 3457353) (lf 3457353)))) (node (node (node (lf 1216014782356914191) (lf 3506557) (lf 107764085456946) (lf 1216014782356914191)) (node (lf 1098981675520925874) (lf 9371756733043346669614) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 185823237144659) (lf 1157540563022135318) (lf 185823237144659) (lf 185823237144659)) (node (lf 69827109511255) (lf 8707664921597154050062) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 963857191877664914) (lf 6862900447727854010392) (lf 8707809056576439468082) (lf 963857191877664914)) (node (lf 8389107771) (lf 9371927873127721943092) (lf 8389107771) (lf 8389107771)) (node (lf 5973385241) (lf 13556596769) (lf 5973385241) (lf 5973385241)) (node (lf 69827243728991) (lf 1125991174495322132) (lf 69827243728991) (lf 69827243728991))) (node (node (lf 52231030431767) (lf 7527109337371195686940) (lf 52231030431767) (lf 52231030431767)) (node (lf 14228750533) (lf 9371900864724097204300) (lf 14228750533) (lf 14228750533)) (node (lf 14967070927) (lf 1157562556744679498) (lf 14967070927) (lf 14967070927)) (node (lf 3490077) (lf 9224119716864478986262) (lf 3490077) (lf 3490077))) (node (node (lf 846773498580074636) (lf 8043744273325080887326) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 130306155323595) (lf 1157540562351046668) (lf 130306155323595) (lf 130306155323595)) (node (lf 13429788191944845393964) (lf 9224119711366920847372) (lf 13429788191944845393964) (lf 13429788191944845393964)) (node (lf 3293523) (lf 134151425392676) (lf 3293523) (lf 3293523))))) (node (node (node (node (lf 303125) (lf 3228003) (lf 8560199067492894195748) (lf 303125)) (node (lf 3288670225) (lf 9371846801737359360040) (lf 3288670225) (lf 3288670225)) (node (lf 44535523106831) (lf 1157540562485264398) (lf 44535523106831) (lf 44535523106831)) (node (lf 13503584177088541573166) (lf 9076689873965052117004) (lf 13503584177088541573166) (lf 13503584177088541573166))) (node (node (lf 82209907429036952849072140) (lf 7895909104260166680592) (lf 115462009143366) (lf 82209907429036952849072140)) (node (lf 135801968320663) (lf 8855337970971087274030) (lf 135801968320663) (lf 135801968320663)) (node (lf 51132995510293) (lf 1157554856941944858) (lf 51132995510293) (lf 51132995510293)) (node (lf 66528440295481) (lf 909809593067159572) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 1270064576834289691) (lf 9298239960631389061144) (lf 9224281872839343685702) (lf 1270064576834289691)) (node (lf 8523341879) (lf 9372026953419035902006) (lf 8523341879) (lf 8523341879)) (node (lf 67626072694811) (lf 16778535034) (lf 67626072694811) (lf 67626072694811)) (node (lf 2105593) (lf 1125997771565187092) (lf 2105593) (lf 2105593))) (node (node (lf 1319065) (lf 9150566931048665137180) (lf 1319065) (lf 1319065)) (node (lf 12101460473106039095364) (lf 9372062995410194464846) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 2105567) (lf 1157562559026380908) (lf 2105567) (lf 2105567)) (node (lf 3195187) (lf 9224434968838395494422) (lf 3195187) (lf 3195187)))) (node (node (node (lf 13624270987) (lf 3506545) (lf 127554489745446) (lf 13624270987)) (node (lf 168229171789875) (lf 9371729710346070769708) (lf 168229171789875) (lf 168229171789875)) (node (lf 122609439694991) (lf 2105364) (lf 122609439694991) (lf 122609439694991)) (node (lf 9445818463007429755056) (lf 1125977980355641358) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 3556974613) (lf 7822230214356251344912) (lf 14093762642) (lf 3556974613)) (node (lf 12416639157) (lf 9298113871936450363438) (lf 12416639157) (lf 12416639157)) (node (lf 48934106488855) (lf 1157559255659610148) (lf 48934106488855) (lf 48934106488855)) (node (lf 69827377979483) (lf 1044919782924828692) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 8043618172539944263818) (lf 9150296715071022415900) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 1056825) (lf 9298122885732774887482) (lf 1056825) (lf 1056825)) (node (lf 6241869909) (lf 1157554859760517188) (lf 6241869909) (lf 6241869909)) (node (lf 3408145) (lf 1126010965704917012) (lf 3408145) (lf 3408145))) (node (node (lf 100617059377319) (lf 8043564129339985739806) (lf 100617059377319) (lf 100617059377319)) (node (lf 15638077641) (lf 9298239996915272777818) (lf 15638077641) (lf 15638077641)) (node (lf 62129453998121) (lf 738667307118788620) (lf 62129453998121) (lf 62129453998121)) (node (lf 3522881) (lf 97866870046746) (lf 3522881) (lf 3522881)))) (node (node (node (lf 112711552868493) (lf 3539321) (lf 891803993067012134) (lf 112711552868493)) (node (lf 64324987412501) (lf 9371909854331165917228) (lf 64324987412501) (lf 64324987412501)) (node (lf 14027448521) (lf 141303619682324) (lf 14027448521) (lf 14027448521)) (node (lf 68727329169461) (lf 97866064740366) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1252047979033116695) (lf 6862891440528599253016) (lf 135256305746036) (lf 1252047979033116695)) (node (lf 67624193450011) (lf 7822257255745224917044) (lf 67624193450011) (lf 67624193450011)) (node (lf 135804653068487) (lf 1157560355305472038) (lf 135804653068487) (lf 135804653068487)) (node (lf 68727329366077) (lf 1107975676205760532) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 990895282853224602) (lf 8855220867485170778140) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 2105505) (lf 8855365006862502707272) (lf 2105505) (lf 2105505)) (node (lf 14832803997) (lf 1157560357452955718) (lf 14832803997) (lf 14832803997)) (node (lf 3424537) (lf 84672461881366) (lf 3424537) (lf 3424537))) (node (node (lf 12416524453) (lf 9371783745845017919518) (lf 12416524453) (lf 12416524453)) (node (lf 119860593516682) (lf 141304022384673) (lf 119860593516682) (lf 119860593516682)) (node (lf 8255283307) (lf 90169349013516) (lf 8255283307) (lf 8255283307)) (node (lf 3244363) (lf 7231871364596804927524) (lf 3244363) (lf 3244363)))) (node (node (node (lf 113809185431691) (lf 3408255) (lf 127555295051826) (lf 113809185431691)) (node (lf 31339772796951) (lf 7822239238048180518958) (lf 31339772796951) (lf 31339772796951)) (node (lf 14430150867) (lf 1157554856673509398) (lf 14430150867) (lf 14430150867)) (node (lf 1684415537923154006) (lf 8707745986390446866446) (lf 1684415537923154006) (lf 1684415537923154006))) (node (node (lf 1253401) (lf 7527028270378879615000) (lf 7453376426261984362564) (lf 1253401)) (node (lf 8389107757) (lf 8043618185729653817398) (lf 8389107757) (lf 8389107757)) (node (lf 103972048106303450790821912) (lf 14094180434) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 69826975227999) (lf 13556596756) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 86441664369572614550798350) (lf 8855274910680699322396) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 1468220762757857351) (lf 9298239989218691383372) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 14967038111) (lf 141301337931858) (lf 14967038111) (lf 14967038111)) (node (lf 3522847) (lf 111060741341206) (lf 3522847) (lf 3522847))) (node (node (lf 1433647) (lf 9371927861033094037534) (lf 1433647) (lf 1433647)) (node (lf 112713566560397) (lf 1098966829160628236) (lf 112713566560397) (lf 112713566560397)) (node (lf 139104127393965) (lf 111060070252556) (lf 139104127393965) (lf 139104127393965)) (node (lf 3539285) (lf 7305712384087305895972) (lf 3539285) (lf 3539285))))) (node (node (node (node (lf 13490135185) (lf 3178857) (lf 945846089083928612) (lf 13490135185)) (node (lf 11879702697) (lf 8855401018067335692328) (lf 11879702697) (lf 11879702697)) (node (lf 61029271330891) (lf 1157559254183215118) (lf 61029271330891) (lf 61029271330891)) (node (lf 62129856946281) (lf 9076707888363561631756) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 14026940557) (lf 7822131135164449013776) (lf 134153707094086) (lf 14026940557)) (node (lf 9076626847213796245654) (lf 7600977388355065577518) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 102762974726248130400518164) (lf 1157560354500165658) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 113643749955258445950943320) (lf 82470754238484) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 102814874558611) (lf 6198817663272125448220) (lf 1062960570116702282) (lf 102814874558611)) (node (lf 12819325111) (lf 8043681238323460374586) (lf 12819325111) (lf 12819325111)) (node (lf 138003542139083) (lf 1157536166854606898) (lf 138003542139083) (lf 138003542139083)) (node (lf 3285391) (lf 107759522054164) (lf 3285391) (lf 3285391))) (node (node (lf 3557105701) (lf 9372026939125384740892) (lf 3557105701) (lf 3557105701)) (node (lf 119310502125765) (lf 9372026969911710318676) (lf 119310502125765) (lf 119310502125765)) (node (lf 2105565) (lf 137449758998638) (lf 2105565) (lf 2105565)) (node (lf 3391797) (lf 90170288537626) (lf 3391797) (lf 3391797)))) (node (node (node (lf 3020038157) (lf 3309941) (lf 135251071254566) (lf 3020038157)) (node (lf 12282405043) (lf 9297969755648862617644) (lf 12282405043) (lf 12282405043)) (node (lf 999913480378728590) (lf 108862456250388) (lf 999913480378728590) (lf 999913480378728590)) (node (lf 2007219) (lf 9224047654872394416142) (lf 2007219) (lf 2007219))) (node (node (lf 46732801187861) (lf 9371864802941729341456) (lf 129757942218856) (lf 46732801187861)) (node (lf 12416622761) (lf 9371909855430677545006) (lf 12416622761) (lf 12416622761)) (node (lf 47834326425623) (lf 17248337958) (lf 47834326425623) (lf 47834326425623)) (node (lf 13946306041455445885018) (lf 1125984577425457172) (lf 13946306041455445885018) (lf 13946306041455445885018))) (node (node (lf 15944730714125) (lf 8043537106642709839900) (lf 15944730714125) (lf 15944730714125)) (node (lf 1564857) (lf 9298140900131284402234) (lf 1564857) (lf 1564857)) (node (lf 6241820749) (lf 1157559257807093828) (lf 6241820749) (lf 6241820749)) (node (lf 3522833) (lf 1126015363751493652) (lf 3522833) (lf 3522833))) (node (node (lf 12215238823) (lf 8043591150937750011934) (lf 12215238823) (lf 12215238823)) (node (lf 12175328519692063703115) (lf 9372081016405773746266) (lf 12175328519692063703115) (lf 12175328519692063703115)) (node (lf 1621357445551554600) (lf 882782497342128140) (lf 1621357445551554600) (lf 1621357445551554600)) (node (lf 3211591) (lf 115459056353306) (lf 3211591) (lf 3211591)))) (node (node (node (lf 918828891648401546) (lf 3277179) (lf 9224281855247157641254) (lf 918828891648401546)) (node (lf 93091568025198314593337364) (lf 9298239971626505338924) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 16174948557) (lf 141304022384660) (lf 16174948557) (lf 16174948557)) (node (lf 1675407238955171892) (lf 115458251046926) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 100615985504407) (lf 7895909108658213191704) (lf 7453367409167124955186) (lf 100615985504407)) (node (lf 1126004373065261234) (lf 9298077846437966217268) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 8191327264458147414166) (lf 11946696754) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 114852675792889672121417788) (lf 882796790993436692) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 17044242358287) (lf 8043591149838238384156) (lf 17044242358287) (lf 17044242358287)) (node (lf 5167980613) (lf 9150548940839411433544) (lf 5167980613) (lf 5167980613)) (node (lf 8523604059) (lf 1157552661139882058) (lf 8523604059) (lf 8523604059)) (node (lf 3244315) (lf 90170020102166) (lf 3244315) (lf 3244315))) (node (node (lf 1417261) (lf 8855355976573503766558) (lf 1417261) (lf 1417261)) (node (lf 42336231399437) (lf 141296639574028) (lf 42336231399437) (lf 42336231399437)) (node (lf 8255266891) (lf 7453223273088327909388) (lf 8255266891) (lf 8255266891)) (node (lf 3391821) (lf 97867541135396) (lf 3391821) (lf 3391821)))) (node (node (node (lf 113810124955787) (lf 5756068777307456864272) (lf 135251876560946) (lf 113810124955787)) (node (lf 65424633258007) (lf 9297978763947629002798) (lf 65424633258007) (lf 65424633258007)) (node (lf 14698602707) (lf 1157560354231730198) (lf 14698602707) (lf 14698602707)) (node (lf 17114800375) (lf 9076707889463073259534) (lf 17114800375) (lf 17114800375))) (node (node (lf 10330573028833030774806) (lf 7600842268271616311320) (lf 8560235113882099269700) (lf 10330573028833030774806)) (node (lf 12685107357) (lf 9371846809433940754486) (lf 12685107357) (lf 12685107357)) (node (lf 14564384921) (lf 15838576673) (lf 14564384921) (lf 14564384921)) (node (lf 115457138711701987074490430) (lf 901140) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 105014031999119) (lf 9371846795140289593372) (lf 105014031999119) (lf 105014031999119)) (node (lf 118211393167559) (lf 9372081008709192351820) (lf 118211393167559) (lf 118211393167559)) (node (lf 778333) (lf 1157562557281550418) (lf 778333) (lf 778333)) (node (lf 3260711) (lf 134150485868566) (lf 3260711) (lf 3260711))) (node (node (lf 105015105872015) (lf 9372080983420424912926) (lf 105015105872015) (lf 105015105872015)) (node (lf 130306155323589) (lf 141296773791758) (lf 130306155323589) (lf 130306155323589)) (node (lf 138554371571884) (lf 9396142092) (lf 138554371571884) (lf 138554371571884)) (node (lf 3359067) (lf 7305793448880598712356) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 13423018128) (lf 3211631) (lf 9224434976534976888868) (lf 13423018128)) (node (lf 11879686289) (lf 9150566937645734903848) (lf 11879686289) (lf 11879686289)) (node (lf 61028197523471) (lf 88521021014036) (lf 61028197523471) (lf 61028197523471)) (node (lf 111225898279995991998988336) (lf 747675606019375118) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 14161207443) (lf 9371702673355143708688) (lf 127556905664586) (lf 14161207443)) (node (lf 3825655833) (lf 8043708253324154880046) (lf 3825655833) (lf 3825655833)) (node (lf 134704738771141) (lf 11007172644) (lf 134704738771141) (lf 134704738771141)) (node (lf 136905775554793) (lf 738675003700232212) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 102815008776339) (lf 6862900449926877265948) (lf 1108000964973805650) (lf 102815008776339)) (node (lf 12819292319) (lf 9371864826031473524794) (lf 12819292319) (lf 12819292319)) (node (lf 122610245001371) (lf 1157559256599134258) (lf 122610245001371) (lf 122610245001371)) (node (lf 3482023) (lf 1044943972181000212) (lf 3482023) (lf 3482023))) (node (node (lf 11544101029) (lf 8043537107742221467678) (lf 11544101029) (lf 11544101029)) (node (lf 128107668906183) (lf 9371927891819419615318) (lf 128107668906183) (lf 128107668906183)) (node (lf 1777825) (lf 1157562559563251828) (lf 1777825) (lf 1777825)) (node (lf 3506487) (lf 7748371185964799000602) (lf 3506487) (lf 3506487)))) (node (node (node (lf 42334217805837) (lf 3309943) (lf 7748434242956652068902) (lf 42334217805837)) (node (lf 12550824083) (lf 9371783753541599313964) (lf 12550824083) (lf 12550824083)) (node (lf 5436465169) (lf 115459526115348) (lf 5436465169) (lf 5436465169)) (node (lf 2056403) (lf 90169483231246) (lf 2056403) (lf 2056403))) (node (node (lf 30238650343447) (lf 9371909838938003128336) (lf 137454523727976) (lf 30238650343447)) (node (lf 16711622825) (lf 9371927869829187059758) (lf 16711622825) (lf 16711622825)) (node (lf 65426780905495) (lf 909818394999078950) (lf 65426780905495) (lf 65426780905495)) (node (lf 13946306040904549089338) (lf 882795691481792532) (lf 13946306040904549089338) (lf 13946306040904549089338))) (node (node (lf 51129237069837) (lf 8043555121041219354652) (lf 51129237069837) (lf 51129237069837)) (node (lf 1548465) (lf 9372026955618059157562) (lf 1548465) (lf 1548465)) (node (lf 6241755165) (lf 1157536168196784198) (lf 6241755165) (lf 6241755165)) (node (lf 3293461) (lf 129749754937364) (lf 3293461) (lf 3293461))) (node (node (lf 57727649128487) (lf 7379535385880762466334) (lf 57727649128487) (lf 57727649128487)) (node (lf 1486246157188972619) (lf 9372081032898448162936) (lf 1486246157188972619) (lf 1486246157188972619)) (node (lf 132506789159081) (lf 1044912086343385100) (lf 132506789159081) (lf 132506789159081)) (node (lf 3342663) (lf 134150754304026) (lf 3342663) (lf 3342663)))) (node (node (node (lf 25840603766799) (lf 3391869) (lf 9224317884044176670758) (lf 25840603766799)) (node (lf 134702591025317) (lf 9372080991117006307372) (lf 134702591025317) (lf 134702591025317)) (node (lf 16174948497) (lf 10805755926) (lf 16174948497) (lf 16174948497)) (node (lf 136905641074869) (lf 134149948997646) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 118208171532435) (lf 9371648634557661675544) (lf 7453376416366379712562) (lf 118208171532435)) (node (lf 1126004372998078618) (lf 9371909858729212428340) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 8120901719) (lf 17248583748) (lf 8120901719) (lf 8120901719)) (node (lf 9445872513900345000124) (lf 1044926379994693652) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 52228882915343) (lf 7896026204447548293148) (lf 52228882915343) (lf 52228882915343)) (node (lf 117111747322053) (lf 9372081006510169096264) (lf 117111747322053) (lf 117111747322053)) (node (lf 8523604047) (lf 1098989370558283850) (lf 8523604047) (lf 8523604047)) (node (lf 3375389) (lf 7748371183765775745046) (lf 3375389) (lf 3375389))) (node (node (lf 90673421238059478307602444) (lf 8855364983772758523934) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 59928551661581) (lf 17248124940) (lf 59928551661581) (lf 59928551661581)) (node (lf 62129722466349) (lf 7231871351402665394188) (lf 62129722466349) (lf 62129722466349)) (node (lf 3162451) (lf 115459727441956) (lf 3162451) (lf 3162451)))) (node (node (node (lf 927828394321764490) (lf 7895891089861657165840) (lf 115461874925636) (lf 927828394321764490)) (node (lf 101717107957911) (lf 7822257252446690033710) (lf 101717107957911) (lf 101717107957911)) (node (lf 1744981) (lf 1157516374034399258) (lf 1744981) (lf 1744981)) (node (lf 140204444672183) (lf 1125977980356378638) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 1269787) (lf 9371765728147973521432) (lf 9224317900536851087428) (lf 1269787)) (node (lf 12684992669) (lf 8855392018564662329398) (lf 12684992669) (lf 12684992669)) (node (lf 14564270233) (lf 2105454) (lf 14564270233) (lf 14564270233)) (node (lf 1153061708849987774) (lf 882803388063301652) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 8191210140627843072142) (lf 9371864809538799108124) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 14362935495) (lf 8855401038958056620110) (lf 14362935495) (lf 14362935495)) (node (lf 729169) (lf 1157560359734657128) (lf 729169) (lf 729169)) (node (lf 3424553) (lf 7748434234160559046678) (lf 3424553) (lf 3424553))) (node (node (lf 104465417232526) (lf 9371765736944066543656) (lf 104465417232526) (lf 104465417232526)) (node (lf 121509793800333) (lf 1157516373229092878) (lf 121509793800333) (lf 121509793800333)) (node (lf 62129856929839) (lf 7231925394598193938444) (lf 62129856929839) (lf 62129856929839)) (node (lf 3408225) (lf 8707745998485074772004) (lf 3408225) (lf 3408225)))))) (node (node (node (node (node (lf 172045) (lf 3539297) (lf 8707755005684329529380) (lf 172045)) (node (lf 7583703087) (lf 7600959370658021179432) (lf 7583703087) (lf 7583703087)) (node (lf 8707854109071898132620) (lf 909815644944941070) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 69826438324271) (lf 7453367388276404027404) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 26939175854093) (lf 6862891436130552741904) (lf 135253084520516) (lf 26939175854093)) (node (lf 135801968418967) (lf 9297996778346138517550) (lf 135801968418967) (lf 135801968418967)) (node (lf 64327135158293) (lf 1157536165243994138) (lf 64327135158293) (lf 64327135158293)) (node (lf 1144050661371592886) (lf 801723200399654932) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 1270046982769180699) (lf 9371864807339775852568) (lf 9224480030123436720196) (lf 1270046982769180699)) (node (lf 8523341883) (lf 9371927874227233570870) (lf 8523341883) (lf 8523341883)) (node (lf 52232909905947) (lf 16510099574) (lf 52232909905947) (lf 52232909905947)) (node (lf 1056881) (lf 1062947375842476052) (lf 1056881) (lf 1056881))) (node (node (lf 270353) (lf 8043744272225569259548) (lf 270353) (lf 270353)) (node (lf 57729259987013) (lf 9150666037728258162766) (lf 57729259987013) (lf 57729259987013)) (node (lf 1827037) (lf 1108015261510713452) (lf 1827037) (lf 1827037)) (node (lf 3506477) (lf 9224254824853300346902) (lf 3506477) (lf 3506477)))) (node (node (node (lf 10403029131) (lf 3441009) (lf 108862791794726) (lf 10403029131)) (node (lf 1466419) (lf 7527055302971760164908) (lf 1466419) (lf 1466419)) (node (lf 114912858267791) (lf 141298384551956) (lf 114912858267791) (lf 114912858267791)) (node (lf 1153054011597586608) (lf 1062927584632930318) (lf 1153054011597586608) (lf 1153054011597586608))) (node (node (lf 1946361877) (lf 7822203192758487072784) (lf 137452510462026) (lf 1946361877)) (node (lf 3825541145) (lf 8043735274921919152174) (lf 3825541145) (lf 3825541145)) (node (lf 1098999269854716100) (lf 1157536165915082788) (lf 1098999269854716100) (lf 1098999269854716100)) (node (lf 9445854496202495295672) (lf 891797393312530452) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 6862900449933387776138) (lf 7895918118056491204636) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 499769) (lf 8043735281518988918842) (lf 499769) (lf 499769)) (node (lf 8191345281055680184474) (lf 945863684692525124) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 3244303) (lf 1062960569982205972) (lf 3244303) (lf 3244303))) (node (node (lf 161631296618535) (lf 6715398556030482104350) (lf 161631296618535) (lf 161631296618535)) (node (lf 128107668906181) (lf 9372062999808240975958) (lf 128107668906181) (lf 128107668906181)) (node (lf 1908841) (lf 6567680478356856487948) (lf 1908841) (lf 1908841)) (node (lf 3440961) (lf 7453232287984164061210) (lf 3440961) (lf 3440961)))) (node (node (node (lf 112711552835723) (lf 3449251) (lf 882796793812254758) (lf 112711552835723)) (node (lf 64325524299827) (lf 8855364991469339918380) (lf 64325524299827) (lf 64325524299827)) (node (lf 5436416017) (lf 10805428244) (lf 5436416017) (lf 5436416017)) (node (lf 68727597867093) (lf 7748380186566983991310) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1252047977422454807) (lf 5829873772398985314328) (lf 16375513198) (lf 1252047977422454807)) (node (lf 67624059232283) (lf 9372062977818008420398) (lf 67624059232283) (lf 67624059232283)) (node (lf 135804116164807) (lf 91270270533670) (lf 135804116164807) (lf 135804116164807)) (node (lf 68727732019293) (lf 1062939679260966932) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 85837127663781805736230924) (lf 7600842270470639566876) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 2105529) (lf 9150503904843137646664) (lf 2105529) (lf 2105529)) (node (lf 14832853149) (lf 108862456578118) (lf 14832853149) (lf 14832853149)) (node (lf 3293463) (lf 1126034055449444372) (lf 3293463) (lf 3293463))) (node (node (lf 128104447402149) (lf 8855274911780210950174) (lf 128104447402149) (lf 128104447402149)) (node (lf 981897982156300426) (lf 141302814277665) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 136355079848104) (lf 82472767504396) (lf 136355079848104) (lf 136355079848104)) (node (lf 3490121) (lf 7748515301152875118618) (lf 3490121) (lf 3490121)))) (node (node (node (lf 1216014783430656015) (lf 3539325) (lf 108863597101106) (lf 1216014783430656015)) (node (lf 1098981675520925860) (lf 6863008546213539004462) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 185823505580115) (lf 1044923634303172630) (lf 185823505580115) (lf 185823505580115)) (node (lf 69827109511223) (lf 9076599803072016171022) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 963870386017198226) (lf 7822131139562495524888) (lf 1062947375977168946) (lf 963870386017198226)) (node (lf 4094074909) (lf 9298239976024551850036) (lf 4094074909) (lf 4094074909)) (node (lf 8120901705) (lf 13557309514) (lf 8120901705) (lf 8120901705)) (node (lf 69827243728959) (lf 11945787412) (lf 69827243728959) (lf 69827243728959))) (node (node (lf 86440483642843358226989070) (lf 7822257242551085383708) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 1630279) (lf 8855419052257054507084) (lf 1630279) (lf 1630279)) (node (lf 14967070879) (lf 1157552661676752978) (lf 14967070879) (lf 14967070879)) (node (lf 3359007) (lf 97866601611286) (lf 3359007) (lf 3359007))) (node (node (lf 1062952877965025444) (lf 8855419026968287068190) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 114912724082829) (lf 1157552656979132428) (lf 114912724082829) (lf 114912724082829)) (node (lf 139104396091597) (lf 97865930522636) (lf 139104396091597) (lf 139104396091597)) (node (lf 3342675) (lf 135250937036836) (lf 3342675) (lf 3342675))))) (node (node (node (node (lf 565269) (lf 3260771) (lf 909817292064899108) (lf 565269)) (node (lf 7583703081) (lf 9371864816135868874792) (lf 7583703081) (lf 7583703081)) (node (lf 52232104534087) (lf 1157552657113350158) (lf 52232104534087) (lf 52232104534087)) (node (lf 13503521126143666798638) (lf 7748542315054057996300) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 10035389090458612408334) (lf 8043483056850111528976) (lf 127556637229126) (lf 10035389090458612408334)) (node (lf 7010591510958326464662) (lf 9150485876150976970798) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 64327672045589) (lf 141297579835418) (lf 64327672045589) (lf 64327672045589)) (node (lf 66528306077785) (lf 945838390622994452) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 87421711769747) (lf 9372026936926361485336) (lf 1062958371093446726) (lf 87421711769747)) (node (lf 4228243487) (lf 9298276005921082507318) (lf 4228243487) (lf 4228243487)) (node (lf 67626072629275) (lf 17249026170) (lf 67626072629275) (lf 67626072629275)) (node (lf 2105585) (lf 945863679390810132) (lf 2105585) (lf 2105585))) (node (node (lf 1319057) (lf 9298140883638609985564) (lf 1319057) (lf 1319057)) (node (lf 12101532535098593321030) (lf 9372081009808703979598) (lf 12101532535098593321030) (lf 12101532535098593321030)) (node (lf 1826977) (lf 141303619682414) (lf 1826977) (lf 1826977)) (node (lf 3277107) (lf 1098960780236013590) (lf 3277107) (lf 3277107)))) (node (node (node (lf 13624369291) (lf 3539313) (lf 129753513033766) (lf 13624369291)) (node (lf 168229171806259) (lf 7527082324569524437036) (lf 168229171806259) (lf 168229171806259)) (node (lf 122609439662223) (lf 141299189956628) (lf 122609439662223) (lf 122609439662223)) (node (lf 2023669) (lf 6124994650483552600078) (lf 2023669) (lf 2023669))) (node (node (lf 5704458261) (lf 9371765723749927010320) (lf 134154512400466) (lf 5704458261)) (node (lf 12416639145) (lf 9371900848231422787630) (lf 12416639145) (lf 12416639145)) (node (lf 65427317907539) (lf 1125990075454144548) (lf 65427317907539) (lf 65427317907539)) (node (lf 69827377979451) (lf 1062934181702746132) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 8043618171440365453450) (lf 9297870667660967264284) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1056817) (lf 9371909862027747311674) (lf 1056817) (lf 1056817)) (node (lf 6241869901) (lf 107762944950340) (lf 6241869901) (lf 6241869901)) (node (lf 3440913) (lf 1044950569250865172) (lf 3440913) (lf 3440913))) (node (node (lf 100067236446375) (lf 8855220868584682405918) (lf 100067236446375) (lf 100067236446375)) (node (lf 15638143177) (lf 9372026973210245202010) (lf 15638143177) (lf 15638143177)) (node (lf 66527500509225) (lf 747674506507747340) (lf 66527500509225) (lf 66527500509225)) (node (lf 3547567) (lf 107762474844186) (lf 3547567) (lf 3547567)))) (node (node (node (lf 112711552966797) (lf 3187075) (lf 9224263840848648126502) (lf 112711552966797)) (node (lf 33538661720085) (lf 8855419034664868462636) (lf 33538661720085) (lf 33538661720085)) (node (lf 16174948559) (lf 135250735710228) (lf 16174948559) (lf 16174948559)) (node (lf 1675407239156768852) (lf 107761669537806) (lf 1675407239156768852) (lf 1675407239156768852))) (node (node (lf 87421443301523) (lf 7379400274593406222360) (lf 137455329034356) (lf 87421443301523)) (node (lf 67623924949019) (lf 8043618184630142189620) (lf 67623924949019) (lf 67623924949019)) (node (lf 122609976533143) (lf 1125991177113255974) (lf 122609976533143) (lf 122609976533143)) (node (lf 114852675792889672658419804) (lf 1125990074983677972) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 8117414157133615939724) (lf 9371729701549977747484) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 9445588753034933305504) (lf 9150512912042392404040) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 14832738461) (lf 1157562556476244038) (lf 14832738461) (lf 14832738461)) (node (lf 3473689) (lf 9076491721079005593622) (lf 3473689) (lf 3473689))) (node (node (lf 128105521160357) (lf 8043681222930297585694) (lf 128105521160357) (lf 128105521160357)) (node (lf 1679437) (lf 137449759055994) (lf 1679437) (lf 1679437)) (node (lf 7315742795) (lf 6567779557548658819084) (lf 7315742795) (lf 7315742795)) (node (lf 3260747) (lf 7305658340891777351716) (lf 3260747) (lf 3260747)))) (node (node (node (lf 113810124972175) (lf 3441023) (lf 129754318340146) (lf 113810124972175)) (node (lf 34638307680295) (lf 7896026214343152943150) (lf 34638307680295) (lf 34638307680295)) (node (lf 118211795902611) (lf 88520753266710) (lf 118211795902611) (lf 118211795902611)) (node (lf 1684415537923153974) (lf 9224254820455253835790) (lf 1684415537923153974) (lf 1684415537923153974))) (node (node (lf 48929945346069) (lf 7527046284777389129752) (lf 7748542345840383574084) (lf 48929945346069)) (node (lf 8389107741) (lf 9297996782744185028662) (lf 8389107741) (lf 8389107741)) (node (lf 14564384981) (lf 17248698450) (lf 14564384981) (lf 14564384981)) (node (lf 115457138711704186634747966) (lf 14093533204) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 86441664369572614550765582) (lf 9150422815860589019164) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 179225630408775) (lf 9372026965513663807564) (lf 179225630408775) (lf 179225630408775)) (node (lf 17114587343) (lf 1157559258746617938) (lf 17114587343) (lf 17114587343)) (node (lf 3326245) (lf 115458787917846) (lf 3326245) (lf 3326245))) (node (node (lf 61026049777679) (lf 9150666011339979096094) (lf 61026049777679) (lf 61026049777679)) (node (lf 130306960629963) (lf 1157559254048997388) (lf 130306960629963) (lf 130306960629963)) (node (lf 138554573168844) (lf 115458116829196) (lf 138554573168844) (lf 138554573168844)) (node (lf 3490135) (lf 7453286336677250744356) (lf 3490135) (lf 3490135))))) (node (node (node (node (lf 13490266257) (lf 3211625) (lf 9224317882944665042980) (lf 13490266257)) (node (lf 11879702673) (lf 9150548923247225389096) (lf 11879702673) (lf 11879702673)) (node (lf 52232104534031) (lf 1157560353694859278) (lf 52232104534031) (lf 52232104534031)) (node (lf 62129722695761) (lf 9224281840953506480140) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 7674638256168252850316) (lf 7895918111459421437968) (lf 135253218738246) (lf 7674638256168252850316)) (node (lf 9076653869361651826838) (lf 9298077843139431333934) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 119311307530437) (lf 1157562553523453978) (lf 119311307530437) (lf 119311307530437)) (node (lf 113643749955258445950812216) (lf 1098960780235292692) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 120407060603027) (lf 6346391615862070296604) (lf 9224434997425697816650) (lf 120407060603027)) (node (lf 12819325103) (lf 8043699252721969889338) (lf 12819325103) (lf 12819325103)) (node (lf 121510733373595) (lf 1157540564901183538) (lf 121510733373595) (lf 121510733373595)) (node (lf 3350935) (lf 1107993268392067092) (lf 3350935) (lf 3350935))) (node (node (lf 1315079681447624741) (lf 9372062967922403770396) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 128106595147973) (lf 9372081013107238862932) (lf 128106595147973) (lf 128106595147973)) (node (lf 1810593) (lf 141304022384750) (lf 1810593) (lf 1810593)) (node (lf 3424565) (lf 6567779565245240213530) (lf 3424565) (lf 3424565)))) (node (node (node (lf 24740957921293) (lf 3211639) (lf 137450094542886) (lf 24740957921293)) (node (lf 12550840499) (lf 9371765739143089799212) (lf 12550840499) (lf 12550840499)) (node (lf 999913480378695822) (lf 141300532297748) (lf 999913480378695822) (lf 999913480378695822)) (node (lf 2056439) (lf 84671925010446) (lf 2056439) (lf 2056439))) (node (node (lf 5704687637) (lf 8043708236831480463376) (lf 15570157672) (lf 5704687637)) (node (lf 12416622745) (lf 8855419035764380090414) (lf 12416622745) (lf 12416622745)) (node (lf 65426781003799) (lf 801732003941990438) (lf 65426781003799) (lf 65426781003799)) (node (lf 13946306041455445884986) (lf 747687700647411732) (lf 13946306041455445884986) (lf 13946306041455445884986))) (node (node (lf 33537051025429) (lf 9371702679952213475356) (lf 33537051025429) (lf 33537051025429)) (node (lf 1564849) (lf 9371927876426256826426) (lf 1564849) (lf 1564849)) (node (lf 8389369941) (lf 1157560357318737988) (lf 8389369941) (lf 8389369941)) (node (lf 3178773) (lf 1062977062656868372) (lf 3178773) (lf 3178773))) (node (node (lf 1384489) (lf 6863008537417445982238) (lf 1384489) (lf 1384489)) (node (lf 1486237360290627659) (lf 9298276037806919712880) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 1621361843598065704) (lf 891789696731086860) (lf 1621361843598065704) (lf 1621361843598065704)) (node (lf 3227975) (lf 127553684439066) (lf 3227975) (lf 3227975)))) (node (node (node (lf 918828892453707914) (lf 3309947) (lf 8707809049979369701414) (lf 918828892453707914)) (node (lf 93091568025198314593222676) (lf 9372026947921477763116) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 14027432081) (lf 1157515274254319638) (lf 14027432081) (lf 14027432081)) (node (lf 16980549845) (lf 127552879132686) (lf 16980549845) (lf 16980549845))) (node (node (lf 118208171548823) (lf 8043483061248158040088) (lf 7748515314347014651954) (lf 118208171548823)) (node (lf 9224227824150620029082) (lf 9371864822732938641460) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 9076798002144061571222) (lf 17248436274) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 114852675792886373586534460) (lf 891803990382395412) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 34636696870935) (lf 9297969746852769595420) (lf 34636696870935) (lf 34636696870935)) (node (lf 5704851525) (lf 9371909869724328706120) (lf 5704851525) (lf 5704851525)) (node (lf 6376087583) (lf 1157554860163170378) (lf 6376087583) (lf 6376087583)) (node (lf 3277083) (lf 6567779563046216957974) (lf 3277083) (lf 3277083))) (node (node (lf 59926403915789) (lf 9298077834343338311710) (lf 59926403915789) (lf 59926403915789)) (node (lf 59929625469003) (lf 1157509776025010188) (lf 59929625469003) (lf 59929625469003)) (node (lf 1941613) (lf 7748371178268217606156) (lf 1941613) (lf 1941613)) (node (lf 3457357) (lf 107763145932836) (lf 3457357) (lf 3457357)))) (node (node (node (lf 113811198697611) (lf 5829855753602429288464) (lf 137450899849266) (lf 113811198697611)) (node (lf 65424633159703) (lf 9371765740242601426990) (lf 65424633159703) (lf 65424633159703)) (node (lf 14430134419) (lf 1125988427595989014) (lf 14430134419) (lf 14430134419)) (node (lf 16712130775) (lf 945833994456023054) (lf 16712130775) (lf 16712130775))) (node (node (lf 10330573028833030774804) (lf 7527082313574408159256) (lf 945863681269973060) (lf 10330573028833030774804)) (node (lf 12685058221) (lf 9371864823832450269238) (lf 12685058221) (lf 12685058221)) (node (lf 14564368585) (lf 17248911468) (lf 14564368585) (lf 14564368585)) (node (lf 1153061709118619870) (lf 16375513108) (lf 1153061709118619870) (lf 1153061709118619870))) (node (node (lf 8191075032088930599054) (lf 8043699236229295472668) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 117661570236615) (lf 8855392031758801862734) (lf 117661570236615) (lf 117661570236615)) (node (lf 778329) (lf 1157554862176436328) (lf 778329) (lf 778329)) (node (lf 3309863) (lf 135249997512726) (lf 3309863) (lf 3309863))) (node (node (lf 855780697969049742) (lf 7379481348182792060968) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 114912724033677) (lf 1157509776159227918) (lf 114912724033677) (lf 114912724033677)) (node (lf 1135039063399170220) (lf 134149814779916) (lf 1135039063399170220) (lf 1135039063399170220)) (node (lf 3490139) (lf 7453367401470543560740) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 13423149200) (lf 3244399) (lf 1107975676206366756) (lf 13423149200)) (node (lf 16174686381) (lf 9298140890235679752232) (lf 16174686381) (lf 16174686381)) (node (lf 61029271330831) (lf 141297579147284) (lf 61029271330831) (lf 61029271330831)) (node (lf 111225898279995991730552880) (lf 9529622542) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 12013756563) (lf 7527046280379342618640) (lf 129755928952906) (lf 12013756563)) (node (lf 8120639543) (lf 8855364992568851546158) (lf 8120639543) (lf 8120639543)) (node (lf 134705007206597) (lf 17248321572) (lf 134705007206597) (lf 134705007206597)) (node (lf 136905775456473) (lf 747682203089190932) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 120407194820755) (lf 7379409283991684235292) (lf 1126029657402884204) (lf 120407194820755)) (node (lf 12819226783) (lf 8043708259921224646714) (lf 12819226783) (lf 12819226783)) (node (lf 138003407855819) (lf 1157560356110778418) (lf 138003407855819) (lf 138003407855819)) (node (lf 3514795) (lf 1062958370958917652) (lf 3514795) (lf 3514795))) (node (node (lf 12080971941) (lf 6862963501421172195358) (lf 12080971941) (lf 12080971941)) (node (lf 14564270279) (lf 9150666042126304673878) (lf 14564270279) (lf 14564270279)) (node (lf 2105553) (lf 1126035157578367094) (lf 2105553) (lf 2105553)) (node (lf 3522871) (lf 738675008666370074) (lf 3522871) (lf 3522871)))) (node (node (node (lf 95117487743115) (lf 3342711) (lf 801732000519438374) (lf 95117487743115)) (node (lf 837769598330101906) (lf 7527172396562072010796) (lf 837769598330101906) (lf 837769598330101906)) (node (lf 5436448841) (lf 141301337702420) (lf 5436448841) (lf 5436448841)) (node (lf 2056371) (lf 7231862345302922264590) (lf 2056371) (lf 2056371))) (node (node (lf 47830836387863) (lf 9150666003643397701648) (lf 15838593132) (lf 47830836387863)) (node (lf 16711622809) (lf 9150666020136072118318) (lf 16711622809) (lf 16711622809)) (node (lf 103367511432038939215151126) (lf 1157536166049300518) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 17114833147) (lf 891802890870751252) (lf 17114833147) (lf 17114833147))) (node (node (lf 51129237020685) (lf 8855211860285916020764) (lf 51129237020685) (lf 51129237020685)) (node (lf 1548449) (lf 9298276008120105762874) (lf 1548449) (lf 1548449)) (node (lf 8389369885) (lf 945864784204152902) (lf 8389369885) (lf 8389369885)) (node (lf 3162391) (lf 1126029657402867732) (lf 3162391) (lf 3162391))) (node (node (lf 10920940896786848227366) (lf 7527109338470707314718) (lf 10920940896786848227366) (lf 10920940896786848227366)) (node (lf 120410416455883) (lf 88520082333708) (lf 120410416455883) (lf 120410416455883)) (node (lf 136904835670185) (lf 1062926485121302540) (lf 136904835670185) (lf 136904835670185)) (node (lf 3375433) (lf 135250265948186) (lf 3375433) (lf 3375433)))) (node (node (node (lf 43432789811215) (lf 3416479) (lf 1062940778907402278) (lf 43432789811215)) (node (lf 134702859460773) (lf 6862999539014284247086) (lf 134702859460773) (lf 134702859460773)) (node (lf 1728595) (lf 17248206870) (lf 1728595) (lf 1728595)) (node (lf 139104664330421) (lf 135249460641806) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 118209782145171) (lf 6198817661073102192664) (lf 9224263847445717893170) (lf 118209782145171)) (node (lf 4094124085) (lf 8855419039062914973748) (lf 4094124085) (lf 4094124085)) (node (lf 5973401625) (lf 13288128545) (lf 5973401625) (lf 5973401625)) (node (lf 9445872513899808129212) (lf 1062940778772611092) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 52231030431771) (lf 8043600157037493141532) (lf 52231030431771) (lf 52231030431771)) (node (lf 116561924391109) (lf 8855365009061525962828) (lf 116561924391109) (lf 116561924391109)) (node (lf 6375989279) (lf 1157559258209747018) (lf 6375989279) (lf 6375989279)) (node (lf 3391773) (lf 738672809643114518) (lf 3391773) (lf 3391773))) (node (node (lf 97318390243469) (lf 9371873817837565493278) (lf 97318390243469) (lf 97318390243469)) (node (lf 100344827939109294114947084) (lf 882794047046451212) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 68726792233005) (lf 7748380185467472363532) (lf 68726792233005) (lf 68726792233005)) (node (lf 3195219) (lf 127554355527716) (lf 3195219) (lf 3195219)))) (node (node (node (lf 927837190414786698) (lf 8043465042451602014224) (lf 127556503011396) (lf 927837190414786698)) (node (lf 101717107859607) (lf 7896044228741662457902) (lf 101717107859607) (lf 101717107859607)) (node (lf 48933972369477) (lf 10335035418) (lf 48933972369477) (lf 48933972369477)) (node (lf 136905775308983) (lf 693636807732150292) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 32437673631771) (lf 7822257240352062128152) (lf 1044942873072304196) (lf 32437673631771)) (node (lf 16980091053) (lf 9371900852629469298742) (lf 16980091053) (lf 16980091053)) (node (lf 16711884953) (lf 16375513121) (lf 16711884953) (lf 16711884953)) (node (lf 2105473) (lf 891810587452260372) (lf 2105473) (lf 2105473))) (node (node (lf 1318945) (lf 8043708243428550230044) (lf 1318945) (lf 1318945)) (node (lf 14362984647) (lf 9298122896727891165262) (lf 14362984647) (lf 14362984647)) (node (lf 1056857) (lf 1126027460996972648) (lf 1056857) (lf 1056857)) (node (lf 3457321) (lf 9224173760060007530518) (lf 3457321) (lf 3457321))) (node (node (lf 855780697969049742) (lf 8043618178033072422952) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 130305886822541) (lf 9529729038) (lf 130305886822541) (lf 130305886822541)) (node (lf 69826572574799) (lf 7305712370893166362636) (lf 69826572574799) (lf 69826572574799)) (node (lf 3440993) (lf 882795694300626980) (lf 3440993) (lf 3440993)))))) (node (node (node (node (node (lf 303117) (lf 3162467) (lf 891802893555384356) (lf 303117)) (node (lf 3288702993) (lf 7896107275837910876200) (lf 3288702993) (lf 3288702993)) (node (lf 8707854109071898083468) (lf 1157536164438687758) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 69826438094895) (lf 7748515293456293724172) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 44531361898509) (lf 7379400270195359711248) (lf 137452107808836) (lf 44531361898509)) (node (lf 105015642742935) (lf 9371783754641110941742) (lf 105015642742935) (lf 105015642742935)) (node (lf 64327403610133) (lf 1157540563290570778) (lf 64327403610133) (lf 64327403610133)) (node (lf 2039929) (lf 882787994900283412) (lf 2039929) (lf 2039929))) (node (node (lf 1270064574955225115) (lf 9371909843336049639448) (lf 8707773038774536716358) (lf 1270064574955225115)) (node (lf 4228309039) (lf 9150666024534118629430) (lf 4228309039) (lf 4228309039)) (node (lf 67626072694859) (lf 17248993398) (lf 67626072694859) (lf 67626072694859)) (node (lf 2105599) (lf 97863917256724) (lf 2105599) (lf 2105599))) (node (node (lf 1319071) (lf 9371909845535072895004) (lf 1319071) (lf 1319071)) (node (lf 57729796874311) (lf 9298239990318203011150) (lf 57729796874311) (lf 57729796874311)) (node (lf 1827033) (lf 1157560360003092588) (lf 1827033) (lf 1827033)) (node (lf 3359023) (lf 9076743922658138800150) (lf 3359023) (lf 3359023)))) (node (node (node (lf 13624254603) (lf 3457393) (lf 111061815083046) (lf 13624254603)) (node (lf 32439284441139) (lf 8855220876281263800364) (lf 32439284441139) (lf 32439284441139)) (node (lf 122609439695047) (lf 270356) (lf 122609439695047) (lf 122609439695047)) (node (lf 1153054011597390000) (lf 78072707710990) (lf 1153054011597390000) (lf 1153054011597390000))) (node (node (lf 29139004497941) (lf 8043564121643404345360) (lf 127557442535506) (lf 29139004497941)) (node (lf 8120639529) (lf 8855392014166615818286) (lf 8120639529) (lf 8120639529)) (node (lf 1761367) (lf 1157552658589745188) (lf 1761367) (lf 1761367)) (node (lf 2056315) (lf 909811792090447892) (lf 2056315) (lf 2056315))) (node (node (lf 8043492070650799079562) (lf 8043492070646436053020) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 499761) (lf 8043744288718243676218) (lf 499761) (lf 499761)) (node (lf 9224371956933029675162) (lf 1157540566109143108) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3293455) (lf 111058056986644) (lf 3293455) (lf 3293455))) (node (node (lf 161631833489447) (lf 6862972508620426952734) (lf 161631833489447) (lf 161631833489447)) (node (lf 14564270277) (lf 9372081014206750490710) (lf 14564270277) (lf 14564270277)) (node (lf 66528037642313) (lf 675616911396077580) (lf 66528037642313) (lf 66528037642313)) (node (lf 3473729) (lf 7748380193164053757978) (lf 3473729) (lf 3473729)))) (node (node (node (lf 95118293082253) (lf 3473785) (lf 9076680881059448520742) (lf 95118293082253)) (node (lf 29140480991253) (lf 9371873825534146887724) (lf 29140480991253) (lf 29140480991253)) (node (lf 7583965201) (lf 17247879188) (lf 7583965201) (lf 7583965201)) (node (lf 68727597867061) (lf 747675610851360782) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 1252047979033067543) (lf 6198808653873847435288) (lf 16509747310) (lf 1252047979033067543)) (node (lf 34638576115739) (lf 9372080992216517935150) (lf 34638576115739) (lf 34638576115739)) (node (lf 118211661586583) (lf 141298385141798) (lf 118211661586583) (lf 118211661586583)) (node (lf 68727732019261) (lf 90167335747604) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 121506572230797) (lf 7822203199355556839452) (lf 121506572230797) (lf 121506572230797)) (node (lf 1450145) (lf 9298077857433082495048) (lf 1450145) (lf 1450145)) (node (lf 14832804045) (lf 141300532625478) (lf 14832804045) (lf 14832804045)) (node (lf 3375385) (lf 1126035154961088532) (lf 3375385) (lf 3375385))) (node (node (lf 15637749927) (lf 9150422816960100646942) (lf 15637749927) (lf 15637749927)) (node (lf 113263389532298) (lf 134151224172660) (lf 113263389532298) (lf 113263389532298)) (node (lf 1117024664621220008) (lf 7231799293808627335180) (lf 1117024664621220008) (lf 1117024664621220008)) (node (lf 3539273) (lf 1098962979259269146) (lf 3539273) (lf 3539273)))) (node (node (node (lf 1216014783430770703) (lf 3359103) (lf 111062620389426) (lf 1216014783430770703)) (node (lf 1499191) (lf 7379517380278345973806) (lf 1499191) (lf 1499191)) (node (lf 185823505596499) (lf 1157552657650221078) (lf 185823505596499) (lf 185823505596499)) (node (lf 66528440148023) (lf 9224173755661961019406) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 963870386419859607) (lf 8043492068447412797464) (lf 1098976173398802482) (lf 963870386419859607)) (node (lf 8389107765) (lf 9372026952319524274228) (lf 8389107765) (lf 8389107765)) (node (lf 5973286937) (lf 17248632906) (lf 5973286937) (lf 5973286937)) (node (lf 69827243663455) (lf 13153894420) (lf 69827243663455) (lf 69827243663455))) (node (node (lf 86441664234464075638292494) (lf 7896044218846057807900) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 47834058006599) (lf 9371927886321861476428) (lf 47834058006599) (lf 47834058006599)) (node (lf 14967038159) (lf 1157554860700041298) (lf 14967038159) (lf 14967038159)) (node (lf 3408159) (lf 107762206408726) (lf 3408159) (lf 3408159))) (node (node (lf 1062952877965025420) (lf 9150566932148176764958) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 121509793849541) (lf 1157554856002420748) (lf 121509793849541) (lf 121509793849541)) (node (lf 139104396091565) (lf 107761535320076) (lf 139104396091565) (lf 139104396091565)) (node (lf 3391829) (lf 137449960325156) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 565285) (lf 3309923) (lf 9224281854147646013476) (lf 565285)) (node (lf 7583703057) (lf 8855364989270316662824) (lf 7583703057) (lf 7583703057)) (node (lf 61028197556295) (lf 88520216395790) (lf 61028197556295) (lf 61028197556295)) (node (lf 13503584176538449985582) (lf 909804097925365772) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 10035389090458612408332) (lf 9371648630159615164432) (lf 129755660517446) (lf 10035389090458612408332)) (node (lf 9076653869361651925158) (lf 9298059828740921819182) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 64327135043605) (lf 1098966830100152346) (lf 64327135043605) (lf 64327135043605)) (node (lf 66528306077753) (lf 1044917583901540372) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 102815008792731) (lf 9372062965723380514840) (lf 9076861042636729712710) (lf 102815008792731)) (node (lf 8523341871) (lf 9372062982216054931510) (lf 8523341871) (lf 8523341871)) (node (lf 104576584825608357357895706) (lf 1157532868319674418) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3219847) (lf 1044942872669356052) (lf 3219847) (lf 3219847))) (node (node (lf 1351717) (lf 9371927859933582409756) (lf 1351717) (lf 1351717)) (node (lf 12101532535098593321028) (lf 9371909876321398472788) (lf 12101532535098593321028) (lf 12101532535098593321028)) (node (lf 1810649) (lf 135250735710318) (lf 1810649) (lf 1810649)) (node (lf 3309875) (lf 1107967979624972310) (lf 3309875) (lf 3309875)))) (node (node (node (lf 909811796654784651) (lf 3178869) (lf 11140972582) (lf 909811796654784651)) (node (lf 102816619602099) (lf 7822230229749414133804) (lf 102816619602099) (lf 102816619602099)) (node (lf 999913480378728646) (lf 107762944606228) (lf 999913480378728646) (lf 999913480378728646)) (node (lf 2056437) (lf 82472901722126) (lf 2056437) (lf 2056437))) (node (node (lf 46732801155093) (lf 8043618164838932889616) (lf 135254024044626) (lf 46732801155093)) (node (lf 12416639129) (lf 9150548926545760272430) (lf 12416639129) (lf 12416639129)) (node (lf 52232641470487) (lf 11140382753) (lf 52232641470487) (lf 52232641470487)) (node (lf 68727731871803) (lf 84669777526804) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 8043618172539877081226) (lf 9371657643955939688476) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 96718788214909369626001440) (lf 8855419042361449857082) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 8389369947) (lf 141300398407748) (lf 8389369947) (lf 8389369947)) (node (lf 3457297) (lf 1062964968028782612) (lf 3457297) (lf 3457297))) (node (node (lf 11678318759) (lf 6862999530218191224862) (lf 11678318759) (lf 11678318759)) (node (lf 8560262142083443769540) (lf 9298276025712291807322) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1621361844068098120) (lf 9395404812) (lf 1621361844068098120) (lf 1621361844068098120)) (node (lf 3178821) (lf 108861986488346) (lf 3178821) (lf 3178821)))) (node (node (node (lf 774704907479523466) (lf 3219847) (lf 7748542329347709157414) (lf 774704907479523466)) (node (lf 64324987297813) (lf 9298140892434703007788) (lf 64324987297813) (lf 64324987297813)) (node (lf 14027448465) (lf 141303753916436) (lf 14027448465) (lf 14027448465)) (node (lf 1675407239156768820) (lf 108861181181966) (lf 1675407239156768820) (lf 1675407239156768820))) (node (node (lf 100615582834835) (lf 7600761203478323494936) (lf 137455463252086) (lf 100615582834835)) (node (lf 138001260109979) (lf 7527172400960118521908) (lf 138001260109979) (lf 138001260109979)) (node (lf 135804116066455) (lf 1157562554328760358) (lf 135804116066455) (lf 135804116066455)) (node (lf 114852675792889672658419772) (lf 11140382740) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 990895282853224588) (lf 6862999529118679597084) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 1613893) (lf 9371873840927309676616) (lf 1613893) (lf 1613893)) (node (lf 6376087639) (lf 945866983227408458) (lf 6376087639) (lf 6376087639)) (node (lf 3490073) (lf 9224065673668950442006) (lf 3490073) (lf 3490073))) (node (node (lf 15637749925) (lf 9371846796239801221150) (lf 15637749925) (lf 15637749925)) (node (lf 59928820162635) (lf 1157503178955145228) (lf 59928820162635) (lf 59928820162635)) (node (lf 8255299691) (lf 7231862344203410636812) (lf 8255299691) (lf 8255299691)) (node (lf 3293515) (lf 9002758795676143108132) (lf 3293515) (lf 3293515)))) (node (node (node (lf 113811198713999) (lf 3506559) (lf 11946278962) (lf 113811198713999)) (node (lf 30239992635415) (lf 8855256906177794457646) (lf 30239992635415) (lf 30239992635415)) (node (lf 120410819158163) (lf 1098966829831716886) (lf 120410819158163) (lf 120410819158163)) (node (lf 1684412239320891446) (lf 7748542316153569624078) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 10330428900450345598996) (lf 8855211858086892765208) (lf 9076707919149887209540) (lf 10330428900450345598996)) (node (lf 12685107381) (lf 9371783759039157452854) (lf 12685107381) (lf 12685107381)) (node (lf 14564384969) (lf 15570108449) (lf 14564384969) (lf 14564384969)) (node (lf 115457138711704186634616894) (lf 15570108436) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 87421577519247) (lf 9297996768450533867548) (lf 87421577519247) (lf 87421577519247)) (node (lf 179226167279687) (lf 9298276018015710412876) (lf 179226167279687) (lf 179226167279687)) (node (lf 14966972575) (lf 1157560358258262098) (lf 14966972575) (lf 14966972575)) (node (lf 3211559) (lf 129752439291926) (lf 3211559) (lf 3211559))) (node (node (lf 61027123585039) (lf 9298239963929923944478) (lf 61027123585039) (lf 61027123585039)) (node (lf 121509793849485) (lf 1125988426924900364) (lf 121509793849485) (lf 121509793849485)) (node (lf 138554573168812) (lf 127552744914956) (lf 138554573168812) (lf 138554573168812)) (node (lf 3539287) (lf 7748434241857140441124) (lf 3539287) (lf 3539287))))) (node (node (node (node (lf 13490266265) (lf 3178861) (lf 1044925280886259748) (lf 13490266265)) (node (lf 16174686383) (lf 9371909852132142661672) (lf 16174686383) (lf 16174686383)) (node (lf 61028197556239) (lf 1157562552718147598) (lf 61028197556239) (lf 61028197556239)) (node (lf 62129722695729) (lf 693632409685622798) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 10403111059) (lf 8043492064049366286352) (lf 137452242026566) (lf 10403111059)) (node (lf 9076653868811560468630) (lf 9371864819434403758126) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 121510330785989) (lf 1157516374705487908) (lf 121510330785989) (lf 121510330785989)) (node (lf 113643749955258445145505848) (lf 1107967979624251412) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 102814874558603) (lf 6641539521041959993372) (lf 9224471026222716846154) (lf 102814874558603)) (node (lf 12819325087) (lf 8855355991966666555450) (lf 12819325087) (lf 12819325087)) (node (lf 122610245066955) (lf 1157552659529269298) (lf 122610245066955) (lf 122610245066955)) (node (lf 3416479) (lf 1126007667169984532) (lf 3416479) (lf 3416479))) (node (node (lf 99517413531813) (lf 9372080982320913285148) (lf 99517413531813) (lf 99517413531813)) (node (lf 13490512069) (lf 8855419057754612645974) (lf 13490512069) (lf 13490512069)) (node (lf 1777873) (lf 1108019659557224564) (lf 1777873) (lf 1777873)) (node (lf 3359031) (lf 7231862351899992031258) (lf 3359031) (lf 3359031)))) (node (node (node (lf 42333143965709) (lf 3252619) (lf 7231925408891845099558) (lf 42333143965709)) (node (lf 12148170899) (lf 7527109346167288709164) (lf 12148170899) (lf 12148170899)) (node (lf 5436465225) (lf 111061479538708) (lf 5436465225) (lf 5436465225)) (node (lf 2023635) (lf 6567734522651896659982) (lf 2023635) (lf 2023635))) (node (node (lf 10182981059645553180693) (lf 8855364976076177129488) (lf 134155988795496) (lf 10182981059645553180693)) (node (lf 16711622837) (lf 9150566940944269787182) (lf 16711622837) (lf 16711622837)) (node (lf 65427317907527) (lf 1157522971909570598) (lf 65427317907527) (lf 65427317907527)) (node (lf 13946306041455445753914) (lf 11006148628) (lf 13946306041455445753914) (lf 13946306041455445753914))) (node (node (lf 51129237069845) (lf 6862963500321660567580) (lf 51129237069845) (lf 51129237069845)) (node (lf 1564833) (lf 9150666026733141884986) (lf 1564833) (lf 1564833)) (node (lf 6241820701) (lf 1157562556342026308) (lf 6241820701) (lf 6241820701)) (node (lf 3195157) (lf 127550731649044) (lf 3195157) (lf 3195157))) (node (node (lf 26940786663461) (lf 8043600158137004769310) (lf 26940786663461) (lf 26940786663461)) (node (lf 1486246156383649867) (lf 9372063014101892137072) (lf 1486246156383649867) (lf 1486246156383649867)) (node (lf 136905372803273) (lf 909804095509004300) (lf 136905372803273) (lf 136905372803273)) (node (lf 3260743) (lf 129752707727386) (lf 3260743) (lf 3260743)))) (node (node (node (lf 918828892453732493) (lf 3342715) (lf 945847188595556390) (lf 918828892453732493)) (node (lf 101716973740197) (lf 9298276000423524368428) (lf 101716973740197) (lf 101716973740197)) (node (lf 16174948553) (lf 1157516373765963798) (lf 16174948553) (lf 16174948553)) (node (lf 139104933028053) (lf 129751902421006) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 118209782161559) (lf 8855139800492854706200) (lf 882803390882021426) (lf 118209782161559)) (node (lf 1126004373065261210) (lf 8855364995867386429492) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 9076798002144061472918) (lf 13153894433) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 139105067245805) (lf 909818389160312852) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 52228882915351) (lf 9371756723147742019612) (lf 52228882915351) (lf 52228882915351)) (node (lf 5704884293) (lf 8855419050058031251528) (lf 5704884293) (lf 5704884293)) (node (lf 8523604055) (lf 111061479833674) (lf 8523604055) (lf 8523604055)) (node (lf 3293467) (lf 7231862349700968775702) (lf 3293467) (lf 3293467))) (node (node (lf 11068316686594672459788) (lf 9371864810638310735902) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 59928551710733) (lf 9395511308) (lf 59928551710733) (lf 59928551710733)) (node (lf 68727060930637) (lf 91268860657676) (lf 68727060930637) (lf 68727060930637)) (node (lf 3490125) (lf 108862657576996) (lf 3490125) (lf 3490125)))) (node (node (node (lf 113811198828687) (lf 6641512492847125954576) (lf 108864805060676) (lf 113811198828687)) (node (lf 93694038668630720082395158) (lf 7379535394676855488558) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 14698569875) (lf 1157562553255018518) (lf 14698569875) (lf 14698569875)) (node (lf 16712130743) (lf 9076743918260092289038) (lf 16712130743) (lf 16712130743))) (node (node (lf 14563877015) (lf 7822230218754297856024) (lf 9002956971651933814852) (lf 14563877015)) (node (lf 12685058205) (lf 7822347328837284118582) (lf 12685058205) (lf 12685058205)) (node (lf 16711885013) (lf 901153) (lf 16711885013) (lf 16711885013)) (node (lf 9445881521099733975230) (lf 16509747220) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 8191210140627843104918) (lf 8855355975473992138780) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 117661570236615) (lf 9150539936938691559502) (lf 117661570236615) (lf 117661570236615)) (node (lf 761945) (lf 141302814326888) (lf 761945) (lf 761945)) (node (lf 3326247) (lf 137449020801046) (lf 3326247) (lf 3326247))) (node (node (lf 104465417232550) (lf 8855220874082240544808) (lf 104465417232550) (lf 104465417232550)) (node (lf 130306155323533) (lf 738678859104550926) (lf 130306155323533) (lf 130306155323533)) (node (lf 69826572574827) (lf 135249326424076) (lf 69826572574827) (lf 69826572574827)) (node (lf 3318163) (lf 7748515306650433257508) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 13423149208) (lf 3285391) (lf 1125990074984284196) (lf 13423149208)) (node (lf 11879653521) (lf 9371927866530652176424) (lf 11879653521) (lf 11879653521)) (node (lf 100948774286038799349235726) (lf 90170758299668) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 111225898279994892218925104) (lf 882783596853755918) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 14161240211) (lf 8855211853688846254096) (lf 13556891722) (lf 14161240211)) (node (lf 3825639465) (lf 9150512897748741242926) (lf 3825639465) (lf 3825639465)) (node (lf 9003002018649834406084) (lf 882795697723179044) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 9445854497302812360888) (lf 10334978068) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 102815008776331) (lf 7526983236581629083676) (lf 1126035154961088622) (lf 102815008776331)) (node (lf 17114325151) (lf 8855364999165921312826) (lf 17114325151) (lf 17114325151)) (node (lf 120410684874907) (lf 1157562555134066738) (lf 120410684874907) (lf 120410684874907)) (node (lf 3547567) (lf 108859033698324) (lf 3547567) (lf 3547567))) (node (node (lf 12081004709) (lf 7527046288075924013086) (lf 12081004709) (lf 12081004709)) (node (lf 15638012103) (lf 9298239994716249522262) (lf 15638012103) (lf 15638012103)) (node (lf 1712289) (lf 1157562559697469558) (lf 1712289) (lf 1712289)) (node (lf 3350935) (lf 91269800181786) (lf 3350935) (lf 3350935)))) (node (node (node (lf 112709673787531) (lf 3375481) (lf 9224173768856100552742) (lf 112709673787531)) (node (lf 1482805) (lf 7600977387255553949740) (lf 1482805) (lf 1482805)) (node (lf 7583965261) (lf 127554154201108) (lf 7583965261) (lf 7583965261)) (node (lf 1728691) (lf 7748371179367729233934) (lf 1728691) (lf 1728691))) (node (node (lf 47832447000599) (lf 9372026932528314974224) (lf 134156257230956) (lf 47832447000599)) (node (lf 1531963) (lf 9298239972726016966702) (lf 1531963) (lf 1531963)) (node (lf 119311441748167) (lf 945847192018108454) (lf 119311441748167) (lf 119311441748167)) (node (lf 1144052860663316666) (lf 909817289648668692) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 51131384569877) (lf 9297933718055750565916) (lf 51131384569877) (lf 51131384569877)) (node (lf 2105533) (lf 9372062984415078187066) (lf 2105533) (lf 2105533)) (node (lf 14832853205) (lf 1157552660871446598) (lf 14832853205) (lf 14832853205)) (node (lf 3211543) (lf 134148204118036) (lf 3211543) (lf 3211543))) (node (node (lf 10920940896786848227364) (lf 7822257243650597011486) (lf 10920940896786848227364) (lf 10920940896786848227364)) (node (lf 113813212455051) (lf 2105377) (lf 113813212455051) (lf 113813212455051)) (node (lf 136355549880520) (lf 76973196083212) (lf 136355549880520) (lf 136355549880520)) (node (lf 3408201) (lf 137449289236506) (lf 3408201) (lf 3408201)))) (node (node (node (lf 43433863553039) (lf 3441021) (lf 9003074048749571244070) (lf 43433863553039)) (node (lf 846777897163571364) (lf 8855247898978539700270) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 50033618231379) (lf 1157522970835828758) (lf 50033618231379) (lf 50033618231379)) (node (lf 1135043461982617780) (lf 137448483930126) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 118209782210711) (lf 6346391613663047041048) (lf 7748542335944778924082) (lf 118209782210711)) (node (lf 4094124077) (lf 9150566944242804670516) (lf 4094124077) (lf 4094124077)) (node (lf 5973385289) (lf 13288874054) (lf 5973385289) (lf 5973385289)) (node (lf 9445872510601273245884) (lf 1098969576328445972) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 34636696838159) (lf 9371765730346996776988) (lf 34636696838159) (lf 34636696838159)) (node (lf 13691846853) (lf 9298086866831360507980) (lf 13691846853) (lf 13691846853)) (node (lf 8523603999) (lf 1107996569813041226) (lf 8523603999) (lf 8523603999)) (node (lf 3440925) (lf 91269531746326) (lf 3440925) (lf 3440925))) (node (node (lf 103915460010125) (lf 8043735266125826129950) (lf 103915460010125) (lf 103915460010125)) (node (lf 100344827939109294114897932) (lf 1157532865769537548) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 13429788193594314408012) (lf 9002758782482003574796) (lf 13429788193594314408012) (lf 13429788193594314408012)) (node (lf 3227987) (lf 129753378816036) (lf 3227987) (lf 3227987)))) (node (node (node (lf 927837191354318991) (lf 9371630615761105649680) (lf 129755526299716) (lf 927837191354318991)) (node (lf 135802102669463) (lf 8043618181331607306286) (lf 135802102669463) (lf 135802102669463)) (node (lf 51132995625029) (lf 10805788698) (lf 51132995625029) (lf 51132995625029)) (node (lf 17114783959) (lf 738672804676943892) (lf 17114783959) (lf 17114783959))) (node (node (lf 50029859676187) (lf 8043618169236979400728) (lf 9076843027138708570180) (lf 50029859676187)) (node (lf 4228341815) (lf 9371909859828724056118) (lf 4228341815) (lf 4228341815)) (node (lf 1794139) (lf 16375881844) (lf 1794139) (lf 1794139)) (node (lf 1056895) (lf 909824986230177812) (lf 1056895) (lf 1056895))) (node (node (lf 270367) (lf 9371873816738053865500) (lf 270367) (lf 270367)) (node (lf 1646665) (lf 9371909873022863589454) (lf 1646665) (lf 1646665)) (node (lf 729121) (lf 1157562558757945448) (lf 729121) (lf 729121)) (node (lf 3506473) (lf 7748515298953851863062) (lf 3506473) (lf 3506473))) (node (node (lf 104465350049934) (lf 9297996775047603634216) (lf 104465350049934) (lf 104465350049934)) (node (lf 130306960629901) (lf 10805690382) (lf 130306960629901) (lf 130306960629901)) (node (lf 69826572574767) (lf 7748434228663000907788) (lf 69826572574767) (lf 69826572574767)) (node (lf 3473761) (lf 9076680879959936892964) (lf 3473761) (lf 3473761)))))))
set_option maxRecDepth 524288 in
private def p34271 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1c2c58782a724d2211c38d877d037d49d6653800b188149ce2df8d78a4d71c3438485ef0e0e1c2c5878b11068a18c431f9272a4d349a4318926b0e0e1c2c587870916221c3458585a913f60d142f79273a3e22b243238d00a493346c9248caaa4d718fc934c7070e1a2c2c3858b0f0b4e2bcc38492690bde17b493583fd06b649c6384870716221c2c5878afd0c8a494a935c7070e1a2c2c3858b0f0b5227ec1a2833f24d649be0cb8264a4db1c7c3a8526b8e0e1c2c587870916222b243238d6d0b32164c24f8d3315fa120c62552698e1a1c242f792690c6616642c984a10e0e1c2c587870d161616a44fd8709068a0cfc933865ea4d31c3438485ed0bde1c1c585870b161e169c57985a913f60d1419f835b0cbe18cc933c19704bd49960128002960b354c6bf87070b26162c2918d650a0e2c12931cd7f1aa6141c6b25261989e1a24620525f82021abc64a525d813a0b5a92dc09d000549668ed88408f5f168c3d7884d100d495e384870d24ab0d2419f81e30bdd494e625800517d949462c9834b067e053a927c14f12bd493604f8002a4970cfc19c8af705a949261238c4aa48f17442d15245805204ba921c2cf024946e68c381a88eef1ddc8dc836ea48309bc387523f898e0df291ec09f247700a4001411f862e047c0bc52398b721a9249fd23905c60b7c49f5239926e0bac4b752378e06136c2a78582a46b0ce42c58178a467045c0898002a4630bdc917c189029548ae2c1922b0ddd48b62c186f32457219c3fc522985ee489e0c48115029548860c485452441483e1518703241d48960d581fca41f0b74358920ea44708440f352218ac61682095c4f5094504a60958001025148362258563242e48342d083bd243f13d41b1462b8e1a115c3154bdf84e609d46ec4bdd97ba2f7c1a6521d8c6a0a4290dc35b0a8e100a90cc70d0c55485e29f854106c548563d1832ea427184c306520d889648342d0521188f218ec294520f8dde47fe8ff832ea41b0e4c218520b804a013a904c71f100945e60d5828c8e7f45e439f52078e32210a902c5830eba21743fd520390ba1e0a400c71d1002160a900c2eb0a7217740ed83df0f0a1f5e40187d6a3ff1e84433c86910cd47f6427873ea3f721743c951f982161f7c3a9c8370ea547de22e80a2a3cf479c39f51f58b7a1a928f9c21905ea065c0f14795828a09543af88450f2947c60cb82f504c130966118c25069947be66a8cd3069932c66588cb30699469e8d3873ea3db17447f051eb8b9a3bc28f4cc2918560d328f3c84f0f9147968d3876ea3c746943ef48558fee21528f0c7250f6946a625991a906dd1c9641b8724895f12bc2548582a3bf028476047118e4a1c443b881a48de71bfc37951dd8e0214f419781450f46476e42e875ca3b31c1430e91d7865e209c41487a68e27042c3aa87130f9a0eea3a1c7430e261dcc0d351d590ba208a8e9c7df23a320dc4284817909a205a8e7d1870349473640485a2a397207c3a14a958e1a1c243838b8d0bfe2e1a514c70914522a528e4c1ed1801471e2c9858b06960ce408e8527013605da54bc70d0e121c1c5638ac10bae2a5a8e2c5930b16028404e8526a3870d2419c81f6a35b142c8d651c18b3a0d2c1a4804b012946fe05080028f731fdc3dc51af8e1a1c2c8d751bda2820db238ac7150eed46ee3bb837123731c543dd4723909e1c8a8dbc4c701d11c3e38781a8a2db09c48b69166a36b1c3438585bf0b820dfc0da836d034a1ee43fb8774a3670dfc1c2835f1a6946c63d98370a35f16ac2d68b9ca35b12c48d5c3712353119c3d9c7b3234f213c3ee51a5906e1f2a57bc7090e0e0cfc19c8af70d7e468e31e82d0a343128c57e519f890246223b6c7150ed92bde57b863d19a9467638687092305466e1f58362a33317b41f883e919b600245ed4735909a1cd28cbc133021146562538466a327191c3229191845645fc232518f8fee1f8a8c6c649231146168c285a2a317192c8c4c5a308ca461640687e1903e1f8257bc63b0c5e18d457b8cec961b0e542df4af79a02164c2c58525230a06841128339068a0a3c67d84ff161a1c4c40685a303421c3438485990b260d2419c81f7224a17b41de83e9093e336c2408af6961b1c2c384878d0fc208a45868464a30f168c3b7884f101146161388d06a3070fa42f6518188ce08b48bfc7e30fee1e3a8bec1ed035145ee1389168a2f3213c3c551779b22103c6a5517584e2455e2d19157045945ce1eb9144a2e3103c3098b5c961b19243258b0c8e1f1dbc387878b045945be0578c4a95ef2bdc535860115f545b60d491290f1545ae114878b0e1e1dbc0d3516984de31ca8b3c2710459459640685a2a2c345848b1d1570b454586124822aa2bf17348a2515da25a1f2a8adc24b22b3168c1159157901a455640f878ca2a702448a8c02300f9453e1e69144a29b19a4562514ba2860eea89fc5a3081e203c8a483ba94531c34384913f145145263fb87cea28f0f441dc51458772450e89887caa28344cc3e4513f8e1a1c242ed85dd157d28a651485d7144d44f63868707156a2aec2fe83baa27709d40d351398132000a89bc023000544d64049133909e1eca898c711225f202c2d1512d906e202a895c01b01221012894c84f0edd449e2078370a24b172467a5123888608342d5861ca24316742cc8373075d) (ReplayFast.packedGroup 6 0x1d743a587a70ffe49fc07949fb8e0e1c2c5878709162226e43238ac924a623ec154870d1616104c57985a709ca110c411859d0b260d2419f840703d20d3c0c78197071e27ec3e3820d037e4a2638f878093731c1c3858b0f24a623ec1548aff0e1a2c2c2098af30b4e139422188230e122c4437e859d0b26360c34c85d7108e2bd438d87c3071e26e41a78406a4a71c1c3868b0b0e122c4457f8823251e360c2eb8af525122bf42cc859306960d1425180f90136000c0229252a51f4a2457f8afd0826208c383870b161e1c2458885990b260d241a2833f0c8e2b242528263160a0d7c02281e6a5132bfc383870d16161c2c587841315e6169c411870916220d1419f8a350bb235d46c1864715920994942c1cf03352bfe386870b082616fc57f5275832e07924dcc0310e0e1c34585870b161e104c57985a709ca110c37e82a90d32210c38c89b903061cb44af8047115a083c04749b980621c1c3868b0b0e162c3c2098af30b4e13943848b110dfa49dc4dc85d7115a012c57a4b058b320d2c1a2913901f12bfe32187070e1a2c2c3858b0f08262bcc2d384e510461c24588859d0b2635d42ec85d7146a2bd457f84070062012c02688ad12be26e415382a313f62b240cb927495ff1c1c3868b0b0e122c44411870b161e104c57985a71aea175c57a8afd09322bfc1f5862f16092bfe383870d16161c2c587841315e6169c3848b11104635d42ec8a3506920cfc0f34afd88260d843838afd08264a1c2c9859d10461c1c3848b110e1a2c2c2098af3250a2bd420380310802009c3858b0f0b4e16641a58345067e35d42ec8a3500960134456895f15fe0a9c15482a313f623ec5648197000603e404c825ea50f1c3438585bea50b175c1a88d2aa503120c621527d812e000a938c35b094926e6384870716220bb429e870d1616111c10781850e162c3c37e834b13712bfe384870716220bb429e870d1616111c10781850e162c3c37e834b0c8a13844dcc6991082210c38b87190eba1cb43fe81430116160c07d815b00b248d44dc4af98c263632209c7070e1a2c2c3858b0f24fa16a44fd85a510461c2458886fd25024a2400b801511f622b40c184e9088e49c457a85390bae4a14018808f0e561cb439787310e2e1c6438d871d0fa61d2c3ff882b07be0f7407985830c360d3c2098af922422bfc34284b91b0d4a16383870d16161c2458885d710462f9c01b928ea4e31c1c3868b0b0e162c3c93e85a913f60054456801711f64a2494088230b3a164c942840706b64a1c9388a35006a4a3e928895ea51b00b400152718e0e1c34585870b161e16a44fd88230e120d2419f81e924e2065c32f52878e121c1c588870b161e2bf432288230e1a2c2c1a4833f17ce2fb42ec865f146a065c0f452858e0e1c3458584470e162c3c27481830e122c44018808f0e561cb439787170e321c6c3ae87830e961e9c3ff80f324fe257c0268a350bb20bac0ec527f81721c243838b110dfa162c1a583390a7a0bb42c18143065e058c07d8177137149f641187070e162c3c3868b0b0e122c442ce85990b264a142ec85d7146a2bd4946928724fe100420380270062012c02688ad12be0614107853d05da493c39587170eba050c0a2927d0942136c57f846d00054a36383870b25122c3a945c04500054a1e383870b161e2bf427087091622191437e8699108e1c6c3be88430e321cb43868b0b250a175c57a85d9146a208c2ce859306920cfc940924f080e07a41d4818f1af206fc32f819713f5493e018804b115a0614927528590461c1c3858b0f0e1a2c2c3848b110dfa35d41cf83a925024a14412871910864a249438afd0c8a138434c52878e0e1c2c5878823251235d41cf83a90e1a2c2c9409285104a1c643bd8d2b250e13a447d801713f6003c0df5289854e0aa44fd801711f54a1e4118d75073e0ea4383870d16164a0494288250e32210c3858b0f0dfa16642c986990c861292942c8230e0e1c3458586fd0b3a164c2c5861f087e10e42238af515f222b42039283812210d2940c20d041e27ec00a88aca4ff208c383870d16161c24588835b15ea175c1d48d74a4fb03ec41187070e162c3c3868b0b0e122c4437e859d0b32164c1a5833f094a052c321895f0d3249dc09988430bb2175c38c8a3515ea1cb4203804b115a49ee107924f888e023a411c7070e162c3c38687090b32164c2f6924f104613842728afd15e60d6c25052798a1a3542934c20f088e187a8d0c2e70da9208e927870d0e1217b42f787070b260d2c19f91a11046257c026814e904749a42ea87070e162c3c3868b0b0e122c4437e853d05da1b5493b885b06520a9c154871713f623ec411861f002e110c57951a18e0e1c2c5878709162216642c986430c8a468293bc2ed0a7a1a6436a926b9082495e42e885aa49f1c3438485ed0bde49a42ea87070e162c3c5858b110dfa164c1a5833f24d627ec153820d24f2495c34c884110861c5c38c885b104a187c2bc84470daa22b4176804b249d495e93b818f0e1a1c242f685ef0e0e1c2c58784db09c22bfc57e846d0006011492b5277a4f21c1c3868b0b24d627ec106870b161e0a9c93485d50dfa49dc34c857b0c3e209438c877b037d49e6935870d0e1217b493487070e162c3c58885990b26190c3228afd094a0d6c2e38cf0a4ef1c1c3868b0b041a)) (q (ReplayFast.packedGroup 6 0xc0118025004e25ec91a899313e24ae413b841301ae2e842ac875b01fe03f45d68b3b0a4a18fc168475b8e121c1c3868bb905da14f40c086fd067e0ce40a1875b0ec61c8438e876510c605a436883030d4e0b5c59d42778e121c1c3868bb905da14f40c086fd0b26162c184827702861d6c3b187210e3a1d9443181690da215543538529175909de18487070e161c345db829d0e122ee4176853d0dfa164c2c5833f067203fc07e8bad167614a416886a715ee0894368827710b221a43cb52bb8e121c1c3868bb905da14f41a5923513e202e43858bb70dfa164c2c5833f0672324460980ff01fa05645d68b3b0a520b443538af7044a1b44664885905061c842098797053a09da95cc7070e1a1c245dc870b176e16642c98345067e190c322864717262b9c25192b78c7e098a95ac59306960cfc9598097029525ee2c9834b067e25ea959c34b068a166407c5205a40a050a958c70d0e0e16742c9834b06920cfc20183c1005600b41df8bad012a053491a8b89117e264c4f8805d01fe2fd2957c2a90d2a03d442492ad90061d3a955ccdb19c20e1467852a98056000a6bbcd3f1aa6103c6bb52a785da05128d0c64723412a5e68d8cc9068a0ce4638828d152d493e38687090bdd282e38687071416169c9274a0b8e1a1c1c5058b58a54b160c951c74b108a1ff238dc71b0e5d4a864348764a53f03d45858144a53b1e2c41ac84f10694a6e1669156a533070c0ce529788c645fc1144d1998d634641a283390522361c1398412a52b10cc1be527f804a48d2939c345067218b41474b71807a000a5a4c70d0e121c1c5a48b711771493e2d68a20a3ab34d41e88d60941716a4505516f921e199c48351698e161c243838bbb0cce2e9a654c7090e0e162c19c834b02f627cc3858bbb0dfa16742cc83af181a34a469f8c6716b605841c185830d32481c3fe4b718bb6296a5a4c70d0e0e2d225b6cd1d22d2332a5a4c5d70bba2952521c64722dd07be0f78b0f0e0e1c345b6870916e62d242ec8a3514852d9e6ae85071b352d2658781ef1952002c6214b1b87520d7a56ac70d0e16071c2e04a9784de104a506c1ef161e1c343838b6d0e122dcc19f834903d2290c2ec8cf493f71c7c39942c982a630320f7c1ef0e161c342e082c886d30da4482d1350b450b26385870716e21c345b6924f03df07bc018818f0e0e1c2c5b8870916e61c345b686fd05922d2422185a7120a290c0cb8ad506be191c93989d78e161c242cc85930cbe18c425049058412176417581db0c3e47543c142c983de00c40c787070e122dcc3868b6d002a22cc0c2820f088e023c39587170f060b2456a81971486176417581da85931c1c00b8905002a22cc3858b710e122dcc32382c88f2b06043ca497b804a052a164c70b0e0e2dc4151870916e60b9c3868b6d041e06140f7818f0dfa164c1a58345067e0ce427489fb014e25ec0a58025141a1c5c3c9885b04a20894164832f0f4a1c6442186950cc248cc0018b1b012e089c148841285931c1c3848b730dfa2a5c4eb810f02222c6c5b382c90a5e1b4254bc707060648cc58d4a0d8e161c1c5b882a30e122dcc173870d16da083c0c286fd0f460cbc91980031636043418189d693f71c2c3838b7109d20a8c3848b7305ce1c345b68447041e06140f78031031e1bf42c5834b067209543c987170e561d243d1808b01e20cbc02c80b902be05ec4eb41ef831e1c2c3838b710e122dcc3868b6d0b260d2c19f81ef0b4e16a45a48a0d002a22cc4fd8185152e065c56a82e7029e25ec1518017120a13a405380f516c709548fd8748952f1c1c3858b710e1a2db40f785a7169216a4506801511662c3c3848b730b260d2c19f8a430bb22f9c01a8a9693f71c1c3858b710e1a2db40f785a7169216a4506801511662c3c3848b730b260d2c19f864715aa065c52189fb152d07be94a81ee952f053c4bd41ef952e49fc383870b16e21c245b9870d0b32164c2e381ef0c8a2d8c1d484a483df49fc386870b0e0e2dc450682a70b8e4a4c0c781ee952f49fc9498707031e1c2c5b8870d0c864a5450685c7054e07be383870916e60cfc2c9834b029e25ec176853d03024a5c459870d0e0e2db4223820d0e122dcc37e8349067206fc3bc877b0e2e1c6442d872d0f4a209436a808d065e187402c81ef03fa2a5a94bc70d0e0e2db4106870b16e21bf400981bf120a1df4274871b108e1a6294ac1cf24fd4a4e386870b038a1702948c28f251f09c4209527f97ca00146204807900e168a929c4db0d3145762d1915d076d493e50685a919e12c3e384870d0bd92c2e3ae885d0e912bfe38d882695fb0d1419f8af58c860992579c4e924ed2b261a2833f04c928d61a4833f03c927ee09881d30bb200d402b8be693731c3438585c1002e16fa4afc70d0e1635e465581cf0b8d255e34c838f108e20a43e14823815e02a44ab44138e1a1c2c38487070dfa16642c98b1116162c3c2098af3088613942d38afd15fe208c51a82090bb2187c41287190f8223ee47d838e915b063c13248238e0e2bfc3868b0b0e162c3c2098af30b4e208c3848b11068a0cfc4dc8647159222b457a85d71aea0994386870b032e171a47dc34f094922b6383870b161e494c47d82a90306104c57984e50e1a2c2c22189fb00620134025895f115a083c927872b0e5a1cbc38b87190e36) (ReplayFast.packedGroup 6 0x47a090c34b0e0e1c2c3868bb709b61fec3958709177214f40c086fd002e2d642228583246e02342ac8bad00b227c406692350242000a044c7070e1a1e8c3848bb905da06043858bb70dfa035406b89f108260a74184832f0e0e1c340428ae70ece060413b870b176e16741a5834901120e2c45f8011012a059c2e3805918822f940998164871709dc38687070416081c51091f314a9022638687070026005c45f820b144102163d187670e921c24383870d17720bb40c082770e162edc37e859d06960d241518797121a02142ba84db09ca2e845ac92b301aa035c4f8841306120cbc0b68059012a22fc38687070416005c51040858e0e1c343858bb70e921e5c48682a30e122ee4323823f10821cac0c086fd0b320d2c1a286950d320e2c05980f917261e74001808502ce22fc3df8089011d1efe13b870d0e0e11042228a0d16b20d6c958408984ee1c343838349067e0ce410582070406288452a8ac1002e2d640f184452532022402c81f482cf00440098a0a810b0d2c1a287070e1a1c2c5db87490f2e24342cc838b01f20a8c3848bb90c8e1bf442086950f461d9c176818104ee16741a48133010e2e8406a80d713e2104c1848165065e016404287be810f1fec3b387090e0e1c345dc853d030209dc3858bb70dfa16741a583490cce104c06989f10ab2160c0b38059010e1efe04a88be8f3b1c1c385870d0f7e2eda1c5c7070e161c345db82a30e122ee432386fd10821a5434c87490f2e243411f879d0716312a3dfc0d1019e2e84333841287171c24385865f0b3219843fd87bf0e0e1c345dc853d03022edc37e858b13ae0d3c24c8c3d16160d6c5ac8a0b002222fc2228583071612b41b284d117412c2e383870d03de0d7c01b8013117d1e7613b8bd28f2f0a8c0c084e9014e03c213bc7090e0e1c345dc870b176e00c413b890d030613a4154879d15ce32445858c910e0e1c343cb89f104ee24340c1859306960cfc0a580fb004a48cc96080031676216408a83030e422eb43b2855502d14b0638487070e1a2ee43858bb70f3a2b9c32382e70dfa00949198003167604545d6852f0d5e1b42648c7070e1a1e5c4f88277121a0d1419c80b9017a02ec5d0841319224aee3408290a573060c29e80a7254d3246386870704ee24343cb89f1017a2e8405c879d15ce16642c9858b06960cfc31c84d50142000c01180252592029c60e815317e51e763ce86330f3a1c1c386879713e209dc48692b91922000c04c8231258631c2648c7070e1a1e5c4f8859306960cfc0118025004e304c0a58c9102a6264c95d8c70a4c34984625477d90521df23ced2c10f3a09dc1a48339003202440fd81aea53f060c94f52c18f3a0d1419f81c304bd49fe04b9264a4b30cbc07987a5249721143a54797907e1e5c649c0031487162c1a58339013202740bb4797907e0d1419c879714860a4460bc0d90005290e41f80030e0e1c3419c858b06961e5c3ce828b02ee03ec330870b176e09dc48682a909d2060c018870917721bf4411809f1326290c29e82ed0c86050c92c86948f2f1c1c3868277121a1e5c316863714871c24383870d17721c2c5db85990b260d1419f82630946290a3cbc413107e1e5c0014b0b932614f405392a7161603c254bc7a5065d1e5e383870b0e1a2edc2cc858b06960ce43cb86671742036c26a809f02ed20fe1a5802324fd1e5e383870d04ee24342cc858b0f2e025c04f8c7309aa4b1a3cbc58b06960ce43cb81769047164c1a5833f021a052a3cbc0b90f3a0684383870b0e1a2edc13b890d055213a43848bb90dfa164c1a5833f0672208c0a5864313261a5429e82ed107e210439087170f2e216c13c86d105fe1a9c16a8b3a8f3b1c34383870b176e1e7454b80030132025c60b89f101b2036c2098ba10d0a199c6498ccb1a3a2bdc9258d9f059a2cea60bc7070e1a1e7413b890d01721c2c5db82a909d2060c60b87170e9203ca60bc7090e0e1c345dc833f0f3a2a5c00180970b260d2c0a5899305da14f413b890d1046190c04d818300621bf42c5875d10b6050c36880ff0d4e149c5d64a978e1a1c24383834b06920ce40118025182e07d491a8ac113e2016c45f803f007a07bc2fa8b4919e9208e38487070e1a2ee43858bb70b32164c1a58345067e026404d809704c6128c0a58ae71726208c3238c4a8f3b1c1c3868277121a162c1a58345067e0ce462e92c1182e000c54b879d258a098a54bc70d0e0e2b9c3ce87090e0e1c345dc870b176e191c2c9834b067e312c54b80a7013a4b260a589928f3b1c3438385990b160d1419c862d0c620a5426a879ca58f02fc5d052c5846202742098177017627c2961c0bb0825290e5c98a4315cd305e38487070e1a2ee42c9858b067e0ce40118025004e2fec57b82d70a52305c59d86af17594b0662e87070e1a09dc486858b06960d1419c805902f627c405d815308260a349608003004a3202960c70d0e0e164c1a5833f04620274573814b183a029c4c952bf873e16fa95ec0a104c54ad60c180f5011e25ee3a588450e591e765d080bf082509de95982770eb702e438687070e122ee43858bb70dfa033495a80d1019e026404d809713e2264c5d084130d0a136c333829d0612324c6b78d1d01fe03f48c98b3b0d2a492c42582790e3e1e7213bd2b3017200c438687070b26162c1a5833f0672))) (q (q (ReplayFast.packedGroup 6 0x1c3438485ed077e07ec38383c10c660b4435f91f307b206bc93943d9882602141078447030a164c19f834b029a0d241a2833903f606b41ec8bdb08d2154463d81331849154638487070346472450f8a231402124e3578d9488d31c243838ac71576497c54344378202325213bc59d0b260d2c1a4833f011200a404a814f04ee07bc587838a87b3021438587090e0e26544cb8971126a25fc4a6829d05c60bfc2d4860123b10e2e3838349067e2f9c0f3838b111e00ec450438b806e00e44a04277867e164c1a5802d029e16741a48029012a16642c583390c6209dc90d86330c5e18b41bd852305a6135409480d500350c1e6618d7b04e2345a13bc5930b3a100c128c39706c1021638687070b260d2c19f8277010a053c4c941d7872e006a043c5f516922f9a042c7070e1a021c5c9838b121a1c245dc853d05da02143858bb709d20aa4052830682cf32141eb8bd4810b021405c870d0e0e16642c5834b068a0ce407d817713e203fc1288bac810f021c04280b90e121c1c3868bb905da14f43858bb70dfa16642c9858b06960d1419c864509c2059c07d817713e203fc5d685290a4a1a9c22e86d110be1c643f484910152075a0b3c7070e161c345db87091772021405c82ed0a7a16641a5834503ae13840c082a90152059a043c0870e1a1c1c1ec8bad005a0214001852101721c34383859906960d1419c91c5238e03e44f8890d017602f420992bb17410f66043802d010a02e4383870d0b32162c1a5833907b215442aa854f171227c45d0817b0852493426943d989fe021c01681310e121c1c3868bb907b22cec09686af013a10da1ecc08707b211a404e928d010d11a619f833905a510de04380fb07621c24383870d17720bb429e870b176e1bf41a2833f0a1e1fcc39088590da2190c323826315cd0f66043808501721c1c38685990b160d2c1a28339059e18d431d829109aa104c5d080bf03ad021e04280b90e1a1c24383858b06960d1419c817713e2021c5d680ff0716243405d841307b2029c5738437192a1afc117921c886f1c24383870d17720cfc19c86a70d5e2cec11782d487b31c1c385870d176e0aa4274870917720bb429e83078302059e0a0875d0e2e1d2407a4087810a02e4383870d0b320d2c1a281d70e0e1c340438167172602a460e40878e0e1c3419c858b010a02e41a5817713e20cfc0ab80fd16760c1c5c9838b121a02a404386a705ad0e2e04280b925650c1e383870d010a02e41a58599068a09460b381d781f224320b3c7070e1a0ce42c5808501720d2c0bb89f10b3202f405d8ba1082611a434084d482cb0bb429e86d1023f49ac34a40878e121c1c3868bb905da14f40c082770e162edc37e864509c21b4442d885f10c61c5c38c871d0e921fec3f487630b06124c95383d9141a0ef45c4843b086e22fc5ac80150026288448682a701e9021638487070e1a2ee4176853d0e162edc37e8345067e021438b885b010e047c2ea91a10daa2bd4573411f84ee2f6c08f87070e1a09dc19f8349010e07a452a81d51939047e383870d010e021438b885b0e122ee4176853d0e162edc37e91a10daa2bf457340878e121c3408f85ed0e1a1c1c3848bb90e162edc17680850e2e216c29e86fd023e175436a86451726190c04385990b2649c208fc087010a1c5c3f387090e0e1c345dc853d04ee1c2c5db859d0b260d2419f811f080e0d3c1ad8b930c8a138424980a9121a005c0f3819a823f07bc13b8349067e059408f8be682cb09dc386870706920cfc01d8306823f079c5a44087810a1c5c42d87e70e121c1c3868bb905da14f413b870b176e1bf42ce859316b213940438b930c8a1b542ea8361080e07bc1a88b491a66124c32f819702c902262ea859d0b260d2419f802d03ce10145a481ee810f063c042871710b61e4c3c187090e0e1c345dc82ed0a7a09dc3858bb70dfa0d2419f808702ca022457386470546468405386d104a2175448681670006075c014811f060f079c52a41d7844a1a9c383870d067e0ce416a8b3b059a32020b3c34b068a16643ad80f882cb09dc38687070e162edc2ce834b0692282c2e38c6717ca04cc00e8c89012a0486014927c8113063c042871710b61e0c38487070e1a2ee4176853d04ee1bf42ce8593032e295408f81210c8618cc36886d50baa2d245068089080e000c24c86a70e121c1c3868bb90b26162c19f833905a62cec3578bad0a4e025c62e41218b32164c1a2833f094a098c251835f01420224001411f8e121c1c3868bb905da09dc2ce834b0692025445f8035040e075a044c7090e1a09dc2ce8593005617bc202408786920d1419f833923d10216383870d03021c2c5db8749010a243427482a901e502162cc834b068a03e442082770e0e1c2c3868bb70dfa02245d084db010a22fc0b38011002628842e382a717ca310434b8133010d0216383870b0e1a2edc0448ba1010a2b9c1c5811f054e0484510411f8e0e1c340428ae701122e843d181810e121c1c3868bb905da1bf4420838b065e1fec090834501061c1c385870d176e136c37e833f003a047c0018b050f3a098c3218694823f1c1c385870d176e136c3848bb90a7a060413b86fd0b3a162c08f89f10ab20c342c18ac1088210ec5068b89256201d41df83970861047e38687070b160d2c069841305fe0c1c59d8ac100e2) (ReplayFast.packedGroup 6 0x2e540548c3d0e3230d225cc1810a7600dc04787330e5e1eb441488050e9a160c25c80f28ec70214223820f0e121c1c3858bbb09d206044218849108a200c396874f011e03d401b80a916e60d6c5ca44af8e121c1c3858bbb0e96244427483970c62060432180850dfa16642c58c411aca1a64054884310922e54422880306b61ff43a78b7301e610fc29d80b9095e134c5d3474b872e18c438487070e162eec0428017144616a46b28d3f0e3218b46bd47198e121c1c2cc858b0cc212c42688ba68d6b1c2438389970c861c2c5dd80850dfa08fc15189d70cbe0d3c35a89110e3a2d6c1ad8b0f0e311c7622185a709ca255a38cc9d70e121c2c32f8707132e0d6c009801716e6230c0ce8037146a015c04346b58e161c2411f862d0c5e18cc4eb86310cbe0b943838bbb0546060404286fd09d2029c6208c2d18a6169c5ad835b16e62c3c29d8783188602e430b85cb01e2168c3a7874b1016200c42288370f521d7c428832f02820b1c35a4717988234a42418d6484ef1c24383870b177616642c58345067213541488ba70826199c0608c72823f14f4953889b0da901c613b807124fa047a26dc4c701c5021e3868709010e07ba08fc11f08260d1419c807104ee496c48642eb872e0d7a08fc6310c5a0d2c1a2859901f20cfc2c9814f0f26190c042870b0e0e162c26a811f09b61c642ec82eb132a1c5c4c347198e161c1c52c8a4b0e2f199c38c42eb8c5a16642c584d50c861e4c19f85930696053c1a280f9023e136c13b80fb0e161c1c1758ba5017e493c63544db8e121c1c8b48719174d0bae274829b0306021438386fd0b32164c458853d05da1fa405486d50b52169c42d88630e2e1c7442087630d2a050c3338a4b171e285c5aa80350076128400a835b1165047e042870b0e121c1c37e88f111b6243c48889070f2e0bac29e829d0bb2136c08f86d48f2709dc03886430e161c2438386fd0b32164c2c5834b06920d1419f81e70baa053c0018097013e1e4c07c88bf11b6243c488853d05da1b5442d8717108224d4209862d053a1354483879709b61a5249ac07104ee000c04b894c8f2709dc0388003013e025c3198345067224d419f83490c66317c0f385990b16099c31684d522f6315c0d891f3161e1e4c4eb48bf867e0d24319807104ee000c04b809f117e164c1a5814f03ce175432180850e161c2438386fd0b32162c4a684130c5a02fc26a8ba7174a261c3f480a70b522b6c8f98a16929b18cc1a28339121922fe1a28339185a306445f8935882624363168290917f09cc3168c4e916314f417686d50282226e43187f390061d8a3f4c2a915e51f9e386870b0b811f661cb801e8f2f1c2c383916e8f271c2c384865f06b60dea3c1c0850e121c1c2cc858b06960d1419c84d51a3203e414885d7082645a45d389110e3302fc6394277867e0ce413b862f05ad107e20f898f12e2040c497441f8e32272c07f8b3487b32f946448133188109de2c9858b04ee18bc318852684ef164c19f834b029a01c4383862f07b2320413b8b3512e203fc64989ca84ef0cfc2c9834b029a01c43838277131e324c38c42778e121c1c0808277132d0f662c9833f06960534383859d06920ce41ec8493166a107c04a92351162272c07f8bf500b607ec234441f8e0e124c59a8593067e0d2c0a683d900e2107c64a876b190a141c3188c868ed710a41e5472186b6101a20fc0590e0e1c245a082ed0a7a2cd43218365010a1bf4318876b1ae61b44284850510b2358c39084290fb22c8c21c841e8ed7142c5f181331879124e6408d0d059a33521ecc7090e0e265c4c7897104ef1abc68640718c861c1c2c9834b06920cfc19c8277029a0f64015878303ce18cc16887a30f7e1dac249846900e21e4c4c78971125e040c6404793867e0ce431982d10f461efc3cb86310f25124e19f833905a2164c1a5814d010a1c1c24987e9164618045f487e719191fa62c9833f0696053419c82d109261c1c0428c8102022e0c3008be90fcf04cc62344938e0e0214384899712fe263c4b8860109251dae19f833905a200ac3d187bf00b21c24383807300ea11a43b58997125e263c4b886af020632523dfc7090e0e1afa3d1c5930b161e76294863b0a491dae19f833905a217543cb81810e121c1c37e8b41166a272c29e82ed0daa155418680ff10ca05ac38fc71f0ed51e5e383871919011e4e3838b35139603fc6428c870a0e32523c1c3d904ee00ac2c9833f06960534383859d249e10140f7838b16921e0c0358069129a02143838d810c0225fa1ecc593067e0d2c13b814d0e1a1c242ce8349067202541ec802f07160f041df81fb0f2617bc67a47938b260cfc1a5814d010a1c243838793132e17644a04793869648d42ce8349012a021438487070f2617644618ac7171a00d402f8bce8f2702143838a471456268c528860101fe32321c5c70d0e1207bc2fa8b4907151e0e6458be70266310a3b3d1d70c3d1d761cb801c8eb702143858707167e16a45004719820203f44f543d986920cfc19c81e303f60f642a8c1c3035d0f6613b8593067e0d2c0a68339069218cc168802f0e1a1c240f385ed07821c1c35f81fb08d249cc20983d9034632ca1ecc33f069209dc0f3802f233a275c2ce83490696025438391f307b2226a234c70708d225321ecc34906720cfc0f38277005e)) (q (ReplayFast.packedGroup 6 0x12de01880850e121c1c37e859d0b26187430f84b70baa1d2c690455d837a06840fe45598e0e1c2424488c301b60e04106870b17761dfc0fe81a1038e288c15381bc8913036c1c083a9041a04f438487070e162eec1a5859d0692025400a80130062288c48882a7030613a42448559172a157452d8047132e02a421c80f505ca1d3c574880315921dfc0c781be8abb1c1c3848b73027a021438681d30bb617d46c18d2b091a310a2acc13d0b32164c25244898e121c1c3858bbb09d200c409e85990b26012c0248a5b132e0ba435a8439815214dc94f4431827a1c24383870b177602141a5859d0b32164c1a4857b0af2111c21f88c316e6025400a8013009601240188a231222296c4cb82a705d24a7c05486b48703036c10680850e121c1c37e834b0b3a16642c58349181a0ebc69f84b7070218742238439087e230c5c68b73012a0fac218438181b604f46bc820d0e121c1c3858bbb068a0cfc413882d10521eb43c083811222005c51182a7037e063c127cc4104ca093c57443818e9a211c5e28d3f0e121c1c3858bbb0dfa16642c582a909d21a5c0798661097602e41c0420d810a1c24383820d041e288c00a88c281b704f438487070e162eec04286fd16b6110c27280db122212246bc8c0d1a7e3104246838f0f8a200c41584b70c3a448c1078a230022230a25bc7090e0e16742c5841b0e31123609e87090e0e16642c9834f091e1ad2244c7070e12036c488870b0e1a171c0e38011118607f62ce858b06920ce40fe40db891a02e438487070e162eec5ad84e5010a110c38686fd03060aa4079874f0ea2200c3d688490f8e1a641c7834f01b6171c0e78419827a1c24383870b177616642c98345067e09942528ae90c922e5206dc7090e0e1c2c5dd86fd05522d6c272848d0172060c079874f1006212434b8661010a110c3a887ad0f8e0e34402834b0b3a162c19c8c0d0912160c2ac8419096e27cc5c68ba701b605e494684308ab3303438487070b3a16642c5855d0ab215540ad8b8d174e2ecc64484310a3e1342244c0850e121c1c5ad84430e162eec27280b903060aa407987510f5a1f1c1c7834f0dfa1d3c40188490d3204f42cc859309121ad2246c7090e0e2d6c09e834b0b160ce40bd89f32566244438e8d79181a1234633471d8e0e1c24959891116b61c3438585c7039e1e0c38487070e162eec154813d010a1bf42cc8593068a0cfc1328ae90ec61c74625834f015e1ad23c1c7070e124acc488858b06720d2c0bd89f316b604f44af8c55091a2fe23b1c7090e0e162c19c834b02f627cc1278c1917e612360b0848c8e3310d45c6448d82fe1c24383870b1776139404285a7088604f437e85990b26162c15480bd174e135c33086971086211c42488451052200c3fe87c30e9e160c1c780f5091a0d3c35ac4a5172907f621a81fd0e121c1c5c68085158e18043848707171a2b1c02f8c10895f20ac256c8030e610c36107844701150b260bd816113e504f609e85a50c861c24383870b17761c3437e834b0b260cfc18684af029e265c35a8911055213a434c8843108a1cb441284ad0302169404287090e0e1bf41a4833f11860064107844724d2073c164808e8d6b26e409e44af827a1c2438384af13722442257c031027a169432187090e0e1c2c5dd80850dfa060c15484e90d32210c422872d095e49ec46144af8e1604f4186870d095b00542e0438189ae2e9a186d28702790b2601a85d503d2296a13bc7070e1224441a585990b260cfc93f814b132e02a45ca84a10136131c001883f01c504f619f8593069604f40a7814b004a1c243838003013e208c04b809d13e618b413b41f19a7e319c2598d64827b12b438387090d6a2ba44cb81810c861c2c5dd80850dfa16742cc8593068a0ce438c82a909d204f42d385a916b6288c1d7801500e2230c018820f088e4ad404780a90e521cc43978b9510d2200c41484a10f0e21243a6869501e6198405c82c9000620fc4f980bd01762e9c5889121052a06ac5c681a1158e0174186860103e10b261a2833f00020284933804e827b1c24383870b17761c6427482a9095a265c0c086430dfa0d2c2c58339188212bc34c80a910922e54401874f01e602e409e82c90006027c237817719122ecc07f89f285931c24383883f004a008c4f982c9191104f638487070e162eec38c84e90552265c0c086430dfa1a6442488030e9e03cc05c84ad095e34a4620859d0b3201c41ec8be5075e34fc04f813d16b60e0491d8ca88e970f6c2038b728e3312b43848707132e0604321870b1776021437e834b0b3a16641a2891101f21c641d78013002e01c44618a230062083c22385a9054e023c2578731098e200c5d3884924a51c663838709095a1c2c5dd808516b6169c349cc41001a34a2257c7090e0e16642c984a10e2e2e52256c7070e12265c0c086430e162eec04286fd069616641a2834f0c6212bc5ad84430b4e13946208d650e3a0e3c1908329053a0a9c15487bd0f8a1f045888a23122221a44018845002203e43b288490e5a230c05c80d701a61a4c0478ba713e604cc2568168895f1c1c38489970e121c1c3858bbb095e12e615382a91446005c48844af872e18c432187090e0e1c2c5dd80850dfa16642c5874b122213a425785a914460054461820f088e1d8c34a866109a22e9c25c8b7306b6) (q (ReplayFast.packedGroup 6 0x1f2e5078a110b4e28123e3c26f22ad1f0e370860e88631c2c38384308f7f1c343858a9f153a169c544443188621efc332866314d91efe383870b0862104c3338ab28f7b05bc04047a38f92183c3cbc84f10350c1e1a28339051e0c1c2094793a37606a23c3c5a714291e0e6cc86311add1e065cc86ad17351dde40885a28ecb19a435d4763894e0dc23a8c70908262bac3558aec8e9f1ac4357803a8e971cbc5c186ad17011cce6c0840f1a851cc63e58837101633ec9238ce68e5f1c243838b1d16461aac590471d87a2320a38cc70700762aec3578a868d6b17f4454805d135918762fe8ab48c030f348ae457b94721ab4527406180c210de30386010109018638684690bfa2a044a586b1086d017e02f889700c2229a02fc05d00be26aa2aec70d0e0e27744ed85ff1351156628685d3228915062d1913506d912e60f7870d0e122d742fe8a3f0bb22d7a25bc83f0e1a1c2454e89db170e016c45b803f007a2d742ee8a44891b2a245a785ff1695122e0c080a9054a03d2228c21b012910fe2e8860d076e4524410443194e24534557441988a215042d043df8e0a18721ecc45901290e2e32e85490db50e0638482b70cb21a820a7c189029d0d4610d81e6841b0bb4369408781ae0abc043416b89de159c22585a082970d4421e83de827b061401b853b028904560c082e9006a0512044c2a909d2160c95180f0810f13cc07c403b8076022401180590e121c1c042834b0b260cfc04880031186021c0c2820f088e02344cb8729029648cc411811510d203ec5a089f317661d94181855502d500ee2c9859d041a00ec201808900561c24383800324a2265c043c20d027a1c2438385990b260d1419f84a5172a021c05980a915d224445828262810f1c24383813d0b3208342c984a5172a1c2c5dd8345067e312c618864909022ba495e8c3c80771c243838349067e2dcc58781e714b6021c01d9251132d0b263bb81a6841b08341d49287041b022402c813d0e121c1c3858bbb010a0d2c2c98345067e0e041648b9509c20e2c2d385a916b6288c00a8017041a000c4618911030a111c04682a90e5e20a43a680f5015e02a4574899704c602740a5438b98821c1c38482c9172a1c2c5dd813d1af219245748381068a0cfc2428263237e3592164c3810716000c620813d1af21c2438385990b260d1419f84a301420b221c5c3810112016409e87090e0e1c2c5dd80850b32164c2d385a916b6288c1ad8015041a2dcc00188c3087e061404687330f5a2014251846d08de2e9c5d9852d246d0e0604480590e121c1c3858bbb010a0d2c2c9833f004600a40a6899703020f642d385a916b6288c00a820d002e230c4888447055213a4046872f10521d3407a80a9014e0e045ca8ae906b6065c1c543d98e121c1c2c9808900460cfc1a58029029a0f644cb438d8f461efa164c2631a2e092c574424f8e1a1c2c58640db83c6100c2fa408981b60b241cf82c90112036c09e87090e0e1c2c5dd80850b32164c1a2833f04ca093c57485a914460e5c00b8419094a24440578b948593022438487070e162eec0428b5b0b4e4a1c127c13d1af2329c3848707068a0cfc12742a7982630343448c1484ef0a9c0df4089831e036c09e87090e0e1c2c5dd80850e1a0d2c2ce85990b260d241a2833f0112230c04a827716b6169c4af82c90b7e1232164c36106be128c01f804b00064af40cf4277827a1c24383870b177602141cb839f002a123451185a91af1022606d813d0e121c1c3858bbb010a0d2c2cc8593067e09dc0a7899701120e5c1cf84a5091a2e546bc8c4b17da02cc2d4803515d2288c0cb8a5a81131c24383833f0b260d2c13b814f132e0214223808301b60d943858bbb0dfa16641a28b5b003600742d384e501f2073c1ec838d012e1f140018803011220ac9344277810a111c107818501b60d9438487070e162eec018808f0e661cbc3d68829100a1f1c3a6827716b6169c272838c84ef036c09e87090e0e1c2c5dd80850dfa0d2c2cc85930b160ce41cb839f094a2e542708431091a304c6bc8d330b52122c5118583002e244413b82a9059203ca246c7090e0e1c2c5dd813d0b32164c2528b9508620d1419f8485091a192469392b715d110c66258c3124c2120431b8c3c83fb0fac0138050827f13a4223820f030a169c047838f0e661eb43e340db8e121c1c3858bbb010a0d2c2ce85990b26162c19f833901b616942d385a916b6288c10683af002e005448888c303060aa4274844703fa023c95a87310e661cbc40187ad10521ea4402874d01e602e40bd89f3017a2e9c269813f0862052c244c09f24c910c609e87090e0e0d1419f89970152029c5ca8ae906b609940cb8056827f1c24383858b06720d2c05c817b13e61bf42c9833f179e053c0af8161132e0cbc09f858283fb1c1c38480850e162eec06d85a716b616a45118015118610c40e181fc886300c404287070e121c2c5dd80db0b4e2d6c2d48a23002e24442d28381083304f438487070e162eec1a2833f24c2312c1328c210c722ba41248c2c870304f438487070696164c1a2833f029e09944cb80a715d1036e38487070e162eec06d84b901b608341c083a908621c1c3848489118606142ac88030e62023404784b7105a1eb43c088271052211c3858bbb0dfa15745118017039e244427484190d31) (ReplayFast.packedGroup 6 0x2de61c8837896e70e541bc4905920a449a5b6c40f06d52d7e1cb837a96bb003475a4b5b84ea06a25acc769065d293e527883a96af0e541bd4ac7920a2b1c1b0847b16152d56482836e96a70f448ae4b518b8616fc15d84f10d4121164228fcc969f09241144b4d86fe2d2623d836096833e5c0068e9a967719bc2d681a6965b1194591c3cd163f11ec1b14b11872e0de2587c6890ca12c2e52785a2960b0d7c1b1837f08f62c0e1b78afd8f66118a57ac1d315e7070c0cd4ae98a124512573c40922b92b6e11480af08c52b26125822887f70fec1b14ac786fe0dba560cfe91567003475c4195836a0652557c83707762a8e253840906f92a76284837906f610242538a958776478c41b4a8d80163cda544c48504964a5a53cc40906f129b614181b294b71a2452cd1cd106a19ba178c2f103cd2956400886e949f463c2314a01a2820eda42ec3b706fe0f341af484fa3c60ee2056c0b5015a08a439f80c6909b0f5c1db484580163b5241bc50908cd018627f806090630c1490746b58ba244f2040c02d0101181e30386b482cb1c040b240898306022208fc181023d1e561728794905f1c0493b48298e064aba40fc18123b910e627184388a6700b4500448b89c6122a0a5c53302950836380820c90331c0c8d0481583024a9a401c70b24711fde15691788feb1c2c8fa46998e061a6234bc7030d2d050e0c08142828306040a0414583020512377c6ff0ddd1bc637f86f08ddb1bfc37646958e061a52367c7010d9d023e0c2808e81170614045461f8e0a187a07ac18301e903c60c180f081df060c07740f3830603ca368c7010da11b5638086d48d9b1c0436646d38e021b4a30dc7050c351fb640187f48f8b200c3f6479f90061f123b4c8030ed11e463cf87908eb31e7c3ac47578fee1d5a3a2c7f70e891cee3fb873a8fab20a43ea47c1908a1f023ccc8450f311f4e42e87d29027207c4184755903e1d52407c837103113ae42784ea900b213c40a47ff909a20ba3fec84d1025168e40785a28b0720142c147fb8ffe160a3fcc7fd0b051fc63fd85828f531fe42c144eb8fe213aa197c7a9065d1e9e3d3832e82d305fc0b4408d830a02320b6c17f02d920762e7881c87171c241c54451831a11421ecc18d07b10c360c2830c948f1c149344a3f856647c251ac437152902560c68094829306240a4414d831205320bdc18702f505de0c381768c531c3431446278e1a189a312c70d0c49188e386862281f3062c07c46df8e121b7a352c70b0d491bee38386fa8d471c2c35146a18e161a8234fc70b0d3d05d60c3817482f3061c0bc46f98e0e1be237bc7070ded1bd638386f48dbb1c2436e46db8e121b6a043c18b010d28ae2a292288f4b0cbc3d2877b908a1dea3d5c32f0b0648243d54a239fda002c77f4a219fde287e0058f0090a314241dd480d86fe0db23d0c7a1065d202e138876e8f5b0cbc3d687aa901306e4408478d80460244029416f812e05bc922476f8b462024406884f103e1dbc3c681a70fc7064c11447658b46455c407880b0fee20dc3f188510eca119a50dc5d30b96427240ec5c921851ef601487bc824712c409141ff8b4644b440e41f983f20cd40ff47c387a2457a301c5cf0f8517e630185f90109048e28391aa81030f2c091808090ab1c2c38380851716169c5a747cf8d7621543e74a199152103c6034a17a2820eea3a5c5cf0ba63562397c72f0e9e1c24383874a942b1b840424a138b96173c6c04a118c962e8a506cca1001e3482505c2cd22b5282627f82bf23011c9e3fb8726940f142c2334a058e121c1c53c8aa3154229a435688c39186333a3e5c6890cdd16ae38687cb0b5616b42d48b4a8b571c343858b850b562d32500c51f079527de4fb8a6893f3191455649f78e161c1c5518665153d20e640f883893eb003c65c4853903e214a413c493104d0d2e1a5858b067205e404b817a93e7148457b48698e1621a23e5c70d0e161f2a4eec9b91a0d241e3858906915322a44ee8d46913716a46bf486990d2226c4fc85a713e9241e4838a1b0b4e28224f8ccb303da33ea4dccced096233823c3c70b0f0e26e2454c417083634ea3c3c70b115246bc3c349dd882235624edc5d1227d26e64548b530b52281a4d6c9ad24f2321a4d6c50b0a0e32124cbc70b0e0e02145d885a9143d26562c9858b0a52027c29147518ea21d3c38484130ea21ab458149938e1a1c240428bab0d5a2cba4c3c5c922c925fe27f846692e3255c3da448d8e1a1c1c246495f8e121c1c5be8b7f0d562de23c0c7090e0e1e043a78b2d0d562caa45bc8b706e1255e41b881c929b173c3708910929732246a989358ba614341dd47818e121c1c3c08b2692231aec487d13110a124362858824920f1c343858b57175216b450c48698e1a1c2c43448c39a3e09bc63b48bf8d5a1c3a45bc7b50b9e1b8441b881d0c1d20fe253883f0d0922ce5c58a9f0bfe2e12454c70d1151206e40d8c5716da09cc65b48b18f720dc2454ca13235e2d42453c5a71521226e2d485ab151921a655e89f70b5a2a2a42dc1c303c5211e04b816f01d1210e21b870d0e0e2c7c2ff8b22908310a41e58081238e000a41fc26722ad209e386870b0e0e29e45438a831502299433285fd1b2120968c2846690372db4138827518bd20468c381a68fd3341c1a48339068a0cfc658929123dd))))) (q (q (q (ReplayFast.packedGroup 6 0x1a0426781b302f628140308e1b09fe3404270803b0bf3191c53144e18bf21c3438486070bfa302c55f918b14bd0d2e19f833905a61c2c38483bd077e000c928834b025211a42498a7f14ba29ec5428a8312860a8c32484e10d56059226fc33f06720b4c386870b0e12162c1bd83790d02133c1de817b24a204a42498a7714ba29ec5408a851506250c53282990c92137c2d3882e88eb1904413837b06f211d4721482783860cfc19c82d3068a0a3c41383bd077e0dcc00184310136367c40d8750904f0cfc19c82d30a66209a421c3c1067e21046278345029b098c0ce40618b260cfc34084cf06e60f2c502802d029a0182420c7090e1a17b41c683f124a91cbe3408a0d098e1902040c0db071a1c2438685ed07e202043f385ef06920cfc42d872f19f51f9e015842900fa00541bc408199f610dc1c68c4f0e12036c38387e7035e210431d863513e2210c4f98af70d7e1cbc21480809087164c1a78599093e1c2c6618ccb199233045fd8689090210a45bb4841835e0e3467d80db0e5e00ac420461d9ade1b846b943c181b60e341e084290e121c342f683bf077a18f431c83f119f6496c30e472f86920d1419f8339239232c230ec7070b26162c19f8339029a0b5c0bc8c81083e100e68686e11a0d0f062c9863d0e121c342f6838d07e233ec19f8339080600b41e0814d05ae01843978d0c80c31c3421b80610c3a11a2201c63f0b16166431c80db06fa44e426a438d869e1c3438485ef0bda036c2ce85990b26162c201804b008a000c7e6838d0c72290c04c807909aa4a521c6c0db069e1c2438685ed0b3a164c20185ef009601147e68003009a078467d83cd0b160cfc19c838d0c6a148c1698fed187210cc0bd837d02521a0424981b31086281423485fd150130e68a88409187232962e8915c987332940058c389fdb1c2c383859d0b16133c342837d01b23fb21c6c0db069e1c2438685ed0b3a164c20185ef009601147e68003189e0cfc19c86412242025c168838ca243036c384870d0bda16742c984030bde012c0228fcd03c216642c58349068a0ce414884d503660dec1cf81d101f200627e6c0030b3a162c19c848908ea026c8904c4f869e1c3438485ef0bda16742c98633189e100c0f08fcca24305dc1be8fed80f210ca7e6c345067e097c4eb4c4f8e121c342f683f10c5a18bc67d80db00e2003462986e1189d390e1df80028bef17dc2d147e99a0e33c437092930fd1351e38587090e0e2aec55b8ab914331ab48c94a0d8b32162c1a28339052218fc26a448da39a20142da40db8e161c3424685bf1a86036c5068d43091a351c7218cc7115230442ce858b085e454a454c8a914313e8e20785d10a813b468de83b6941b1234386870b0b7e350c50680db8752036a50cc9f12369036e385870d0b82073c06d4a0d8e161c3424685c10b7e350c2ce858b085e073c8a983a91da2472450c8a0c9dab19146cd4ed19c860d241a2833f067232c2721cad509192dee6a18ce6943346d48a98a188f7f1c2c38681cf0b8112366a18ce719f612342d5c40f19c1123624685d10a823382246cd430b3a162c217837f19c2103c24687bf19e11236678859d0b16350c2178a3519c2103c1bf85d1091a16ac42a85ff16f634346ccc6ab22952dee385870d170a1c242cc858b0bda17bc31783fd0c7618d48f984d115ae2dec32386631b31386e21b870d0e161c1c55e85fd1589311e6a98d3b070a348a246cc470b3216741d7858b1a8610bc2464d959a9a34dc1c28d7e988f34bc545c00d188d036e38687090b3a164c1a4833f01b521a601383f1078d1236955848c8b5721a421b85aa891b1c34383848d086e2a2c2fe8a909a871c3438491989a7f083c22382ed0a7a0604431882b0da61b5430d861f0d1e1ba41974d2185f6079a68cc2170c4d27564ea80fd12f1084e0fc81fb042606c265bc31d02f117863098ba10bc132ce34485b0995300346d84ca7a06e00347684ca1881e0eda64ac4b106e1324e0e28c13036206741558c9186320a42632cc6718ca0d32646c6d124ae4852645c6130b5e198c3044c89839e0e7c5f9819b06f208745c74c8784e2069a641c36308f6194a63dc56f02f131de0cc8c7386760d041314c6b84e608b25f1c2f504220d325f0cbe317c20d3262fc2710451193e344864e98af13e407c4c55843a189a625c23f0339310e8b29155239a44a4620c271172b069c0da8b94987b44bc2d191a50f722f5261ac1cf03392b1e2588ac6972b2e540ce4c319f46003474e4c2d9c86003470d4c258d9614bc3d54c2188220eda60ec1d3033530662849146982b12c41b74c13838a06ba606d1ff0de1301e284912f0b4646948c78aae97f3129c1be462b8c56088410e819a839b073412dc25b03392fd622a845097e7073c1cf85c290bb44bc2d191a510b92fb60058f1890bb1ee442e4be9838e007a158c2b10d412f56208885c97a7003c14bc00b1e190a4e14b83330525217642e836c979f040c0334bc584e6455a5dcc49906c12ede24b83629767125c1fd4bad814e03d25d3c2bb0d412e961ca835e9743205c4034b9b89320d8a5ccc41111612e5611f82289727103c8ae4b8f889a189a5c6c3bb1717478c23245b38c2616ca0a3c1270312051c2d04b89890a118a54ac50915292e0e1398b4e97030ea41b04b7f873e0dea5bec00b1da5) (ReplayFast.packedGroup 6 0x1352387c33f06724974169466d8d4e16742cc85930b1633842178631081e148c26889b912bd19066a18ce70ba61904344806122ca473441c88050cda16d413381b50d6b0d2419c81b103ed19ae2018cfa8c831b8467d461d95fa0dc22fdc3850a8117e63dc836c8a1f120458544e183da069226fc48108c10f0638489930bfe0f0453f4475a4ae1fc2235c09d247502060408670878317fc1e04469849e33c221bce1b0e1a1c2c38388b28863141c233438d8a0e20921a5c5fd157d0c1e34486e1054f19b4040c83922c90186386870906920cfc2f685ef010206bc03083fd10b508d68b1822881b71a04506406180c2336a040c06119b633ec384870d0bda0fa4040863d01b50206384870d0bda0fa467d80810c6a036e06d85d10e96358a06dc7090e1a17b41f4830719cd0206384870d0bda036c12783e9046a33ec0408437079a1c2c1a28339051e0a9c2ff860506960e346898cbd1aa609c43448b06871b33ec06d87090e1a17b41e68081046a0fa412782a7086e18148ae43078e121c342f68cfb010210dc30042a7868a0ce41478437010a0c1c20985fb054e0d2e8ae8d60854f1a242d19165239a452441c88050cd6129c1bd837f0b6a068c1db8cbc846b08d40308cdb01b618b43178cfb0e1a1c242f683fd080601c211accfb010210dc03087090e1a17b41e68d3307d232946ae40818e1a1c242f785ed01b61c2c3838081036606bc11a824f07fa0e34042803b158a01c41538d790696229a1c6ccfb071a18bc3168402871b08d406d85990b260d2c1bd836108d6128a1a5c235072e036a11ac0db010206cc0d7806119f61c3438485ef0bda1c2c2cc8593046a0d2c69984311a6a1b841c68d37158618ec31e849f147e2aa43258a60886334cc38485990b2618dc31a86390d02349c24f8d371a1e0df426f83bd1a8e1aac558845f15550e361a58d330e1a1c2c34492bf1a510d2e317862d1a6e1b8469a423581b602040d781b300c21c3438485ef0bda1c2c38385930b160d1419f833900762b1411a82a71a6618bc319863100e20a441f8804d24fe0b4c2918468854f190c3238a63046628fa11ac70b0e0e2b1401d86390c5a28fc2fc8d3281030184384870d0bda1c2c38385990b26020401d8ac5054e08d431b862d071a036c38385930b160fa412785231576498c3858707158a10c404242358e161c1c0408ac5010a018406d82351a6a093c2188d7a846b0a9c385870701022b1404280610e121c342f680db06960fa41278235060e10c62d38397152108d638385930b1618cc31f8523157608d45b38d6c846b1c2c3838ac50076191c3448a631afe08d438c434b8e161c1c562803b0b32164c1a586330c7e0e36699849f13f10d2e65c834506720a3c9478d0e854f02040308345067218d431e82a7051e32e4687928f1a6902060308cfb0e1a1c2c38485990b260d1419c834b0c5e18ec31a863d051e0a9c65c8d0f1a6a127c6998271010229c43228a72854f1c2438685ed01b6093c1f4863d0c6a18ec3178cfb079a34041a28339051e0a9c6658cc308ea32f2153c70b15ee0a9c6898d611aa609c43448a70854f16742cc858b1a0e10c426a8121086627dc70d8417054d0d2e0308cfb0e121c342f683cd01b60d2c31c8633071a34dc6cf8d9b07d2093c6b18d7f08eb17443448e1b22b90e3667d834b0c7218fc30e80610e121c342f685930b16173c3708d3507d2358429185070b46452435a434b80c21c2438685ed01b60d1419c834b04ce49cc397828f051a18dc1be837b071a11d465c8d0f1a4e34cc26f83bd1a8e1d3c38744df9a4e164c2c58d230a46141c6a344758e121c342f6859d0b26162c19f833907d210cc291812105aa26b453f83c18d5a2ae21c6c3971a6d0d2e0308cfb01b61c343858709071a137c25384cf098e11d45388a6f14e617f41e08a691a6e0dcc127834b14cd137e06d80610e161c1c218868506f60e5c69a447580c233ec384870d0bda036c2c9858b094e133c263861d08ea1b841e08d3507d235842918507157111d66678d9f04e2347a1e0ccfb0c3a0184384870d0bda164c2c586e10d5634d41f4852308ce137c55a438d80c233ec384870d0bda036c38587070b26162c1c686370c5a1a141e0850f1186138455f8abd0d5611d455a8d0f07d2148a270c8c3094e1c3438587090bfa13845618aa106e616fc54785a71986319c1378d1689c317f438585930b161aac2708ab7153e0ef4291450f9a3631c41378cc889c31aac32284751a2a118426fd18f0bed11d63558a1918c609bc66043c18e1a1c2c3848a7114de29cc2fe8a6906e616fc53385a71afe35946bc8d170d5628621c6c70d0e161c242cc858b103629c4539838d0dc210c426a846b0c623b54040438d9036367c68e88bf19950d2e2d38d7e81032bec2ff8a6a80c3313c1a7870d0e1217bc2f680db0baa1c2c38386fd0b32164c19f8339071a0ec41f883c101020184353863b093e0d2c1de84290d7e470416880fb029e11d45568aa715522aac4a38aa5114a14c469f85530fda143a1a5c0610c7602046278cfb0b260d3c2cc849f069611d6680848119d90d2e3868707155a2a9c2fe8a9880c3210404083c10e121c342f6838d07e2313c1a78cfb0bde036c2ea87070b32164c2c5833f06720b4c4218a3f0fce470423a86610c6e127c26f834b06fa)) (q (ReplayFast.packedGroup 6 0x21438487070d7e0afc317863d080605a41c386890cca455c68d443f86fe0d7c62343878b3a162c21785a7010a052c2a984e501ae1c3438486fd179235846a58d9122ee0e1c8d98b87079a14bc21f8801061e21bc37744df8386007a0a5c14b0411100e030862f0c6a360c3448d86829705a41bf814b079a0d7c20144619ac60f4469b440399ce0f6e1e88cda82d317342e48d588297451406b8d6306fe01842ce8593029610041b0847b02d2357431891650c8235420b4c6890c6a35820a5c0d71ac60dfc2d2916506be1f846238d2306f6129c0a5863b1aa1052e26f862f1ab9035e1bf80610e1a16742c9858b0d4e052c04282090b96035c35586c302d20f6c20184010ab62d92201c3610b5a100c8b287e108f618c435a84a708c245146a846b5810a1c345cb86630c5a11943c145ad8d4e164c2c5855b8a4618c4201d1451ab90f6e030870d0e1616742c9858b17522da44ca852924ca10120b4c20901ae1b0c0a580850d5a1a9c1bf870d0e160f340b48b3706be0cfc19c82d30c66100a0b4c0d70296021435586a70b26162c19f833902d203ec29482d7132505a61bf814b079a035c104835f0b9602140b4855b07b602146cc8d2287b708241bf814b079a035c1af808502d21b8c8ea86c307a218b46ae416984120dfc1e680d706be16b435a84e5087a1b1437e87f102d2476c1ed46b597820f445e145ad8e3a32121edc5930d4e162c1bf814b0412021406b86ab0d8a1b1c1ed85230d8616b41e886311ab916b62c9858b0a4618c469943db879a1c344c4835f02860f6c1eb8d2282d3082406b86c509ca1bf421e87a9254220042d685dd079a1b0c0a580850d561a9c1bf870d0b32164c2c586b50e3e148c4c9835f021e47544f286e50cc605a45cb80b909a91c7e04f871f022e000a38fc3cd0412035c0a580850d561ab41bf870d13260d7c8ea866308e62ca235ac8490d4e164c2c586610d2a0a74151881b0e1a0d1419f8907132629345808add045e499a06bc2090b96052c353837f0e1a1c2c38485930b160cfc19c8bb509ca1ad42918bab0e9e201c59c88170bbe0f3421e835f01ae18e416940d78e1a1c242c986a70b16148c5d5852d135a03ec04285530e162ed437e859923aa1b94332866316122e7c26a80b901ae037c48589ef030605a438f85828d6b1c24385870d02962ed41bf82090b9618dc3188807102e177c1e6835f23aa1a24201cd5d07a234ca104c06119e9052e35a837f0b4e052c10485d30b46452403085d30b3a162c2018733085e366442a440380c2174c353833f067229e46cc83bb09fe141c3a58d670c7e0b4a104c5a70c261b0c10486ab1b1a1a9c19f8339080618cc16944038d4e164c2c584030c62148a104c6a70b26162c19f83391b1a18cc31882d30a461d2a0a5c6b50b4e1a9c1bf80610e161c242ce85930b161ebc0a586130bb62dbc20083610412148c5d784438a0e35aa104c47b0ba618c440387ff0c9a36320a5c5a70d6a0184413814b0c6e361a0a5c37f0b4e1ad44208031104e1ebc104870b0e121c1c5dd85d3088601842ce85930dc2459430d88131056052c5b7840106c218c423d864d1b05052e3eb8061029619343188d829083018438587090b3a164c2028be710822dba3d7c70b0e121c1c5dd80610f5e209c31b8d870dc23602420c35f07a634aa413c6a700c21c2c38485930b16359c2918507175d1ebe2e986130f5e178e5d085e28f5f0f341e8835f1a5d1cbe3ff88068d6b01846aa86131ab101866a1806119cd135e6648af71b3501c60dc81a480c3135c038837f00c20dec39786b50b3a350c2c5843300de01d400180d100351e1e1a283390e320a42397c4d700c201c41bf86b50b3a350c2c5843300de16641a280f900351ad6038837f06f1135e670872f0f5e01c41bf8d43104e35dc1b3840f070a34bc1af83fd00c20d24038837f0e1a1c242cc858b067e17bc0f181c30d6a007c3c3868101ae135a413c7af00e20dfc955835f079a329467d407180e233c43d7c06106920ce456a81f68ea31c2c38692be8c831f8423240719a86339c03887af104e1d4432047ed835607da320c7ed0c6a18b438687090c6e17bc68682250c8228fc6808ced0e161c2428388431662191c5994751904e01c43d787ed0c6a0894316870d0e12340442086370bde34343a7875119da089c4218a3f0c81210e38587090e0e2b7c5708a1915c521063d7822500e21fb431a8493104e01841a48339108206ac3fb816f03e921063d780710fda18d441386411a19209e03886351a86164c2c5881b8c6e148a3f6c225067e0ce431a82d28f5f01c41a48345067e0ce431c91ee80e32dec3f680711a0e1ebc2e88cfa8f5f018438687090e0e0d2419c85ed079a18f466a8777228a1e4427f85090d7e32040fd82bf024231ac62e43598f5e0d62038c0711a191fb60388d0d0eb718ec676466d836a312a320c6410cd91cbe8e180608cdb1d6c3a789968c831c3438587090c821d3c3558b39167a16a44ff46418e12264c20185a9143a1ab44fe44038e161c245d786ad166101c63538d4300c207ac1a4833919ce341c2e986411a0207ec67d84030cda01c40118003132a1cbc1be84090fcf07fc301474b8e161c1c5d8874f167d1cbe353870f0e3218c435387070b32162c26a8ced0242141c2498b348e3316642c580a10132) (q (ReplayFast.packedGroup 6 0x52c3838a9d0a120d6c5c8444399ce082405c85cd029616642c5866109aa0df42048205096a2a520b2c59301f6162c292803b01ae339c38381650a1208120b2c98f12120aa42748164840b052c2ce859300c208240f78401049e021438e8d6483df1d2c0f740d782961d440308cf5088618dc22e80d70f0608142da8613142916d606b84430c6236321acc3d106b112be00691e881af110c31b820501ae339c2e986c31a0e1a248e69165100a204c2da864f036a08fc0ce80610e161c241a4833f03ca32740c88a568887110c6b28ce70a0e174c6b2814b19ce0ecc8c483cd08f60d8c38b444380c21c3c6c0870f08850ece89791a522ca1f8425783b28887110c6b58ce70ba6052c8b2912f23121f848d2847b08ce129c1be840907660f341e883631a5d110e2218ce68e1f339c387850719d91c3e67687bf0b261a9c2c585230e3e184c38789928e3f339c2e9814b19ce459489791890fc2469423384a706fa10241d983cd08f601841b1871e8f7f339c2e987bf10b6339c030859d0b2610148a28823163e462242dc5d300c20d241a2833f0672359c8b98be08f7f01842ce8593080a339c386870906920d1419f83390a0e35946b38be107ae07bc3558b6b0e3b184c6b5470f867e0ce43874693877612be204919506f9081610284090d262c440a5420580c235d467385d3040a0edc1dd894b07ae141c5f284891ac908168d28ce70ba644ba0a5c14b19e2227c3df833f069201840f2814b19ce1c34385859d0b260164452885b0b7e229c1d484010f1a208c38e8a25113a07bc52082050bfe111c1ef84af0119229645281a12385229e386870b0b8200542df489f914a068442d889f19c122960a58cf115aa1c2c38685c1039e1c3438585bf192e0ea44fa489f9152300242dc14b19e107fe0ff921290ab133c1474843966603f44c648418d86243c35c470f85ae1c3c932446180c211846c548278bb228ba2edca330bb62b92411c349068a0cfc19c882307ae2f741e8882380c234ac1e98be6903717f48ae48178a1211923d7d2070ff11e068aa82288ebb489c001434b80761c34384834b15411d2e04285d700751cce8c3917c8e3f4a046954719896a2092372c72700cd1b1e016851f079102fe4e089b5017e238a347c6ab1395190601380028b5b009c1f583c68b57176c2ec8b188a83079402744d7879a12e62e6915c886f01842ce859306920cfc0f3840517b60f5c25c8cfa8807105c67d43db9b2218dc6b541a3882215020a5c1a30412339c06b80610b3a164c2c5842f029610146708349067e01840f38cfb081e100c25c414b8b3a162c21781a30296339c10480d707b610dc670443f904644da21bc3cd080610dc2088c110046024403d8051104616b221bc5cd0a81100e1ea83cf0b9a0184386870b0e121bf41a4833f0c26103c0428b85170e1a3c34685dd0c8e1b2c5228ad7225e47340f2819712ae44cc507921316da08041878557177e1eaa1edc70d07b633848b88cfa87b73384386870b0e1233ec309840f170a2e1c5a5864506b62dd21c3c5cd1725068e1c38d008297339c104838701ae1694030870d0b3a16642c98401075e052c69983d115f22d0a0a5c59d0b26018420085990b4a0ebc1ed80610e1a1c2c3848349067e2d0c5a38b450346191c2d48a3d02962b3a1c3c6310b32164c2c5833f067218b4317863309a22774686852305a61e021b4c8052399068e3868709168617645a3416989622c2a0a5d27514050376331836881af035c1a4833901ba16742c5842f19f610dc0fd8061224a0dfc2d2870d0e16164c0a58d55188e34ec3098361170a11ec21f916506ce10143f08463173a44dc2368d50829716ac030870d0e162e143098cf481af0dfc06b814b02d201846c58d630b9a19020b4c0611b160f341af8460829733ec10480dd06fe05a40a586351a0d052e1a48345067e0ce43098a79225e47344ab8805106a0dec90985b1094e07ac0da866f035e068c65840dd81ae018406e84031b15037606e83870296035c1bf816909ae358c2ad864195ce0de226bc4ff0e121c1c35f8635067e0ce43208af705a2332c319868909ad19062ce85990b1619041bc843306f648f426a46418b3a162c1bc81210865156e1e682eb08c113960f691ce887b02443ae40dd8c820dfc2d3838706f6156c1bc814b09ca035c2ce858b0d8e06cc00d80dd012210ca06ec33f069201840f280850aa61c3438486fd0b3a164c202871d012a294c51388ef148201ac297830f030610f4001880101ba1e1c43786e38cc21bba363c64106fe0e1c1bc859d0b16006c03784328d6b18d426a464186fe0e1c1bd855b06f21ad40d881b300221b1c31c87190c82000a363c33f069201840f2814b09fe169c27280d70b3a164c36380fb0dc648cc90584050dca1c7667a8c9d03aa2f6a372c0850aa61c3438486fd14a6227c49e8a410a5e061422282ed006e4812371c7090e0e1b12363c33f0e121c1c19c82d10d8b1afc68646b586fe0e1c043837a8c8316742c580750865156e26f81c3010e06c21c3c3870c6a156a2d6d1371821156e1c385a501ae0dfc0308d8b1ac636540b4836108f60d7c1e686371a9a35cc8b2915d0fc20d9c23143878b4e021406b837f0b4a01841c38d8b1b2a367c0b483610d12198c23d91651b361f8431884631ae50e1e0a584ff0b4e) (ReplayFast.packedGroup 6 0x2a4585416584ce129c544415f821a1c2438385930b160cfc19c85250d7e08ec168411792ea274407e8b1481b7036c0878117021a057c01481618b3a162c2198c010412339c201843682bf0d2419f806103ce16742c9840504121c2438381610d7e13fc0b2815f0e1a1c240b382050b562c5a102c70d0e1227542ec89d301fa25da0b3ca37127203f44cf41658412339c0b3915e82c30cfc19c91a282bf01842ce8593080a052c67382eb1045050648a89a102022672098c63d0c76047616885250d7d045e67d802306920ce40fd859d0b1610cc01280db0226157460081531901044e67384171801043e2c9833f021e044c08b8119245d045e38487070b260cfc35f8117245d044e08787090e0e047435f80030b260cfc089922e823b164c19f875c821f16641a280b901f2035c6299251029601842ce8593021e100402481d68223082406b855b0295043e06b814b001a0bac69b410d81ae343206dc0b901ae1c24383858b067205dc06d810f02221b1206dc0db029602e42c5833902f616641a280f9072e01842ce85932256043208dc091003504360a582eb01b7043406d80b90b160ce40bb817b0052035c03087090b3a16642c983450802000c04f815f01f2314c2508461120602a45b0410d81b602e42c5833902ee05ec01480d700c21c242ce8593021a10044bc816108c1043606d870d0e12264405c858b067205dc0bd80290102082406b814b068a0cfc1278003023a046c521809f02be26344b78141179635fc2a986610c5a185c418826312a9036e06d82ed0261036e05c858b067205dc0bd802901ae036c086414380c216742c99137080904c605c858b067205dc0bd802901ae043600180b90b160ce40bb8345067e290c086809f02be050431682630261050668f8d73017216642c5834506720a4426a8d9f04e612d44ad41318b32164c2518d9b0c8a191c4a840db817216641a280f90a7a02e42c5833902ee03ec0bd80290412035c67380610e1a1c2c2ce859306920cfc06d84050262191436888630fe605040a180a901660f5c48088f50bb223b40f4819700061704475815f113504c606d813102ca01841a4833f03ce067a0b2c0b90b160ce40bb817b0052339c10485cd01ae0d1419f8003247a290c0af8d7304c618b46cf8163896a2c2a0b0c00302bf1c24383811d02361afa098c0b90b160ce40bb817b0052036c030859d0b26101429e80fb0412035c1a48345067e07a409886d110c61fcc0a1815f24b6097a0afc14b02be0bac4eb415f99ce08241eb80d71b3632ac31e81d5249228b2098c70d068a0cfc321864704ca04c451885dd15a104c62eb85d91459036e29e81310172162c19c817701f6035c01881430ec21fcc38d88630da2190c32286470172162c19c817702f600a4104814b00c21c342ce8593068a0cfc06d80550802013c036837906b6057c131809d226d057e4138ad881b702e42c5833902ee05ec06d80b90b160ce40bb817b005204fe048805081b700c402c870d0b32164c1a2833f009644dc521809f01b6098c251830d15b1036e2cc8593068a0cfc521809f04c6128c45540818172162c19c803b256602040bd817701b60bb40af40db80c216742c9820903de101402c8401069e00c4042803b0bb2035c67387090e0e1bf40b0804d11b6036c221818309d2047408d809f088e04fc186898f0d7e08144fd8d730a06160a0b0c707087e25020afc0610b3a164c10481ef080a03ec02c80310076021406b814b026214f40a187610fe61c6c431830d0da2190c322815f009601b45fc83da82bf1c1c2cc85931172122425140dba5162502040c0610b3a164c10481ef080a00c4042803b0bb2035c38386fd02ca036c04088e911b623c40bf82ed0a7a050c02587610fe6476c43f871b10c6083c223830d0da2057c0b0832f0d221fc2040c0db02ca01842ce8593041207bc20280310802021401d85d901ae1c1c37e8183055213a4040816302be0584209844305da14f40a187f323b60cbc30c87f088872504025888e8827058427481830b3a164c030820903de10041a78405006200ec04287070dfa083c223813f040a1fec38d808e840b14f429a897306b6260a0b1c34f0062268c497804b05da14f444c8143027e1fcc4e7886306b61b4432289e08103036c0b280610b3a164c10481ef080a00c4042803b0bb21c1c04089a3125e012c176853d1132050c186871b0ec1020627482a9030616742c98061041207bc2028031010a00ec05c8ce70b9a1bf405d80bd08260f6c022804b040a083c223830d0e5a1c6c903816301021a520b1c6cb0d921e9c0b187fa840b13a4154859d0b26018410481ef080a00c401d8ce70b9a1c1c45d888f05da14f400181430f0e1d7c3308637240e1a54102864516150f6e2ce859300c208240f784050062021401d85d901ae1c1c2cc894114960bb429e81430ec21fcc38d8863061a1b4445086430c8a00fc524800308da128a06dc59d0b26018410481ef080a021401d85d901721c1c02689a311e202ec05e841301b6292a0b2c593067e03ec9178209010a059431883db08861a2457c4443829616742c98061041207bc234840087b7052c31b845d0b3a164c030820903de100412780851af6184c1ed416581f600ec2c9858b0a4a110c0b28645040a339c2ce859300c208240f784010b9a)))) (q (q (ReplayFast.packedGroup 6 0xf22374c3950b851b9e04e92428dcb20341af46c58686061c19b818b01c2215407146b58b9e473a348c259033917862e485e08d0b061c0c5809705160382340c4b304de2a22335c18d030e197e214807a8c930dfc00d44db830e062c04d84da8bc71b0c2f14623a4962a5a30cc2ed0da1185e34d85c4856706340c581b500410aae15982ab036117760f0819e8bb70e7c1bc45b5997609d463044ef8556067222cc01f003213bc22c81428b67174465045ab841e111c1ef45a1855213a4079897b0119167615486948717142c23241df89ea13b41bd41dd83ba077c08942f985f20e2a2ccc02b08520f1a0b5c37302d60d7c2a383608b2712cc231458b8436066a2bfc3f103c2014a2b5c1c31826067457981b106320aac01d455d8dca208226fc4df056a067226fc01907b2137a2adc6bf0a0718bc36f416b82d6159c1b084ed0285135e1b183c906be13d42b1853f0896050a1edc56107b5134e3618652896f141c5c644a988ea1b42249c50708c911b62a6814e88d3072c0cd446188ca04c458744438396067221fc4570c5110de0e1841983360bd40ce44138ada1bea1dec5070779101600b80e2880712c454a43db89de07ba1e0c41707750ef61dd91e308cd0d361f3839302850d2e0c6818b0386006210bc44d042e18a21a4c4570c450d162b58174867f14741e44339804602443c6805105b70bec91742d98cee0ac215fc5770afa15fc356830519190aee15d87f48547480c0ec429d8546191c34a428d87d20f1a130c4fd01f1093e267837c84130ff41af41f18e4647f40338aa3019500ee01d8be2828f00ec0a341ef807610620b5c03b02d5065601d920c82cf00ec910414380761682089c03b0699021616c833105b501be07b811a80c300b4168403b822601bc01d80610e121c1c1a48345067e0ce40428d0723de050c27f86bf057e0b4401683cb02ce33842148cfb03f644948ab917504ce06cc658416780de00ec0a184ff02260cfc19c87090e0e1afc168802d0796102415f862f1a020d141a491ef0c7633b40428d070b32162c1b284b109a2059c3db837082cf1c2c38491550fc208ac23186491421050e030803b0c5e340431d8ced06720cfc1a2834919f644942d1918f08ca12148f441138c7a00ea042c635007733ec686806114261ddc2d1876d231e08240b381130076021438587090c2617640a1847b0cbe08fc319862d1a1a1c3438587e919e232740ca85c08287044c042803b0bb2184c19f833902ce18cc169862d03de3434030870706921fa40f28465147613fc0a141679a023434089803b00c21b0c67a411380c233d46868061142646140f7866b0c7218b468681130d86346c35586ad00c2284c3858707107e119a089c113094e07c4686874f03de01845098824822719ac31c81f10c5a3404686874f19f607bc0308a130e1a1c2c384870706920d1419f83390d0a099c0898cf10c262ed43bb85a30f22463c8f782290c921192089c66b0e0e1c2c342806f0c7207c4249802d06720d14089927d0519044e385870d0b8219ac38386850c5a18e40f88d011a1a1d3c67d833f06720b4c0f78061142601bc3848349068a4a4c0d581e504c2044c1e083bd1452059c2ff918d176907c66868cfb0dd21b9c19f83390cd618e416981ef08ba01bc386870b0e120d2459c85ff0bfa184c5428b2103ee07ec0d08059085201dc4e4824f0d0206ac1458b2b0b8207c2127c7090e162cf433087070b32162c3428aed09a60a7405c827902da1da43cd41ef83de33b431b866a83df33b40308cf50c6200ec68686c31a01059e38687090bb62b4a0b0c84313d1057e07f896e82972a1454386ab14fd050e383874f0d5a2942098d18f106504762e59158822728d41a541118f2208aa086c40906d9036e1f58b1a810306d40ce406f821a0204001806f00521c2438385930b160cfc19c813080df02040a5800301b601bc10487090e0e16742c9858b06920cfc19c843303f648fc08e8af70a4a044435f82d1022607bc2ff85fd1526175c1a5411da4fe0582088c14b00de16742c58433247e0d2419c81fb0e121c1c2c9833f15ee149435f82d10222044e5368cc6822300bc19c858b069207ec2ce84330412044c25b8c0081b702040a18c0119ce08240af8cfa8103020403740d7890a4622037c06f18b9020638487070b26162c19f83390136025c04c811c80df1c2c38480b9010201bc06b80db02ce2e8a06dc0d700de082406d808101721c3438585d702ce2e72087c55f062248aa06bc11101b501be06d820901ae052c2ad806f096a1d6a037c0db079a082406b814b00de12a4087863705d64752087cd730c6a35ba037c0d7094e043c0a5837d0412036c3a5855719ce0f541eb83cf01021c2c38486fd0b3a162c40087fb10de1c6c377832306220c3c21980590116093c2eb8ac300de2302127c70d0e1627b403688bc821f2f2c31a8bc881b7036c67382090b9a043c39883b682cf16642c5863b0d69057e20b84d6821f16742c980610802052c1cb8a7881b7052c17580810e1a1c2c5b4820903de339c2e680db103634ba06dc20901021c343858b6903de339c54585cd0bfa2d4a040c0db021a000c31d80b90102043c086815f013a059a102d1cd100a16ca0b3c599068a03e467382090b9a162c19c8ced185618d426a82911a0e198c332895b11f2) (ReplayFast.packedGroup 6 0x5f40c484d9053a03f41708897035615d42be857709c6137427384e913be278c4e689e70d8219e420f877d10361eb4105820f13361bdc4f2481b8b36061c15282a1133626cc32d82ba8efb166c1a1818710e2219437786610d42190c32b883e8cf3163419b86790df51b060c3818905fe0c144db86978cf6107a0d5c187053a03f40c6889705c213641a1817d03120cf40d5899b04160a9434b841f104a279438284470c460bfc4db867b13ce16a436092b5011e029c39689b3240e1dec34c82770c8622b2360c2a50416061c0c4833d068e00c401a8133028203d40f4874d031e1df413b4623854a082c1978623095a1b0234bc4d9054a06340c380fd112e082c170817d0b3e0d1c37f83050c460cbc09984ad011e111c41841ab830e0a7407e818d112e136406e817d03120cf42ca869703560c8414d82a9054226dc4f389b30f9e2794223867b083e16ac330867d13c6155c377886f100215ec375c6590dbd16ae0c3818901fa19ec20f818d112e111c170859b068605f41c086a3056215ec4f486bf0b4a190c6ce86d110c2218c57f88010dd616aa33dc58d066e19ec37d41ab853a03f40c3881b06020bfc4d589b703560d1c19b81f690370a7407e818d030e225c2cf83471036083c418c62713c9206e14e80fd0d2e06340c3889705c2136406e859b02fa1eb454b832f10ca492c25686ed139a20c44d9881b13ce0aec32186590af620fe36889e890370a7407e8187106226cc26c818d112e05f434b82e1152e492c19784ad0dda273437b89e50f5a219419e859510361b7c32e882713bd20c60be829d01fa1a5c1708a9724962eb426c4827815203d240dc29d05c203f406e818703120cf41a3857b13d2083436886470bb226cc93a81408def167c1a385bb24311bb622286c981ea1b06099808e8d2f061c382870313ca1f3c4f346238416188c07a45038062023a14ec189053a26342ca833d0a061b722cec58d066e18b437d429d830e06244938303031a223426c859f05c61bb44c582a909d20a742ce85a510361b0435f84e905521c042c6817d066e1eb442586968b3b1b0415484e9053a1afc3808189031a22342c6817d0b3e0d1c19b92191312083c3d6832f109612b4956859d0d2f1bdc34b459d90ca1b0435f80dd0b3a1b3c34486351b0916760c483470b3e48644c4884b031a223422384e905521c040c3892702fa16742c1815b02ae0c3400280f08b3b13a42c683370d92167437bc6610df50a763808189031a22340c3892701ba16340be859f068e0cdc6c4829d0dee107c2af88270b4a48644c4820f0c263032413c1870312249c2af8701031a22340be88251312083c22387ad0f56212c3648698904b167c1a38626853b1c040c4818d111a05f42cf8661053a169434b884b0f5a206e103820f127631544c4429d8cc203746c4870103120634446817d0b3e0d1c90c8d7d1312083c2d485d90f5a24cc49d884b0d2a0a7432189530c7228fa376c2e30e021b040c38189124e0c0c0c6888d09b203742cd834302fa167c1a3881b0d7e107c6c4882124321a8c3528d7d131219843218613041e1bb4435887124ae1eb436882a10a6a254c411c65b130120860c6818b104216f400c4821831a062c00d481b8b1a0cdc37d81870312249c26c818b0cf619e44ae80e7101b02ec62d40dd8b1a0cdc35386f901b920160c681871122083c4e247f5830e06244e380ff12d9057e0c3818902bd1fa60c381890316232c07f88e28f5f0c3409980f08d53262c07e89e68af703f429e89e889b3061c0c4818b11ce03f446a414b8e060aa427487af0d2d03762ca833d0d4e1b740c681870312167c20f87870f0622bc0a580dd040e083c2bd8c55165d03760c489690b2a0cf435386dd166614f417681871386157c188818b11fe063445786ff02fa167c1a384d9065e1eb4438884b0de619843f48b2f2432169406e8b310b6e2c4c22284e70f5503760c489690b2a0cf435386dd166614f435481871386157c0c588ff031a22bc37f817d0cc613a459388010d32111421d86c31626037458e83731a811fa60be87ad105a062c47f818d115e166c1a184470b561eac2d284e90d462cc226cc1871386157c188818b11fe063445786ff0b360d0c0be82a505360aa415089fd15d62cc456687cf165e111c3f486a3056e198433e8b250de62c9c26c8a548fd316942de83df162620ac27388008f9f167c1a385b92431052e2ca833d0d4e1b740c38189083e1e1c3c1896916660bb44e1855f0622063445786ff0b3e0d1c3138b2f0bfe083c223814b031623fc0c688af030e270c0be8347066e07dc0fd805902da2bac0d589fd054a1efe046871b0f4d05b605d829b16b205b23c3c18703121ac435681608f07061c0c486ab02bf057c4e4476d87d616b41e48599032a0d7a3b4c4b117111d7e2e882cd0a1a24d437087ce8ebb026c0e381b1003e171415782608eb7103c1b0836306fe0f345008b6c8ea3077c0a14541868e0cf40c4818d0a8115162a282da8e9f06040c2817f1102004c48e474b830605fc25980c48e631d4c083471f870a2d52026c04d08d90ade15b865b0d491c7624d849d02851c5e1f483c88e1f0dec225837c8e1b0f2422483ca889b113431445718ae21bda1e2c3eb07891c2e24a83608e13120c23247078b92201a35cc46523a61ae237ec28d0ac6)) (q (ReplayFast.packedGroup 6 0xa84057921523f6094a364c1870312262407e89e48d5f061c0c4893301fa266a354c64b0d1d1a56152808f02721eb2347c59b06861a8c0c6818b0cff16e432ac5b70041192e2cf83470d3618a2308c10f0c222cc20b0c10f030e06240b046198b360d0c19e85950152029c13184a3159518460c381890d5117fe087818703122bac4da80ff12b117de21a83c28bc7201c3ff86528bb3009c1e445d787fa0baa2e0c4b1160916f62e787e68b3b17dc306455b831a061c4ec88b500b62a6a0fdc347066e07ea2a7c6e10ce114de01383f10791140e2c683370df112a634d85be880f1a6c2e043df8f2e182a191cc790016306a158c271046906f628391448357172c2f1414b8df204a609486af0d5a27aa094c68f1385043e0c38189025231fa06ec187031204a463f81ab0312043c0a58103031a061c0808881104a24a4223820f0e0a062c46280dd0b360d0c19e8595037a1b7c496852f05c60afc20f8305056213742748925125619d435042b1830e062c0c488c50b3605f43d487ab10ce0a6c15486ef123224ac33082b0857f163419b829d8df607a631a86f8837b06ac0c4810f0296040c0c68187020222044128929088e083c382818b118a03740be8643037a24b429782e30da2218c40084e309ba13a449189251256196c33c8917083e0a8415f41bd8b2a0cf431786dc8357043c0a581030312061c080858d066e153c2a98925037a107a0a5c18d030e167c1a3814b112206ac2238627138906ae2cf83470c4e043c3f481ab0fea13a40be81870312052c48d853103d20a7420f855307bd0a7608787e903561fd427482a903d2061c0c4814b123614c40c6889102fa167c1a3829d0b06189c19143df8b060aa40c6889106472014173d26d13f61b2214ec10f030e052c2a789c10b1a0cdc0dec67f0df506ae0f481870296043c0c4829d037a06ac2a78553138219e420f41e9830e052c0c4833d0b2a1bfc380841f1392167436f41bd830e052c0c4891b021e1fa42cd834309c6137427389bf138226ec33c841f03d2201419181bd0d461a9415b867d0cae26bc4da815f05ce029c150830b103d06f60f48805030e271414e818d11220d1c19b85a50b7a2664152808f0e5a12b43bd882b037a0f7c0d085ff03ee269a191c187031a22440c4891b0b3e165401880370e4226f20f4c59f068e07a214ec187031a22442cf8347088e11144e289bb03d316dc90c41ab821e061c0c4814b123614c40c688910fd205f42cf834710021fc42c188630efe476c4fd926d0356271490c87cf0b6e26644dd820b054a1bb20d5c10f030e06240a5891b0a62063444887e901ba166c1a1833d0b3e1654308820f0356190c36f86a502be169410685d70bb226f40a0829d137e07a44d782a125721bb40188721137507a60c3818d1122140c19e859f0b2a0d1c0f48407032e0d6c2e1429d830e062448d833d068e02a43258815135e00c40f4818f032e266415281be8357061c0c4891b067a165430c89c90dbe195c32c89bf135e0a84413414b867a16540a581ab0ab61b720d5c18d0312043c07f8885104a25ac223820f030e052c20f86ff035615543f480dd02fa057c35f852f1b12364c3098d7d10421fd415484e90f56200436588490d31052e0c4810f01fe167c1a3814b0c4e25aa0a5c1ab021e03fc2c683370df6198419187f5053a043c3f484e9055206340c480ff110a111c1078705035615540be833d0b2a0d1c0a587ab100216a442489310d2a190c36f815f127e0b9c93a894e8647163419b86fb031a062407f8885088e083c38285550fd20d0c0c3817d067a16541a3818b0cf619e44ac80e712ce02ec14d8c6909ba31b43098c650d361b7c6378c2502bd0a760c4833d0b2a14bc295896f12ca195436f41ab831a062408780ff110a1fa40c38323062205640aa8309083e2564412867b12d61fd422385a0821f06ac2cf83470dee062c0d588ff021e2cc427482a9107e06244b4818d115e061c4e1817d041e111c14e80f1026a04e495a429d831623fc0c688af030e270c0aec15902aa1682078c15d088e083c3d5832f026e04ec25692ad061a054c078415d841e0572099c20f09d20aa4176813302bb05740ad8157065e12b495687ae82670bb429e8447041e13a415487ab0b0605640aa89fb061a04cc044410f907e06ac0c588ff031225a40c688af030e270c06e859b068605f419e85950dd60a74152829b054227f45758acd0f9e19ec597841f088e157c25486df0d420aec4218661162614f4273810e8953062c47f818912d2061c4e1817d0c86196c32c8b25108614dc27184a8907f06ac2cf83470e0a1bde3138b2e853b06ac42a86eb053a062c47f818912d206344578187138603742cd834302fa0cf42ca8347065e485454b84ad255a20c492b877b162620fc4fe848b164a1bdc36f86a5108616942db853d041a06fc597818f088e17640478a39006207a241fc1ab10aa1bac14e818d115e03743e7883f088e2cba42ac187138606241888309083e19ec57546eb831206ac4b4818713860cf42ca82e505da2b343758842907f062c47f818912d2063445781871386166c0be832f242a4ab492b883116260aec37b8b250a6e138c05487ab02ae03c2418d2ad095a139c37646f78c86195c421853d0da10a760c688af0416083c4fe87cf165d06ae06e818d030e) (q (ReplayFast.packedGroup 6 0xb2c360861109d2022c0b0857b041a217c92580a501e9022e08780a909b203f408f813501e21b0430884e9030e062418089ab05fe26dc0c6889705c203742ea858d02fa167c09b86c9088e04ec0a085eb13a200dc29d813d105612b43eb880101160f7420a8059076210cc4ec413d831a061c44b8447068e0cdc30f85a90fda266a09dc447006a07643c284ad011d04de0c3818d112e06242f285e713a2015c01b8bd8826b06340c3810f015203f444b80dd03121c1438086c913d217942f389d100ae00dc5de411f8b1a0cdc14e818d030e043c05480fd112e083c36480dd0312081c0a085e702c21afc0948d0a81e3061c08780a901fa0b8426c817d03120cf42ca80f10aea15dc26e84e309d2139c4f189df0c22273433c881b083e1eb43be86a70f0e195c36d40f1830e043c05480fd09b203742ea818901e20a6c15482a1136e18444d9867b083e04540b0857b0f0e0834431885910ce047c2ab89e30cfa1a3c2d586c8823f06340c3810f015203f444b817d1002111c37786c90cc21a3a08ac59b067a16541c086590c6a1b6a078c18d030e043c05480fd112e0b8426c817d0f4e48541978aff255a20c408a862301e2047c3d5813701e9047e08780a901fa061c4cd89cd01ba17542cf8347023e186c36485bb0c51047e02c8187021e02a407e858d0312167c19b841d13b210d41b989e30aae04ca078c17d01520b8490a81150f5a21943d3871b031a061c08780fd112e03742ea858d03120cdc078808b0ae600d401b8141022e17ac0b086d30d4e052a08ac18d030e043c05480fd112e0b8406e85d50312110422381170d9217a40a08035054503c63d387ab0e3604ec04540a9831623fc08f861109d21c0c0548135031a22bc0c389c3021e05f408a8b2f041e111c0ae80f0822b061c4e1810f0b1a062419b8115062204ce14e841e822b062c47f811f0c2213a40548115026a063445780dd02fa167c1a381330273169431441338e06175441786991666212c2f387ad040e28e208fc0a9022a04d40c688af0316043c06e85d50b360d0c0be8855023e2f1c35285a50dba2cbc4018654823f043c42a80a9022a04d40c688af031623fc0c389c301ba17540be81890c5e140c20f86ff0d522cbc10780f10f5a15dc2718865164a1b5432b8b328153045409a818d115e062c47f81871386043c06e85d502fa0624195829b05520a842ff8611159a19ec20f855f0266196432d8161164a14f427180a90daa047c4318035006e200451c8117088e17a45974133831623fc1548611053617fc2cd82d8822b062c47f859b0c86045414d82a90bfe0b643084115867a1654321813316661b6c0c588ff0b3604540548b250c76128a08ac18d115e04e451c8207026a062c47f810f02fa04f42be857709d2045430887f310aa0cba09ec18d115e04e451c8035040e062c47f813d0af24ad209ec18d115e062c47f8139147200d409a929e826704cc3088645164a191c566818b11fe0aa409e818d115e04e451c8035040e190c09a810f01ba17542cd8343067a165413284a5031e0d6c0ed8b1310621e12099c643031a22bc09c8a39040e04cc5978701026a062c47f810f0b360d0c0be86a510aa200c2db89fd16260a94418832e827b190c0c688af027228e41038133165e166c1a18b15027a184435288030b6e0acc4fe413d831a22bc2208139147200d410386430b360d0c19e85950c8e19145668b2504ca12940c7834f240104e6321818d115e166c1a1833d05ca058409c820b041e27f459788030c22191c9378acc82730b940b0853d031a22bc0c389c301ba17542c6859f02662cbc2f48b15088200dc09e871b0faa022c1ee805900ba04e209ec18d115e0374172816102662cbc2f48b15006e04d40c588ff0b360d0c19e85950ec204f495c80a9159a098c592863f094504ce29e8701026a0634457818b11fe061c4e1810f01ba17542cd834302fa062409984470c221a9442a85a5148e20ac4168aff095a1eb434a829b13fa17fc15d867b1626107c273855f0ff50b9609a818d115e062c47f80dd067a16542f385eb0db62cbc58a80370a760b943b08145061a029c566430d86860cf431e826285cb06344578447041e03742ea858d0b3e1c6c3ea8aff061a0f7430d8059082e04e61d88433163904d608780dd064a0c9c174813905ca04d41768a39159a2ccc2f38b2f031a22bc223818b11fe03742ea859b011e4ad425684e309d220ac59286110c3e169415b44758daa110423a46dd841e111c3b346d1831206344468969021e0374103820f1276179c36446cd8bca1e0a33fc441006e1fc43e983dc8923061c087862f0d9602bc07f85310fd2190c32b8659137e26bc27180a905421242057c10f0d961fa406e862f0c8617540c381890a06107c33f86570cb225944a7852b09c60a84057849198a2142c24887eb24da03d233fc1870312246c1888555031a22142cd83430316057c3c1852f0d9a2164430886715fe1bbc33086a30b4a291c33f896a8d9703743178643021e17542cd8343031a061c0c4818b0202040c4408503083e1ac42a983050d9624b417186cf10b221844338aff0dde198435185a5148e19fc49446cb830e062c0c488c50cae19644918917015e3142129c1870312043c3178503083e249c18184d90c8605f41628787059a195c32c898112a6) (ReplayFast.packedGroup 6 0x14c4080889111c6271c01b80bb05761a9440189bb0b4a02bc4e2880509ce1c14523882b1062200414d85530d2e17fa05dc03700b6043c04580ff030e04044e3859f068e02ec40285b90c5102ee321808b021e016c08080ff030e271c248815f05da14c406e85d50daa218457f885910ce06243178503083e1e0c2a98037031a22442cd834301760c8437786610d4616942dc80af0c3e271205dc6430116043c02d810101fe061c4e3849102be0bb429880dd0baa1b5443281890c5e140c20f86ff006e05f43d680bb061617fa05dc6ff030e05f41a383370f5a0c3c3f689a6806f016c087808b01fe061c08089c70316238c29880dd0baa06244cc80370c8618bc2818491083e057c3c182ed0daa217c925848b137e196c4d780a718a100de087805b011604040c5818701fe0634448820b138e03742ea859b0686062435086a5015e02ec0478035006e05044de85eb02be19cc33b86750c6a04a405f80e718e902ee0c3818d11220d0c2cd86a5015e16940c588e30416165439684ad24961f04415848b0c3e26fc4e285b71376139c47d40af888e11144e285b71375022e02d810f01ba17542cd8343031a062405d80af0d4a022c07887e9110a03bc08a8447088a25ac2db8960822b06340c488851262082c08a808c81df06340c488851262082c152818712360d0c2cd86a50b4a17540be833d02a6056408b896b0e0a291c36e882b105a4ab494480ef037e063c1268265129d045e0c6818b0ca904560c68189110a24c410583430b361a942d2818b095a20ac30f865512d503c61a1859b00b602bc35285a5021e06340c381890316040c48980f10caa24a2078c18703160624087805b020623140c6888104160a9406e85d5088e291c415882d095a4a240478007037d022e087805b01760d0c2cd80af0d4a169406e85d501160aec08a818d03121fa4442896b01e2258208ac3430b36016c05786a50b4a043c06e85d5031a061c0c4818b020622044628929123a03c61078447148e139c41584ad0f3e023c004838e8177061c0c487f5020624aa045c05b0b360d0c0c4808b12da02bc401408b80b6043c2cd8343030e0624081892b0d96200a02dc10f0b360d0c0c68189011625a4446805b0416083c49986c90176184440185b90c961a8a05dc0dd0116016c087818912d20634446820f0d921b440b08207127617a44ba85390882082c499820312920ca41968187124e062c46a85d502fa0cdc27480f101e602e405d815712ba20043fb8863103208cc4a940f18116016c3688161031206344468207127603740878969041e1b242f489750a720c9c2ea874924ae03c436940bd82a6056c95280f280b7061c0c4808b124e062c46a8969021e045c05e8153026e0c9416e8953022a184427480f301ba06240458117017a01640c38927031a223402d894902ba25a409b82dd12a60454308810f05be24ec2f386c9083e04f40ad811f060617543a3874d10ce2bfc0a5861f0b521aba09bc1870312043c0458117017a249c0ae841f0dfe04f40ad815312d20c0c0c588d50b360d0c0be81370c2204ec3d08a9710ce492c37780f30cc2138c3508657130105762c683370d7a1be20a5c189068e0cdc3778665244a257209ec1890116061c49380bd021e054c08b89690606062c46a817d067a165435382c50db6140c20f86ff04a6184409bc4e90552496209ad24b01e502f608b811f0312022c4b4810f030e249c181818b11aa0634446817d067a165405e86a7058a1b6c281841f0dfe094c09b40bd822e047c0c4808b12d2061c4938303031a22342cd834302fa023425680bd026a1844350813b070218bc4a98bcd05ba0cba09ac189031a022c446811f011a12b44b48187124e0c0c0c588d5068605f419b87030552168419780b901760b744ae895304660a4205ec189031a022c446811f011a1ca443384ad12d2061c4938303031623540878661026a18442d080bb017a055c4ae89850dde1a0c20f4135822e06240458969030e249c181817d027604f419782dd026904f60c4810f030e1bfc5e686bd083d04ee0c58189011623541508135822a254a08bc11f0312022c4b4810f030e249c181818d111a04d42b980f10276107c08b808d0e5204f443386e2827b03c40c4808b12d205841718701030e249c181818b11aa03742ea859b068605f439584ad24ae0cbc36782a90c861a84308411782761afc0c38189021e04d4078808b02c214d44c08539022e249c0c6888d01ba166c2c6859f0b2a01640a9805d18ea25f421a843309b60fa4250413b8312022c2c68337027625f40f48412827706240458161026a061c2b9896905c61c0408f89270606062c46a818d111a05f402e816d12ba19ec09bc61105521efa09ac161026a03c6353858d066e061c0c4810f02c2022c0788968826b0624045896905c61c0408f8187124e0c0c0c588d5021e03742ea859b068605f4369885910c6219443387ad05360aa4150895d0c22254c33d841f0abe1bbc400866109c6208c350411f8312022c4b48187124e0c0c0c588d5031a223408780dd0baa05f41a385810af21104223843b022e1b244be85e90bca058449f811f0da621943d682a5055224cc30885b90899047e087858d030e062419b86a701e31ab4054c6f9083d022e08780dd0baa061c05484d901fa047c09a80f10642)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x25c74d441d84de069a20ace95012e3ac2209c0b923ed0a6e06280cb053603d2126c7bb0fca09321eec3dd1f290fbe75680971d210f9683685c920dd0f7604b8f5487b73d7404b8f9c878b0f142e485cf20350f1680c85cb203d0ee614581b0823b0b3408e43a5848e08d21cdc79110ad0e3e1d3835c8703002c79143738b9a168a197c091065d0d362e68a94865f046c05dc0bb00390cb62c28591085d0cae17f80188113172485440718c1a022403843298a16173c8c44327a11e1724848432589660dc2190c4b32362164a18fc00d23bd05de18e81768627003473f43118a12035a187c48516150c36259836e8607003c18040a9815238f20aec15d1c7a0c060058e1e85ff03e427d801c85db0dfc253837a85d3131c1bd42e79ce2120473742e5873e007a171c5d112090b860c4818d009d0b7e36185cb0bc50b6672885cd1cad0b168bf8462857f28ac02a42bb87ee024c02941db87ca076a15cc313062a06ca15bc27304690ace2c2858709490abe2b2817485530abc07c42a58b92168a151c4bf07360dea14ec509077109868d380c684a714fc2a383c8849b0dc4204897f079508ce2538b0a841f4794231420da3fa031a105c4cf06f5081e2e98e5e840b141c2e9918883ff1ecc1b641e9859a142c8c041db87de050a0ecc527006505b61248160826304c43284161859a142c8c8415f87b60f2a0aec00f0151056e2c3852682b317443ad41578b9207fa0aac5c90409052e2e68b52828f00940a34141804e1db209ec1c309bd04ee1c8834c8273135c1e34137830620a2046c449011904d615684ee82670fa437e4129874a1c2a08fc02b0cbd045e01383c4822b009c2bf410f8a7a2052026c2fb0099040627b82b681e700ac33540f1863e15c2077c34b0ad5037615e8260817f12c457e40bd8006006c04b80bb857203e2057c44f012902a60068e18811f0fa4175408d88960d7a045c41b03da1e4a044c9570ee1016e14581b28073150c36d4037856a098a01ac1e1033500ce2c6818703120cdc0878133006e043c02d80330202061c0c581890206231415484e9031a220438180dd0baa05f43588553060a00d4496852f05c61b4c431886510021eb42208447040e247c49485e9028100d6019830500b6154c3588037021e04040c3818b0312040c46282a9031a220438180dd0baa166c0be859f006a14b4295891f124617942f589290282083c16f86dd0f5a16942d38871123a1bc4377835b0bfa198c1d7892106e6249201ac0dd021e016c0198101020600e418285530d6200dc0c3818b0312231415484e90e060d0c0be83370f52160c433926d0dde198433286631232249404480f3017200d2044c18703160624462859b0b1a135405c80f2807306240c6818711021104223891f0bca24a201ac63f052100ce02d81870312043c06e80330c5e00d407f8503083e154c0c688910a6200dc3f484e90e0617540be80390cfe143428486311ae100e602d810f006a03fc0c3818901ba00cc3178503083e154c2988643006e1fa415484e90e0617542cf8347137a00e42f2815f027220ba01cc187031a22440be89c5100a02ba01ac1870312043c06e80330c5e140c20f805b123615540c688850c8600dc3f482a909d21c0c2ea817d006a00e44b58089064e081c49b85e90bce258c23a815e811306240be87e9031a22140c3891b0aaa00e44b583110176110404486cd12c500e61078447017500d60c4810f006618bc02d87e90a5e14ac280815f12ca19744a780ab18a100ce01b810f00b61fa415484e90e0603740c6817d031200d42aa80ff110a00e44b5820f088e00cc49b80bb0a5e14b40af85eb12c500ce06e810f00b6022c01a80ff031214b44b1852b12ca0634442803912d6111c10780370fd20aa427485d5011a054c079874d0e3600cc047408d831a06244428447041e166c2ca808d095a20ac52385a7094a0d6c4b0408b831a062402d810f006a03fc442803912d6111c1078555006e1fa415484e90e0605f405d40398312016c087803501fe155401b87e909d21c0c06e858d030e05f419b80bf017a24c40458583100227ec43180f1126e00e44b185e501de02a40af40f1817e06242ea8343067a179c0af881924de253a01cc18d031222141038039011d03be05f85d5031217a42f2893f0da6057a045c05b021e00d407f8189017a24c40c68885088a25842dd808a817b0374087805b01fe02fc0c68189110a155401b87e9055213a4381858d030e05f419b80bd0882258c2f2815f01de02a635386ab015103be07f8189031a22140be87e90aaa02fc05e844112c617940af85e9127e082c2ea80890da6055409a885e817f0624297852d02be17944b140bd841602ee05e858313f60232044c18d031222142ea817d0af211044b185e90bca24fc0af87ad10ca1b4a01ac037021e016c3f482a901ba166c0c6818703121654448891b057e107c04480bb0882111c4de89c50bd217940a086bf05d200d45f7843907fa12944df4089821e016c0c38189083e02ec2a9891b0a6200dc3f484e90e0603742ea859b0b1a0d0c0be833d0b2a0cdc0c5880110c608340af86db0c6a18f431d8619011202e414884d5017d02ee19e85950d4e1b6c3c140af888e0b9c2c1408b8b3e0d1c314403780b6043c06e85d50b360d0c0c6818702fa06240c5808b01fe) (ReplayFast.packedGroup 6 0x5b216ac2d5001a195420a85d30a0e467a16ac00d1d31076619b8595067a0b540ec47c1812e016a3dfc50920a51ece12581608d9b3dc42e886cc823b003c08e47af84e2446a355c26f04e6416233ac6ab013219d23d5c7891dc91ea612482348f4f3ccc04f8eb28f433cc404f8eae8f3f3bb404f8e9e8f27025c759478981323a0a3c3ce9301323c1a3c2c7dd0fca44a43c881a70cda317a3c1d1651072153a3bec0991ea50476006811d1d6d1b4624086d08ef700342808ece823b140408e875c8edb3d7c04b8f9e8ebb003476746cd9ed6025c7d846a5896a0b146354501869608421d9c1dd033d058e7c980971ea5047639683b302c6057c08e86c0846f1a9404b80991f85047636f800d0b9247348948e1d09c245f40da819d047e08dc7728271023a3bdc155c6351df1058e155872d02c6057e0068ef281e703cc214815f0b31058e0b185c9001a01dc2ea4163801a17240b185a3231e104c77c838b0c66140a0b1c6350c5e18f403b907102c641ca1d9c50107661b06006867e8d4b3d3c04e8f7c8ceb3d2c04e8f648a0314041d98665801a1752280c72d0766140432ec5cd00ed195e785809d1d651756772857d813a3a7a280c5010b9200347934501801a01dc35243b385560ecc0068f270b92003489791a518323baa0b1c48102c50ece2e683d1076510de1cf81c7035e170c00e845b1a310aae00682ab1dd903760e7839f01ba0b9218cc6571f35037606e85c48557003404d857d0baa197400680a10136027c2be85d505563a6c28086651d5e10dc2e4860a85571754155800d19120c6221bc1c50ad606c40ce819b08320cdc2cf834304c631542038290863318ec0508eb91d9a1b0433a8eb485570034050857d1e063b0c61f8f370b9201dc76d8211886e15440e18af30362067410883190556044a32ec65d19123a3a269c24b09a5020604081a68d8309bc2504675873e1d722bec57d001a1b322bec00d0afa3bb2305c67500ef461c03b457d801a3adc3b68ef3014244bc4ab863b0c2618dc3608f091e161b842be860a8edb026c74180a11dca1ddc38a80771d9d1b060e186c084bb09740cf420b9f660274834407784de08d433681a680b7082c02d8077049e15bc65b46c1833a1b040d84767859a45d23b1c2cd1fcd1d86744809b1e311d6e3c487ff161d10ee21d8099013a39f203bc24f041601dc02d43dd87ba02647a4809d07b90a66084829904551d5e204860c8e9b40a404d8f5e8e933dc404d90aa8e8f3cc404d8e9284170a2c267820b0362005c073472d801a3ada395c1ed00cd0bbe17782628e5300246d74721801237522aec153082e157238dc24b04691c2e0068eec80e3172403847038ba21dda247c48f1dd919ce2e686728e0313141be442d885a10940a145218a4214da274c4e9045902f605e801c8dfb174420b914a8df3174485e46f78ba2168a378c52107911bb628591888dd7419404e8fae8dc71dd40d346df80021aa22aec1ed0ab91b760048db48dab1b54752455d8b92157490946d5813a3bf2369c5090f850ece28483b28d9f12d436746d1896a09cc367ca4f0f951306260839d06f51b362e48ef28d97054c364d1f908c91b06133823f04691aa607986a88d7f09bc8be46a98b3210a41bc815f06f9137635480a109b9191e2e686468d7b14242e691468bd717ac04d80a11ea9179e00585e68d533de404d90d48bcf179c05086a88d63121423246af801a16821a4c6250692088c110801c8c8f0f44323441381f6104a356c00b1d0d1aae7b280971f551aa62f3809b1d0901c630980708d4b3bfc04e8ea68d333fdc04d8f568d2f3d5c04b8f968d2b3a0c04d8eec8d1f3a1c04d8f0c8d073a0404d8ed88cff3a0c33ec0971d3d14c62988e808cf717343bb467981f6028a33bc4b3106d19d676c809f1d3919ce2e4909e8cd7032c081822c85330a643ca46659d56027c796465f9e46027c753465d9cfe026c7604659870a0c3232bc09f1d81195675380971d15192e0078eb68c8f142442786228c8b10440a546238902205a30fc00f0012374a086c10d22a5186e00680091b51186600680091b6d184600785348bff003474f45fd801232a22f5cfef01323d6a2f3ce8d01323c022dcc0eb0b71179683480991ed9178e20487628b730dfc00f45018a02028475045b7800a3ae22d5c0051df5169e003800b1b61160600385808b4315d46e74583801636ba2bac0070ae916060058db28aff12042c9457d83d615422bdc30d0f66164a2bcc7350f1115de6e580091fa915d60028eba8ae312cc2408afd0619157e0048555800a3b9a2a9c5530012001474345539b8e00346d345438a8600240028f108a8738240068dbc8a7b372c0028eb68a77142c16685398b96210229ac009001a36aa281c4830a0514c604b8e9c8a5f369c04b8da88a5b12142c9452b8492091c77a450389023bd2280cf01013a3aa227dc29701421292277cf9700163a8a274c10b0eae1e3a08dc4f509f2046a273c00f1fdd12962528fe889c7003c55944df801e2d7226ec0991efd13660068f00852f0a5c7fb44d78a420f2a256c00f094b002c77d44a18b964a6a220c32502a61102248c5cb0b4511d623a907e8917002c7ea44758b924202226cf130b923c4220ec1b908391116048801888834784031443b9d0a025c75044398a16172c8c4441f9cfe)) (q (ReplayFast.packedGroup 6 0xb342e980c106ae0a743e6875522aa1f84085857d045903062e980c102c208cc0f4823f07a209bc3ca416d8c6a05b2384c5c9220d0ca60078fd682db0ca40b686cb801a3d020b6c3290d961f9c166838b0fca1e441168267036207147f0862d02da4312365c2cd0a161b2c828826f045a1e3c8c787091e4d1b2e36587e7890218b486246cb859a0e2c3f28791045a09bc82586cb1c8e1f4e21485da8d970b3428586ca86530ca42418ef906521f4c2538b7f090218b4849479988520df2060c50b059a0e2c3f28791045a030436443298f32129c1948b7f212d1e66231918f0b46173c3cc80ef0ef91e66231918f0b46173c3be881d206a09bc00487851bf11df60078fe68d5300ac35446c18dae17ca1d6c3ad00dd0afe909897106d9083600082be8213042410687988c971df47e94109801a04222b5c6c11e4d0b762e8879a82130b74317810885bb1f9c3f482dd09623bd47778481070a2c0a16ec64b05ba3b3c614856a85bb1f9c3f4800f02123adc040848105b9104e2098ef28f771edc3dd915510031c546204081896202023f4c1090c6a3bda209c5c91de1083600684130baa003408487e9041a0e142b882dd8c5e3bd2106c2dd0fd2003400781450eea1e3c11280b91dde3adc3fb8c931d9d03d607a820c8d831724792468ba1121b4c84746878c66028a32bc4b304e60d540a291a9061a1e3c3db8c6b2396040c0654655838e06c2209c10901f602e422e863d01450b7631a8108858b14047eb4227a53a19ba084c109044e0b74006865481030b1423187dd0fca44a43c8808118bd0b76084822705ba003432b42dd801a089c0078ecd082612cc0a287750f1e20ec3fb8ee30d0e0e1432c85710af61edc7a2847d239618b47a382730cde31ac06382290d160b745b180f48d0f03bc79c46658d0e1712209c6650826089e11381090d811fee2d187b909620dbc1aa8b0a844f00343328ee9044e3bca3fbc26f1729089e2e78788810308fc1138080858b12c416291668feb3e6404b8f588fe705fc0c180c28fe3078457947959bbe3f3c2ee905e8c4f114c313476586fe0c32321c5c50c4f088431344398962118a209c00d1e4104260848299801a3be20a2c7b9231e0c341aa8592821304242098798821300340a287f100120424321800f059a142c8c4916522ae11fc3aa9155053104263f884130f2a0684166850b00123bd424087650211104e21c84128f2b1e543ae47f189061bb23cac7950b9e057a3f6cfe5218217746fb457d8182281a21cc00d0afa003421c8eeb1df21f462e9879a8873003421c857c8f1312cc58591cd22660d54186443988721fa43c4800d0fa23be23f5c1cf006910e63c487e9064210240068ef908723bc443487288f1300343c447e9801a1f9e3328ee88faf425c2e990888fab12cc283840f23551e6e284879b23111f4e2e7890c8fa3142c1aa91a88ccb117433247a7a01e173c806479b86ae451238cc00f1fe119e62e885d321d1199600686650cf21e6c779863d1df2173c28586390e323bda332c0550cc919e63cd80b900aa19e433242bf8a6e0fc40f082bf0bb915a62b486f48f4314243f287d1155d1e7e0068e828f3701543ccc00d0f551e4e8c287088de7174483746bb8ba63dda1cdc39b0d75015600680550de602e411286790f3d1e162ee80350f0708fc0da916a8ef7174485546f380aa1a5236fcf75012e3ef2156c2ad051d1ae62e98c068d6f173c3c14055801a0154325467d8ba2301a32ac7931d31182e1ce83768af3054c0f689a48a630d140ba842706f90156006805481bb09c48be40558ef6037436f8055023a3bdc70e8ef104e23bcc8be877322aa002462f823f0bba36ba0f8c15303e1037606e85310ae700347754531801a14be2e88ef28a2b3dbc04b8fb6884312d4172846281bb1dec03b80dc85cb09bc3c240dd801a1082068c0dd16fe073c06882e48843168c8a48eeb0cfe142414e835723110fb6292803280ab003402a4309a06a173c81741158af208a202ac0550172089408a83090c6a19e41f64415a1320fbe2e990b087db1e9c2e787a08613015405c82250cf20c2218cc15302150c2608a8055001e0c64280860a85ab42942e7909e85770aec2e985d122390aee88a85cf222508ce2848b8b0539059e16690c2822b059c00780090c6a015405c8225014608cc08a827986123cac2e88f408467047416a416780aa02e411280a300aa003c0b380090466045626082bb031a2f4408a8c1e84670154007863507da09e41198409096e3baa119c23306f90fb631685028613173c2e98f2685ab3cf42e78f3a8577000415d837906fa0f2c1e384cb03dd0aee210842702860fb428a83c884f33b3428080771dc5059e08e8ec50a0201dc76e410f836a00d202ac00d0d2a18d43168009001e003408780550556142c1668655028b173c77940558012003c00686350c5a130433e811d07de107c16a852f000221a40f082bb0a6e0fc40b38054821f198429887d30902042420a87c11dc50426166850b02c20e2c364824504821f7c3f2875323a21e44084822d061209e43cd87990fe621b40a2810f0ae61ae435b85cf0de51f4e76f85011d9114c620f85010a611f3e3a981088f2b0b342858655801a003c004912f22ca455c8cf91890ea64554134847f02121e5411544159d9a14047b1416d8902) (ReplayFast.packedGroup 6 0x309c2418cd706c20d8c1d183a703220c6c06f804911a6117c46a856503dd01260be854d028605c40a4804902f106460c18181030a05fc46288750a9a012402680150ae2066c46f88dd11c2064464c40d9830606040c2817f0212025c06c80cf19ae231443a83630a9a01240a44199800e3262020c041022b2f5c0028c2680830454020863319a105e60c1818502fe21d4001927f226e009c63e817919c61594284887c8083030c62c817d008209f41438281038607740cd4041818631640c0818502fe099c6578199019e034c613800b1932000c116803d008222020ccc199195e08940618c59030606040bf826704fe309c0058c99045a011c01e8c17118909fe0c1818502fe21d400c831b055906660618c5904ce0a14145827f051233446578199184d09ee10c8d208333060c0c0817d001632640cc80b7000a08fc1d98bd683331cdc39d91290f1e2e5208accfd008a33a408a8485184d045667e80c318b201146748115050a340c13d8199047e309c0c18181016e1cec39a88330fb62c3c231876919de129c5bf8cdc84f7030c62c8045030206140bf849f01a603dc440827b1125127e0618c59022a0a14681804519d2060c0c0818502fe006c439887510f213d406f854b093e21ec0eb84b119b906660618c59022a0a14681819905030a0464c42fb8e621f7a140c00b184d09ee2a584a283330a0413d828502fa0664089863d05f615d4008819c8aeb060c0c0817f118a037c07888d311b6067433181cf0d3e236217dc2fb033d045667e826719a2045461341998436087c0cc411583060604564824b0f1e1cec05b40c3808a33a41338c270fe6472c3db873d0e6a060c0c0800d0016335c64c80c3047e02dc23d836106fe0e5c1868cdc81874a640ce8caf036a1d0c3f94045808a18fc6688c27049618c467e404584ce18fc6688c270186060c0c081850136045405b847b001a002c0028cd719322f5c1b1836100060114021803f0336005c43940c398b2060c0bf80c28ae30bdc0a74561800a2f5a29fc835225244cc258827116763052298c4850f65030e114873f0185141628285090a1643c2282d0fb0a1a43b2278c7510869135e26b905b1f4e143482744d789ae142c2838fa489af1efc7d4448f8f921e5c301415b8a7e056c2514223844602520e2c1c5033911fe2f885ed08fb0bf4223c5490db5110629f84ed0ac2050a210c2cd2069102e7e480e980163b3a072c0e501d213e42b7814286af003c8114355800e375a173c3eb06bd0b9684081ed20450b1e240848e858307b4837429f8eea1e3c3fb4137821219040048137040200b46e4429b805a3e4a135c203213903ce01580f2827b0d0409e42038b9a1be20f4c0090ae906fe01686f081eb00b426b40c181220072033c1e9096604dc06083850cb200342bd857123521ec43da87b708fe11f432b85050a121ff439291cb22aa0024335826b00ce042422e800301ea008c173862d1ce503d6708862d1c25030607a8203026e07a40608145213619dc3ef91a50d7a1fc48594145801237ba07ac13703d212cc00680f5070a19648d481450f6e14243c791cb037e19aa101c13703d2080c1c291a90a12003c7ec4203826e07a425980c1001e402c33b87dd2266449c80b413783d212cc0848203070a1964006857b0ae246a43d887b50f6e11fc23e86570a0a1ff439291cb22aa0024335826b2552019c3208da080cf1d2c259815300ce031414d840b026e492c2d787050ff1080e06081090012003400180271b75019e25981530882019c0628203026e4ad422385ae8423000c0138dd681eb03d40f4c29f0a0208440f4800f01823f647ee86b91fce18bc7f186d10c6a3f92108c109053e000c0078009004e372c5ec8210853f1d7414f829902da003416086d31de10b062b9829f05430424320429f853e00246f582dd1be50a7e0048dd703d20424001802b001209bc11281f91b4637cc0f69241059a37e407d80b90a6215e431a82928533003c3964255801a36b2116c19f0f06066a0f4c1e904aa0ca411681c3006a1a2a12ad025001e07a47eb822d02da1a2a116c00d0db907a600481e90403042400141e9804e37a20dfc26f1dad05b6137878481d7115c62a40c1837e003c004816d018212cc07781c70caa099c07586771fb103ae3ee91fd0196031c07580191b9602440a98e3a837f04240b68009001e03bc00180271b9505b606085a501eb0034767800d001e12cc13781450eea1e3c0d481a7045a08a410082c1053e06fc3bf8779255a47ec12a857f0ae21f741c180f4818302e422e80c102da07a4007816d01de3f5a0f4c5db16fe0e7c0e385670b8a13c426a416d818205b413b862f04e612d40f4829884ef003477b416d818216940b68481001e003477b84b504e61a9423182c705821f743f291fd225220d43c880c70fe608a41508ecf0ce219bc5ad81a70dfe08043d2827682db0304849800f02da432c81884b51fc60b9441b90a082db003411280b905263d0c7f18edf04e60424210835706aa176c1cf8e4315e1030631a80c1001e05b42808fe682db1f440b640c182da003c2be862d018115f60b68009001e191c31187dd0fca47f489487910fa215f47e88de30fd641822bec26f0fe608b411482c7058208fc12085a5034e06a40da8201033a06fc65687a4818300347a280090a12))) (q (q (ReplayFast.packedGroup 6 0x5620f2c397038907662e983bc829b01640a681fa82cb00a462d4125831206340fe816480bf06340c481fd00bd03fe2e482be81fb06340c583a9003503862e6884c80c3105c019c5d110a100a607f806100b2067c12f81250066061c0c580e1045e0d2c0148cb50d8a03f46884061824a00cc03081870316026411c80e082fb079467c4061824a00cc0c38189067a0cdc168806104fd01760c6818700b904960be812501324a3411d417d824a16340c381890b2a05f429285230dce009413e417d8c7e04920a6c02305c104960148cd280c30cf419b8060805300a404d818b030e0384071822506860cdc264828f069603fe0a6800b193502ce5f8800b17ed029e61b800b1945022e1f4835e80cb1c44032402999d6022c1128029012e01fe31a81d88053022c0c3818b01c20a2c13380e3094e00a405980a700fe308a07ec187031603840718267094e01fa014c02919fd022e11280a706ca088c04b833d066e05f411280a706ca062c0c3859b0b1a1344073826701fe00a427f834b19d6022c3f28791045214ac64d408b88ce11942588d97090a3132014c0a706ca03f404b822301fa1a140538125197e062c0c3809701c6129c0708267031a0d1c19b8d6903ee022c604802900f104960c3818b012e038407184a704ce1a14092802d00fe33141718cba81fb089407e40ff8b3616341a18187066e062c268828f01cd029e11280ff012e03f405342238b3616340c3818b09a2038a0e2c22319b105361a1833d068e0cdc8f44125830e06240928a09024d03fe11280a70c5e053207ec62f03b1029e14382250b36165425180a7186603f460d80ff038a0d2c36241c5831a062c08481c481ff3124112833d0686098c0c6818b183e092407f84810389078e1ca836081fb3124112833d0686098c0c681870316025c36280e101c6078c13384a701fa307c00781c583ae30ba07ecc4d030e062407e846709fe049c016816580b2067a07ec7dd106a1f2c0e28c3e814f029c07e824b24fe00145f540fd812e0a1c0c68187031603f46a480e101c6099c25382290f1e463c231848303ae34c207ec0970167061c0c580e102ca038a053c225067a0d0c13185950b36128c14381890316029c647824b090a254405288f6814f16542cd84a3050e08940c3833d066e062c144824b1a920aa405380b311ca03f416888fc8553092c2ca859b094606240c582a901562342154c5950b36128c24182511a610a26112833d0686098c2ca859b094606340c580ff0906121469881d71a9103fe0c3818912a226c407f80fd23210a1e69e8287031606340eb414d83b2061c0c4833d066e0534169802d024907662c681d880ff06340c5807f00310a1e61d800d1a49078e0c3818b0f82133c071405983c60d2c02c42858002061c0c587690a5a357c630828501c101fe0c6818b036a1924164405980b20a1c03f4265851234e41328d448513104420d8d56850f0d1c19b81f70b1a167c21781890316339467c8cdf185210440f28945014a23ca03fc18d030e16342cf842f068e0cdc0fb807f17fd09fe04b812684bf026c13f405980b206340c58c45001a075c696405d94d2228c02e89a4829b163419e8595066e0b4c291803280bf163419e8595066e097a02cc14d00b2017c0148bfe829b053419b858d067a1654168879d0065053631f814c84fb30a40028bd8829b053413e8029066e0cf42c685950a4a00cc31e82d684fb01645ff414d80b2017e1a3833703ee06340c3807917fd016613e863d029a16342cf805908661c0419b858d0b3e0164219834703ee1654291805f19ca33ac2838d0a84fb16342cf805908660aa431a814d8b1a167c02c843303c6166c1a1833d068e0a1c13e862905120aa4317863b09aa0dd42dd814c8553163419e8595066e0b4c019852308e60df2144c59b0b1a18fc26a837c850f16342cf805908660d1c19b81f7030e062c26d827f01c21b1413380e3094e0a1c144805f05520b3c156917d197632fc2838ccc855b1dcc41c8d050a9e342a154cce519d6142463f42898b1a165429282cf0a450a1e2c68595006618f4291427f8b1a0cf42ca83370132025c12f427d866e163437d81e50b3e0164219834703ee0d0c0c3818b052a09fc47989a9101a29a20f2c343067a0d1c19b827c83c70cf41a381e303ca064213fc343066e0a540c68187082e181c6af85b514e909f60f68cb0832306340c48051004a06440c681890002014202fc18d030e017c2ad4265881e105c6014191832216342ca81c10c7614940a341918b1a1654294819083cb088c1a3833d03ca078c1fe8c9f001630ba12fc2d107d9095e20d8370847716342ca863d0c7e149a111c343067a0d1c19b84ae832300cc2cd858d030e0cf42cf833703220b4a0a3c59b0b1a061c19e859f066e00cc0a382d08383166c2c68187067a167c2ca83370c7a18fc2918033032308ec0a382d682fb0b440194179a31e452434941718a8e128a0a4c1c104ae067208cc56709a9037e0e4858b0041036620d860e81a713e415440c386c60eba043c33306620994319825e8093152c16d404588b6088a021c1c9033501060c2817f008a33a40618c59008211ec06c8049010e034c613848319ae0d841b1837f00261d3c44a854d0006117c021889702320522024c04519d2030c62c804108f603640c1818102fa) (ReplayFast.packedGroup 6 0x129c1698cd7030606040c2836106be309c16d804d032e06740148367110e00444664029808201342a38183030206140bf806d10e6220444480cd089200a2036c041009a060c0c080110096115407388cf00da1142170c1830302061444180111191065e0cb801d0096158216dc4a7008205ac66e84b318b2309c23d84b11a06060c0c0819b033e06d411f80b70e6e1cd417087230fb60d9c16d8c7d071618d468442db830a05fc423806317f9041e657837f05a6335c1d183a9074e0b6c3a98c2702d633742598c59030205fc0028bd724fe31f408384ff0a12338c01383eb07910b860b58cdd0e6e44cc89482e106d90b6e613816b19ba1ed439c836d05b61dc4170c561034a07ac204915317fa138467b42db984e33bc1698cd7030606040c2817f036a06e464c819d033608fc05b800508f6117c5eb836307f6012c026814311021594446416b85a6335c1cb82d302d6335a16cc18102fe142417d883685af174c20881c085a7003461340ff883603fa168c7bd0bc6211a167c5551bcd0b262e887a304290b1e208860106c5071e3dc914917a900fe0e3803e842b17441e041db80561daa067cb7f17020bac2ed84ed0a8e159c0ed814280d301a481682151de101a623890a9021241fc03482c92166033c25384b316ae423a067c0cf218201a4163826f059d0b1e23890a908f60b1c85f84630fca1e4406790c10c7241b45648ef0819f11c4854806908f609d425a80cf08c61f743f088350ce2459430290bc85930b1c85f8471215201a423d82c9218209d436742c985920b3e31c906c85930b1c85f84712152042483f806904de3bc454484a70d022d7c84742c7858e42a424c8ef1001a41fa163c06908f63bc41638fb7013a41b4164908f0b261f743f291290f220b3c81682158a020852167c00b0fee3f7a164c109057e41fa163c45d00d202e407d8686857f0e5c0b542bb86b60ce2034c47b1ede026c854851500d2427428484650fbe469415d908f04060eec20790bc80d33dbc04d90a9021241fc7788001057e094c0958068857f18bc7b7809b2152042483f809920da025c778851508f6430c1c58161059a142c3ef823f048e1d4c7ef9197033a067c6f8804980920b9c00a81fc85773dbc04d90a9021241fc04c906d1de2145423d82bb057e18bc861838b059a142c3ef8753232e05046f842bf85763dbc04d90a9021241fc0008253025605aa15dcf6f013642a428a847b213a1424232918f0dee42f2156c24b0eb6317a0b5c37906f602340b5421580163f7a065c18b06b614641e4406985ce00146f8403f835e0ea45c08b1b0196007422a800300d200fc10a42a987fa2c6a097c56f0a65049e097812705e611b214ac53710d2158c1f8808b011a0d8c27a921702850a3e344848c82f7049c0bd812c8513104425c42858e5e19420a7c557050903e6199833101f2053c93f922e842b085404a42878ac610ca110c2210b7610fa0bdc31702f50a1633486ee83ab3f5c84781d51bd109fe846908f0c26424213ec1ed1cbd09ae146871702ca022a132c3eb0271097e13a84bb018d065638684c70852109c23c8253032908ee7f2800b1ded08e60058ef4845f003c77342298a260f22111d063210e0b347d6420f858e41ec2428ee683f7140c84141f79e1609247a241f58b9e1cca0f7c78b0fba2b6a0f2c5cf082e123c1dd41dd8c260f7c8e641db8892075e1d0835e83a34a140e780d116e207161cf801c8383141c8a540e594360aec2e690a4805300a40724195805213c20c8c0290859063601481da831700a438e4141805205020c4c02903b9061e014845882d700a40b5413b805204ea09cc029027100ee014803a82fb00a40f74165805206520a1c0290285044e0148112829b0e441f0835e828f00a4015837708820f2a07ec029084e050c2a480fc824b0fa41b140fd8bda17cc069c21d087d033e1078b5a819719545f480cf01a502ce0cd835f0bd2170a053c02b026502962e88ae880ff0e5c174405f8ce609aa02ec40f126901662378362805307140b280290b1a0d0c0c681890b2a0cdc0c5827d03fa06441e68059014e01741338291014a075c00d835b01fa0004012802300be01fc059814702a6484427f84a704ca0ed48f380ca81fb09f40e28189031a07f40c883fd00b2150202ec05d04fa07140c4818d03fa05340d940a784fa07140c4818d03fa0702052c059038a06240c6827d03fa029a02fc0590645017602c81c5068606341a3818b003203f40e8405984fa07140c4818d03fa06441fe83cd03160164170802300ba301416c81d70036300c1bf8ed1081e303a02ec05d06960d0c19e8347066e32c202ec1c500be09f40c6818903fa0164170920b004605942c681870b3e0d1c19b818b034207d402e843302fa049413289a911e625140a980a5183504960e284c516bd01761a3833704fa07140c4818d03fa01641708023034207d40cd81b503220ff41e68165005216341a1859f052a10cc0be81a500ba1dd413a91491abe363c20b81fa80bf07140c4818d04fa07f402c920b05c2017c09285950b360964251836103ca0dfc0c883fd079a07dc66f836d0f6a1edc8d287e103f630dc6a782851ab507ee10183b683ef07140c4818d04fa07f402c920b05c2008c02f81250b2a166c12c84a306c207940b28265180630246028c0f0966)) (q (ReplayFast.packedGroup 6 0x5e2281c69d02e113f600784ee837b06f4591820489ef06d433241198dd22c3408c8ba6898b13147c944f196fe129c218419183220dea270c3a722aa2d3a073d18f01cd07461fe8b04835706ac36183cd190507163dd808100d72d3460a4045839e176c0e88bf3038a01ac02244df893209420c8c19106f103fe0f680fe89b7105c0a544d583da1ad21d3c5cd22c90e8e1d383a2803713e427a801a88f3131c04d8478817702ec00d44d1801e0b920c8c4bf0321133e16684c980163be2262c00b1d3d12de3b18f92895309bc25444af8ada1bd2254d1bb034d128e1238e9e893f0b3471a4167a0da059c7db448f8212047402a90e2891b3bb422bc00b1fb50a1e219828705650f661ec80af06ed108e22b808a87db0b341154039a3061c5c01c85f085fb108c1f642f184a644da01cc2fd0071050e1788142885f01e42b7842e88e7022c3124471813646da237c02704d50e4e2c2858709450e3e24a838e85e312541c9835c8287053417884270285065e370819688db31cc17ac2f503cd0ace23c863105650bbe0cf846905dd049e1f5802d013e049a10ec21d0b8d035626184bf01aa11b41c8835e88db130c25f80d500a60d8a178c14d066e0f0a10cc21905e1051e1fa835e81e70534079814704a10cf61ca833c81ab0f9c06a44678c422d42020c02b0081050e5db814287470e8c0a143f387e6075a152c2a5083617e222dc00f0e41116685886c321590cde28b833688a700146ee42e39b4e001c73f41e985c607a46d742ed9b5e00346f340c580560fa40c5871706c6485c06284a2851f0a3c1768a5a82e30d840b8835e85b70b6c87341dd8dc20772228c5d30eed11260058db48887143448844418ba637aa21dc4b1121910b625386b68247104409143fb896209321acc5cd06b1012e0258bf480770ad401d42a78d120a9a1fbc0051b950f261e48ebc84a700048cd82e70b5a094c27a83ed8856050a1f0c00d1d950f7e0f780c6879f04247ea43c9800a37421e0c00b1df90ef6005843a8777002c77643b7801617521dac00b1e6507762e481dc844f1a2425a8273044e2e0a088c2cd02210ece0028dda875f142437e43a18f2e18321cdd06301323d9a1bac00b1e290bee13782fa86e70f34119435b80163c3a1a5c00b1e2d0d1e0058ee68687171431385be867b190c2df42e585ca393219bc51102850cce317810086471c2c83d431b80e631ea18bcdc91bca0b346fc419581360652065c027019506662e881988593105c16441bd8ba606f20a3c429028d0c2e2e984b685f30be40cf414f8616053a008c01119d10c3610483fd03c200d411085f085f3066c1b1835f05f208842fa406386be018c254869b0b12190a17dc273208d0bce0848f1285c7002c3574187830e006a170c00b1c390b6e7c68fc72202019c88c4187828613cc0c342d9890605a20c3c095043e061a169cf8704e23dea15ec3a307e60d7a140cfd3041f002c772420d9eaa07ee0058e8483c7087431441c1874e0d8427c801a8333103c50b9126832f0e6c635418b87d2487c0454185882e2f3c10a418387ae1782010cb1b17020ea49428c35039e012c01082b518ad0606013820d000505fe26f8b7d1f9505de02a800282d7146c08b40b3839e0ea40594119872a16fc27b81e281a71b5c1af86c101a617b203ec07b02ee01f208ac6ff2459041e37f8c0c820b13f415e86a28203083c0fd90ac81f3103c3dc91490b660f3437240d587c2050a065c5ad05ce466c22580ca819307b40ab40c5814e00ac0c58423051902de2e48c8a80a7130c24b814280a301442a2805280db07841fb86c080c70d8425484530315015e152841b1161011e2e68615079e177a020c423078d00de1bd811906f1005600a8013806e004c5af8cdc806f0b4c66b801319ba004467484c718b2131468184a7030605fc1cb80cf19de00dc13a80c90e8a20ec3e58bb919f900de0088ce9006e027c65792650a0206645eb4037802633740088ce9098e316463e84a7030606040bf80c50e821d4c082863f19a20b3431d8d088027004c00ac2d319ad004e08a801306c20d8c8cd837f079a0ff46718cf30b9a3b442078cf6802700446748183030206140bf847b0932309c67e800517ae041c05b87370e46004c050913717fa01b40314013802233a424b8495184e00145eb800b1932126467e8107008e11ec0c18181016e1cec07c803700820ea400a801319de040401a88c711b218ac2d488d6806f03e40088ce9093233f424b8495184e00145eb800b1932041c0238183030206140bf81fd110221cc6718037056a106417a8c57002e015c06a8209110e0f344458cf306ce12e207cc01119d2126467e8497092a309c0028bd700163264083804705ee12249174047830606140ce819f08860b840c4804701f221da083c01119d2092c31f8cd0808308241738cf306e6338a008c18300823164008817f02d6337406291fd0fba472c3db82d319ae039e186837f1692164a020c16b19ba00441698cd70082025c5828c2718fa0b6467183eb0ac101060018011008231f416c80e719c50106008816b19ba04849468bfd0082338a073c02702290106208804080db106c67b4041830a05fc03191e106e100a62e981c0802300440b58cdd0962340c2598c590772309c00581c3193100461408107195e05ac66e84b318b2) (q (ReplayFast.packedGroup 6 0x3de138823522ae296c1538811048a090418285570376041a056c0ad025201bc7ec40ad81ee02b402a8373057e02b6094848d015a08a475e841f09fa3b1a114c129091a02b4130810904523fcc27e8ffc84c309843fa852d07b50986284845b04c23f84019840f0f921f3489987e106da2d3423242618b4a0f2480390050ba2151406b9008815b123408480f7025202b475e8ebb1d8e12cc29340ad84de02ac25983de815702b494b846301560982179c42516f103de2178129063e0f742f5810901ee0bca18fc42f076e0c7a25cc2bf1fa90c7e05c842f02523fbc8ef809d000a003426290131baa3fdc128839704120c7c808855d1c7d10be094864b091a0f7c0848129096610bc262809d1fd212e4207815982b211ec19044b9898a02740948ff0885f04a428484b303323f821efc1291fad0ede08482bf06e704a47ea43258f6e44cc8e583de81ef0c9404c80f71fe10c967ae80f78ba203da179cfe901323d5a094c63b02520eea144c023227104a625c82f306e604a413782890372002c297881085132a34137828885e70c9417983b6811b023421742f385e612e42c4837285e70dcc19283b70016144417982bf1e3d144628481090ba21444773457d93b6093225cc373064a12e4270c00b0cfd12e6005850902123b9c2978510877b1424288432b81220caa144c5d10edd04a6144822f0016001c0078129077a0dcc19284b909c242aa25cc00b000e36bc20784b8851308bc005800702520dcc19282890afa131404b85951b5d15f600584fd1de504a619282890252131404b822f019e001c00585951b690c7e08d832e82530c94144831f013608bc0678129000e002c2c98db4863f0c941b983bd063e163418f908b00aa41ea18fc31f021215f42cdc5d1210115f61899076877b166c1928289077a026c2ce857c877b166c1de8a1e8b3b04a4003800b0b2636c22cdc289064a0ef42f380b9014215f4003800b1b7216560488b810752006c197459387520cba2c6c0cf17d915f619284fb077b0dcc192857d077a0edc2c4c4b30b110ef62be8373064a0ef4284800b13b61e1a2bec57d064a162e08483468b1314240cc824c880f002c3d540eb8c2e03ac2034585801a3b922c0d1371bfd15fe89b8dec8a4344dc6dc44a98ba2173488643258512001c00582a9a26e36ba031c3a900c50a26170806f0512002c1ce8eef037203d607a8ef2851315d40378061098a148404f800f00160c94786865f019e2c6c1548f19079a0a247974325813a025c007800b0afe3b9c067839d1dd21044741826f09660c9425487b703261e022bfcefb1dfe033c58d82a90daa0f341448f048acb003c2b244b980162c6c15483cd09723bc22bec00b019e3ba229ad155130d148603084c50016001c9328dae89fb14244ed44e188ba3c4c6df874717020aa413784991e76138479f4033881e00ca158c5d10561018631d806089cb033c117445b8b9a144218fc0cf0c6a0c7a030c2e1091a01841b9439d80163baa1b9c00b00de3baa18fc509000e2c6c5c083cd08f608cc23285cd063e382c154910e863f1f943c887dd2252321c0c98c5e86270e7c54e42f180163ba2164c00f21010186030824d80163bca0dfd0911be6175c84040618a1201840f684170ba21f248a482c90f2e1672049c093086503de17580f704a104de007907881ef11ec1b940f58ba21392037c63b0afa3f6c07a825300de06fc1f58fd501ea0bc407b8137062503de07a806f02aa2aca07ac25300de03dc0df83eb01ea1024013815524fe003c7b39063096609bc254857f049903de129806f037e0fac07a80f70852161c83b40f784a601bc1788155037e0fac290800f1c9a418c07b8475230d0bc6129927f00df094c037831f073a116c1788f9688b7094c2c3839d84a605940378b41063f094c18f82f104a6059418fc06f09f9094e2ba853c8453042434b418d80163a0a0aac02d24b503de7b386bf210101be22e80fb063e094c29a806f044a1174051913680df15f422e831f04a614d40c6839d0b1e089401580fb0006042419c806f045203dc7fc83f106fe11147fd81b502aa3ff21cec31f05e214d20bec39d02f90eb636c812a863f0c7c0b28534863f15f47ea82a10afa0eb42d042538afa16141298fef063e161c1788fe8863f15f42c08253863e16142be8535031a165c89b82531fa90c7e2c2857d0b12116c18f913688b7116c2c4c109255216122c3c109226d161629a857d0c7a3fbc0b282a11fd1160e23d8b808b0316dc6e645358afa14f21d6c57d0a6908a689b83ad014506360138229078e0f2c28c818c8453009c21582fd031a08a22bfc7910fc50bc62d6808d05e10e8e1f585d90a32009c11483a28afb15d411785ad011a0bc42ba8165045f002c117406b8f72463c03540c988360322035c06b087115d6003858281e7076c28c84290b3203cc09d837680830fac020825287470e8c173416587d616b42ec816506bd112600384488adf0e8c1af456d87d22c6a27dc00f09f515960038e068ac3001c6f6455b801e16020f2c1ed03c915562e88ac68a9b04247d6454786be074c1e685e08a8b0ff40694541813644da296c40f0ba22172294c0370ace165c219438d89660e32293c40f0c3a11ec0ac45259732168a28dc4170051144628891888a27141c102851188f6453c1b141798a0e) (ReplayFast.packedGroup 6 0x79a0fcc23b206207e4813423b809a00ac214851d079507e613981f78ba207d638d8ece83e70cdc25f860a83cf09cc11a823f2046204409481b5033a3f520d8cfbd219e04d6137929a80fb0afc02686a900fa06c486b807d009a003c09a8ff08363013491e807d1ee201f431d81e6826b070c2a881b1026a07cc14841e7a13e3ee486490c707320e4208cc3f90231077e3e9804c80fb03f403e8501098903f691e804c80fb01f431d80fd032b042c7b58f651eea3ddc16686e1088501f607d804d005610a406a8799098601f4280809103d105d61398bc522ca0b348aa90cd15923be207ec2bf01f904ee1398777046a1e442958eb715923f8a07ec5010c7608ec07e84e3021604ec3b18fe7032e3f6209dc4cf1789041e1398bc5046a1d8c16681068217174416a40fd81f6088c843906303ee41e2078d13703d1013631f804c80cb173c8159033060e40c2026c06501e201340ba8e3501e23964078810b01fa392a085c045089503f603280f1009a026c31d844b0c8205d472f85cf059a455c8b282670eaa4554238822b02a208fc08584ff247e065423c831b077e077c1748331066a067c07e81e6809b18dc09d80f1009a38d209dc0f11c9603c472c80f1027607d416685cf03f238c48ba8e2c83f30b3407d83e1084a39220fac0f10c76397a078c06501aa03c20bec0091c0504f60048dd8821f0ddc28b817c81e318dc09e813b01e218ec032810f02ea3eac03281751f3e3efc7de81f51f7105d628f802d032904f631b817500ca026c320813d02f7003439441758c7603ec042813b01e20a4c7b281f91ebe3dd47b88f7704e207b41668a64827b04ec31d82e50c6e03ec1119063204604768b69084821f01347a540f18c6e03c413b908481e302e409d8065009a18ec22580f1021e047400680091de206046d7410f80ca18ec09d80b9009a03c408780090c823722087c153027a18ec09d80b9009a03c400480b9052601340bd810f02ea0abc159417b8c82019209ec63b00ca02e40268345027603c414986410c36054c004810f810a0c5c5ef89b4809b0194225851f0d8e027c0168533084e18c40bd804d08d2067c17b826281e30b9405c829303f20214087822301e20d145438a650cd229f2087c1f905ca1984087813c889f3bac12590a080cb0afc032857320f1050e88b871b1e5504ee280844a81ab03540a1837b06fa109c09d444b857e081a21fcdeb000a3baa1a0d265068107d613881f4885f091c1f644258b9e127c3e3441f80161a521f0c5cf17890f7e00781ba87b719040f443b3801e0d2a1c8c2cd17890dd630c90788683187c70280071fe90c662198376828f0e440a343059dc60034824415f82be4202032c63f00c9014622780508607174403b42fb812a0d0410f8c570fb1019631d8064845b0ecc769420d86ea003c1f04207853206ee1a38fd4827b43647e090d7206e09d42bc40dda30e0372087cfad05f6054c4d240658c6e0192068c34b20010196032807f037502a60068e9f1dee02a477c4083902219b411a406580ca38bc0328083072e09441758495079a081c05d845500a62b9c1bb4083810601942808c2d040e0344244813d1cca39847338e3704ea14343e18811021e398a09ec20701a21224137816d027a39b471c84a11cd504f60068e171c56128471240d180ee36940048e6081070afc04140a98ba61d9a041c06501520c0c032c0651eca0194106813d0a023d7c068830d060a020c7ba40d1891200c41168f911f063d342e9850d22ca1f0c8aa80d0845b1aec7bb87671e9504f6106806507be154a041c7770e2a0f6a032c20d027a08b4280841f00ca0c6483a4065872e094417582c1092a0fd405d80530106012c1bb819b081206d40324319a0e6122418c8fc10a1a079486b4319891209d42e9845110223eac3ac81b50a1a0c6401a87c302cd107e244903f1f42143420f422d827a083411683df89be0e5c12882eb092a02ec22a80950096072463b422d8bfa16ac6fd413d841a04f411683b102da1092116c3df04de08b403b83b7001237e2116c39704a20bac24a80bb009608b2212c0e500ed0f7e2e98076827b0afc106813d07be140482443df801a1404771413d841a04f42809047001a3b8209ec27307ba04f424485011f3d04f609e82e3204504f60e1813d0aa232440d842e380120952106c3df041a3d4c0058e9900163a5c00582e309121314166850d129a3a4a1efc3df07cf0afc1f3441f8dfa40f21f3c4ad15810f7e15f83df067a0f9c800800d1d990f9e2bb8489098a054c166850d07ba1c4c139841720390f7e007800b1e2e003c2e9855b091213140a982cd0a1a0f743898273082e440a1eec153059a0f721bac3751ffd0f7628684e883770ec404d81ba87b703747b8427b833a09ec0cf43c9882e1caa1dbc5d3210d0e662e885d321910cf62e885d3203d0c7e38187770ba639ea182c5cd0ba63e2a147c3cd0ab106ce0d981af04ce06d414740d1831e1fb46fb823f045612241668fbc808b03440228002820f089408342a78732119a143c3e908fd00e61f48038832b065491f4261831e13ea029c49500a5091621f8472824f147c093424187d217ca114c3e706c504a60c7812881fb112c07e411982320cf45c783410d4107de2e981978a1a065a0ddc4c706fa1c3c1434107848e07da052c3d30149))))) (q (q (q (ReplayFast.packedGroup 6 0x197483f40a5802e3eb2027c0a501c603c4004801300aa499412a40378ace00dc2cb804e81e3005c0528c3081c7408c052c017014a1404262801300aa49942808610814b14040dd407fa4ca07a2027c4f30b1e061a00bc2bf009e005c83c404f801a005c775404d9fbe04a48614017857e013400b807f009e042489b817d014a042489b8ca8809f013400980e300fe005c07d80f1091e013c0048dfe809f000404881e10bba1e3402783ff246103c6009804d00fe005c004858081c701fc02684e280ff418c026c04d002e004c03f8055226e038c2e880091be5038e0098055226e14248c4914509060f4c6d7407f809a19f4840404d802e01fc0098055002600242bf4017802e013407186f30f35038e00b906280cf17442e690e480a7140481b404d802e004c86a801309b1005e02980170c6a00be1cc8c06802f03ec00b80670026013402a8003005e014c022879b0ba208fc28480f1218e431407190b481e317442e9862f0d95038e2408460815300146f1404d80a6013472640758f222002033c0530406301a029c01700fe019c054801300aa000c07d80750c6a00bc11f80531cf2044418f405380260fbc07d80e30b464594393914922aa014c11581ed0309038e82b84d70df902a60098067002e01fc02a800301f6038c017823f0152391473b82b11ce902a611f80130ef6004c2d19165046a1c9c8a49155015208ac10a8103079240a2017c5dd005d038e03a807e81531ebc82b407580ea004c7294075802642a426d90aa80cf140400b4053802642aa00bc05300ea1f4402980170ef9016e35582d31ec1014e00980170a0a014c071806100ce400471e8fcb0ba60b3402d8f5701523ffc12787a108123aec3c8830b016a08aa054c1e51ff9019e0308c070ba60d2a030c013052d016e13783dc80a7005c009850500a60edc603405381f6004c87d8e6921aa174c166805300b63dfc0a98713082e43d2029c01321f643e487a84170ebd005e31a8016809b0ebc840401780ce01345bf85db094e1334204801706260d342e885db16fe10cc05484372032018482e4017809a176c0338b7f099a004c0298ff7002610cc054801680a7018402685db0812019c5bf84cd094e004c21980a9086e4154029905709b63912054c62f054d013605482990a120134071ce610dfa435a026c013009a14243178c070ba2440488190fd049211842428f128153004c7ed800f00ff004c83d40678026019c5bf85db073e14a2029c053069a3fec030904280e7004c27340678c5e004c039806709ce0b7438c406780e6004c07d80750a12019c33e82db1f1e3d747c484810492118203ac00f00263f6a039c013009a04a403990d50cfa435a039c0730cfa44047c09103044e43f2039c01321ea410487c8e6921e63dfc87b85d1036609cc8e681eb03e1014e82081291fed01367fe8ff7075e38f200bce3f2026136c80840138c7e01cc0268013024201d47d886370c7618c400b807300ea409c83382d5214609c4029917480eb004c263804d0852076c087859880e718fc0268013013601cc89b85fd00e901ce02680130c6e18ec0398121015201d6009807f20c60134009863700e6048403f863b0732088c8ba908480e7004c04d804d226e03c417180178026026c0018013098e0dec1be809b009a01cc03a80e3002e06ba078c01300fe03c407bc501204503c6026801300fe026c07840138c6e18fc00940f3888237e206ac7770e2a09d489d84f714b1021600690d280fb0cf43d340658d86092c3274053859a050a009c01300a641ca009c0531eca014c83780530026019413a863b20ea10b45bf40658026033c0f3805380ca3dd403280530026077c13790c72146174431881f921950196032805304e2004c0ef8f711ed6174431881751ee50196029801303be01f414980fd04e218ec032808501e6427c8528fb10dc20352079c63b073218c402281070989014e009807d01e6014c82380091bc20134151839f065d014e318805281e701f40798f5e80a7013415182f3072a2d5c5b9805306ba04640c840f384e601f431d83090c6207d481840d5859a2bba032c569095e0df2009c0131eca01f48109073026a035483386f304ea01347728811000a06d421e8de48027013491e8065026a03cc06a90c71f72427c00990c907321d9a009d0b500260d3c1b286a70c62431477980f7000a06fc02f40f3826a035403280f30216065409d81b0832b06547a5413b821604ec84d90bb1f6a0b340cb413b821609c411a8bc5102208fc0da81b9033a12da079c065026a0134079812909be04ec7ba90a306063f9209dc04d01e609c409d8f6b1ee617440ba413b82520134079813b21360c0c7ee413b82520134079839702760d8403b847b0ba242841568eea82773f642e8813a80cb01f4817807d1ebe04d403e804d206609cc26f903100ca03cc0fb9026826b04d40f9c58520c5079e03e8ca682eb1c6c7414135826a1e7c7b3413582be013491e863100fa079c0ba90331f7a433c2e7813482eb18c403e81e704e60194131823b03e605d47da8fbb060e3efa0f9c04d085200ac40e83c703b60f8c0f9423b821642941c88fb080cb019481a41e78476079c85190332196174413781f98e363bda0f3c23b03f204a40f382631fb201dc02f816d0c31098e2e880770275079e11d90790ba2) (ReplayFast.packedGroup 6 0x25c36684b303a215d20cbc05f225e168c8d2918f032a06441ce419582a613820b5c13102d60254020857483230a742848b2c82a712cc2d18b0b0f72054a098c131027644dc2b040e1881e0382098c131030a4aa4511923b098a064400391371bf9064628489db20dd061601c8fea826304c40bc9137089104c60178039026248ec31a84c50a1206140c389db218e42d4862824908c2121477941878c5e00ba0c2c509007e276c1644131805e18d401c92a9214604dc017803f0c5e426c8508689049206140988438830b1214775417b8482078c8c141798036401a0bac01b202500be017848c827b14d4217402f805e042409e817502f605e42628133180e41e20bec01b1ff905ee09e802f013a005c0bcc6a9027905d615f813c82d704240dd41599dd6002c04a413d827a05642c5802e82b304f4017810900723fca0a6c097031904f60a6813d012a0e74099851282a711ec3b28360829b132404a40ab896602aa09ec095005e162c09e8041005d050e003800b1b8504f62ba8094827700e480141358cf2419a099c39905a9013e196804e82171d5c03d402f805e042c76080070a41042e22b802f82164aa409984c5026a00bc7754135801604ba099c46b02164aa400b412f80363f82085c10b024f0bc47eb410ba552042c91d84c5007210541da800b1e463cc48a1805c821748ec95484c50072042c285857d073904664ed8ef28217429427e90c88177002c0038dc0810f0e848e64065a17a172c86440378a5608d200dc111003618f4085401b9fb60254085803700ca006c7f38e3b1f923e4c28580bb1fb2021c10340bb83ca02ea043c1410a79006e032801b1fce146c71d401b8216027400d8341021602741ed401b82160274032801b1d7e00149328dd28037006c04a406580ca01fc04a8eb71fce3e4c28582bf0f263f5201bc07f012a00dc09381190216027431c80871fce38ec7f28f53082e12d40ec4127806e01fc04a80650233301c262406588d6042a01bcfd9012a019408580950232021c31c83db028200da043c28314da084c15c80870479046604a811900cb0afc0324119a5523f62085c10b0223004c04a410b812a044400b810b1581044615f809481a70fa4069410f80263f5a085cfd500aa0f6a04ac0391fad013e2b18522803700b40a6927d072e05041b0835f0036013c04a8171043e13e43ec41078a1a276a081c3f503ad03ee04f851f0a661b1c3868435025e159c09382b281ab0d8c1af847b06fe07fc24940bd861611ec16340938a120662032cfd502123f6a01cc2071fc200e42968fd880c712cc0ac40399fc202f47e9806500c600e431d80a507d200fc15e838f06be0d8c19b82870786088410b81ae80733adc03280631fb6024c7f2862d1fc618d47f38365090a14c47c9829b051a04cc01c8409084618741908435094e3d4c1458846812712c41f4809280e7466c23d838a80b30fac954805906be2ecc8cd811709ea0bf2032cfdf0b92019475b853d07d601cc7f180cb17360b9c8cd8fe71fb60dfc23d857b1ea649fc3768f9280e70fac01385c90496261c40980d51fb60cfc7f386c300e6194a06ac0d709fe1762032c0bd1fa5018e7e48063017a3f4c037807f0ada0192031cfdf017a3f4c7e48fe100de01fc0328fe71d6e040c7f1810701aa018c07d40d5817a3f4c7e48fe100de01fc0328eb71fce3f7c0818fe3020e3f6c06a80631fc9035613884b101aa153c71d883b107a20d43dc87450e2a07bc1b881a904be10240f587bd1ea5041e24c919b07ed040e1258987046a204c13880fd1fca18dc7ed40659d6e019414a83f680cb01947ed8eb71fba01bc7f38fdf22ca4734409853f1fca03f43168fe281fb121426940659d6e01bc7f3806507d202943638fe314163e4a032ceb71fba01bc7f38fdf22ca204c0328fe30932466c29e406580ca18dc7f240bd9fc202f42e48fdf052a14f207dcfc91d6e3e4c7f28fdb00de12c47f38a070fba44cc0028c151b960dfc17340f1885605aa031c3a91636018c281834281c700b493e40d5883607b445b40bf8836325205ec63f017602f456380be81a30004062826a817f18f480a40bd8176055431f8fdb08763e4a05dc6391fc902961f48b9a8127022c1b1837f08f602fc1b7407f9fce173c7f0407388f6466a030c7e5086100961d882250049005e15f8061002e004c831810920d1005e03090630126018400b8faa80a70afc030807300fe02940848052814b01fc030801700a602949328501027902962808fa0812749942fe407f80e601fc0308109094901fe00b807f098901ce030801320764354280807300c30afc00b80251f62004c030805520f10186932837480b700947ec80250739006e00d80bc809f0e5c24d80bb08aa0bea01bc39700262d7c01b8378804b0afc012804f00260154932817a809f005c2ff8025814a013c07180f1014a03ec02d81e9098249fc01280611ff22dfc1cf85db099602f4197809280c301841ad8b7f0bb6129c20481d90695016e07880d103d2029407d801301e2013c93f80d503423fdc786805b074903568b2915501aa3fe487f8f0f048e317a06ad1650fc22dfc1cf84f1094e441406a8f8481f703c4052804f01a201840f485a3239a44a493f80fb02f24002068c5d301a103ee20e86ac81e30294027837301c70b3c93f8f6702da)) (q (ReplayFast.packedGroup 6 0x4272076cdf51bf20b7c6f840b5a12e0b7c84740b1800a37e2045c0051be9010e08981890085018e77680051bd9010602082bf0439010610e8217014e018c020808b000a02c431d80a5031502c6002821d042e37b405880d3030902c600280b10315022e045863b014a05ea045c08b1df2034c209408b8b96022c778404180c608740a88daf016a03b431d831722b6010205ac21d02a204b46f6863502a236bc0318df90412459407191550fc237241f680b5071502c66fc813907d200b41b18dc9062e11ec285838b02c21f7c05887ce82a3018c10e800502a203b431d8e9f1df2065e16691750c6e3bda0a8c005014e087477681c51dee0aac77681c51dee022c77880771d06038c74f853b0c5a3bd2045ceed01a204e41f4808b005a0d8c5828e9f08f6129c25982cd0a1605843648e83047e0544202819c80c7018c0cc8119800a065a031c0630c76018c053821d023237ac6fc82291b9214344ed8df2845348f461e8da2823300147758ef904523a7c2868118845348f4113cc3d1c39018e053821d044e00146f58ded1be6103c0318c3d1b8a368c09083bd1b91089e7768eeb04433bcc2078063187a38741de820c843f144c77c421d8abe0bb210bc0b3039e4a1461a83a9170211b417a865b043906be05981ae8033073c9428c35083200641a882b505fd03ae0e780eb250906be0e79285075210641a8801c81db00b407640ab84de02aa076c1390c62027c076412d9bd237b40e28df681db03b4016851f035e11b42b882ef0259085613886371cb903f62e5872f01f9084e28386b0841b083474140e784de12cc19280e7053d04e61f48138841b048474f4019833610641a88018841301dc6e24203a0ce01dc7b541ffa0f2103c84041a3882245741a981a283f3190400b41f780ee3d9a0a5c367029507d61bf82a483e30e142e6871f06b2117c3e141ef9bd2002483b41e780ea0fea0f2c07703c7422c84483bd1f5e04847b441df87ae0e1a0edd099038a428a0ebc1d70b9a174c88841d383a601dc7b441d9987a054c71941d7a20e172c88541d3a0ca07467258c3d20cd06fe61e8e52837737cc0f68da283673d943ea906e83633d940a99064835f067c0ce827b043204b20d5d0a5077a3efa0aed093212205564c384d5102606d409fc19d033608fc0e981aa824b008c09f40538762014a091c039200d00be017802881db125c114405580260152012c025005103561c4848709561a3407684ea818704941f48287174a091405e833b088d01a62e98068817f1a2432780b50c99029600980a480b7141c06b402980523f84014801a80a3006c7ae402980b618fc00780c317a6030c18080c30246014406a802920f10146061805b044a014413086410ac90146061815d00b618e402d80c301aa0144005820d1e263c5c20d8155235a13ba028c0c301aa016c0aa800b06ca07a41068f13017e0144899844d2399059684085cf210d030e06a81650776002c02d80c30c72388471385551c51030e02d86390246030a0b2c00b1dda0354003816507d2022c1b1803f00b602f42a486330255059602d863902ca06145638df6834330f484c4089811242aa0bdcef10b963be20a1d0c10b92431a091c63d00b5035622582f0817b460c211817a80d3104405e405b80b600e4170820700b601a4005852f187901a6034839c8053104401483b28187068406184151879030e0d084110246030c1fe820901aa17041bf8fa3223d030e00580c2824706840a18123017506860058007018606840d78e0c83430ff40d041af9c2a383c70985cf158d068685185c12131065e6f585d11be5030e0618195a3d615aa061c5a3187a1ee406140a5857a0292034c3df00b615d4320846f07d60d7c1b1837f001601a41528ef2831737c42e58df880a3009c29b83f110d214640288434830b37cc2e48df081873c8c0c28f2880cf019c83340a58c760294045818b07d205ec06185490db60a1c19d824481a70af4045818b07d205ec06983ad0185064620d8f26830f395c3618e5e830b02fc79341798932466a0bbc3eb0d8d05661d8801680b7016c83283e700b7016c0ac81790002004c0bb84b882b3016c1788001002605dc15f834680b7016c097413780363b1a02dc13700b60bc209bc2f107b605042ba40a79bd2001477440418c6237d2017c02f0c760092017c025005e004c02083c11fd5010602083b1005e04d405384c50b46452483a805d20dd044600982f0805f010401280a7005e18c41cc9165001645542958110814f48f401240418082029c0ac8024814f009495480a708ee14dc0f440a787d2029c1b184970add01060128041026e05660098158826f009431d802500264aa409b820f030904de0098095013e092403287770f22002c088cef907da3a7a020c041004a004c11c80392011019640e8064808318c4012402f822200960208187026e0094017863d03e504de09780410d5204dc0c3c2bf008105ae2548709221104c624e82ba8083010431e802e808305ac510816b026204ec0178635215e010484c877b030e42b412482b7083d01065e980410ac105ae04a813102d60bc4084802f0322420483c840f0ba218d484284031f5a025c19983211ecd06460178197032a18d40c8800b033314bc7754191a25e168c8d2918f0322428c77587690c5e42820cac4c5032a) (q (ReplayFast.packedGroup 6 0x421a03ac5d300d6141c00681ff229500ce011830d01ca00cc85880e7077a3ddc93e8fbe8067008c001830d00ea039c283845b0a2a00cc85e4075a14e42a485591cd225e020c03b840f02ae44cc8d282671eda07ac49a82d11f650186258807500c102c6058801120c902c6006801120c6012c008813500ba02c405a927f017a00cc7d540bd8a2643a205ac011036641d2058c01120d10176318802c8083004402040598cb6171a019c40f00661f243e691330fc20db45a6881680ab072c12d404b8022010402e403b8752073c9428b1b00960072016c011005a00ec02c8ee50082050402a8ee680b302fc01d802d002201040a080592106015602a864080b300b405f80110082060401d814100260404006824b0026033423a907b050a1c6c1878667017900ee016801100b23b94020803b1dda02c41508ee68077016401d863b1df100ee02c80111dca00b40208181082600ec0cb8e9e80b300b400880bf0082060402c83a3016a0404006847520f641dc0b480bd8c6a421205ac63b00b300b400880bf0082060402c80d5005a004405f80b1008101660168011017e01040c0806500b20034841871b04e202f202cc011005a02fc020818102ee01641f5919b05ce2c6c23d837f016a42fc84990c51cb603fc85b40b580ca201c3ff87770f22092c05a822b0ca6059c0c386c3054a432206ac00d019b421c841907f01fa41ea05fc05d002200b400680b120c50176008805c8163009c132403b8026009c91e80fa805b00b4775803b008d00b601d8063002202fc080802d1dce3bd477680171dd202c401a81cf1dde0e147d1815e81630654778850f02960d62016c00d005a00ec2cd402d801a00ec05f8063016201dc7b3907b24fe00b205fc0b10076018c22e8013017e3b9c77480c5006a05b40da8695226e03d470e40c5832a3bc489783d1234a308470e913700ee1a5205fc03b017e00342cd40bf80760314058803b017d03160069082817f1c6c138800d017b18dc84240b1807600440f9403b80c60c34008803b20ce113c77580b12132017c850848502261c6c1388635214502c60588063061a017a058c0110076419c8508eeb0e3609c431b90a2807700440ac8063002200ec18680bf017a017c058908b03a60ef493f8fae8163018c01d830d016202fc05e805f018701dc61e8e531c5e0ef493f8e34817f06541138ee8817b00ec0588063061a02f40b590930e3609c431b9094817b00ec0588063061a017c61e8215010502c6031830d0022419403381d08077018c008830d007647ac7728ee900ee088474185411dd900ee031830d004602c401d805f017a024400181c102e201dc3bb85a306fe1c543dc836d0812103c8a9807b1ee207ac06681a5036a111205ec063061a017c0f2403b8c7600ea058c03b00c60c34008863b20d2019c0d883bd02423eaa01dc0b1017a018c18680e500461ddc2d180770e2a1ee40f18091038205c41bf836d0812454c03d81eb063a06940da819d033600ec22240bd80c61504031830d01ca45943bb807722aa1c5462086371ee902c6031830d002241c48369075074e1f841099069176648f47d5828f0671022e00690ea80d300849428b1b01364a2a031c01100823b9402ec0051bc9016e0e7832b0031004631e8010808f003483c402da1063b9c1888fac802318cc02e8011005a009c023818100ca18fc08091890402421c28580630c81011e0088047005b18fc008805b043a030c016405b80b60872031c09d0a99016e032805d0022089402d82bf212e3ba4847815d017e393c28586eb2551016e02d808b0162019402d85a3231e01740a98225090a0e2c33a806280b7019402e80111dea3be47788ef302aa054c70e805b1d05018e031823f000a03b2031c365033a04b431c81b5047a099c03486e280bb004403181810022018c31f90ab216242a4191863f215a466c1f582e702aa04ac729854b024900b609c802d00b9029e006907680d7003483d406980d201ac0534069800a37da031c63f00c5011e15f804680bb0fa405e836308fa0be2024c0492335016e0159138808f18fc8cd82e7072604ac2c892170a96045c94181fc805b00b41f483f3018a0d8c1c9815b0bed004602385730c66004431f810100b601741028ef880bb0034023405b8c7e1c2c023c011210e18cc31f907b0202081483c40118c66004431f80472112017421f80478c7e01a402d839705d609440b883cd08f60e642cb81c109f213b4119804701be0f6423581611d3d016e03480110fae016a05fc0d72125016e774909700b6424a034c0110c7e0afc845405d828e011e1cb825102e20e4c08d84ed06310046319801101e60c3407280471dd6428424281690c72428a023c01101e60c34072822504420174144927f008e06aa02ec22102a2141c1c680d71ee5011e283806901ae396a008c63301e60c3431f90a9213242c4776801101ca00c411290ad08b2068424883a71ca6452489791cd1026214c144880f1eda15fc010820b214e14342ac893500ba035405f80470a721acc1ea840d059604520a8c3bd02a6076411b913681e718cc21f863f02a2018c0798e9f04f20ef2079c161000a03ca0b0c0051bea0c446e44151813a48ec0b0818502a23be20c2c0051bf201a46d14161882a06fa0a8c2d71c3904b60cf82190339044e85090a505be) (ReplayFast.packedGroup 6 0x175477c87ab0a16040c77582e702820dfc8d48ee882070104094800b1df206f4027410181de00ba07fc0111fa5035625980d481fb03d481340f9802640e404280f9207903ee008828081c70024108406b8c6240c431d863f206a408405f879100d6038c7cf404781ea3902015c02b008d036601580d881eb00ac61e40f380561492043c02b010d03c6015878881db00ac1de40eb80562022073c02b0bf5039601581c681bf00ac3e340dd805608d206bc02b22c103560158b0a81a700ac8b240cd805644ba065c02b22b503260158608818b00ac0a940c380561ea2060c02b22c502fe01587768107020c5c440bd8056202a01bc02b006d02d60158810816300ac8e740a7805646e2052c02b0345024601587fa811f00ac1b48cb2811b00ac8e6408b80562b1a044c02b100d021601585a2810700ac8c2408188f6092c16f407d8056387c71180471c4101e6194907680eb0424006869480df40a4032c1092045017e0778024808b0044037402b80560114008806f02523f640158045002204a48f64045808a00ac0088078808b00ac022805f04f101160158045002201941e2800b02f50196008829504a5017e008800b00f901167738011091500ae03a8065008a00ac2808028805701d402f80450056020431d80250386052495491390832066c0ce82310656488c0d64081808a01fe280802e80eb011403a80250c76017c0228075004a01840b28079801e01fa03ac5010089017e022807500be140401280a1005244dc2e8807880f70014779405f80be174401781c3006a01e608c8ef280eb017c03a804480ef14040124075826618f401781c3006a10fa036c0a91dc501ae1f6824b1d9d019e3ae902280c30fa458d80a4808b40bc18485d10b92409c816875d2046023c31d83e91636034a013c01104a601140308c3d00621174020800b1c3a0aa4013826f0d290116008848d00c601040308044803705f400d80cf202d018e00881291fc2004400d406180c217440088129044a0ec400b812280c3174400885d31e82174c2e8800b203d017616182430455016e0028dd680b3375c02ac0051d9d013e0088206808b002c10f40438022094a020c011025d00ce007802d802200e2013d1cd102244cc89481b5035203040f5837f0219008e04a801180660114016802300c6009c0c0801100820f94021804f0112079c193404f8c5a050a021c0230082018c0c0863b00c901060218c4300aa09dc021802300c60104019805501b60182021c011005a008c031804100660604772906520d20164831848302d203ac8394041809e0174621804f005a008c031803300860174020805a80bb00448328e4b20de0b0420d805520e616f431d9074809f0174621804f00ba015401180630066036c0308587215d01860118063004e41ec83b81e721090176008802300c6013c0198ee520ca41a402a80db20e60b64831405b80ee3dd202cc0630046036c019404f8046018c0168033039a06042a0805a80870604075403380663bbc036802d0046018c008803320d601540bc806b02824232019c02d0c5e00cc011804300c500ce3bb8791239a44a40278c410066015413b404f80221614019c02300c606040198043074611d2021c18100c900ce019802300aa018c02780430282421484080dd1c99010e016802300c6010c027c02d0046018c019805901960b9c027837f1886015401180630302430484a90c701fe397202cc05518864212027c033188600cc011806300aa013c77b9085212a433c857919b22ca039c23d91370fc20e2c36f404f804600b403181790a8207da019c02300c60604008906320da0b9c019814106fe41bc72582a520c9010e21480910086454c18e811e8067018c01180330059012e0848ee68083026c320403387d6466c173849d0ade03c4098402380463bac0088017006601040f09285004600b4020803300c20c340998ee71de63ba420785fb1ddd011e1c285fb1f461044713403380463bac0118ef1005a011c01980230cf61e4461a80eb047e317c77b40478022005c023802300963c4479a8f1d070a3e8c79d404b8046011c0258ee71dd207c4777404b8046011c02080331dce0314774404780463bc40088017008200cc02e80231dd2008c77685cd00460ef403b820d0185010602080338046004477240238022005c025802300660c3402340238066013c045804b005a0164011404f809e019c03a80332132428c0ed8081090641e203ac05f00ce310c0258033009e008c034807480cf00cc027801100ce438403c90df158e05a424190d280f300440198023010a01a40254075801a43ba02ac62d0059013e01680eb004700cc02380332112012c02f8033005a004484d909f213a184c0648e51239a080c0118091009e010c3cb817303d6042a021c05503120974021406d801a41f2019c0330c5e00b2035d0b9038a429a030c6d7006a078403685ef039218a202cc103250a073c61a8b810752315402c404f8122008c04691528067013c019804b061a075c02e90970a26422a027c0a7006702c4019805d010601ac0068061005a18b48424033806602c4025805d061a03940614033805a012c02a8023012218c40199285039e07840c4832b018205cc03c83a9075601ec18a832d009e10040b78338806700b40258631016200cc03a8083801a)))) (q (q (ReplayFast.packedGroup 6 0x63c0178357005b18ec016804700c2017402f90210c6240c4813818f01ea035c720842100a2131202fc05d005a083c030802707390176088802c808f00b40c7802e805b01fc009802d204a004402f402d805a018481380f90036011a020c01105c500ee00890228037001c01b863b003640bc03590270242041c7cf4007802200e43188019247a001c0948225062e035c6fa4033807600cc020405b83da106c04280bf019a029c05880870f721e444ab827104da09a40db870504ae0db406c83830aae12f43f787c50f5a21bc02e814e808300ec020875c807700ec01c804100b60194720806f01fa01141aa406f8082019401d817e80cb016c01d803900820894094806505ca01bc1118637023901be01d805b00ca00dc93f81e880cb00e403280bd008a18dc0058085214603947144065817a18dc05d405b80760064129403b8082004401d8019035e408a01dc0110076408a020c225020100de112807f00ca00dc137804100b6004c037405b8022043a020c06500b600de020840b0eba00dc0c0863b0036408c767902d0c6240c4040919a806f00dc0099025002600447eb806504de01be0498ee8806f00dc032806f0032409c7208637206612ec079406f806e01066eb8055006f0194318826f006e010202dc01100b600e2036c63b00350196032801101310196112802f031a017e0208fc880b709bc06e8193016900ae1a7802b032201f2000c00101c50146000923a809f0004154404b80024992024c0012551000e000800280370124813801b0609012677180a9008b0004320402380c609f2010c011204d006e00d82bf2099006e00080f51c8244dc0364019800244da00bc1f90003000402d805108ba01bc15f801700a21174012818f00360b1200bc01b204a0006000800b0042008a000c019002e000413780b480430afc01040198042006c00c804503720afc78d4045802204da010c021002e0004137801900a2042402280eb1e1d0116010801100a2042475d4021802e0044022824700410116022801680430f3c028401b80b60124028807300ca014200cc04b00a2000406280190096033c00d805f1089006602580010172008405980188097006c028805f00c9006e027801b00960142024c017000209bc02481a7010a06d400080510966005c13787b90e8a0dbc2dc80c6809344a4046401b8092013c00b800104de00442d2809300a2042400d8ff2809f010400b8001009e160c0678ee9000203540284049802e01440558000802f01440008049002e01d483580cf018a419202fc05108ba017a03ac051021201248314017809201d47e980170a02408203ac01700a21174024818f004a4082039c0c50001005e02881090002012400b80c520c5005e028845d002202b4084804900e6005c86e90d1037a436a00bc049002e01ce0288011021201247e9906520c605042d3405180e6014402480fa80a301cc008805100260254039800104de024c028863100ea01cc094800104de030c06f82cd1e8901d6039800104de014404f84a301b901ce024807f1d9e01cc02880750c6218ec041903080eb027c7cf407380b60124810405b809201fa028c04900a228847768001020609bc049805382ea014600885012051013e1378092808b000413780dc800301140008051012e026c02780cb1f89013e02d8011008a0004028809b00ea137434786990252091c05190fa808b016c00080510136179402284e1009d01160278053008a014404d80d10002014404d8eed0e9242a409e90b0809f0044028809b009e000409d4053809e0004028809b00a6016c008813a80b70304000874c80a7014c00080c100161a0a029c00100a2025c04d818f098a0e04094804f00160004028809b0ec23ccc0838f30809f028402880010136013c00881410ac205d2027c0510002030404d8683009e409c0a08452809f01240294001809e0afc000404f800204241cd80a100a20424027809700920114111801102fa02fc3c8822b048e3b9a027c0c100c9000608b804f0182000481385090226042402d89db2089016e08b804f01820454000c0c1009e3b3c08490230002099402d404f8082101c03980410252045c0698eeb009e4292069c04102120d1c013811280e7044c00880390092011408b810900e63b9c831804f210d01ce022800701a61f840058ef900e636ba08bc051012e045c0088e9f0016058a08bc0c10ed9044e060810d824e042e00890248197003475440c180a2026c03b405180ea01447b340a18092005a028c0490142014400b8f68814703041f640a1814201447b540a18a5a3dc204ec6312061024e12380dc81071084065405180a2020c04f86310c7611747bb8f730d2a3d2c16680ca810701247b2405180a2020c04980998a023d7a049c0251ea1020e028818f01061174024802f0e99020e0c780251ebd014600880510106024c024814d0145024e022845d013e02fc3c88f4b0d2a10bc7bb4083809207ea027c0c1085d012602480a100ed0126085804f013202740898f5f1f3e40942598049204e024c8174049809e04340899025021602647af84b3013a3b3c0419031001600147e48dd704b21a44024819e822b03b48134113857e04360858109009e408a085c0a1009e040e03b9028809f013c05080110919013e0088253008204a402782250016) (ReplayFast.packedGroup 5 0x3c003800d0016004c00c8e4b004e036c728400b845e0034007800701ea002c06d8eea802708bc0078007011618e400c8e5c801b002c001818f004a03a401881291df23bbc0dc800d009e3872007c003031e00940748129003213940058ef91dde38740dc800d89aa3bca003c00d000601dc812400580ee000e00180050066001c01c863f041d001e0078003035e001a007c00300d2001e003801100cd001e001863f020100160098005000603bc7eb800f007e41da002c0130219000e00380130006001413f9091211a043431880132126001c8478637212a1a24383808f0ffa06d42d7837f003600a400a8de903aa060c02490888037151c0cd400d8022049a002c0030026001400c81ee800b000c00990910006004c7279077000e423c26d9089008a07ba001c637000e000c0429149003600e4002800d003a431c72e90c1003201246fb80e121450076002801b0072000c003800d003a42f472b80490a5a427200ec005003600e4001800d003a396400c807b1be50076066895701121ff404287b90c62184c00e80230b5e007c344840f2142012472d402386fe0d7c1e68af50bc1007e05b836a803b184c04487ff0022027404781b5027e01b2006c011000e1404816902f206603344ab80890ffa106c15280570c2603241bf866306be16c41e681b5183a1782001c01b00720044002800d000e41fc84090230c26008c726841b0c6e421406682a500ae070c001895706fe0d2400f819b019200740828663007a086c0578b848047420404280191bce001c83f914901c2008a00dc0050036063c31f802e8047012483c401b849a006c07481b90056018c72f8023005a106c038402b89aa0b8200dc0190ae9001685a8005000e42cc00c80491bde077c84d4005801a41f485a8e55000e42cc15280f506fe426c1738eef000a37ba006c00d003600dc0158045213500ae00c86451ca9006e0a2800d806e0024006863f0c6e18ec03f8de51be6375c6fb8df9003606ec0ee400d80320114006802a806f18fc00390b30012001c01b8e0121ca0064731841b01cd00de01b834f000e00342a18541008a00ae01580e6805b0044003804c802b006401440078c7e004c00380150216001c016801300f1001e0038015805e00b43f8821c800f0054003802d008e00e400880210076408c01b8541008100ee0088e41014a00ea023c12f00220604000822c802b00b483180071fa6005483381810bf900560169063000e03fc8108fd3002a103c837401581ce03bc8354007800e00b42564007808e00b400a818f005e001c0dc84d1016100560198007006e02e422e90b5002a41f402d8e54808f)) (q (ReplayFast.packedGroup 3 0x375c6fb81c3077203c46e2400d801614040058011001a003c00b8dd6801f0024002400d8016004400282e3000a002c0088633206202148c78003009601147cf8623204d002e005812e8007000c006400580060014006c00b00a50016002800b1faa004407b4005801e001c0098011000a005472080fd001e001c00980150022390402c8011061a0b9c006902c802b14040094005800a004c008804900a2409c0768f9e8027003c0058094801f002c09780110a02003c0258dd700220152007c50100223e7c02c801102820452006c1f5205d002e001818f0016009402180e88017000c0c7848d000608bc0c7802501d2) (q (ReplayFast.packedGroup 1 0x3e00c800d000e000c00280ef0386011401a800f0772428c85c81f12181003e0068007000a3dac7b786451c5d00260088003000a003400380910012) (ReplayFast.packedGroup 0 0x58009003200440018005001a001c04880f1001e390405280010041)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34271 : (runProg 6 (evenMask 217) (s34271,get4 s34271 0) p34271).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1.H2 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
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
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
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
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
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
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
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
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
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
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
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
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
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
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1478 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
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
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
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
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
  have Z1640 := (m.upC 31 0 [23, 63] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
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
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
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
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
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
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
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
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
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
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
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
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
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
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3107 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3128 := (m.lowC 60 0 [61, 62, 56, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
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
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3224 := (m.upC 62 0 [60, 58, 30] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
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
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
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
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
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
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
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
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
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
  have Z5532 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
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
  have Z5601 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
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
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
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
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5906 := (m.poolC false [20] [15, 63] 0 1 (by decide))
  have Z5914 := (m.poolC false [33] [15, 63] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [15, 63] 0 1 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z5946 := (m.poolC false [58] [15, 63] 0 1 (by decide))
  have Z5950 := (m.poolC false [60] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6053 := (m.poolC false [5, 20] [15] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6121 := (m.poolC false [6, 20] [15] 0 0 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [63] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 12] [63] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6185 := (m.poolC false [9, 20] [15] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 24] [63] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 36] [63] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [15] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [15] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [63] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [15] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 60] [63] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6245 := (m.poolC false [10, 20] [15] 0 0 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6301 := (m.poolC false [12, 20] [15] 0 0 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6353 := (m.poolC false [17, 20] [15] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6399 := (m.poolC false [17, 60] [63] 0 0 (by decide))
  have Z6401 := (m.poolC false [18, 20] [15] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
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
  have Z6457 := (m.poolC false [20, 34] [15] 0 0 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6461 := (m.poolC false [20, 36] [15] 0 0 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6465 := (m.poolC false [20, 40] [15] 0 0 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6469 := (m.poolC false [20, 51] [15] 0 0 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6473 := (m.poolC false [20, 53] [15] 0 0 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6477 := (m.poolC false [20, 54] [15] 0 0 (by decide))
  have Z6478 := (m.poolC false [20, 54] [15] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6481 := (m.poolC false [20, 57] [15] 0 0 (by decide))
  have Z6482 := (m.poolC false [20, 57] [15] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6485 := (m.poolC false [20, 58] [15] 0 0 (by decide))
  have Z6486 := (m.poolC false [20, 58] [15] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6489 := (m.poolC false [20, 60] [15] 0 0 (by decide))
  have Z6490 := (m.poolC false [20, 60] [15] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [15] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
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
  have Z6638 := (m.poolC false [40, 54] [15] 1 0 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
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
  have Z6694 := (m.poolC false [54, 58] [15] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6702 := (m.poolC false [57, 58] [15] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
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
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 60] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 60] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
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
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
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
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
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
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  intro h2 h3 h9 h21 h50 h51 h57 h67 h68 h74 h85 h114 h119 h121
  have u2 := posOk (f:=f) (i:=2) ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mpr h2)
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u121 := posOk (f:=f) (i:=121) ((cell (p:=z) (x:=56) (s:=1) (by decide) (by decide)).mpr h121)
  have u1 := Z1
  have u65 := Z2
  have u5 := (R u2 (R u1 Z4 1) 2)
  have u17 := (R u2 (R u1 Z6 1) 2)
  have u33 := (R u2 (R u1 Z7 1) 2)
  have u66 := (R u2 Z35 2)
  have u4 := (R u68 Z141 68)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u115 := (R u121 (R u113 Z2512 113) 121)
  have u117 := (R u121 (R u113 Z2515 113) 121)
  have u97 := (R u121 (R u113 Z2518 113) 121)
  have u81 := (R u121 (R u113 Z2519 113) 121)
  have good : Claims4 f s34271 := ⟨⟨⟨⟨⟨⟨(R u65 Z28 65),Z3762,Z7530,(R u65 Z28 65)⟩,⟨(R u32 Z1206 32),Z5372,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z1971,(R (R Z6124 u21 21) u85 85),Z1971,Z1971⟩,⟨Z2797,Z6987,Z2797,Z2797⟩⟩,⟨⟨(R Z352 u67 67),Z4751,(R (R (R Z7648 u21 21) u85 85) u119 119),(R Z352 u67 67)⟩,⟨Z1398,Z5538,Z1398,Z1398⟩,⟨Z2144,(R (R Z6304 u21 21) u85 85),Z2144,Z2144⟩,⟨(R u121 Z3041 121),(R Z7175 u74 74),(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩,⟨⟨Z628,Z5025,(R Z7763 u119 119),Z628⟩,⟨(R u32 Z1574 32),Z5698,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨Z2305,(R (R Z6484 u21 21) u85 85),Z2305,Z2305⟩,⟨(R u48 (R u32 Z3280 32) 48),(R Z7241 u74 74),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5173,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1819,Z5830,Z1819,Z1819⟩,⟨(R u48 Z2468 48),(R Z6676 u119 119),(R u48 Z2468 48),(R u48 Z2468 48)⟩,⟨Z3515,(R Z7358 u119 119),Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R u68 (R Z193 u66 66) 68),Z3824,(R (R Z7567 u21 21) u85 85),(R u68 (R Z193 u66 66) 68)⟩,⟨(R u96 Z1245 96),Z5414,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2004,(R Z6180 u74 74),Z2004,Z2004⟩,⟨Z2878,(R Z7045 u74 74),Z2878,Z2878⟩⟩,⟨⟨(R u65 Z452 65),Z4812,(R (R Z7664 u21 21) u85 85),(R u65 Z452 65)⟩,⟨(R u32 Z1425 32),Z5564,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R Z2184 u74 74),Z6368,(R Z2184 u74 74),(R Z2184 u74 74)⟩,⟨Z3101,(R Z7191 u74 74),Z3101,Z3101⟩⟩,⟨⟨Z659,Z5065,Z659,Z659⟩,⟨(R u32 Z1628 32),Z5730,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨Z2341,Z6536,Z2341,Z2341⟩,⟨Z3341,(R Z7264 u74 74),Z3341,Z3341⟩⟩,⟨⟨Z936,Z5217,Z936,Z936⟩,⟨Z1856,Z5859,Z1856,Z1856⟩,⟨(R u112 Z2487 112),(R Z6884 u74 74),(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3614,Z7412,Z3614,Z3614⟩⟩⟩,⟨⟨⟨Z281,Z3859,Z7590,Z281⟩,⟨Z1311,Z5477,Z1311,Z1311⟩,⟨(R u48 Z2045 48),(R Z6212 u74 74),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R u121 Z2942 121),(R (R Z7095 u21 21) u85 85),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z531,Z4901,(R (R Z7680 u21 21) u85 85),Z531⟩,⟨Z1472,Z5583,Z1472,Z1472⟩,⟨Z2223,Z6424,Z2223,Z2223⟩,⟨Z3158,(R Z7208 u74 74),Z3158,Z3158⟩⟩,⟨⟨Z694,Z5101,Z694,Z694⟩,⟨(R u96 Z1652 96),Z5752,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2376 112),Z6582,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3425,(R (R Z7289 u74 74) u119 119),Z3425,Z3425⟩⟩,⟨⟨Z1017,Z5262,Z1017,Z1017⟩,⟨Z1906,Z5914,Z1906,Z1906⟩,⟨(R (R Z2676 u114 114) u115 115),(R Z6915 u74 74),(R (R Z2676 u114 114) u115 115),(R (R Z2676 u114 114) u115 115)⟩,⟨Z3654,Z7434,Z3654,Z3654⟩⟩⟩,⟨⟨⟨Z320,Z3877,Z7626,Z320⟩,⟨Z1355,Z5518,Z1355,Z1355⟩,⟨(R (R Z2105 u9 9) u33 33),Z6262,(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨Z2999,Z7118,Z2999,Z2999⟩⟩,⟨⟨(R Z559 u67 67),Z4924,Z7710,(R Z559 u67 67)⟩,⟨(R u32 Z1522 32),Z5645,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u48 Z2254 48),(R (R Z6460 u21 21) u85 85),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3222,(R Z7225 u74 74),Z3222,Z3222⟩⟩,⟨⟨Z742,Z5138,Z742,Z742⟩,⟨(R (R (R Z1762 u66 66) u97 97) u114 114),Z5800,(R (R (R Z1762 u66 66) u97 97) u114 114),(R (R (R Z1762 u66 66) u97 97) u114 114)⟩,⟨(R u112 Z2428 112),Z6624,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3455,Z7325,Z3455,Z3455⟩⟩,⟨⟨Z1140,Z5297,Z1140,Z1140⟩,⟨Z1951,Z6074,Z1951,Z1951⟩,⟨(R Z2757 u50 50),Z6969,(R Z2757 u50 50),(R Z2757 u50 50)⟩,⟨Z3703,(R (R (R Z7508 u21 21) u85 85) u119 119),Z3703,Z3703⟩⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z42 1) 2),Z3767,Z7536,(R u2 (R u1 Z42 1) 2)⟩,⟨(R u32 Z1216 32),Z5377,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z1977,Z6142,Z1977,Z1977⟩,⟨(R Z2808 u51 51),Z6996,(R Z2808 u51 51),(R Z2808 u51 51)⟩⟩,⟨⟨(R Z375 u4 4),Z4760,(R (R Z7652 u21 21) u85 85),(R Z375 u4 4)⟩,⟨Z1405,Z5543,Z1405,Z1405⟩,⟨Z2153,Z6328,Z2153,Z2153⟩,⟨Z3054,(R Z7179 u74 74),Z3054,Z3054⟩⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z5050,(R Z7772 u119 119),(R (R Z643 u5 5) u9 9)⟩,⟨(R u32 Z1578 32),Z5703,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2313,(R (R Z6489 u21 21) u85 85),Z2313,Z2313⟩,⟨(R u112 (R u96 Z3306 96) 112),(R Z7246 u74 74),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5183,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1826,Z5834,Z1826,Z1826⟩,⟨(R u112 Z2474 112),Z6686,(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3553,(R Z7384 u119 119),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3830,(R (R Z7571 u21 21) u85 85),(R u65 Z231 65)⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z5429,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨Z2016,(R (R (R Z6186 u21 21) u74 74) u85 85),Z2016,Z2016⟩,⟨(R Z2891 u119 119),(R Z7051 u74 74),(R Z2891 u119 119),(R Z2891 u119 119)⟩⟩,⟨⟨Z472,Z4822,(R (R Z7668 u21 21) u85 85),Z472⟩,⟨(R u32 Z1432 32),Z5569,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2193,Z6384,Z2193,Z2193⟩,⟨Z3107,(R Z7195 u74 74),Z3107,Z3107⟩⟩,⟨⟨Z667,Z5069,Z667,Z667⟩,⟨(R u32 Z1636 32),Z5739,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨Z2345,Z6548,Z2345,Z2345⟩,⟨Z3392,(R Z7270 u74 74),Z3392,Z3392⟩⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z5227,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨(R u68 Z1860 68),Z5863,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2646,(R Z6902 u74 74),Z2646,Z2646⟩,⟨Z3618,Z7422,Z3618,Z3618⟩⟩⟩,⟨⟨⟨Z288,Z3863,Z7596,Z288⟩,⟨Z1316,Z5493,Z1316,Z1316⟩,⟨(R u112 Z2058 112),(R Z6222 u74 74),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2962,Z7105,Z2962,Z2962⟩⟩,⟨⟨(R Z537 u3 3),Z4908,(R (R (R Z7684 u21 21) u85 85) u119 119),(R Z537 u3 3)⟩,⟨Z1479,Z5597,Z1479,Z1479⟩,⟨Z2231,Z6440,Z2231,Z2231⟩,⟨Z3175,(R Z7212 u74 74),Z3175,Z3175⟩⟩,⟨⟨(R Z719 u74 74),Z5110,(R Z719 u74 74),(R Z719 u74 74)⟩,⟨(R u96 Z1656 96),Z5760,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2386 112),Z6590,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3433,Z7293,Z3433,Z3433⟩⟩,⟨⟨(R u68 Z1027 68),Z5266,(R u68 Z1027 68),(R u68 Z1027 68)⟩,⟨(R (R Z1922 u97 97) u117 117),Z5946,(R (R Z1922 u97 97) u117 117),(R (R Z1922 u97 97) u117 117)⟩,⟨(R u49 Z2682 49),(R (R Z6934 u21 21) u85 85),(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3663,(R (R Z7489 u21 21) u85 85),Z3663,Z3663⟩⟩⟩,⟨⟨⟨Z329,Z3881,(R (R Z7636 u21 21) u85 85),Z329⟩,⟨Z1362,Z5524,Z1362,Z1362⟩,⟨Z2110,Z6274,Z2110,Z2110⟩,⟨Z3018,Z7130,Z3018,Z3018⟩⟩,⟨⟨(R Z564 u67 67),Z4936,(R Z7729 u119 119),(R Z564 u67 67)⟩,⟨(R u32 Z1533 32),Z5652,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u48 Z2261 48),(R (R Z6465 u21 21) u85 85),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3226,(R (R (R Z7229 u21 21) u74 74) u85 85),Z3226,Z3226⟩⟩,⟨⟨Z747,Z5143,Z747,Z747⟩,⟨(R (R Z1786 u33 33) u51 51),Z5811,(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨(R u112 Z2433 112),(R Z6638 u119 119),(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3465,(R (R Z7334 u21 21) u85 85),Z3465,Z3465⟩⟩,⟨⟨Z1147,Z5305,Z1147,Z1147⟩,⟨Z1956,(R Z6088 u119 119),Z1956,Z1956⟩,⟨Z2776,(R (R Z6973 u21 21) u85 85),Z2776,Z2776⟩,⟨Z3710,Z7512,Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u68 Z184 68),Z3774,Z7547,(R u68 Z184 68)⟩,⟨(R u96 Z1229 96),Z5394,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z1990,(R Z6156 u119 119),Z1990,Z1990⟩,⟨Z2840,Z7013,Z2840,Z2840⟩⟩,⟨⟨(R u68 Z380 68),Z4773,(R (R (R Z7656 u21 21) u85 85) u119 119),(R u68 Z380 68)⟩,⟨Z1409,Z5550,Z1409,Z1409⟩,⟨Z2159,Z6340,Z2159,Z2159⟩,⟨Z3068,(R Z7183 u74 74),Z3068,Z3068⟩⟩,⟨⟨Z648,Z5056,Z7790,Z648⟩,⟨(R u32 Z1582 32),Z5707,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨Z2326,Z6498,Z2326,Z2326⟩,⟨Z3322,(R Z7252 u74 74),Z3322,Z3322⟩⟩,⟨⟨Z894,Z5188,Z894,Z894⟩,⟨Z1845,Z5846,Z1845,Z1845⟩,⟨(R u112 Z2478 112),(R Z6696 u119 119),(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3561,Z7397,Z3561,Z3561⟩⟩⟩,⟨⟨⟨Z247,Z3847,(R (R Z7575 u21 21) u85 85),Z247⟩,⟨Z1283,Z5439,Z1283,Z1283⟩,⟨Z2025,(R Z6196 u74 74),Z2025,Z2025⟩,⟨(R u121 (R u113 Z2927 113) 121),Z7066,(R u121 (R u113 Z2927 113) 121),(R u121 (R u113 Z2927 113) 121)⟩⟩,⟨⟨(R u2 Z476 2),Z4858,(R (R Z7672 u21 21) u85 85),(R u2 Z476 2)⟩,⟨(R u96 Z1446 96),Z5575,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2203,(R (R Z6402 u21 21) u85 85),Z2203,Z2203⟩,⟨Z3121,(R Z7199 u74 74),Z3121,Z3121⟩⟩,⟨⟨Z671,Z5077,Z671,Z671⟩,⟨(R u96 Z1643 96),Z5744,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2352 48),Z6558,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3397,(R (R Z7274 u74 74) u119 119),Z3397,Z3397⟩⟩,⟨⟨(R (R (R Z986 u67 67) u81 81) u115 115),Z5240,(R (R (R Z986 u67 67) u81 81) u115 115),(R (R (R Z986 u67 67) u81 81) u115 115)⟩,⟨Z1871,Z5867,Z1871,Z1871⟩,⟨(R (R Z2650 u50 50) u51 51),(R Z6906 u74 74),(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩,⟨Z3642,(R (R Z7426 u21 21) u85 85),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R Z295 u66 66),Z3869,(R Z7608 u119 119),(R Z295 u66 66)⟩,⟨Z1329,Z5502,Z1329,Z1329⟩,⟨(R u112 Z2067 112),(R Z6230 u74 74),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R (R Z2970 u50 50) u57 57),(R (R Z7110 u21 21) u85 85),(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨Z542,Z4914,Z7688,Z542⟩,⟨(R Z1513 u85 85),Z5621,(R Z1513 u85 85),(R Z1513 u85 85)⟩,⟨Z2236,(R (R Z6449 u21 21) u85 85),Z2236,Z2236⟩,⟨Z3181,(R Z7216 u74 74),Z3181,Z3181⟩⟩,⟨⟨Z724,Z5120,Z724,Z724⟩,⟨Z1723,Z5775,Z1723,Z1723⟩,⟨(R u48 Z2403 48),Z6604,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3439,Z7307,Z3439,Z3439⟩⟩,⟨⟨Z1037,Z5280,Z1037,Z1037⟩,⟨Z1930,(R Z6034 u74 74),Z1930,Z1930⟩,⟨(R u49 Z2693 49),Z6950,(R u49 Z2693 49),(R u49 Z2693 49)⟩,⟨Z3670,Z7500,Z3670,Z3670⟩⟩⟩,⟨⟨⟨Z340,Z3886,(R (R Z7640 u21 21) u85 85),Z340⟩,⟨Z1375,Z5529,Z1375,Z1375⟩,⟨(R u121 Z2119 121),Z6284,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R (R Z3025 u51 51) u57 57),Z7149,(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨Z588,Z4965,Z7747,Z588⟩,⟨(R u96 Z1547 96),Z5663,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u112 Z2274 112),(R (R Z6472 u21 21) u85 85),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3235,(R (R (R Z7233 u21 21) u74 74) u85 85),Z3235,Z3235⟩⟩,⟨⟨Z763,Z5147,Z763,Z763⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z5815,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2437 112),Z6650,(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3501,(R (R (R Z7339 u21 21) u85 85) u119 119),Z3501,Z3501⟩⟩,⟨⟨Z1173,Z5309,Z1173,Z1173⟩,⟨Z1960,(R Z6102 u74 74),Z1960,Z1960⟩,⟨(R (R Z2783 u114 114) u117 117),(R (R Z6977 u21 21) u85 85),(R (R Z2783 u114 114) u117 117),(R (R Z2783 u114 114) u117 117)⟩,⟨Z3726,(R Z7518 u119 119),Z3726,Z3726⟩⟩⟩⟩,⟨⟨⟨⟨(R u68 (R (R Z188 u66 66) u67 67) 68),Z3813,(R Z7557 u119 119),(R u68 (R (R Z188 u66 66) u67 67) 68)⟩,⟨(R u96 Z1238 96),Z5408,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z1995,(R Z6172 u74 74),Z1995,Z1995⟩,⟨Z2856,(R Z7039 u74 74),Z2856,Z2856⟩⟩,⟨⟨(R u65 Z446 65),Z4783,(R (R Z7660 u21 21) u85 85),(R u65 Z446 65)⟩,⟨(R u32 Z1414 32),Z5559,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2170,(R (R Z6353 u21 21) u85 85),Z2170,Z2170⟩,⟨Z3078,(R Z7187 u74 74),Z3078,Z3078⟩⟩,⟨⟨Z653,Z5061,(R Z7827 u119 119),Z653⟩,⟨(R u96 Z1603 96),Z5723,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨Z2335,Z6516,Z2335,Z2335⟩,⟨Z3333,(R Z7258 u74 74),Z3333,Z3333⟩⟩,⟨⟨(R (R Z931 u81 81) u114 114),Z5197,(R (R Z931 u81 81) u114 114),(R (R Z931 u81 81) u114 114)⟩,⟨Z1850,Z5855,Z1850,Z1850⟩,⟨(R u112 Z2482 112),Z6704,(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3575,Z7402,Z3575,Z3575⟩⟩⟩,⟨⟨⟨Z263,Z3855,Z7579,Z263⟩,⟨(R u121 Z1293 121),Z5459,(R u121 Z1293 121),(R u121 Z1293 121)⟩,⟨(R u48 Z2038 48),(R Z6204 u74 74),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u121 (R u113 Z2934 113) 121),Z7072,(R u121 (R u113 Z2934 113) 121),(R u121 (R u113 Z2934 113) 121)⟩⟩,⟨⟨Z512,Z4888,(R (R Z7676 u21 21) u85 85),Z512⟩,⟨(R u96 Z1456 96),Z5579,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2208,Z6412,Z2208,Z2208⟩,⟨(R Z3130 u57 57),(R Z7204 u74 74),(R Z3130 u57 57),(R Z3130 u57 57)⟩⟩,⟨⟨Z679,Z5093,Z679,Z679⟩,⟨(R u96 Z1647 96),Z5748,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2362 48),Z6570,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3415,(R Z7282 u74 74),Z3415,Z3415⟩⟩,⟨⟨Z993,Z5257,Z993,Z993⟩,⟨(R (R Z1896 u5 5) u33 33),Z5871,(R (R Z1896 u5 5) u33 33),(R (R Z1896 u5 5) u33 33)⟩,⟨Z2672,(R Z6910 u74 74),Z2672,Z2672⟩,⟨Z3649,(R (R (R Z7430 u21 21) u85 85) u119 119),Z3649,Z3649⟩⟩⟩,⟨⟨⟨Z300,Z3873,Z7616,Z300⟩,⟨Z1342,Z5507,Z1342,Z1342⟩,⟨(R u112 Z2074 112),(R (R Z6245 u21 21) u85 85),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z2985,(R (R (R Z7114 u21 21) u85 85) u119 119),Z2985,Z2985⟩⟩,⟨⟨Z550,Z4918,Z7695,Z550⟩,⟨(R Z1517 u85 85),Z5634,(R Z1517 u85 85),(R Z1517 u85 85)⟩,⟨(R u48 Z2243 48),(R (R Z6454 u21 21) u85 85),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3192,(R Z7220 u74 74),Z3192,Z3192⟩⟩,⟨⟨Z738,Z5127,Z738,Z738⟩,⟨(R (R Z1733 u33 33) u50 50),Z5785,(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u48 Z2408 48),(R Z6616 u119 119),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3449,Z7311,Z3449,Z3449⟩⟩,⟨⟨(R Z1119 u21 21),Z5287,(R Z1119 u21 21),(R Z1119 u21 21)⟩,⟨Z1937,(R (R Z6054 u21 21) u85 85),Z1937,Z1937⟩,⟨Z2749,Z6960,Z2749,Z2749⟩,⟨Z3680,(R (R Z7504 u21 21) u85 85),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R Z347 u67 67),Z4744,(R (R Z7644 u21 21) u85 85),(R Z347 u67 67)⟩,⟨Z1385,Z5534,Z1385,Z1385⟩,⟨(R Z2131 u97 97),Z6294,(R Z2131 u97 97),(R Z2131 u97 97)⟩,⟨Z3031,Z7157,Z3031,Z3031⟩⟩,⟨⟨(R Z614 u74 74),Z4996,Z7752,(R Z614 u74 74)⟩,⟨(R u96 Z1558 96),Z5686,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u112 Z2281 112),(R (R (R Z6478 u21 21) u85 85) u119 119),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨(R Z3261 u119 119),(R (R (R Z7237 u21 21) u74 74) u85 85),(R Z3261 u119 119),(R Z3261 u119 119)⟩⟩,⟨⟨Z774,Z5163,Z774,Z774⟩,⟨(R (R (R Z1814 u67 67) u97 97) u115 115),Z5823,(R (R (R Z1814 u67 67) u97 97) u115 115),(R (R (R Z1814 u67 67) u97 97) u115 115)⟩,⟨(R u48 Z2462 48),Z6664,(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3509,Z7343,Z3509,Z3509⟩⟩,⟨⟨(R (R Z1197 u85 85) u119 119),Z5337,(R (R Z1197 u85 85) u119 119),(R (R Z1197 u85 85) u119 119)⟩,⟨Z1967,Z6116,Z1967,Z1967⟩,⟨Z2790,(R (R Z6981 u21 21) u85 85),Z2790,Z2790⟩,⟨Z3758,Z7525,Z3758,Z3758⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u81 81) u97 97),Z3763,Z7532,(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u81 81) u97 97)⟩,⟨(R u32 Z1209 32),Z5373,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z1972,Z6134,Z1972,Z1972⟩,⟨Z2801,(R Z6988 u119 119),Z2801,Z2801⟩⟩,⟨⟨Z353,Z4755,(R (R Z7649 u21 21) u85 85),Z353⟩,⟨Z1400,Z5539,Z1400,Z1400⟩,⟨Z2145,Z6312,Z2145,Z2145⟩,⟨Z3044,(R (R (R Z7176 u21 21) u74 74) u85 85),Z3044,Z3044⟩⟩,⟨⟨Z634,Z5027,(R Z7764 u119 119),Z634⟩,⟨(R u32 Z1575 32),Z5700,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2306,(R (R Z6485 u21 21) u85 85),Z2306,Z2306⟩,⟨(R u48 (R u32 Z3283 32) 48),(R Z7242 u74 74),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5177,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1820,Z5831,Z1820,Z1820⟩,⟨(R u48 Z2471 48),Z6680,(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3528,Z7360,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3827,(R (R Z7568 u21 21) u85 85),(R u65 Z221 65)⟩,⟨(R u96 Z1247 96),Z5417,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2007,(R Z6182 u74 74),Z2007,Z2007⟩,⟨(R Z2887 u119 119),(R Z7047 u74 74),(R Z2887 u119 119),(R Z2887 u119 119)⟩⟩,⟨⟨(R Z455 u74 74),Z4814,(R (R Z7665 u21 21) u85 85),(R Z455 u74 74)⟩,⟨(R u32 Z1426 32),Z5565,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R Z2185 u74 74),Z6370,(R Z2185 u74 74),(R Z2185 u74 74)⟩,⟨Z3103,(R Z7192 u74 74),Z3103,Z3103⟩⟩,⟨⟨Z660,Z5066,Z660,Z660⟩,⟨(R u32 Z1629 32),Z5731,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨Z2342,Z6540,Z2342,Z2342⟩,⟨Z3384,(R Z7265 u74 74),Z3384,Z3384⟩⟩,⟨⟨Z941,Z5221,Z941,Z941⟩,⟨(R u68 Z1857 68),Z5860,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),(R (R Z6889 u21 21) u85 85),(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57)⟩,⟨Z3615,Z7413,Z3615,Z3615⟩⟩⟩,⟨⟨⟨Z282,Z3860,Z7592,Z282⟩,⟨Z1312,Z5480,Z1312,Z1312⟩,⟨(R u48 Z2047 48),(R Z6216 u74 74),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2946,Z7097,Z2946,Z2946⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z4903,(R (R Z7681 u21 21) u85 85),(R (R Z533 u3 3) u9 9)⟩,⟨Z1473,Z5584,Z1473,Z1473⟩,⟨Z2226,Z6428,Z2226,Z2226⟩,⟨Z3163,(R Z7209 u74 74),Z3163,Z3163⟩⟩,⟨⟨Z695,Z5104,Z695,Z695⟩,⟨(R u96 Z1653 96),Z5757,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2377 112),Z6584,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3427,(R Z7290 u74 74),Z3427,Z3427⟩⟩,⟨⟨(R u68 Z1018 68),Z5263,(R u68 Z1018 68),(R u68 Z1018 68)⟩,⟨(R (R Z1918 u97 97) u117 117),Z5922,(R (R Z1918 u97 97) u117 117),(R (R Z1918 u97 97) u117 117)⟩,⟨(R (R Z2677 u114 114) u115 115),(R Z6916 u74 74),(R (R Z2677 u114 114) u115 115),(R (R Z2677 u114 114) u115 115)⟩,⟨Z3656,Z7443,Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R (R Z322 u3 3) u5 5),Z3878,(R (R Z7633 u21 21) u85 85),(R (R Z322 u3 3) u5 5)⟩,⟨(R Z1356 u74 74),Z5520,(R Z1356 u74 74),(R Z1356 u74 74)⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),Z6268,(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨Z3005,Z7123,Z3005,Z3005⟩⟩,⟨⟨(R Z560 u67 67),Z4926,Z7713,(R Z560 u67 67)⟩,⟨(R u32 Z1523 32),Z5646,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u48 Z2255 48),(R (R Z6461 u21 21) u85 85),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3223,(R Z7226 u74 74),Z3223,Z3223⟩⟩,⟨⟨Z743,Z5139,Z743,Z743⟩,⟨(R (R (R Z1763 u66 66) u97 97) u114 114),Z5801,(R (R (R Z1763 u66 66) u97 97) u114 114),(R (R (R Z1763 u66 66) u97 97) u114 114)⟩,⟨(R u112 Z2429 112),Z6628,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3456,Z7331,Z3456,Z3456⟩⟩,⟨⟨(R Z1142 u85 85),Z5298,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨Z1953,Z6076,Z1953,Z1953⟩,⟨(R Z2759 u50 50),Z6970,(R Z2759 u50 50),(R Z2759 u50 50)⟩,⟨Z3704,(R (R Z7509 u21 21) u85 85),Z3704,Z3704⟩⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z43 1) 2),Z3769,Z7540,(R u2 (R u1 Z43 1) 2)⟩,⟨(R u32 Z1218 32),Z5381,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z1984,Z6144,Z1984,Z1984⟩,⟨(R Z2809 u51 51),Z7007,(R Z2809 u51 51),(R Z2809 u51 51)⟩⟩,⟨⟨Z377,Z4762,(R (R Z7653 u21 21) u85 85),Z377⟩,⟨Z1406,Z5547,Z1406,Z1406⟩,⟨Z2154,Z6332,Z2154,Z2154⟩,⟨Z3061,(R Z7180 u74 74),Z3061,Z3061⟩⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z5052,Z7775,(R (R Z644 u5 5) u9 9)⟩,⟨(R u32 Z1579 32),Z5704,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨Z2314,(R (R Z6490 u21 21) u85 85),Z2314,Z2314⟩,⟨(R u112 (R u96 Z3309 96) 112),(R Z7247 u74 74),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5184,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R Z1840 u4 4),Z5836,(R Z1840 u4 4),(R Z1840 u4 4)⟩,⟨(R u112 Z2475 112),Z6688,(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3555,Z7391,Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3831,(R (R Z7572 u21 21) u85 85),(R u65 Z233 65)⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z5430,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨Z2018,(R (R (R Z6188 u21 21) u74 74) u85 85),Z2018,Z2018⟩,⟨Z2892,(R Z7052 u74 74),Z2892,Z2892⟩⟩,⟨⟨(R u2 Z473 2),Z4831,(R (R (R Z7669 u21 21) u85 85) u119 119),(R u2 Z473 2)⟩,⟨(R u96 Z1440 96),Z5570,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2198,Z6392,Z2198,Z2198⟩,⟨Z3108,(R Z7196 u74 74),Z3108,Z3108⟩⟩,⟨⟨Z668,Z5070,Z668,Z668⟩,⟨(R u32 Z1638 32),Z5741,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u48 Z2349 48),Z6552,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3393,(R Z7271 u74 74),Z3393,Z3393⟩⟩,⟨⟨Z967,Z5230,Z967,Z967⟩,⟨(R u68 Z1863 68),Z5864,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2647,(R Z6903 u74 74),Z2647,Z2647⟩,⟨Z3619,(R (R Z7423 u21 21) u85 85),Z3619,Z3619⟩⟩⟩,⟨⟨⟨Z289,Z3864,(R Z7601 u119 119),Z289⟩,⟨Z1317,Z5498,Z1317,Z1317⟩,⟨(R u112 Z2061 112),(R Z6224 u74 74),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2965,(R (R Z7107 u21 21) u85 85),Z2965,Z2965⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z4910,(R (R Z7685 u21 21) u85 85),(R (R Z538 u3 3) u9 9)⟩,⟨Z1482,Z5601,Z1482,Z1482⟩,⟨Z2232,Z6444,Z2232,Z2232⟩,⟨Z3176,(R Z7213 u74 74),Z3176,Z3176⟩⟩,⟨⟨(R Z720 u74 74),Z5111,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨(R u96 Z1657 96),Z5764,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2387 112),Z6596,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3434,(R (R Z7295 u21 21) u85 85),Z3434,Z3434⟩⟩,⟨⟨(R u68 Z1029 68),Z5267,(R u68 Z1029 68),(R u68 Z1029 68)⟩,⟨(R (R Z1923 u97 97) u117 117),Z5950,(R (R Z1923 u97 97) u117 117),(R (R Z1923 u97 97) u117 117)⟩,⟨(R u49 Z2686 49),(R (R Z6947 u21 21) u85 85),(R u49 Z2686 49),(R u49 Z2686 49)⟩,⟨Z3665,Z7491,Z3665,Z3665⟩⟩⟩,⟨⟨⟨Z330,Z3882,(R (R Z7637 u21 21) u85 85),Z330⟩,⟨Z1363,Z5525,Z1363,Z1363⟩,⟨(R u121 Z2112 121),Z6276,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R (R Z3020 u51 51) u57 57),Z7132,(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩⟩,⟨⟨Z565,Z4943,Z7733,Z565⟩,⟨(R u32 Z1534 32),Z5658,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2266,(R (R Z6466 u21 21) u85 85),Z2266,Z2266⟩,⟨Z3228,(R (R (R Z7230 u21 21) u74 74) u85 85),Z3228,Z3228⟩⟩,⟨⟨Z748,Z5144,Z748,Z748⟩,⟨(R (R Z1787 u3 3) u33 33),Z5812,(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,⟨(R u112 Z2434 112),(R Z6640 u119 119),(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3467,(R (R Z7335 u21 21) u85 85),Z3467,Z3467⟩⟩,⟨⟨Z1148,Z5306,Z1148,Z1148⟩,⟨Z1957,Z6090,Z1957,Z1957⟩,⟨Z2780,(R (R Z6974 u21 21) u85 85),Z2780,Z2780⟩,⟨Z3715,Z7513,Z3715,Z3715⟩⟩⟩⟩,⟨⟨⟨⟨(R u68 Z185 68),Z3793,(R Z7548 u119 119),(R u68 Z185 68)⟩,⟨(R u96 Z1232 96),Z5404,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z1991,Z6160,Z1991,Z1991⟩,⟨Z2841,Z7014,Z2841,Z2841⟩⟩,⟨⟨(R u68 Z392 68),Z4777,(R (R Z7657 u21 21) u85 85),(R u68 Z392 68)⟩,⟨Z1410,Z5551,Z1410,Z1410⟩,⟨Z2162,Z6344,Z2162,Z2162⟩,⟨Z3073,(R (R Z7184 u74 74) u119 119),Z3073,Z3073⟩⟩,⟨⟨Z650,Z5057,(R Z7808 u119 119),Z650⟩,⟨(R u96 Z1599 96),Z5712,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨Z2329,Z6504,Z2329,Z2329⟩,⟨Z3324,(R (R Z7253 u74 74) u119 119),Z3324,Z3324⟩⟩,⟨⟨(R u2 Z897 2),Z5189,(R u2 Z897 2),(R u2 Z897 2)⟩,⟨Z1846,Z5849,Z1846,Z1846⟩,⟨(R u112 Z2479 112),(R Z6698 u119 119),(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3564,(R (R Z7399 u21 21) u85 85),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u2 Z259 2),Z3848,(R (R Z7576 u21 21) u85 85),(R u2 Z259 2)⟩,⟨(R u121 Z1284 121),Z5441,(R u121 Z1284 121),(R u121 Z1284 121)⟩,⟨(R Z2027 u119 119),(R Z6198 u74 74),(R Z2027 u119 119),(R Z2027 u119 119)⟩,⟨(R u121 (R u113 Z2928 113) 121),Z7067,(R u121 (R u113 Z2928 113) 121),(R u121 (R u113 Z2928 113) 121)⟩⟩,⟨⟨Z478,Z4875,(R (R Z7673 u21 21) u85 85),Z478⟩,⟨(R u96 Z1450 96),Z5576,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2204,(R (R Z6404 u21 21) u85 85),Z2204,Z2204⟩,⟨(R Z3126 u57 57),(R Z7201 u74 74),(R Z3126 u57 57),(R Z3126 u57 57)⟩⟩,⟨⟨Z676,Z5083,Z676,Z676⟩,⟨(R u96 Z1644 96),Z5745,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2359 48),Z6560,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3399,(R Z7277 u74 74),Z3399,Z3399⟩⟩,⟨⟨(R (R (R Z988 u67 67) u81 81) u115 115),Z5242,(R (R (R Z988 u67 67) u81 81) u115 115),(R (R (R Z988 u67 67) u81 81) u115 115)⟩,⟨(R Z1892 u33 33),Z5868,(R Z1892 u33 33),(R Z1892 u33 33)⟩,⟨(R (R Z2651 u50 50) u51 51),(R Z6907 u74 74),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,⟨Z3644,(R (R Z7427 u21 21) u85 85),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R Z296 u66 66),Z3870,Z7611,(R Z296 u66 66)⟩,⟨Z1330,Z5504,Z1330,Z1330⟩,⟨(R u112 Z2070 112),(R Z6232 u74 74),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R (R Z2971 u50 50) u57 57),(R (R Z7111 u21 21) u85 85),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨Z544,Z4915,Z7689,Z544⟩,⟨(R Z1514 u85 85),Z5623,(R Z1514 u85 85),(R Z1514 u85 85)⟩,⟨Z2237,(R (R Z6450 u21 21) u85 85),Z2237,Z2237⟩,⟨Z3182,(R Z7217 u74 74),Z3182,Z3182⟩⟩,⟨⟨Z735,Z5122,Z735,Z735⟩,⟨(R u2 Z1725 2),Z5776,(R u2 Z1725 2),(R u2 Z1725 2)⟩,⟨(R u48 Z2404 48),Z6608,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3445,(R (R Z7308 u21 21) u85 85),Z3445,Z3445⟩⟩,⟨⟨Z1095,Z5281,Z1095,Z1095⟩,⟨Z1931,(R Z6036 u74 74),Z1931,Z1931⟩,⟨(R u49 Z2698 49),Z6951,(R u49 Z2698 49),(R u49 Z2698 49)⟩,⟨Z3672,(R (R Z7501 u21 21) u85 85),Z3672,Z3672⟩⟩⟩,⟨⟨⟨Z341,Z4733,(R (R Z7641 u21 21) u85 85),Z341⟩,⟨Z1376,Z5530,Z1376,Z1376⟩,⟨(R u121 Z2121 121),Z6288,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z3026 121),Z7150,(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨(R Z590 u4 4),Z4971,Z7748,(R Z590 u4 4)⟩,⟨(R u96 Z1548 96),Z5671,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u112 Z2275 112),(R (R Z6473 u21 21) u85 85),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3236,(R (R (R (R Z7234 u21 21) u74 74) u85 85) u119 119),Z3236,Z3236⟩⟩,⟨⟨Z767,Z5156,Z767,Z767⟩,⟨Z1796,Z5816,Z1796,Z1796⟩,⟨(R u48 Z2456 48),Z6652,(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3503,(R (R Z7340 u21 21) u85 85),Z3503,Z3503⟩⟩,⟨⟨Z1191,Z5312,Z1191,Z1191⟩,⟨Z1962,(R Z6104 u74 74),Z1962,Z1962⟩,⟨(R (R Z2785 u114 114) u117 117),(R (R (R Z6978 u21 21) u85 85) u119 119),(R (R Z2785 u114 114) u117 117),(R (R Z2785 u114 114) u117 117)⟩,⟨Z3733,Z7522,Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u68 (R (R Z189 u66 66) u67 67) 68),Z3820,Z7560,(R u68 (R (R Z189 u66 66) u67 67) 68)⟩,⟨(R u96 Z1241 96),Z5409,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z1996,(R Z6174 u74 74),Z1996,Z1996⟩,⟨Z2864,(R Z7040 u74 74),Z2864,Z2864⟩⟩,⟨⟨(R u65 Z447 65),Z4798,(R (R Z7661 u21 21) u85 85),(R u65 Z447 65)⟩,⟨(R u32 Z1419 32),Z5561,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2176,(R (R Z6354 u21 21) u85 85),Z2176,Z2176⟩,⟨Z3080,(R Z7188 u74 74),Z3080,Z3080⟩⟩,⟨⟨Z656,Z5062,(R Z7828 u119 119),Z656⟩,⟨(R u96 Z1604 96),Z5724,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨Z2336,Z6524,Z2336,Z2336⟩,⟨Z3335,(R Z7259 u74 74),Z3335,Z3335⟩⟩,⟨⟨(R (R (R Z932 u66 66) u81 81) u114 114),Z5203,(R (R (R Z932 u66 66) u81 81) u114 114),(R (R (R Z932 u66 66) u81 81) u114 114)⟩,⟨Z1852,Z5856,Z1852,Z1852⟩,⟨(R u112 Z2483 112),Z6708,(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3578,Z7404,Z3578,Z3578⟩⟩⟩,⟨⟨⟨Z267,Z3856,Z7581,Z267⟩,⟨(R u121 Z1299 121),Z5463,(R u121 Z1299 121),(R u121 Z1299 121)⟩,⟨(R u48 Z2039 48),(R Z6206 u74 74),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R u121 (R u113 Z2936 113) 121),(R (R Z7083 u21 21) u85 85),(R u121 (R u113 Z2936 113) 121),(R u121 (R u113 Z2936 113) 121)⟩⟩,⟨⟨Z518,Z4893,(R (R Z7677 u21 21) u85 85),Z518⟩,⟨(R u96 Z1457 96),Z5580,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2209,Z6418,Z2209,Z2209⟩,⟨(R Z3131 u57 57),(R Z7205 u74 74),(R Z3131 u57 57),(R Z3131 u57 57)⟩⟩,⟨⟨Z680,Z5097,Z680,Z680⟩,⟨(R u96 Z1649 96),Z5749,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2363 48),Z6572,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3418,(R (R Z7283 u74 74) u119 119),Z3418,Z3418⟩⟩,⟨⟨Z996,Z5258,Z996,Z996⟩,⟨(R (R Z1897 u5 5) u33 33),Z5872,(R (R Z1897 u5 5) u33 33),(R (R Z1897 u5 5) u33 33)⟩,⟨Z2673,(R Z6911 u74 74),Z2673,Z2673⟩,⟨Z3651,(R (R Z7431 u21 21) u85 85),Z3651,Z3651⟩⟩⟩,⟨⟨⟨Z308,Z3874,Z7617,Z308⟩,⟨Z1348,Z5508,Z1348,Z1348⟩,⟨(R u112 Z2076 112),(R (R Z6246 u21 21) u85 85),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z2988,(R (R Z7115 u21 21) u85 85),Z2988,Z2988⟩⟩,⟨⟨Z551,Z4920,Z7697,Z551⟩,⟨(R Z1518 u85 85),Z5642,(R Z1518 u85 85),(R Z1518 u85 85)⟩,⟨(R u48 Z2248 48),(R (R Z6456 u21 21) u85 85),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3207,(R Z7221 u74 74),Z3207,Z3207⟩⟩,⟨⟨Z739,Z5132,Z739,Z739⟩,⟨Z1749,Z5788,Z1749,Z1749⟩,⟨(R u48 Z2409 48),Z6618,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3451,Z7313,Z3451,Z3451⟩⟩,⟨⟨Z1121,Z5288,Z1121,Z1121⟩,⟨Z1943,(R (R Z6056 u21 21) u85 85),Z1943,Z1943⟩,⟨Z2750,Z6961,Z2750,Z2750⟩,⟨Z3697,(R (R Z7505 u21 21) u85 85),Z3697,Z3697⟩⟩⟩,⟨⟨⟨(R Z348 u67 67),Z4745,(R (R Z7645 u21 21) u85 85),(R Z348 u67 67)⟩,⟨Z1389,Z5535,Z1389,Z1389⟩,⟨Z2136,Z6300,Z2136,Z2136⟩,⟨Z3032,(R Z7169 u119 119),Z3032,Z3032⟩⟩,⟨⟨Z618,Z5001,Z7753,Z618⟩,⟨(R u96 Z1559 96),Z5689,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u112 Z2286 112),(R (R (R Z6480 u21 21) u85 85) u119 119),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨(R Z3262 u119 119),(R Z7238 u74 74),(R Z3262 u119 119),(R Z3262 u119 119)⟩⟩,⟨⟨Z775,Z5164,Z775,Z775⟩,⟨(R (R (R Z1815 u67 67) u97 97) u115 115),Z5824,(R (R (R Z1815 u67 67) u97 97) u115 115),(R (R (R Z1815 u67 67) u97 97) u115 115)⟩,⟨(R u48 Z2465 48),Z6668,(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3510,Z7346,Z3510,Z3510⟩⟩,⟨⟨(R (R Z1198 u85 85) u119 119),Z5362,(R (R Z1198 u85 85) u119 119),(R (R Z1198 u85 85) u119 119)⟩,⟨Z1968,Z6120,Z1968,Z1968⟩,⟨Z2791,Z6982,Z2791,Z2791⟩,⟨Z3759,Z7526,Z3759,Z3759⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u2 (R u1 Z40 1) 2),Z3764,Z7534,(R u2 (R u1 Z40 1) 2)⟩,⟨(R u32 Z1210 32),Z5374,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z1974,Z6138,Z1974,Z1974⟩,⟨Z2802,Z6993,Z2802,Z2802⟩⟩,⟨⟨Z356,Z4757,(R (R Z7650 u21 21) u85 85),Z356⟩,⟨Z1402,Z5540,Z1402,Z1402⟩,⟨Z2146,Z6320,Z2146,Z2146⟩,⟨(R Z3050 u115 115),(R Z7177 u74 74),(R Z3050 u115 115),(R Z3050 u115 115)⟩⟩,⟨⟨(R (R Z639 u5 5) u9 9),Z5028,Z7768,(R (R Z639 u5 5) u9 9)⟩,⟨(R u32 Z1576 32),Z5701,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2308,(R (R Z6486 u21 21) u85 85),Z2308,Z2308⟩,⟨(R u48 (R u32 Z3284 32) 48),(R Z7243 u74 74),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5178,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1821,Z5832,Z1821,Z1821⟩,⟨(R u112 Z2472 112),Z6682,(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3533,Z7361,Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3828,(R (R Z7569 u21 21) u85 85),(R u65 Z225 65)⟩,⟨Z1254,Z5422,Z1254,Z1254⟩,⟨Z2010,(R Z6184 u74 74),Z2010,Z2010⟩,⟨(R Z2888 u119 119),(R Z7048 u74 74),(R Z2888 u119 119),(R Z2888 u119 119)⟩⟩,⟨⟨(R u2 Z470 2),Z4819,(R (R Z7666 u21 21) u85 85),(R u2 Z470 2)⟩,⟨(R u32 Z1430 32),Z5567,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R Z2188 u74 74),Z6372,(R Z2188 u74 74),(R Z2188 u74 74)⟩,⟨Z3104,(R Z7193 u74 74),Z3104,Z3104⟩⟩,⟨⟨Z665,Z5067,Z665,Z665⟩,⟨(R u32 Z1632 32),Z5733,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨Z2343,Z6542,Z2343,Z2343⟩,⟨Z3385,(R Z7267 u74 74),Z3385,Z3385⟩⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z5223,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨Z1858,Z5861,Z1858,Z1858⟩,⟨Z2628,Z6890,Z2628,Z2628⟩,⟨Z3616,Z7415,Z3616,Z3616⟩⟩⟩,⟨⟨⟨Z283,Z3861,(R Z7593 u119 119),Z283⟩,⟨Z1314,Z5484,Z1314,Z1314⟩,⟨(R u48 Z2048 48),(R (R Z6218 u74 74) u119 119),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2958,Z7100,Z2958,Z2958⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z4904,(R (R (R Z7682 u21 21) u85 85) u119 119),(R (R Z534 u3 3) u9 9)⟩,⟨Z1476,Z5585,Z1476,Z1476⟩,⟨Z2229,(R Z6434 u119 119),Z2229,Z2229⟩,⟨Z3166,(R Z7210 u74 74),Z3166,Z3166⟩⟩,⟨⟨Z697,Z5107,Z697,Z697⟩,⟨(R u96 Z1654 96),Z5758,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2378 112),(R Z6586 u119 119),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3428,(R Z7291 u74 74),Z3428,Z3428⟩⟩,⟨⟨Z1019,Z5264,Z1019,Z1019⟩,⟨(R Z1919 u97 97),Z5930,(R Z1919 u97 97),(R Z1919 u97 97)⟩,⟨(R (R Z2678 u114 114) u115 115),(R (R Z6920 u21 21) u85 85),(R (R Z2678 u114 114) u115 115),(R (R Z2678 u114 114) u115 115)⟩,⟨Z3658,Z7446,Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R (R Z323 u3 3) u5 5),Z3879,(R (R Z7634 u21 21) u85 85),(R (R Z323 u3 3) u5 5)⟩,⟨(R Z1359 u74 74),Z5521,(R Z1359 u74 74),(R Z1359 u74 74)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),Z6270,(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨Z3006,Z7126,Z3006,Z3006⟩⟩,⟨⟨(R Z562 u67 67),Z4930,(R Z7723 u119 119),(R Z562 u67 67)⟩,⟨(R u32 Z1531 32),Z5648,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u48 Z2259 48),(R (R Z6462 u21 21) u85 85),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3224,(R (R (R Z7227 u21 21) u74 74) u85 85),Z3224,Z3224⟩⟩,⟨⟨Z745,Z5141,Z745,Z745⟩,⟨Z1765,Z5807,Z1765,Z1765⟩,⟨(R u112 Z2431 112),Z6632,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3460,(R (R Z7332 u21 21) u85 85),Z3460,Z3460⟩⟩,⟨⟨(R Z1143 u85 85),Z5303,(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨Z1954,Z6080,Z1954,Z1954⟩,⟨Z2774,(R (R Z6971 u21 21) u85 85),Z2774,Z2774⟩,⟨Z3706,(R (R Z7510 u21 21) u85 85),Z3706,Z3706⟩⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z44 1) 2),Z3771,(R Z7542 u119 119),(R u2 (R u1 Z44 1) 2)⟩,⟨(R u32 Z1219 32),Z5389,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z1988,Z6148,Z1988,Z1988⟩,⟨(R Z2810 u51 51),Z7009,(R Z2810 u51 51),(R Z2810 u51 51)⟩⟩,⟨⟨(R Z378 u4 4),Z4763,(R (R Z7654 u21 21) u85 85),(R Z378 u4 4)⟩,⟨Z1407,Z5548,Z1407,Z1407⟩,⟨Z2155,(R Z6336 u119 119),Z2155,Z2155⟩,⟨Z3066,(R Z7181 u74 74),Z3066,Z3066⟩⟩,⟨⟨Z645,Z5053,(R Z7787 u119 119),Z645⟩,⟨(R u32 Z1580 32),Z5705,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨Z2315,(R (R Z6492 u21 21) u85 85),Z2315,Z2315⟩,⟨(R u112 (R u96 Z3310 96) 112),(R Z7250 u74 74),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5185,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R Z1843 u4 4),Z5837,(R Z1843 u4 4),(R Z1843 u4 4)⟩,⟨(R u112 Z2476 112),(R Z6692 u119 119),(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3559,(R Z7392 u119 119),Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3832,(R (R Z7573 u21 21) u85 85),(R u65 Z238 65)⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z5434,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨Z2021,(R Z6192 u74 74),Z2021,Z2021⟩,⟨(R u121 (R u113 Z2921 113) 121),Z7055,(R u121 (R u113 Z2921 113) 121),(R u121 (R u113 Z2921 113) 121)⟩⟩,⟨⟨(R u2 Z474 2),Z4848,(R (R Z7670 u21 21) u85 85),(R u2 Z474 2)⟩,⟨(R u96 Z1444 96),Z5571,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2201,Z6399,Z2201,Z2201⟩,⟨Z3109,(R Z7197 u74 74),Z3109,Z3109⟩⟩,⟨⟨Z669,Z5071,Z669,Z669⟩,⟨(R u32 Z1640 32),Z5742,(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨(R u48 Z2350 48),(R Z6554 u119 119),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3394,(R Z7272 u74 74),Z3394,Z3394⟩⟩,⟨⟨(R (R Z983 u67 67) u81 81),Z5231,(R (R Z983 u67 67) u81 81),(R (R Z983 u67 67) u81 81)⟩,⟨(R u68 Z1864 68),Z5865,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2648,(R Z6904 u74 74),Z2648,Z2648⟩,⟨Z3620,(R (R Z7424 u21 21) u85 85),Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z293,Z3866,Z7604,Z293⟩,⟨Z1324,Z5499,Z1324,Z1324⟩,⟨(R u112 Z2064 112),(R Z6226 u74 74),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R (R Z2967 u50 50) u57 57),(R (R Z7108 u21 21) u85 85),(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩⟩,⟨⟨Z539,Z4911,(R (R Z7686 u21 21) u85 85),Z539⟩,⟨Z1485,Z5603,Z1485,Z1485⟩,⟨Z2233,Z6446,Z2233,Z2233⟩,⟨Z3179,(R Z7214 u74 74),Z3179,Z3179⟩⟩,⟨⟨Z721,Z5114,Z721,Z721⟩,⟨(R u96 Z1658 96),Z5765,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2389 112),Z6600,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3436,Z7305,Z3436,Z3436⟩⟩,⟨⟨Z1030,Z5272,Z1030,Z1030⟩,⟨Z1924,Z5951,Z1924,Z1924⟩,⟨(R u49 Z2687 49),Z6948,(R u49 Z2687 49),(R u49 Z2687 49)⟩,⟨Z3666,Z7492,Z3666,Z3666⟩⟩⟩,⟨⟨⟨Z335,Z3883,(R (R Z7638 u21 21) u85 85),Z335⟩,⟨Z1371,Z5526,Z1371,Z1371⟩,⟨Z2113,(R Z6278 u119 119),Z2113,Z2113⟩,⟨(R (R Z3021 u51 51) u57 57),Z7136,(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩⟩,⟨⟨Z569,Z4957,Z7741,Z569⟩,⟨(R u32 Z1535 32),Z5661,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u112 Z2269 112),(R (R Z6468 u21 21) u85 85),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3233,(R (R (R Z7231 u21 21) u74 74) u85 85),Z3233,Z3233⟩⟩,⟨⟨Z749,Z5145,Z749,Z749⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z5813,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2435 112),Z6644,(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3496,(R (R Z7336 u21 21) u85 85),Z3496,Z3496⟩⟩,⟨⟨Z1167,Z5307,Z1167,Z1167⟩,⟨Z1958,Z6092,Z1958,Z1958⟩,⟨(R (R Z2781 u114 114) u117 117),(R (R Z6975 u21 21) u85 85),(R (R Z2781 u114 114) u117 117),(R (R Z2781 u114 114) u117 117)⟩,⟨Z3722,Z7514,Z3722,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨(R u68 Z186 68),Z3794,Z7551,(R u68 Z186 68)⟩,⟨(R u96 Z1235 96),Z5405,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z1992,Z6164,Z1992,Z1992⟩,⟨Z2852,Z7015,Z2852,Z2852⟩⟩,⟨⟨Z403,Z4778,(R (R Z7658 u21 21) u85 85),Z403⟩,⟨Z1411,Z5557,Z1411,Z1411⟩,⟨Z2164,Z6348,Z2164,Z2164⟩,⟨Z3075,(R Z7185 u74 74),Z3075,Z3075⟩⟩,⟨⟨Z651,Z5058,Z7811,Z651⟩,⟨(R u96 Z1600 96),Z5720,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨Z2330,Z6508,Z2330,Z2330⟩,⟨Z3328,(R Z7255 u74 74),Z3328,Z3328⟩⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z5191,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨Z1847,Z5852,Z1847,Z1847⟩,⟨(R u112 Z2480 112),(R Z6700 u119 119),(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3566,Z7400,Z3566,Z3566⟩⟩⟩,⟨⟨⟨Z261,Z3852,(R (R Z7577 u21 21) u85 85),Z261⟩,⟨(R u121 Z1287 121),Z5453,(R u121 Z1287 121),(R u121 Z1287 121)⟩,⟨(R Z2028 u119 119),(R Z6200 u74 74),(R Z2028 u119 119),(R Z2028 u119 119)⟩,⟨(R u121 (R u113 Z2930 113) 121),(R (R Z7070 u21 21) u85 85),(R u121 (R u113 Z2930 113) 121),(R u121 (R u113 Z2930 113) 121)⟩⟩,⟨⟨(R u2 Z479 2),Z4878,(R (R (R Z7674 u21 21) u85 85) u119 119),(R u2 Z479 2)⟩,⟨(R u96 Z1451 96),Z5577,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2205,Z6406,Z2205,Z2205⟩,⟨(R Z3127 u57 57),(R Z7202 u74 74),(R Z3127 u57 57),(R Z3127 u57 57)⟩⟩,⟨⟨Z677,Z5087,Z677,Z677⟩,⟨(R u96 Z1645 96),Z5746,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2360 48),Z6564,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3412,(R Z7278 u74 74),Z3412,Z3412⟩⟩,⟨⟨Z989,Z5247,Z989,Z989⟩,⟨(R (R Z1893 u5 5) u33 33),Z5869,(R (R Z1893 u5 5) u33 33),(R (R Z1893 u5 5) u33 33)⟩,⟨(R (R Z2652 u50 50) u51 51),(R Z6908 u74 74),(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,⟨Z3645,(R (R Z7428 u21 21) u85 85),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R Z298 u66 66),Z3871,Z7613,(R Z298 u66 66)⟩,⟨Z1333,Z5505,Z1333,Z1333⟩,⟨(R u112 Z2071 112),Z6240,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R u121 Z2978 121),(R (R Z7112 u21 21) u85 85),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z545,Z4916,Z7690,Z545⟩,⟨Z1515,Z5624,Z1515,Z1515⟩,⟨Z2238,(R (R Z6452 u21 21) u85 85),Z2238,Z2238⟩,⟨Z3184,(R Z7218 u74 74),Z3184,Z3184⟩⟩,⟨⟨Z736,Z5125,Z736,Z736⟩,⟨(R u2 Z1727 2),Z5778,(R u2 Z1727 2),(R u2 Z1727 2)⟩,⟨(R u48 Z2405 48),Z6612,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3446,Z7309,Z3446,Z3446⟩⟩,⟨⟨Z1114,Z5283,Z1114,Z1114⟩,⟨Z1932,Z6044,Z1932,Z1932⟩,⟨Z2734,Z6952,Z2734,Z2734⟩,⟨Z3675,(R (R Z7502 u21 21) u85 85),Z3675,Z3675⟩⟩⟩,⟨⟨⟨Z342,Z4734,(R (R Z7642 u21 21) u85 85),Z342⟩,⟨Z1380,Z5531,Z1380,Z1380⟩,⟨(R u121 Z2125 121),Z6290,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z3028 121),(R Z7154 u119 119),(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R Z591 u4 4),Z4982,(R Z7750 u119 119),(R Z591 u4 4)⟩,⟨(R u96 Z1556 96),Z5679,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u112 Z2279 112),(R (R Z6476 u21 21) u85 85),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨(R Z3258 u119 119),(R (R (R Z7235 u21 21) u74 74) u85 85),(R Z3258 u119 119),(R Z3258 u119 119)⟩⟩,⟨⟨Z772,Z5160,Z772,Z772⟩,⟨(R (R Z1812 u97 97) u115 115),Z5819,(R (R Z1812 u97 97) u115 115),(R (R Z1812 u97 97) u115 115)⟩,⟨(R u48 Z2457 48),Z6656,(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3505,(R (R Z7341 u21 21) u85 85),Z3505,Z3505⟩⟩,⟨⟨(R Z1195 u85 85),Z5330,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨Z1963,Z6112,Z1963,Z1963⟩,⟨(R Z2786 u114 114),(R (R Z6979 u21 21) u85 85),(R Z2786 u114 114),(R Z2786 u114 114)⟩,⟨Z3739,Z7523,Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨(R u68 (R (R Z190 u66 66) u67 67) 68),Z3821,(R Z7562 u119 119),(R u68 (R (R Z190 u66 66) u67 67) 68)⟩,⟨(R u96 Z1242 96),Z5410,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z1997,(R Z6176 u74 74),Z1997,Z1997⟩,⟨Z2865,(R (R (R Z7041 u21 21) u74 74) u85 85),Z2865,Z2865⟩⟩,⟨⟨(R u65 Z449 65),Z4804,(R (R Z7662 u21 21) u85 85),(R u65 Z449 65)⟩,⟨(R u32 Z1420 32),Z5562,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2179,(R (R Z6356 u21 21) u85 85),Z2179,Z2179⟩,⟨Z3086,(R Z7189 u74 74),Z3086,Z3086⟩⟩,⟨⟨Z657,Z5063,(R Z7845 u119 119),Z657⟩,⟨(R u96 Z1606 96),Z5727,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨Z2338,Z6528,Z2338,Z2338⟩,⟨Z3337,(R Z7260 u74 74),Z3337,Z3337⟩⟩,⟨⟨(R (R (R Z933 u66 66) u81 81) u114 114),Z5211,(R (R (R Z933 u66 66) u81 81) u114 114),(R (R (R Z933 u66 66) u81 81) u114 114)⟩,⟨(R u68 Z1853 68),Z5857,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u112 Z2484 112),Z6710,(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3579,(R Z7407 u119 119),Z3579,Z3579⟩⟩⟩,⟨⟨⟨Z276,Z3857,(R Z7584 u119 119),Z276⟩,⟨(R Z1301 u81 81),Z5464,(R Z1301 u81 81),(R Z1301 u81 81)⟩,⟨(R u48 Z2041 48),(R Z6208 u74 74),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R u121 (R u113 Z2937 113) 121),Z7085,(R u121 (R u113 Z2937 113) 121),(R u121 (R u113 Z2937 113) 121)⟩⟩,⟨⟨Z519,Z4898,(R (R (R Z7678 u21 21) u85 85) u119 119),Z519⟩,⟨(R u96 Z1458 96),Z5581,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2212,Z6420,Z2212,Z2212⟩,⟨(R u121 Z3132 121),(R Z7206 u74 74),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z689,Z5098,Z689,Z689⟩,⟨(R u96 Z1650 96),Z5750,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u48 Z2364 48),Z6574,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3422,(R Z7286 u74 74),Z3422,Z3422⟩⟩,⟨⟨(R Z1014 u4 4),Z5259,(R Z1014 u4 4),(R Z1014 u4 4)⟩,⟨Z1899,Z5879,Z1899,Z1899⟩,⟨Z2674,(R Z6912 u74 74),Z2674,Z2674⟩,⟨Z3652,(R (R Z7432 u21 21) u85 85),Z3652,Z3652⟩⟩⟩,⟨⟨⟨Z309,Z3875,(R Z7623 u119 119),Z309⟩,⟨Z1351,Z5510,Z1351,Z1351⟩,⟨Z2083,(R (R Z6248 u21 21) u85 85),Z2083,Z2083⟩,⟨Z2991,(R (R Z7116 u21 21) u85 85),Z2991,Z2991⟩⟩,⟨⟨Z554,Z4921,Z7704,Z554⟩,⟨(R u32 Z1520 32),Z5643,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u48 Z2249 48),(R (R Z6457 u21 21) u85 85),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3208,(R Z7222 u74 74),Z3208,Z3208⟩⟩,⟨⟨Z740,Z5133,Z740,Z740⟩,⟨(R (R Z1759 u97 97) u114 114),Z5792,(R (R Z1759 u97 97) u114 114),(R (R Z1759 u97 97) u114 114)⟩,⟨(R u48 Z2410 48),Z6620,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3452,(R Z7316 u119 119),Z3452,Z3452⟩⟩,⟨⟨Z1133,Z5291,Z1133,Z1133⟩,⟨Z1948,Z6062,Z1948,Z1948⟩,⟨Z2754,Z6964,Z2754,Z2754⟩,⟨Z3699,(R (R Z7506 u21 21) u85 85),Z3699,Z3699⟩⟩⟩,⟨⟨⟨(R Z349 u67 67),Z4746,(R (R Z7646 u21 21) u85 85),(R Z349 u67 67)⟩,⟨Z1394,Z5536,Z1394,Z1394⟩,⟨Z2138,(R (R Z6301 u21 21) u85 85),Z2138,Z2138⟩,⟨Z3035,(R Z7173 u74 74),Z3035,Z3035⟩⟩,⟨⟨Z621,Z5005,(R Z7755 u119 119),Z621⟩,⟨(R u96 Z1560 96),Z5692,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u112 Z2287 112),(R (R Z6481 u21 21) u85 85),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3264,(R Z7239 u74 74),Z3264,Z3264⟩⟩,⟨⟨Z777,Z5167,Z777,Z777⟩,⟨(R (R (R Z1817 u67 67) u97 97) u115 115),Z5826,(R (R (R Z1817 u67 67) u97 97) u115 115),(R (R (R Z1817 u67 67) u97 97) u115 115)⟩,⟨(R u48 Z2466 48),Z6670,(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3512,Z7352,Z3512,Z3512⟩⟩,⟨⟨(R Z1199 u119 119),Z5368,(R Z1199 u119 119),(R Z1199 u119 119)⟩,⟨Z1969,(R (R Z6121 u21 21) u85 85),Z1969,Z1969⟩,⟨Z2795,Z6983,Z2795,Z2795⟩,⟨Z3760,(R Z7527 u119 119),Z3760,Z3760⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u2 (R u1 Z41 1) 2),Z3765,(R Z7535 u119 119),(R u2 (R u1 Z41 1) 2)⟩,⟨(R u32 Z1215 32),Z5376,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z1976,Z6140,Z1976,Z1976⟩,⟨Z2807,Z6994,Z2807,Z2807⟩⟩,⟨⟨Z357,Z4758,(R (R Z7651 u21 21) u85 85),Z357⟩,⟨Z1403,Z5541,Z1403,Z1403⟩,⟨Z2152,Z6324,Z2152,Z2152⟩,⟨Z3052,(R Z7178 u74 74),Z3052,Z3052⟩⟩,⟨⟨(R (R Z640 u5 5) u9 9),Z5046,Z7771,(R (R Z640 u5 5) u9 9)⟩,⟨(R u32 Z1577 32),Z5702,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨Z2312,(R (R Z6488 u21 21) u85 85),Z2312,Z2312⟩,⟨(R u112 (R u96 Z3300 96) 112),(R (R Z7244 u74 74) u119 119),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5182,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1824,Z5833,Z1824,Z1824⟩,⟨(R u112 Z2473 112),Z6684,(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3536,Z7381,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3829,(R (R Z7570 u21 21) u85 85),(R u65 Z227 65)⟩,⟨Z1255,Z5427,Z1255,Z1255⟩,⟨Z2014,(R (R (R Z6185 u21 21) u74 74) u85 85),Z2014,Z2014⟩,⟨(R Z2890 u119 119),(R (R Z7049 u74 74) u119 119),(R Z2890 u119 119),(R Z2890 u119 119)⟩⟩,⟨⟨Z471,Z4821,(R (R Z7667 u21 21) u85 85),Z471⟩,⟨(R u32 Z1431 32),Z5568,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2189,Z6380,Z2189,Z2189⟩,⟨Z3105,(R Z7194 u74 74),Z3105,Z3105⟩⟩,⟨⟨Z666,Z5068,Z666,Z666⟩,⟨(R u32 Z1633 32),Z5738,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨Z2344,Z6544,Z2344,Z2344⟩,⟨Z3388,(R (R Z7268 u74 74) u119 119),Z3388,Z3388⟩⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z5224,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨(R u68 Z1859 68),Z5862,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2645,(R Z6901 u74 74),Z2645,Z2645⟩,⟨Z3617,Z7416,Z3617,Z3617⟩⟩⟩,⟨⟨⟨Z287,Z3862,Z7595,Z287⟩,⟨Z1315,Z5487,Z1315,Z1315⟩,⟨(R u48 Z2050 48),(R (R Z6220 u74 74) u119 119),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2959,(R Z7103 u119 119),Z2959,Z2959⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z4905,(R (R (R Z7683 u21 21) u85 85) u119 119),(R (R Z536 u3 3) u9 9)⟩,⟨Z1478,Z5586,Z1478,Z1478⟩,⟨Z2230,(R Z6436 u119 119),Z2230,Z2230⟩,⟨Z3167,(R (R Z7211 u74 74) u119 119),Z3167,Z3167⟩⟩,⟨⟨Z706,Z5108,Z706,Z706⟩,⟨(R u96 Z1655 96),Z5759,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2385 112),(R Z6588 u119 119),(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3432,(R Z7292 u74 74),Z3432,Z3432⟩⟩,⟨⟨(R u68 Z1025 68),Z5265,(R u68 Z1025 68),(R u68 Z1025 68)⟩,⟨(R (R Z1920 u97 97) u117 117),Z5943,(R (R Z1920 u97 97) u117 117),(R (R Z1920 u97 97) u117 117)⟩,⟨(R Z2680 u114 114),Z6922,(R Z2680 u114 114),(R Z2680 u114 114)⟩,⟨Z3660,(R Z7483 u119 119),Z3660,Z3660⟩⟩⟩,⟨⟨⟨(R (R Z326 u3 3) u5 5),Z3880,(R (R Z7635 u21 21) u85 85),(R (R Z326 u3 3) u5 5)⟩,⟨Z1360,Z5522,Z1360,Z1360⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),Z6272,(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨Z3009,Z7127,Z3009,Z3009⟩⟩,⟨⟨(R Z563 u67 67),Z4932,(R Z7727 u119 119),(R Z563 u67 67)⟩,⟨(R u32 Z1532 32),Z5649,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u48 Z2260 48),(R (R Z6464 u21 21) u85 85),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3225,(R (R (R Z7228 u21 21) u74 74) u85 85),Z3225,Z3225⟩⟩,⟨⟨Z746,Z5142,Z746,Z746⟩,⟨Z1770,Z5810,Z1770,Z1770⟩,⟨(R u112 Z2432 112),Z6636,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3462,(R (R Z7333 u21 21) u85 85),Z3462,Z3462⟩⟩,⟨⟨(R Z1145 u85 85),Z5304,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨Z1955,Z6084,Z1955,Z1955⟩,⟨Z2775,(R (R Z6972 u21 21) u85 85),Z2775,Z2775⟩,⟨Z3708,(R (R Z7511 u21 21) u85 85),Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z45 1) 2),Z3773,Z7545,(R u2 (R u1 Z45 1) 2)⟩,⟨(R u32 Z1221 32),Z5393,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z1989,(R Z6154 u119 119),Z1989,Z1989⟩,⟨(R Z2813 u51 51),(R Z7012 u119 119),(R Z2813 u51 51),(R Z2813 u51 51)⟩⟩,⟨⟨(R Z379 u4 4),Z4767,(R (R Z7655 u21 21) u85 85),(R Z379 u4 4)⟩,⟨Z1408,Z5549,Z1408,Z1408⟩,⟨Z2156,Z6338,Z2156,Z2156⟩,⟨Z3067,(R Z7182 u74 74),Z3067,Z3067⟩⟩,⟨⟨Z647,Z5055,Z7789,Z647⟩,⟨(R u32 Z1581 32),Z5706,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨Z2319,Z6496,Z2319,Z2319⟩,⟨Z3320,(R Z7251 u74 74),Z3320,Z3320⟩⟩,⟨⟨Z883,Z5186,Z883,Z883⟩,⟨(R Z1844 u4 4),Z5842,(R Z1844 u4 4),(R Z1844 u4 4)⟩,⟨(R u112 Z2477 112),(R Z6694 u119 119),(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3560,(R Z7393 u119 119),Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R Z244 u85 85),Z3842,(R (R (R Z7574 u21 21) u85 85) u119 119),(R Z244 u85 85)⟩,⟨Z1281,Z5436,Z1281,Z1281⟩,⟨(R Z2024 u119 119),(R Z6194 u74 74),(R Z2024 u119 119),(R Z2024 u119 119)⟩,⟨(R u121 (R u113 Z2924 113) 121),(R (R Z7056 u21 21) u85 85),(R u121 (R u113 Z2924 113) 121),(R u121 (R u113 Z2924 113) 121)⟩⟩,⟨⟨Z475,Z4854,(R (R Z7671 u21 21) u85 85),Z475⟩,⟨(R u96 Z1445 96),Z5574,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2202,(R (R Z6401 u21 21) u85 85),Z2202,Z2202⟩,⟨Z3115,(R (R Z7198 u74 74) u119 119),Z3115,Z3115⟩⟩,⟨⟨Z670,Z5072,Z670,Z670⟩,⟨(R u32 Z1642 32),Z5743,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2351 48),(R Z6556 u119 119),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3395,(R Z7273 u74 74),Z3395,Z3395⟩⟩,⟨⟨(R (R (R Z985 u67 67) u81 81) u115 115),Z5236,(R (R (R Z985 u67 67) u81 81) u115 115),(R (R (R Z985 u67 67) u81 81) u115 115)⟩,⟨Z1865,Z5866,Z1865,Z1865⟩,⟨(R (R Z2649 u50 50) u51 51),(R (R (R Z6905 u21 21) u74 74) u85 85),(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩,⟨Z3632,(R (R Z7425 u21 21) u85 85),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R Z294 u66 66),Z3868,Z7605,(R Z294 u66 66)⟩,⟨Z1327,Z5501,Z1327,Z1327⟩,⟨(R u112 Z2065 112),(R Z6228 u74 74),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R (R Z2968 u50 50) u57 57),(R (R Z7109 u21 21) u85 85),(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩⟩,⟨⟨Z541,Z4913,(R (R Z7687 u21 21) u85 85),Z541⟩,⟨Z1511,Z5608,Z1511,Z1511⟩,⟨Z2235,Z6448,Z2235,Z2235⟩,⟨Z3180,(R (R (R Z7215 u21 21) u74 74) u85 85),Z3180,Z3180⟩⟩,⟨⟨(R Z723 u74 74),Z5116,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨Z1712,Z5767,Z1712,Z1712⟩,⟨(R u48 Z2402 48),Z6602,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3437,Z7306,Z3437,Z3437⟩⟩,⟨⟨(R u68 Z1031 68),Z5276,(R u68 Z1031 68),(R u68 Z1031 68)⟩,⟨Z1927,Z6032,Z1927,Z1927⟩,⟨(R u49 Z2692 49),Z6949,(R u49 Z2692 49),(R u49 Z2692 49)⟩,⟨Z3668,Z7498,Z3668,Z3668⟩⟩⟩,⟨⟨⟨Z336,Z3885,(R (R (R Z7639 u21 21) u85 85) u119 119),Z336⟩,⟨Z1374,Z5528,Z1374,Z1374⟩,⟨Z2116,Z6282,Z2116,Z2116⟩,⟨(R (R Z3023 u51 51) u57 57),Z7145,(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨(R Z586 u4 4),Z4962,Z7746,(R Z586 u4 4)⟩,⟨(R u96 Z1546 96),Z5662,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u112 Z2273 112),(R (R Z6469 u21 21) u85 85),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3234,(R (R (R Z7232 u21 21) u74 74) u85 85),Z3234,Z3234⟩⟩,⟨⟨Z761,Z5146,Z761,Z761⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z5814,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2436 112),Z6648,(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3500,(R (R Z7338 u21 21) u85 85),Z3500,Z3500⟩⟩,⟨⟨Z1168,Z5308,Z1168,Z1168⟩,⟨Z1959,Z6098,Z1959,Z1959⟩,⟨(R (R Z2782 u114 114) u117 117),(R (R Z6976 u21 21) u85 85),(R (R Z2782 u114 114) u117 117),(R (R Z2782 u114 114) u117 117)⟩,⟨Z3724,Z7515,Z3724,Z3724⟩⟩⟩⟩,⟨⟨⟨⟨(R u68 Z187 68),Z3810,(R Z7553 u119 119),(R u68 Z187 68)⟩,⟨(R u96 Z1236 96),Z5407,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z1993,Z6168,Z1993,Z1993⟩,⟨Z2853,(R Z7038 u74 74),Z2853,Z2853⟩⟩,⟨⟨(R u65 Z443 65),Z4779,(R (R Z7659 u21 21) u85 85),(R u65 Z443 65)⟩,⟨Z1412,Z5558,Z1412,Z1412⟩,⟨Z2167,Z6352,Z2167,Z2167⟩,⟨Z3077,(R Z7186 u74 74),Z3077,Z3077⟩⟩,⟨⟨Z652,Z5060,Z7816,Z652⟩,⟨(R u96 Z1601 96),Z5721,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨Z2332,Z6512,Z2332,Z2332⟩,⟨Z3331,(R Z7256 u74 74),Z3331,Z3331⟩⟩,⟨⟨Z920,Z5192,Z920,Z920⟩,⟨(R u68 Z1848 68),Z5853,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u112 Z2481 112),Z6702,(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3572,Z7401,Z3572,Z3572⟩⟩⟩,⟨⟨⟨Z262,Z3854,Z7578,Z262⟩,⟨(R u121 Z1290 121),Z5455,(R u121 Z1290 121),(R u121 Z1290 121)⟩,⟨(R u48 Z2035 48),(R Z6202 u74 74),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R u121 (R u113 Z2933 113) 121),Z7071,(R u121 (R u113 Z2933 113) 121),(R u121 (R u113 Z2933 113) 121)⟩⟩,⟨⟨(R Z482 u9 9),Z4879,(R (R Z7675 u21 21) u85 85),(R Z482 u9 9)⟩,⟨(R u96 Z1452 96),Z5578,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2206,Z6408,Z2206,Z2206⟩,⟨(R Z3128 u57 57),(R (R (R Z7203 u21 21) u74 74) u85 85),(R Z3128 u57 57),(R Z3128 u57 57)⟩⟩,⟨⟨Z678,Z5091,Z678,Z678⟩,⟨(R u96 Z1646 96),Z5747,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2361 48),Z6568,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3413,(R (R Z7279 u74 74) u119 119),Z3413,Z3413⟩⟩,⟨⟨Z990,Z5253,Z990,Z990⟩,⟨(R (R Z1894 u5 5) u33 33),Z5870,(R (R Z1894 u5 5) u33 33),(R (R Z1894 u5 5) u33 33)⟩,⟨Z2671,(R Z6909 u74 74),Z2671,Z2671⟩,⟨Z3647,(R (R Z7429 u21 21) u85 85),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R Z299 u66 66),Z3872,(R Z7614 u119 119),(R Z299 u66 66)⟩,⟨Z1335,Z5506,Z1335,Z1335⟩,⟨(R u112 Z2073 112),Z6244,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z2984,(R (R Z7113 u21 21) u85 85),Z2984,Z2984⟩⟩,⟨⟨Z548,Z4917,(R Z7693 u119 119),Z548⟩,⟨(R Z1516 u85 85),Z5628,(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨Z2240,(R (R Z6453 u21 21) u85 85),Z2240,Z2240⟩,⟨Z3189,(R Z7219 u74 74),Z3189,Z3189⟩⟩,⟨⟨Z737,Z5126,Z737,Z737⟩,⟨(R u2 Z1730 2),Z5779,(R u2 Z1730 2),(R u2 Z1730 2)⟩,⟨(R u48 Z2407 48),(R Z6614 u119 119),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3447,Z7310,Z3447,Z3447⟩⟩,⟨⟨(R Z1116 u21 21),Z5284,(R Z1116 u21 21),(R Z1116 u21 21)⟩,⟨Z1934,(R (R Z6053 u21 21) u85 85),Z1934,Z1934⟩,⟨Z2748,(R (R Z6959 u21 21) u85 85),Z2748,Z2748⟩,⟨Z3677,(R (R Z7503 u21 21) u85 85),Z3677,Z3677⟩⟩⟩,⟨⟨⟨Z346,Z4738,(R (R Z7643 u21 21) u85 85),Z346⟩,⟨Z1381,Z5532,Z1381,Z1381⟩,⟨(R u121 Z2128 121),Z6292,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z3029 121),Z7156,(R u121 Z3029 121),(R u121 Z3029 121)⟩⟩,⟨⟨(R u68 Z600 68),Z4984,Z7751,(R u68 Z600 68)⟩,⟨(R u96 Z1557 96),Z5680,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u112 Z2280 112),(R (R (R Z6477 u21 21) u85 85) u119 119),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3260,(R (R (R Z7236 u21 21) u74 74) u85 85),Z3260,Z3260⟩⟩,⟨⟨Z773,Z5161,Z773,Z773⟩,⟨(R (R Z1813 u67 67) u97 97),Z5820,(R (R Z1813 u67 67) u97 97),(R (R Z1813 u67 67) u97 97)⟩,⟨(R u48 Z2461 48),(R Z6660 u119 119),(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3506,(R (R Z7342 u21 21) u85 85),Z3506,Z3506⟩⟩,⟨⟨(R (R Z1196 u85 85) u119 119),Z5336,(R (R Z1196 u85 85) u119 119),(R (R Z1196 u85 85) u119 119)⟩,⟨Z1966,Z6114,Z1966,Z1966⟩,⟨Z2789,(R (R Z6980 u21 21) u85 85),Z2789,Z2789⟩,⟨Z3756,Z7524,Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u68 (R (R Z191 u66 66) u67 67) 68),Z3823,(R Z7563 u119 119),(R u68 (R (R Z191 u66 66) u67 67) 68)⟩,⟨(R u96 Z1244 96),Z5411,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z1999,(R Z6178 u74 74),Z1999,Z1999⟩,⟨Z2866,(R Z7043 u74 74),Z2866,Z2866⟩⟩,⟨⟨(R u65 Z450 65),Z4809,(R (R (R Z7663 u21 21) u85 85) u119 119),(R u65 Z450 65)⟩,⟨(R u32 Z1424 32),Z5563,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2183,Z6362,Z2183,Z2183⟩,⟨Z3100,(R (R (R Z7190 u21 21) u74 74) u85 85),Z3100,Z3100⟩⟩,⟨⟨Z658,Z5064,(R Z7851 u119 119),Z658⟩,⟨(R u96 Z1608 96),Z5728,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨Z2339,Z6532,Z2339,Z2339⟩,⟨Z3339,(R (R Z7261 u74 74) u119 119),Z3339,Z3339⟩⟩,⟨⟨(R (R (R Z934 u66 66) u81 81) u114 114),Z5213,(R (R (R Z934 u66 66) u81 81) u114 114),(R (R (R Z934 u66 66) u81 81) u114 114)⟩,⟨(R u68 Z1854 68),Z5858,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u112 Z2485 112),Z6712,(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3613,(R (R Z7411 u21 21) u85 85),Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z277,Z3858,Z7587,Z277⟩,⟨Z1307,Z5473,Z1307,Z1307⟩,⟨(R u48 Z2044 48),(R Z6210 u74 74),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R u121 (R u113 Z2939 113) 121),Z7088,(R u121 (R u113 Z2939 113) 121),(R u121 (R u113 Z2939 113) 121)⟩⟩,⟨⟨Z522,Z4900,(R (R Z7679 u21 21) u85 85),Z522⟩,⟨Z1466,Z5582,Z1466,Z1466⟩,⟨Z2217,Z6422,Z2217,Z2217⟩,⟨(R Z3155 u117 117),(R Z7207 u74 74),(R Z3155 u117 117),(R Z3155 u117 117)⟩⟩,⟨⟨Z690,Z5100,Z690,Z690⟩,⟨(R u96 Z1651 96),Z5751,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2375 112),Z6580,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3424,(R (R Z7287 u74 74) u119 119),Z3424,Z3424⟩⟩,⟨⟨(R Z1015 u4 4),Z5261,(R Z1015 u4 4),(R Z1015 u4 4)⟩,⟨Z1901,(R (R Z5906 u21 21) u85 85),Z1901,Z1901⟩,⟨(R (R Z2675 u114 114) u115 115),(R (R Z6913 u74 74) u119 119),(R (R Z2675 u114 114) u115 115),(R (R Z2675 u114 114) u115 115)⟩,⟨Z3653,(R (R Z7433 u21 21) u85 85),Z3653,Z3653⟩⟩⟩,⟨⟨⟨Z310,Z3876,Z7624,Z310⟩,⟨(R Z1354 u74 74),Z5517,(R Z1354 u74 74),(R Z1354 u74 74)⟩,⟨Z2084,Z6252,Z2084,Z2084⟩,⟨(R Z2998 u114 114),(R (R Z7117 u21 21) u85 85),(R Z2998 u114 114),(R Z2998 u114 114)⟩⟩,⟨⟨Z557,Z4922,Z7705,Z557⟩,⟨(R u32 Z1521 32),Z5644,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u48 Z2253 48),(R (R Z6458 u21 21) u85 85),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3210,(R Z7224 u74 74),Z3210,Z3210⟩⟩,⟨⟨Z741,Z5137,Z741,Z741⟩,⟨(R (R (R Z1761 u66 66) u97 97) u114 114),Z5794,(R (R (R Z1761 u66 66) u97 97) u114 114),(R (R (R Z1761 u66 66) u97 97) u114 114)⟩,⟨(R u48 Z2411 48),Z6622,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3454,(R (R Z7320 u21 21) u85 85),Z3454,Z3454⟩⟩,⟨⟨Z1138,Z5293,Z1138,Z1138⟩,⟨Z1950,Z6064,Z1950,Z1950⟩,⟨(R Z2755 u50 50),Z6968,(R Z2755 u50 50),(R Z2755 u50 50)⟩,⟨Z3701,(R (R Z7507 u21 21) u85 85),Z3701,Z3701⟩⟩⟩,⟨⟨⟨(R Z351 u67 67),Z4750,(R (R Z7647 u21 21) u85 85),(R Z351 u67 67)⟩,⟨Z1396,Z5537,Z1396,Z1396⟩,⟨Z2141,(R (R Z6302 u21 21) u85 85),Z2141,Z2141⟩,⟨(R u121 Z3037 121),(R Z7174 u74 74),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨Z622,Z5007,Z7757,Z622⟩,⟨(R u32 Z1573 32),Z5697,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2295,(R (R Z6482 u21 21) u85 85),Z2295,Z2295⟩,⟨(R u48 (R u32 Z3274 32) 48),(R Z7240 u74 74),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5171,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1818,Z5827,Z1818,Z1818⟩,⟨(R u48 Z2467 48),Z6672,(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3514,Z7355,Z3514,Z3514⟩⟩,⟨⟨(R (R Z1200 u85 85) u119 119),Z5371,(R (R Z1200 u85 85) u119 119),(R (R Z1200 u85 85) u119 119)⟩,⟨Z1970,(R (R Z6122 u21 21) u85 85),Z1970,Z1970⟩,⟨Z2796,Z6985,Z2796,Z2796⟩,⟨Z3761,Z7529,Z3761,Z3761⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34271 ok34271)
