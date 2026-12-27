import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1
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
private def s27371 : Store4 := (node (node (node (node (node (node (lf 1138821) (lf 7527055287578597376016) (lf 1138821) (lf 1138821)) (node (lf 102815948431499) (lf 747686058761961492) (lf 102815948431499) (lf 102815948431499)) (node (lf 131406606491851) (lf 1071967769371164684) (lf 131406606491851) (lf 131406606491851)) (node (lf 16175186152) (lf 1071941381495046170) (lf 16175186152) (lf 16175186152))) (node (node (lf 43433863553039) (lf 7526983236581629083676) (lf 43433863553039) (lf 43433863553039)) (node (lf 12416622741) (lf 93466273333281) (lf 12416622741) (lf 12416622741)) (node (lf 5973286937) (lf 765690009763528718) (lf 5973286937) (lf 5973286937)) (node (lf 3490065) (lf 8560199068592405823526) (lf 3490065) (lf 3490065))) (node (node (lf 31337759285257) (lf 7379517371482252951582) (lf 31337759285257) (lf 31337759285257)) (node (lf 4228243487) (lf 6124994647185017716744) (lf 4228243487) (lf 4228243487)) (node (lf 14967038159) (lf 8707754996888236507156) (lf 14967038159) (lf 14967038159)) (node (lf 3195205) (lf 891820486144081988) (lf 3195205) (lf 3195205))) (node (node (lf 270367) (lf 8855419042361449857082) (lf 270367) (lf 270367)) (node (lf 57729259987013) (lf 693632409685573644) (lf 57729259987013) (lf 57729259987013)) (node (lf 9150666052579047833768) (lf 9224263832052555104278) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 878288798419763216) (lf 1126010965705277514) (lf 878288798419763216) (lf 878288798419763216)))) (node (node (node (lf 319503) (lf 6420169582758764707864) (lf 319503) (lf 319503)) (node (lf 90673421238059478307602444) (lf 891801246972297238) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 7583965201) (lf 137447141703692) (lf 7583965201) (lf 7583965201)) (node (lf 66528440393833) (lf 7748398213060121411620) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 927837191354318991) (lf 7527046286976412385308) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 3825655833) (lf 945864784204152902) (lf 3825655833) (lf 3825655833)) (node (lf 50033349713947) (lf 8560235084195285319694) (lf 50033349713947) (lf 50033349713947)) (node (lf 3277083) (lf 1125991174495961126) (lf 3277083) (lf 3277083))) (node (node (lf 1270046982769180699) (lf 7896134291938117009438) (lf 1270046982769180699) (lf 1270046982769180699)) (node (lf 499745) (lf 7453223270889304653832) (lf 499745) (lf 499745)) (node (lf 1827037) (lf 6272586621870053474326) (lf 1827037) (lf 1827037)) (node (lf 3539277) (lf 9224434994127162933316) (lf 3539277) (lf 3539277))) (node (node (lf 99517145063557) (lf 882794046778015752) (lf 99517145063557) (lf 99517145063557)) (node (lf 128107668906121) (lf 882787994900283404) (lf 128107668906121) (lf 128107668906121)) (node (lf 200118431744044) (lf 1044917584841736214) (lf 200118431744044) (lf 200118431744044)) (node (lf 963877534318641198) (lf 9224435013918372233320) (lf 963877534318641198) (lf 963877534318641198)))) (node (node (node (lf 110510650499205) (lf 6862900447727854010392) (lf 110510650499205) (lf 110510650499205)) (node (lf 61026049777679) (lf 747687708901818404) (lf 61026049777679) (lf 61026049777679)) (node (lf 102762974726248130400632852) (lf 9224047654872394416142) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16779149500) (lf 945846089620799524) (lf 16779149500) (lf 16779149500))) (node (node (lf 1243039680132513813) (lf 9150422815860589019164) (lf 1243039680132513813) (lf 1243039680132513813)) (node (lf 11585104751533025091610) (lf 1062964971585765458) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 138003407790235) (lf 7453160227091591118868) (lf 138003407790235) (lf 138003407790235)) (node (lf 3326245) (lf 891806192492920874) (lf 3326245) (lf 3326245))) (node (node (lf 981886983952621706) (lf 9371846801737359360040) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 46734412161093) (lf 7305793433487435923464) (lf 46734412161093) (lf 46734412161093)) (node (lf 15638241445) (lf 6272640665065582018582) (lf 15638241445) (lf 15638241445)) (node (lf 3211625) (lf 945864781184254022) (lf 3211625) (lf 3211625))) (node (node (lf 126455515512999) (lf 90170758299660) (lf 126455515512999) (lf 126455515512999)) (node (lf 8634004080183119200394) (lf 891802890870751244) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 62129856700463) (lf 7748380193164053757978) (lf 62129856700463) (lf 62129856700463)) (lf 8043465042451602014224))) (node (node (node (lf 13624369291) (lf 7527091320773662916632) (lf 13624369291) (lf 13624369291)) (node (lf 3288719405) (lf 909818394999078950) (lf 3288719405) (lf 3288719405)) (node (lf 47834326425623) (lf 8781388847497343172622) (lf 47834326425623) (lf 47834326425623)) (node (lf 1056889) (lf 765703203903062054) (lf 1056889) (lf 1056889))) (node (node (lf 30238650343447) (lf 7379454321087469649950) (lf 30238650343447) (lf 30238650343447)) (node (lf 4094009373) (lf 1062924286097981448) (lf 4094009373) (lf 4094009373)) (node (lf 1810645) (lf 8781397857995132813332) (lf 1810645) (lf 1810645)) (node (lf 3522861) (lf 1044928579958013994) (lf 3522861) (lf 3522861))) (node (node (lf 990895282853224596) (lf 7822338317239982850094) (lf 990895282853224596) (lf 990895282853224596)) (node (lf 47834058006599) (lf 9224281838754483224584) (lf 47834058006599) (lf 47834058006599)) (node (lf 66527500509225) (lf 7305793441184017317910) (lf 66527500509225) (lf 66527500509225)) (node (lf 3482023) (lf 8707809069770579001418) (lf 3482023) (lf 3482023))) (node (node (lf 101716168319113) (lf 725162012908371982) (lf 101716168319113) (lf 101716168319113)) (node (lf 120960038027460) (lf 93466273333260) (lf 120960038027460) (lf 120960038027460)) (node (lf 9372026984762366017742) (lf 8781541976481743814682) (lf 9372026984762366017742) (lf 9372026984762366017742)) (lf 7379409277394614468624)))) (node (node (node (node (lf 10000343173) (lf 7379517363785671557136) (lf 10000343173) (lf 10000343173)) (node (lf 1053944579064430763) (lf 891794094777704468) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 122609439662223) (lf 1062964968028782604) (lf 122609439662223) (lf 122609439662223)) (node (lf 958547) (lf 1125984577426210842) (lf 958547) (lf 958547))) (node (node (lf 87420906365067) (lf 8043492070646436053020) (lf 87420906365067) (lf 87420906365067)) (node (lf 101716973625493) (lf 891820489163980868) (lf 101716973625493) (lf 101716973625493)) (node (lf 16711885015) (lf 8560172033800502018062) (lf 16711885015) (lf 16711885015)) (node (lf 3227925) (lf 9224281855247157641254) (lf 3227925) (lf 3227925))) (node (node (lf 84122774184073) (lf 7527109338470707314718) (lf 84122774184073) (lf 84122774184073)) (node (lf 12819325087) (lf 7453160220494521352200) (lf 12819325087) (lf 12819325087)) (node (lf 14966972575) (lf 7748542319452104507412) (lf 14966972575) (lf 14966972575)) (node (lf 3211591) (lf 8560199085085080240196) (lf 3211591) (lf 3211591))) (node (node (lf 1319071) (lf 8855365006862502707272) (lf 1319071) (lf 1319071)) (node (lf 57730333745221) (lf 882783596853706764) (lf 57730333745221) (lf 57730333745221)) (node (lf 15906726091) (lf 8781559988681230073878) (lf 15906726091) (lf 15906726091)) (node (lf 878304192388087836) (lf 1044950570190569554) (lf 878304192388087836) (lf 878304192388087836)))) (node (node (node (lf 581671) (lf 7526974227183351070744) (lf 581671) (lf 581671)) (node (lf 130304812884133) (lf 88520753315862) (lf 130304812884133) (lf 130304812884133)) (node (lf 1522266157846528083) (lf 7748299121773691174926) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 16711876792) (lf 882795694837497892) (lf 16711876792) (lf 16711876792))) (node (node (lf 82209907429036952849072140) (lf 7600842270470639566876) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 12416639157) (lf 108862456627270) (lf 12416639157) (lf 12416639157)) (node (lf 138003542139091) (lf 945833994992893966) (lf 138003542139091) (lf 138003542139091)) (node (lf 3391773) (lf 7748515309948968140842) (lf 3391773) (lf 3391773))) (node (node (lf 102815008792731) (lf 8855419026968287068190) (lf 102815008792731) (lf 102815008792731)) (node (lf 1564861) (lf 7453232278088559411208) (lf 1564861) (lf 1564861)) (node (lf 1810593) (lf 8707556839604143472662) (lf 1810593) (lf 1810593)) (node (lf 3162451) (lf 1126007667170377796) (lf 3162451) (lf 3162451))) (node (node (lf 1026919682631073957) (lf 909815644542287880) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 1044953874296242312) (lf 1044917583901540364) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 16175177957) (lf 9224434968838395494422) (lf 16175177957) (lf 16175177957)) (node (lf 963886881576763476) (lf 129750291873900) (lf 963886881576763476) (lf 963886881576763476)))) (node (node (node (lf 110511187435657) (lf 7822131139562495524888) (lf 110511187435657) (lf 110511187435657)) (node (lf 96218744414351) (lf 891802890870751265) (lf 96218744414351) (lf 96218744414351)) (node (lf 121510330785941) (lf 7305604285601620901902) (lf 121510330785941) (lf 121510330785941)) (node (lf 69827243729007) (lf 1062939679932645412) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 117108257235077) (lf 9150485866255372320796) (lf 117108257235077) (lf 117108257235077)) (node (lf 16845873339) (lf 1071984262045827105) (lf 16845873339) (lf 16845873339)) (node (lf 9224371956933029609626) (lf 675621315750838292) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3309863) (lf 8560199070791429079082) (lf 3309863) (lf 3309863))) (node (node (lf 51129237069845) (lf 7379508371979579588652) (lf 51129237069845) (lf 51129237069845)) (node (lf 178126521466949) (lf 882780301674709000) (lf 178126521466949) (lf 178126521466949)) (node (lf 1062977070777794724) (lf 747680009300525078) (lf 1062977070777794724) (lf 1062977070777794724)) (node (lf 3195245) (lf 9224416980828165046342) (lf 3195245) (lf 3195245))) (node (node (lf 22542605918217) (lf 107756703195148) (lf 22542605918217) (lf 22542605918217)) (node (lf 44535388921925) (lf 765703198936973324) (lf 44535388921925) (lf 44535388921925)) (node (lf 1648386740299874350) (lf 7305676349792728727578) (lf 1648386740299874350) (lf 1648386740299874350)) (lf 6420169578360718196752))) (node (node (node (lf 42333143965709) (lf 7822320290746845429784) (lf 42333143965709) (lf 42333143965709)) (node (lf 3288670225) (lf 1071947981584711718) (lf 3288670225) (lf 3288670225)) (node (lf 119311441748119) (lf 7231871352502177021966) (lf 119311441748119) (lf 119311441748119)) (node (lf 3350935) (lf 7453367402570055188518) (lf 3350935) (lf 3350935))) (node (node (lf 5838725143) (lf 7379472335485979164702) (lf 5838725143) (lf 5838725143)) (node (lf 1548475) (lf 1125974681820692488) (lf 1548475) (lf 1548475)) (node (lf 1810589) (lf 7231889370199221420052) (lf 1810589) (lf 1810589)) (node (lf 3359035) (lf 9224434979833511772202) (lf 3359035) (lf 3359035))) (node (node (lf 52231030431771) (lf 9371873826633658515502) (lf 52231030431771) (lf 52231030431771)) (node (lf 118211393167559) (lf 945830696323792904) (lf 118211393167559) (lf 118211393167559)) (node (lf 132506789404873) (lf 8707745990788493377558) (lf 132506789404873) (lf 132506789404873)) (node (lf 3252619) (lf 9224317903835385970762) (lf 3252619) (lf 3252619))) (node (node (lf 1044936279962468516) (lf 765700456868823054) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 1695823) (lf 945863679390810124) (lf 1695823) (lf 1695823)) (node (lf 9372026984762097385646) (lf 909811794909413402) (lf 9372026984762097385646) (lf 9372026984762097385646)) (lf 7895918111459421437968)))) (node (node (node (node (lf 13221666949) (lf 8043681215233716191248) (lf 13221666949) (lf 13221666949)) (node (lf 1417261) (lf 945844442366623764) (lf 1417261) (lf 1417261)) (node (lf 999912930287337614) (lf 1126015363751493644) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 8121131093) (lf 7453232293481722200100) (lf 8121131093) (lf 8121131093))) (node (node (lf 113810124972175) (lf 6862945485923151052828) (lf 113810124972175) (lf 113810124972175)) (node (lf 65424633159703) (lf 1044942876494856260) (lf 65424633159703) (lf 65424633159703)) (node (lf 14564368537) (lf 8707754993589701623822) (lf 14564368537) (lf 14564368537)) (node (lf 3211543) (lf 1044926380800540710) (lf 3211543) (lf 3211543))) (node (node (lf 7969822190145161576596) (lf 8855274911780210950174) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 12819226783) (lf 8781325793804024987656) (lf 12819226783) (lf 12819226783)) (node (lf 778273) (lf 8707809040083765051412) (lf 778273) (lf 778273)) (node (lf 3162443) (lf 8560235113882099269700) (lf 3162443) (lf 3162443))) (node (node (lf 1351717) (lf 74769005379592) (lf 1351717) (lf 1351717)) (node (lf 128106595147973) (lf 78073110315020) (lf 128106595147973) (lf 128106595147973)) (node (lf 16040943787) (lf 8560235088593331830806) (lf 16040943787) (lf 16040943787)) (node (lf 878297595452440606) (lf 1071972167820623954) (lf 878297595452440606) (lf 878297595452440606)))) (node (node (node (lf 4899151881) (lf 8043483061248158040088) (lf 4899151881) (lf 4899151881)) (node (lf 129754989961380) (lf 765700457674129434) (lf 129754989961380) (lf 129754989961380)) (node (lf 119860996235458) (lf 6124994650483552600078) (lf 119860996235458) (lf 119860996235458)) (node (lf 8523833403) (lf 8781541981979301953572) (lf 8523833403) (lf 8523833403))) (node (node (lf 10738606216) (lf 7379517370382741323804) (lf 10738606216) (lf 10738606216)) (node (lf 12416622761) (lf 1044946175029739594) (lf 12416622761) (lf 12416622761)) (node (lf 122610245066955) (lf 1071934784425279502) (lf 122610245066955) (lf 122610245066955)) (node (lf 3359007) (lf 882798993238163498) (lf 3359007) (lf 3359007))) (node (node (lf 120409073885339) (lf 7379481348182792060968) (lf 120409073885339) (lf 120409073885339)) (node (lf 1548449) (lf 747672312853348360) (lf 1548449) (lf 1548449)) (node (lf 1925349) (lf 7231862349700968775702) (lf 1925349) (lf 1925349)) (node (lf 3293535) (lf 8707773038774536716358) (lf 3293535) (lf 3293535))) (node (node (lf 1368103) (lf 1071945231127920648) (lf 1368103) (lf 1368103)) (node (lf 181425459003467) (lf 82471291109388) (lf 181425459003467) (lf 181425459003467)) (node (lf 132507057627309) (lf 1125982378402938902) (lf 132507057627309) (lf 132507057627309)) (node (lf 6346364587667236257808) (lf 1126030756914561134) (lf 6346364587667236257808) (lf 6346364587667236257808)))) (node (node (node (lf 900803498022609028) (lf 9150296712871999160344) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 131403384971407) (lf 945846092506480676) (lf 131403384971407) (lf 131403384971407)) (node (lf 990910679573217476) (lf 693632415725469710) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 140204578824415) (lf 90167873273892) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 117110136348821) (lf 9150503880653881835548) (lf 117110136348821) (lf 117110136348821)) (node (lf 12550758555) (lf 137449758998646) (lf 12550758555) (lf 12550758555)) (node (lf 6241820749) (lf 8559982885914686996500) (lf 6241820749) (lf 6241820749)) (node (lf 3195179) (lf 909820591136653354) (lf 3195179) (lf 3195179))) (node (node (lf 85837127663781805736280084) (lf 7600977387255553949740) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 117111747289221) (lf 8781541966586139164680) (lf 117111747289221) (lf 117111747289221)) (node (lf 16040911047) (lf 7305676347593705472022) (lf 16040911047) (lf 16040911047)) (node (lf 3211631) (lf 9224434995226674561094) (lf 3211631) (lf 3211631))) (node (node (lf 57727112224777) (lf 111061479538700) (lf 57727112224777) (lf 57727112224777)) (node (lf 51132458639373) (lf 1071947978161569804) (lf 51132458639373) (lf 51132458639373)) (node (lf 132507192058031) (lf 765696606967513114) (lf 132507192058031) (lf 132507192058031)) (lf 7822122127965194256400))) (node (node (node (lf 1207006483456327693) (lf 8043699234030272217112) (lf 1207006483456327693) (lf 1207006483456327693)) (node (lf 12483739828) (lf 882798990016725025) (lf 12483739828) (lf 12483739828)) (node (lf 118211661586583) (lf 8707610878401625505806) (lf 118211661586583) (lf 118211661586583)) (node (lf 3178765) (lf 882796794349125670) (lf 3178765) (lf 3178765))) (node (node (lf 118209782161559) (lf 8043555122140730982430) (lf 118209782161559) (lf 118209782161559)) (node (lf 12684992669) (lf 6272532570977943535624) (lf 12684992669) (lf 12684992669)) (node (lf 6376087583) (lf 765693308298412052) (lf 6376087583) (lf 6376087583)) (node (lf 3375425) (lf 93466408157226) (lf 3375425) (lf 3375425))) (node (node (lf 87421577519247) (lf 8043618184630142189620) (lf 87421577519247) (lf 87421577519247)) (node (lf 8486466157489772093634) (lf 1044909888260341768) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 132506789388457) (lf 9224254824853300346902) (lf 132506789388457) (lf 132506789388457)) (node (lf 3219847) (lf 1044946172144058442) (lf 3219847) (lf 3219847))) (node (node (lf 1400875) (lf 945844441963970574) (lf 1400875) (lf 1400875)) (node (lf 61028197556239) (lf 1044943972181000204) (lf 61028197556239) (lf 61028197556239)) (node (lf 62129856946257) (lf 8781596019677272358938) (lf 62129856946257) (lf 62129856946257)) (lf 7379454313390888255504)))) (node (node (node (node (lf 188425) (lf 8043708236831480463376) (lf 188425) (lf 188425)) (node (lf 59926403964941) (lf 738678859641421846) (lf 59926403964941) (lf 59926403964941)) (node (lf 5436465169) (lf 129750291808268) (lf 5436465169) (lf 5436465169)) (node (lf 8523817079) (lf 747687706016137252) (lf 8523817079) (lf 8523817079))) (node (node (lf 113811198828687) (lf 9371702679952213475356) (lf 113811198828687) (lf 113811198828687)) (node (lf 12819292311) (lf 107762945015876) (lf 12819292311) (lf 12819292311)) (node (lf 1794139) (lf 9224263827654508593166) (lf 1794139) (lf 1794139)) (node (lf 3522841) (lf 9224434977634488516646) (lf 3522841) (lf 3522841))) (node (node (lf 32437673631771) (lf 8043681222930297585694) (lf 32437673631771) (lf 32437673631771)) (node (lf 516145) (lf 7305604282303086018568) (lf 516145) (lf 516145)) (node (lf 1056857) (lf 1044916485195890708) (lf 1056857) (lf 1056857)) (node (lf 3293515) (lf 945863681806843972) (lf 3293515) (lf 3293515))) (node (node (lf 160532187676709) (lf 725162012505718792) (lf 160532187676709) (lf 160532187676709)) (node (lf 128106595147913) (lf 909808493555515404) (lf 128106595147913) (lf 128106595147913)) (node (lf 9224444023324234301610) (lf 945838393039405078) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 954870333990141982) (lf 1126015363751772242) (lf 954870333990141982) (lf 954870333990141982)))) (node (node (node (lf 40134926016521) (lf 6198817661073102192664) (lf 40134926016521) (lf 40134926016521)) (node (lf 61026049810471) (lf 88521021751322) (lf 61026049810471) (lf 61026049810471)) (node (lf 46734814781461) (lf 7748308128972945932302) (lf 46734814781461) (lf 46734814781461)) (node (lf 1144052309766652090) (lf 909817292601770020) (lf 1144052309766652090) (lf 1144052309766652090))) (node (node (lf 46732801155093) (lf 7600896313666168111132) (lf 46732801155093) (lf 46732801155093)) (node (lf 16711622825) (lf 111058459639841) (lf 16711622825) (lf 16711622825)) (node (lf 138003676356763) (lf 6124994653782087483412) (lf 138003676356763) (lf 138003676356763)) (node (lf 3195173) (lf 7748524317148222898218) (lf 3195173) (lf 3195173))) (node (node (lf 837756402579759242) (lf 7527172394363048755240) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 1630403) (lf 8560054936911655288840) (lf 1630403) (lf 1630403)) (node (lf 1925315) (lf 8707601875600417259542) (lf 1925315) (lf 1925315)) (node (lf 3473761) (lf 9224281872839343685702) (lf 3473761) (lf 3473761))) (node (node (lf 127005338443943) (lf 88520215609356) (lf 127005338443943) (lf 127005338443943)) (node (lf 120410282221707) (lf 84670180179980) (lf 120410282221707) (lf 120410282221707)) (node (lf 8855504637150434525356) (lf 738675009203240986) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 7526956208386795044880))) (node (node (node (lf 10403045515) (lf 7527046284777389129752) (lf 10403045515) (lf 10403045515)) (node (lf 1071961176664260774) (lf 90170758971428) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 990909030104334484) (lf 7305649321597894688782) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 140204511576254) (lf 7305676356389798494246) (lf 140204511576254) (lf 140204511576254))) (node (node (lf 954862087250813060) (lf 8855419025868775440412) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 9224227824150619963546) (lf 765686706262343688) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 14832853197) (lf 7231871355800711905300) (lf 14832853197) (lf 14832853197)) (node (lf 3391789) (lf 945849388021465130) (lf 3391789) (lf 3391789))) (node (node (lf 846764701413228692) (lf 9371765740242601426990) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 8412634141899923931268) (lf 7748542312855034740744) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1908841) (lf 8707628897198181531670) (lf 1908841) (lf 1908841)) (node (lf 3342703) (lf 108859570946118) (lf 3342703) (lf 3342703))) (node (node (lf 92919941079177) (lf 10805477388) (lf 92919941079177) (lf 92919941079177)) (node (lf 121509793849541) (lf 891806189405683724) (lf 121509793849541) (lf 121509793849541)) (node (lf 140203773452495) (lf 882790197279359002) (lf 140203773452495) (lf 140203773452495)) (lf 6198817656675055681552))) (node (node (node (lf 2080514063) (lf 6420178592157042720796) (lf 2080514063) (lf 2080514063)) (node (lf 1482805) (lf 909820594022334506) (lf 1482805) (lf 1482805)) (node (lf 972895731106496662) (lf 7305676343195658960910) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 3326221) (lf 8707755006783841157158) (lf 3326221) (lf 3326221))) (node (node (lf 117659959230615) (lf 8043564129339985739806) (lf 117659959230615) (lf 117659959230615)) (node (lf 4228341807) (lf 639585921796259848) (lf 4228341807) (lf 4228341807)) (node (lf 14967070935) (lf 8707745989688981749780) (lf 14967070935) (lf 14967070935)) (node (lf 3506497) (lf 7748524331441874059332) (lf 3506497) (lf 3506497))) (node (node (lf 8191210140627843104918) (lf 8043681238323460374586) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1035945575865442498) (lf 74774710485000) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 9150666052579048063176) (lf 8707754997987748134934) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3473791) (lf 1071967769774112842) (lf 3473791) (lf 3473791))) (node (node (lf 163831125213227) (lf 88520216444942) (lf 163831125213227) (lf 163831125213227)) (node (lf 100949364644900102929432590) (lf 108859570569228) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 111225898279994892218925104) (lf 1044919783864991770) (lf 111225898279994892218925104) (lf 111225898279994892218925104)) (lf 7379472327789397770256))))) (node (node (node (node (node (lf 1597573) (lf 7600842263873569800208) (lf 1597573) (lf 1597573)) (node (lf 102816082649227) (lf 765693303332282388) (lf 102816082649227) (lf 102816082649227)) (node (lf 122609439694991) (lf 111058459639820) (lf 122609439694991) (lf 122609439694991)) (node (lf 16175169768) (lf 1071941381629263898) (lf 16175169768) (lf 16175169768))) (node (node (lf 3154370575) (lf 7600770212876601507868) (lf 3154370575) (lf 3154370575)) (node (lf 12685058213) (lf 93469293838378) (lf 12685058213) (lf 12685058213)) (node (lf 8120901657) (lf 765690009897746446) (lf 8120901657) (lf 8120901657)) (node (lf 3522833) (lf 8781559997477323096102) (lf 3522833) (lf 3522833))) (node (node (lf 84628054252200188107210772) (lf 7527091324072197799966) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 8523341855) (lf 6272568599774962565128) (lf 8523341855) (lf 8523341855)) (node (lf 17114587351) (lf 8781541973183208931348) (lf 17114587351) (lf 17114587351)) (node (lf 3227973) (lf 891820486278299716) (lf 3227973) (lf 3227973))) (node (node (lf 270365) (lf 9150566947541339553850) (lf 270365) (lf 270365)) (node (lf 40136939708425) (lf 738668406630367244) (lf 40136939708425) (lf 40136939708425)) (node (lf 9150666052578913616040) (lf 7748542320551616135190) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 878287699444989976) (lf 8707908153360427843666) (lf 878287699444989976) (lf 878287699444989976)))) (node (node (node (lf 581647) (lf 6641530511643681980440) (lf 581647) (lf 581647)) (node (lf 103915460059301) (lf 909815645481811990) (lf 103915460059301) (lf 103915460059301)) (node (lf 1728595) (lf 137447141720076) (lf 1728595) (lf 1728595)) (node (lf 113643749955257345633878072) (lf 765702104391434276) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 927837191354310794) (lf 8043555121041219354652) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 3825639465) (lf 1044943976006484038) (lf 3825639465) (lf 3825639465)) (node (lf 67626072629275) (lf 8707809036785230168078) (lf 67626072629275) (lf 67626072629275)) (node (lf 3293467) (lf 1125991174495977510) (lf 3293467) (lf 3293467))) (node (node (lf 1270064574955225115) (lf 8043708244528061857822) (lf 1270064574955225115) (lf 1270064574955225115)) (node (lf 466977) (lf 738665113464373256) (lf 466977) (lf 466977)) (node (lf 1827033) (lf 7231817313704694988822) (lf 1827033) (lf 1827033)) (node (lf 3359055) (lf 1071964471239229508) (lf 3359055) (lf 3359055))) (node (node (lf 99517413499013) (lf 891787497707937800) (lf 99517413499013) (lf 99517413499013)) (node (lf 1044953874296258756) (lf 891795194289242124) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 132507057873069) (lf 8781713111068560949270) (lf 132507057873069) (lf 132507057873069)) (node (lf 1116999921649516590) (lf 127551268618344) (lf 1116999921649516590) (lf 1116999921649516590)))) (node (node (node (lf 92919001325701) (lf 7379409281792660979736) (lf 92919001325701) (lf 92919001325701)) (node (lf 91277957943850287122169870) (lf 765702107411333156) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 119311307530437) (lf 6125012664882062114830) (lf 119311307530437) (lf 119311307530437)) (node (lf 16779018428) (lf 9224317882944665042980) (lf 16779018428) (lf 16779018428))) (node (node (lf 99516339658901) (lf 9371783744745506291740) (lf 99516339658901) (lf 99516339658901)) (node (lf 94905178124558541550600218) (lf 115456506216481) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 9224371956933029675210) (lf 7748308132271480815636) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3162407) (lf 891806192627138602) (lf 3162407) (lf 3162407))) (node (node (lf 1286173) (lf 7527055302971760164908) (lf 1286173) (lf 1286173)) (node (lf 1459212463857270853) (lf 7748515291257270468616) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 15906676933) (lf 7231871356900223533078) (lf 15906676933) (lf 15906676933)) (node (lf 3228009) (lf 945864781318471750) (lf 3228009) (lf 3228009))) (node (node (lf 126456052383911) (lf 91270269943820) (lf 126456052383911) (lf 126456052383911)) (node (lf 8634058123378647646346) (lf 945846087204503564) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 69826438094895) (lf 8707610884998695272474) (lf 69826438094895) (lf 69826438094895)) (lf 9150269686876188377104))) (node (node (node (lf 13624500363) (lf 7379535382582227583000) (lf 13624500363) (lf 13624500363)) (node (lf 3288719401) (lf 945847192018108454) (lf 3288719401) (lf 3288719401)) (node (lf 65426781003799) (lf 738668411999256590) (lf 65426781003799) (lf 65426781003799)) (node (lf 1056881) (lf 765703204037279782) (lf 1056881) (lf 1056881))) (node (node (lf 47830836387863) (lf 8043537107742221467678) (lf 47830836387863) (lf 47830836387863)) (node (lf 12685107381) (lf 1071931485486940168) (lf 12685107381) (lf 12685107381)) (node (lf 14832803997) (lf 747678909788897300) (lf 14832803997) (lf 14832803997)) (node (lf 3359023) (lf 8781713122063677227050) (lf 3359023) (lf 3359023))) (node (node (lf 17044242358287) (lf 7896134300734210031662) (lf 17044242358287) (lf 17044242358287)) (node (lf 5302198343) (lf 8560235080896750436360) (lf 5302198343) (lf 5302198343)) (node (lf 1621361844068098120) (lf 7453367393773962166294) (lf 1621361844068098120) (lf 1621361844068098120)) (node (lf 3506545) (lf 8781596046065551425610) (lf 3506545) (lf 3506545))) (node (node (lf 128105521160357) (lf 725164211931660302) (lf 128105521160357) (lf 128105521160357)) (node (lf 129756131049668) (lf 93466407550988) (lf 129756131049668) (lf 129756131049668)) (node (lf 9372026984762366017710) (lf 891797396399898650) (lf 9372026984762366017710) (lf 9372026984762366017710)) (lf 7526983229984559317008)))) (node (node (node (node (lf 11074084997) (lf 8043618164838932889616) (lf 11074084997) (lf 11074084997)) (node (lf 1053937981860438154) (lf 891801246838079508) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 131405532684431) (lf 1071972167417741324) (lf 131405532684431) (lf 131405532684431)) (node (lf 1007735) (lf 6272640672762163413028) (lf 1007735) (lf 1007735))) (node (node (lf 96216999387275) (lf 8855148809891132719132) (lf 96216999387275) (lf 96216999387275)) (node (lf 103915996881045) (lf 909834887673495620) (lf 103915996881045) (lf 103915996881045)) (node (lf 14564384921) (lf 8781532962685419290638) (lf 14564384921) (lf 14564384921)) (node (lf 3277077) (lf 8781596026274342125606) (lf 3277077) (lf 3277077))) (node (node (lf 119307280507017) (lf 7600896314765679738910) (lf 119307280507017) (lf 119307280507017)) (node (lf 12819292335) (lf 7748308125674411048968) (lf 12819292335) (lf 12819292335)) (node (lf 17114587295) (lf 8781559987581718446100) (lf 17114587295) (lf 17114587295)) (node (lf 3424585) (lf 8781560013969997512772) (lf 3424585) (lf 3424585))) (node (node (lf 1319069) (lf 9371873840927309676616) (lf 1319069) (lf 1319069)) (node (lf 57729259970569) (lf 891790796242665484) (lf 57729259970569) (lf 57729259970569)) (node (lf 15906726059) (lf 909809595886157846) (lf 15906726059) (lf 15906726059)) (node (lf 954870333855924252) (lf 9224416987425234813010) (lf 954870333855924252) (lf 954870333855924252)))) (node (node (node (lf 1122313) (lf 7600761203478323494936) (lf 1122313) (lf 1122313)) (node (lf 103365704237220) (lf 88520753332246) (lf 103365704237220) (lf 103365704237220)) (node (lf 120410953392339) (lf 666610817961197582) (lf 120410953392339) (lf 120410953392339)) (node (lf 136904768684216) (lf 7748524313849688014884) (lf 136904768684216) (lf 136904768684216))) (node (node (lf 82209907429036952849072136) (lf 7822203199355556839452) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 12416639145) (lf 108862456643654) (lf 12416639145) (lf 12416639145)) (node (lf 121510733439131) (lf 9224317870850037137422) (lf 121510733439131) (lf 121510733439131)) (node (lf 3440925) (lf 8560172049193664806954) (lf 3440925) (lf 3440925))) (node (node (lf 120407194837147) (lf 9150566932148176764958) (lf 120407194837147) (lf 120407194837147)) (node (lf 1564857) (lf 7748380183268449107976) (lf 1564857) (lf 1564857)) (node (lf 1777825) (lf 693636813771980822) (lf 1777825) (lf 1777825)) (node (lf 3539285) (lf 1126007667170394180) (lf 3539285) (lf 3539285))) (node (node (lf 1026915284316102788) (lf 945844441561317384) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 1663051) (lf 1062931982679457804) (lf 1663051) (lf 1663051)) (node (lf 132507057823949) (lf 1071939182471790614) (lf 132507057823949) (lf 132507057823949)) (node (lf 5756068777307456864272) (lf 1126029657402933356) (lf 5756068777307456864272) (lf 5756068777307456864272)))) (node (node (node (lf 110512261177481) (lf 7895918115857467949080) (lf 110512261177481) (lf 110512261177481)) (node (lf 131403384971431) (lf 891802896977936420) (lf 131403384971431) (lf 131403384971431)) (node (lf 117112149942421) (lf 7748326143371455447054) (lf 117112149942421) (lf 117112149942421)) (node (lf 115457138711704186634616894) (lf 1071946879053185060) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 117110136316053) (lf 7600977378459460927516) (lf 117110136316053) (lf 117110136316053)) (node (lf 12819325099) (lf 1071984265468428392) (lf 12819325099) (lf 12819325099)) (node (lf 6241869909) (lf 675621315885056020) (lf 6241869909) (lf 6241869909)) (node (lf 3424553) (lf 8707773023381373927466) (lf 3424553) (lf 3424553))) (node (node (lf 33537051025421) (lf 7527109346167288709164) (lf 33537051025421) (lf 33537051025421)) (node (lf 117111747322053) (lf 7453376393276635529224) (lf 117111747322053) (lf 117111747322053)) (node (lf 16040927463) (lf 747680009434742806) (lf 16040927463) (lf 16040927463)) (node (lf 3244397) (lf 8781713137456840015942) (lf 3244397) (lf 3244397))) (node (node (lf 57727112241189) (lf 107762944606220) (lf 57727112241189) (lf 57727112241189)) (node (lf 59928551710789) (lf 882796790993436684) (lf 59928551710789) (lf 59928551710789)) (node (lf 132507192090799) (lf 7748398207562563272730) (lf 132507192090799) (lf 132507192090799)) (lf 6862891436130552741904))) (node (node (node (lf 42334217707533) (lf 7896107267041817853976) (lf 42334217707533) (lf 42334217707533)) (node (lf 7583703081) (lf 91270270582822) (lf 7583703081) (lf 7583703081)) (node (lf 119311441649815) (lf 7305658328797149446158) (lf 119311441649815) (lf 119311441649815)) (node (lf 3482023) (lf 7748515307749944885286) (lf 3482023) (lf 3482023))) (node (node (lf 47832447049751) (lf 7527046288075924013086) (lf 47832447049751) (lf 47832447049751)) (node (lf 12685058221) (lf 5534662808028219293704) (lf 12685058221) (lf 12685058221)) (node (lf 6376087639) (lf 7305676346494193844244) (lf 6376087639) (lf 6376087639)) (node (lf 3473723) (lf 1071950177588068394) (lf 3473723) (lf 3473723))) (node (node (lf 86440483642843358226989070) (lf 8855392014166615818286) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 127007486189767) (lf 945830696458010632) (lf 127007486189767) (lf 127007486189767)) (node (lf 132506789404841) (lf 8781532967083465801750) (lf 132506789404841) (lf 132506789404841)) (node (lf 3449251) (lf 8707908148962381332554) (lf 3449251) (lf 3449251))) (node (node (lf 1044928033423917192) (lf 882794047180668942) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 61028197556295) (lf 1062957271447273484) (lf 61028197556295) (lf 61028197556295)) (node (lf 9372022478413690945710) (lf 909811795043631130) (lf 9372022478413690945710) (lf 9372022478413690945710)) (lf 8043492064049366286352)))) (node (node (node (node (lf 13221798021) (lf 9150485859658302554128) (lf 13221798021) (lf 13221798021)) (node (lf 26941055131661) (lf 1071945231933227028) (lf 26941055131661) (lf 26941055131661)) (node (lf 1071970524325265550) (lf 127551134302220) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 7852433461) (lf 7748380198661611896868) (lf 7852433461) (lf 7852433461))) (node (node (lf 113811198713999) (lf 7895963154052764991516) (lf 113811198713999) (lf 113811198713999)) (node (lf 12416639143) (lf 1062957275004371012) (lf 12416639143) (lf 12416639143)) (node (lf 16711885001) (lf 8781541969884674048014) (lf 16711885001) (lf 16711885001)) (node (lf 3408153) (lf 1044926380934758438) (lf 3408153) (lf 3408153))) (node (node (lf 7969822190145161576584) (lf 9150422816960100646942) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 17114325167) (lf 675614718681071624) (lf 17114325167) (lf 17114325167)) (node (lf 761945) (lf 8781596016378737475604) (lf 761945) (lf 761945)) (node (lf 3195211) (lf 8707809066472044118084) (lf 3195211) (lf 3195211))) (node (node (lf 29140078370853) (lf 88519812939784) (lf 29140078370853) (lf 29140078370853)) (node (lf 110514274869385) (lf 78073244532748) (lf 110514274869385) (lf 110514274869385)) (node (lf 16846250187) (lf 8707809041183276679190) (lf 16846250187) (lf 16846250187)) (node (lf 878304192522305566) (lf 1071972167954841682) (lf 878304192522305566) (lf 878304192522305566)))) (node (node (node (lf 4899282953) (lf 8855139800492854706200) (lf 4899282953) (lf 4899282953)) (node (lf 1433647) (lf 891801247240732698) (lf 1433647) (lf 1433647)) (node (lf 119861130453186) (lf 6272568603073497448462) (lf 119861130453186) (lf 119861130453186)) (node (lf 69827243499579) (lf 891802893958037540) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 1220629) (lf 8043600157037493141532) (lf 1220629) (lf 1220629)) (node (lf 12416622745) (lf 1062960573539254346) (lf 12416622745) (lf 12416622745)) (node (lf 138003676356819) (lf 78073245368334) (lf 138003676356819) (lf 138003676356819)) (node (lf 3490079) (lf 882798993372381226) (lf 3490079) (lf 3490079))) (node (node (lf 102815008776331) (lf 7600842277067709333544) (lf 102815008776331) (lf 102815008776331)) (node (lf 1515681) (lf 9224119709167897591816) (lf 1515681) (lf 1515681)) (node (lf 1876163) (lf 7453223278585886048278) (lf 1876163) (lf 1876163)) (node (lf 3318163) (lf 8781560015069509140550) (lf 3318163) (lf 3318163))) (node (node (lf 3154452519) (lf 88519813791752) (lf 3154452519) (lf 3154452519)) (node (lf 181425459019851) (lf 1125982378402168844) (lf 181425459019851) (lf 181425459019851)) (node (lf 15906676941) (lf 1125982378402955286) (lf 15906676941) (lf 15906676941)) (node (lf 6420151563962208682000) (lf 1126030756914577518) (lf 6420151563962208682000) (lf 6420151563962208682000)))) (node (node (node (lf 900812294115631236) (lf 6715371531134182948888) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 131403384938639) (lf 1044925284308811812) (lf 131403384938639) (lf 131403384938639)) (node (lf 8117540287063797563540) (lf 693632415859687438) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 140204578824383) (lf 1125990074984333348) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 810733705035423876) (lf 8043708243428550230044) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 16845856939) (lf 675614712372756488) (lf 16845856939) (lf 16845856939)) (node (lf 6241820701) (lf 8781343814799604269076) (lf 6241820701) (lf 6241820701)) (node (lf 3244331) (lf 8560235099588448108586) (lf 3244331) (lf 3244331))) (node (node (lf 85837127663781805736230924) (lf 7822338316140471222316) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 125907840311429) (lf 891787500795248648) (lf 125907840311429) (lf 125907840311429)) (node (lf 16040911015) (lf 7453250300183650320406) (lf 16040911015) (lf 16040911015)) (node (lf 3244399) (lf 1071965570750857286) (lf 3244399) (lf 3244399))) (node (node (lf 89464347826477860678582280) (lf 115459526115340) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 59928551661581) (lf 91267250044940) (lf 59928551661581) (lf 59928551661581)) (node (lf 140203907735759) (lf 7305793443383040573466) (lf 140203907735759) (lf 140203907735759)) (lf 7895909104260166680592))) (node (node (node (lf 1207006484530069517) (lf 7896134288639582126104) (lf 1207006484530069517) (lf 1207006484530069517)) (node (lf 1491124) (lf 882798996258062378) (lf 1491124) (lf 1491124)) (node (lf 122609976533143) (lf 747675611254013966) (lf 122609976533143) (lf 122609976533143)) (node (lf 3244301) (lf 9224254833649393369126) (lf 3244301) (lf 3244301))) (node (node (lf 118209782210711) (lf 6862972508620426952734) (lf 118209782210711) (lf 118209782210711)) (node (lf 1548461) (lf 7305550239107557474312) (lf 1548461) (lf 1548461)) (node (lf 8523604055) (lf 765693308432629780) (lf 8523604055) (lf 8523604055)) (node (lf 3408193) (lf 1125993373519216682) (lf 3408193) (lf 3408193))) (node (node (lf 122606218043535) (lf 7822320306140008218676) (lf 122606218043535) (lf 122606218043535)) (node (lf 963883583378350274) (lf 1062924286635638792) (lf 963883583378350274) (lf 963883583378350274)) (node (lf 128108474212521) (lf 7453376400973216923670) (lf 128108474212521) (lf 128108474212521)) (node (lf 3416479) (lf 8781713139655863271498) (lf 3416479) (lf 3416479))) (node (node (lf 32438747504683) (lf 1044923633766301710) (lf 32438747504683) (lf 32438747504683)) (node (lf 61028197523471) (lf 1062958370958917644) (lf 61028197523471) (lf 61028197523471)) (node (lf 62129856946225) (lf 945840591928442906) (lf 62129856946225) (lf 62129856946225)) (lf 7527028265980833103888)))) (node (node (node (node (lf 319497) (lf 5829873772398985314328) (lf 319497) (lf 319497)) (node (lf 59926403915789) (lf 747686058896179222) (lf 59926403915789) (lf 59926403915789)) (node (lf 5436448785) (lf 130849669234700) (lf 5436448785) (lf 5436448785)) (node (lf 8121147447) (lf 9224119724561060380708) (lf 8121147447) (lf 8121147447))) (node (node (lf 783713206245908618) (lf 6420241642551826022428) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 12282290327) (lf 1126007669787672644) (lf 12282290327) (lf 12282290327)) (node (lf 52232909905947) (lf 909805197839646734) (lf 52232909905947) (lf 52232909905947)) (node (lf 3162395) (lf 1071947978564812838) (lf 3162395) (lf 3162395))) (node (node (lf 50029859676187) (lf 9150485867354883948574) (lf 50029859676187) (lf 50029859676187)) (node (lf 516129) (lf 693629117190586376) (lf 516129) (lf 516129)) (node (lf 729121) (lf 1062930883705405460) (lf 729121) (lf 729121)) (node (lf 3342667) (lf 9224317900536851087428) (lf 3342667) (lf 3342667))) (node (node (lf 99517413531813) (lf 738678858701897736) (lf 99517413531813) (lf 99517413531813)) (node (lf 128107668906181) (lf 945837291111350284) (lf 128107668906181) (lf 128107668906181)) (node (lf 1941613) (lf 8707908120375079010326) (lf 1941613) (lf 1941613)) (node (lf 981891931754414110) (lf 1126015363751788626) (lf 981891931754414110) (lf 981891931754414110)))) (node (node (node (lf 40134926082057) (lf 6346391613663047041048) (lf 40134926082057) (lf 40134926082057)) (node (lf 61027123585067) (lf 88521021767706) (lf 61027123585067) (lf 61027123585067)) (node (lf 64327135158293) (lf 8781325797102559870990) (lf 64327135158293) (lf 64327135158293)) (node (lf 16846266589) (lf 9224281854147646013476) (lf 16846266589) (lf 16846266589))) (node (node (lf 46732801187861) (lf 7822257242551085383708) (lf 46732801187861) (lf 46732801187861)) (node (lf 1531963) (lf 111061479882826) (lf 1531963) (lf 1531963)) (node (lf 138003407855819) (lf 6272568606372032331796) (lf 138003407855819) (lf 138003407855819)) (node (lf 3227941) (lf 8560181056392919564330) (lf 3227941) (lf 3227941))) (node (node (lf 981871590655615114) (lf 7600959370658021179432) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 1663171) (lf 8707628889501600137224) (lf 1663171) (lf 1663171)) (node (lf 128658297356482) (lf 738672810045767702) (lf 128658297356482) (lf 128658297356482)) (node (lf 3490145) (lf 8560235114981610897478) (lf 3490145) (lf 3490145))) (node (node (lf 127005875314855) (lf 88520618311692) (lf 127005875314855) (lf 127005875314855)) (node (lf 120410416439435) (lf 84670314397708) (lf 120410416439435) (lf 120410416439435)) (node (lf 1957999) (lf 6272640667264605274138) (lf 1957999) (lf 1957999)) (lf 7600743184681767469072))) (node (node (node (lf 11476787339) (lf 7379481339386699038744) (lf 11476787339) (lf 11476787339)) (node (lf 1071952929991475342) (lf 765703206922960934) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 990910679573102740) (lf 7453223274187839537166) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 1148555359906676926) (lf 7748398214159633039398) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 954862087519248516) (lf 9150566931048665137180) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 4094124077) (lf 891787497707765768) (lf 4094124077) (lf 4094124077)) (node (lf 1810651) (lf 7305658332095684329492) (lf 1810651) (lf 1810651)) (node (lf 3440941) (lf 945849388155682858) (lf 3440941) (lf 3440941))) (node (node (lf 990879889489084564) (lf 8043618181331607306286) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 8412670170696942895236) (lf 8560199052099731406856) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 66528037642313) (lf 765694407810039830) (lf 66528037642313) (lf 66528037642313)) (node (lf 3375473) (lf 1126008766682005574) (lf 3375473) (lf 3375473))) (node (node (lf 128104447402149) (lf 10805493772) (lf 128104447402149) (lf 128104447402149)) (node (lf 130305886871749) (lf 945849385739436044) (lf 130305886871749) (lf 130305886871749)) (node (lf 140203773452463) (lf 7748524308352129875994) (lf 140203773452463) (lf 140203773452463)) (lf 6346391609265000529936))) (node (node (node (lf 3154255887) (lf 6715326497336932417564) (lf 3154255887) (lf 3154255887)) (node (lf 64325524299813) (lf 945849385739436065) (lf 64325524299813) (lf 64325524299813)) (node (lf 999917878962077846) (lf 7748398200965493506062) (lf 999917878962077846) (lf 999917878962077846)) (node (lf 3375377) (lf 8781541983078813581350) (lf 3375377) (lf 3375377))) (node (node (lf 117659959279767) (lf 8855220868584682405918) (lf 117659959279767) (lf 117659959279767)) (node (lf 4228341791) (lf 7305577260705321746440) (lf 4228341791) (lf 4228341791)) (node (lf 14967070927) (lf 7453376399873705295892) (lf 14967070927) (lf 14967070927)) (node (lf 3522881) (lf 8560181070686570725444) (lf 3522881) (lf 3522881))) (node (node (lf 8191210140627843104910) (lf 8043699252721969889338) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 1646665) (lf 1125974681821544456) (lf 1646665) (lf 1646665)) (node (lf 9150666052579048063144) (lf 8781541974282720559126) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3539327) (lf 1071967769908330570) (lf 3539327) (lf 3539327))) (node (node (lf 163831125229611) (lf 88520216461326) (lf 163831125229611) (lf 163831125229611)) (node (lf 122609439695047) (lf 1126008766681628684) (lf 122609439695047) (lf 122609439695047)) (node (lf 132507192107241) (lf 1062934182240288794) (lf 132507192107241) (lf 132507192107241)) (lf 7527046280379342618640))))) (node (node (node (node (node (lf 1597579) (lf 8043564121643404345360) (lf 1597579) (lf 1597579)) (node (lf 129205167055019) (lf 765700457271476244) (lf 129205167055019) (lf 129205167055019)) (node (lf 131405532717199) (lf 111058593857548) (lf 131405532717199) (lf 131405532717199)) (node (lf 974965) (lf 84670315135002) (lf 974965) (lf 974965))) (node (node (lf 5301854223) (lf 7822131141761518780444) (lf 5301854223) (lf 5301854223)) (node (lf 12685058197) (lf 93469293854762) (lf 12685058197) (lf 12685058197)) (node (lf 14564384981) (lf 7305793436785970806798) (lf 14564384981) (lf 14564384981)) (node (lf 3178773) (lf 909818391979180070) (lf 3178773) (lf 3178773))) (node (node (lf 84628054252200188107210760) (lf 8043600158137004769310) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 12819325111) (lf 7231799291609604079624) (lf 12819325111) (lf 12819325111)) (node (lf 14967038111) (lf 891794097865015316) (lf 14967038111) (lf 14967038111)) (node (lf 3293509) (lf 9224263857341322543172) (lf 3293509) (lf 3293509))) (node (node (lf 270361) (lf 9371927876426256826426) (lf 270361) (lf 270361)) (node (lf 57729259986953) (lf 747675606019325964) (lf 57729259986953) (lf 57729259986953)) (node (lf 16040960235) (lf 8560199059796312801302) (lf 16040960235) (lf 16040960235)) (node (lf 878288798956634136) (lf 8781695129655400267858) (lf 878288798956634136) (lf 878288798956634136)))) (node (node (node (lf 319511) (lf 6862891440528599253016) (lf 319511) (lf 319511)) (node (lf 130303739125925) (lf 945838390623084566) (lf 130303739125925) (lf 130303739125925)) (node (lf 50033618231379) (lf 5682263785514463297550) (lf 50033618231379) (lf 50033618231379)) (node (lf 16712007896) (lf 765702104525652004) (lf 16712007896) (lf 16712007896))) (node (node (lf 1187857) (lf 6862972507520915324956) (lf 1187857) (lf 1187857)) (node (lf 3825541145) (lf 1062958370958917665) (lf 3825541145) (lf 3825541145)) (node (lf 104576584825608357357961242) (lf 8781596013080202592270) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3326235) (lf 7305793452179133595690) (lf 3326235) (lf 3326235))) (node (node (lf 1270064576834273307) (lf 8043735266125826129950) (lf 1270064576834273307) (lf 1270064576834273307)) (node (lf 401441) (lf 738665113598590984) (lf 401441) (lf 401441)) (node (lf 1826977) (lf 7305604289999667413014) (lf 1826977) (lf 1826977)) (node (lf 3440975) (lf 1071964471373447236) (lf 3440975) (lf 3440975))) (node (node (lf 125906229502117) (lf 891801246032773128) (lf 125906229502117) (lf 125906229502117)) (node (lf 972888033719779464) (lf 909809593067159564) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 15906726093) (lf 1062931983217033238) (lf 15906726093) (lf 15906726093)) (node (lf 1144021519413788718) (lf 1126027458379677800) (lf 1144021519413788718) (lf 1144021519413788718)))) (node (node (node (lf 110511187370117) (lf 7526983234382605828120) (lf 110511187370117) (lf 110511187370117)) (node (lf 91277957943850287122137102) (lf 882795691481792545) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 119311307530389) (lf 6272586617472006963214) (lf 119311307530389) (lf 119311307530389)) (node (lf 137454792966332) (lf 1044925281288912932) (lf 137454792966332) (lf 137454792966332))) (node (node (lf 117108525703317) (lf 7527172387765978988572) (lf 117108525703317) (lf 117108525703317)) (node (lf 12685107371) (lf 115459526410322) (lf 12685107371) (lf 12685107371)) (node (lf 8191345281055680184474) (lf 8559964871516177481748) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 3211559) (lf 9224263843047671382058) (lf 3211559) (lf 3211559))) (node (node (lf 15944730714125) (lf 7822203208151649861676) (lf 15944730714125) (lf 15944730714125)) (node (lf 178125984563269) (lf 8707745983091911983112) (lf 178125984563269) (lf 178125984563269)) (node (lf 15906676901) (lf 7305658333195195957270) (lf 15906676901) (lf 15906676901)) (node (lf 3309929) (lf 1044943972986585158) (lf 3309929) (lf 3309929))) (node (node (lf 126456052433063) (lf 93461307203596) (lf 126456052433063) (lf 126456052433063)) (node (lf 8634058124478159274122) (lf 90167738400780) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1648386740367253582) (lf 747682208323780634) (lf 1648386740367253582) (lf 1648386740367253582)) (lf 5829873768000938803216))) (node (node (node (lf 909820593553129611) (lf 8043618169236979400728) (lf 909820593553129611) (lf 909820593553129611)) (node (lf 3288719377) (lf 1044926383820439590) (lf 3288719377) (lf 3288719377)) (node (lf 65426780905495) (lf 738668412133474318) (lf 65426780905495) (lf 65426780905495)) (node (lf 3187075) (lf 9224137740059081523238) (lf 3187075) (lf 3187075))) (node (node (lf 3691192343) (lf 6420241643651337650206) (lf 3691192343) (lf 3691192343)) (node (lf 12685107373) (lf 74774575415304) (lf 12685107373) (lf 12685107373)) (node (lf 1810637) (lf 747678909923115028) (lf 1810637) (lf 1810637)) (node (lf 3457327) (lf 1062942978333311018) (lf 3457327) (lf 3457327))) (node (node (lf 34636696870935) (lf 8043708253324154880046) (lf 34636696870935) (lf 34636696870935)) (node (lf 5839069255) (lf 8707809033486695284744) (lf 5839069255) (lf 5839069255)) (node (lf 1621357445551554600) (lf 7748515298953851863062) (lf 1621357445551554600) (lf 1621357445551554600)) (node (lf 3539313) (lf 945866980207509578) (lf 3539313) (lf 3539313))) (node (node (lf 128104447385737) (lf 738678859104550926) (lf 128104447385737) (lf 128104447385737)) (node (lf 129757137707210) (lf 1125993373518610444) (lf 129757137707210) (lf 129757137707210)) (node (lf 8855513644349823500462) (lf 891797396534116378) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 7600770206279531741200)))) (node (node (node (node (lf 13221568645) (lf 7527172381168909221904) (lf 13221568645) (lf 13221568645)) (node (lf 1053944578930204810) (lf 909815645347594260) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 131406606491791) (lf 115456506216460) (lf 131406606491791) (lf 131406606491791)) (node (lf 974931) (lf 7231871364596804927524) (lf 974931) (lf 974931))) (node (node (lf 113809185431691) (lf 9150296715071022415900) (lf 113809185431691) (lf 113809185431691)) (node (lf 846777897163456660) (lf 945863679390810145) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 14564368585) (lf 7748524301755060109326) (lf 14564368585) (lf 14564368585)) (node (lf 3293461) (lf 945847188998209574) (lf 3293461) (lf 3293461))) (node (node (lf 101715094446217) (lf 7896044219945569435678) (lf 101715094446217) (lf 101715094446217)) (node (lf 12819292319) (lf 8559964864919107715080) (lf 12819292319) (lf 12819292319)) (node (lf 778333) (lf 909808496374530068) (lf 778333) (lf 778333)) (node (lf 3490121) (lf 909834884653596740) (lf 3490121) (lf 3490121))) (node (node (lf 1319065) (lf 10805583884) (lf 1319065) (lf 1319065)) (node (lf 99135754527527676485877768) (lf 945833992576417804) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 16846282987) (lf 909809596020375574) (lf 16846282987) (lf 16846282987)) (node (lf 981891931620196380) (lf 1062964968565866578) (lf 981891931620196380) (lf 981891931620196380)))) (node (node (node (lf 1677860873) (lf 7822122132363240767512) (lf 1677860873) (lf 1677860873)) (node (lf 129753983303844) (lf 747686059164614682) (lf 129753983303844) (lf 129753983303844)) (node (lf 981902380739748034) (lf 5682272792713718054926) (lf 981902380739748034) (lf 981902380739748034)) (node (lf 136904768684216) (lf 8560181053094384680996) (lf 136904768684216) (lf 136904768684216))) (node (node (lf 82209907429036952849055752) (lf 8043564128240474112028) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 12416639129) (lf 1126008769299300422) (lf 12416639129) (lf 12416639129)) (node (lf 138003542139083) (lf 1044913186661007374) (lf 138003542139083) (lf 138003542139083)) (node (lf 3473693) (lf 8707746001783609655338) (lf 3473693) (lf 3473693))) (node (node (lf 102814874558603) (lf 9371927861033094037534) (lf 102814874558603) (lf 102814874558603)) (node (lf 1564833) (lf 8707610875103090622472) (lf 1564833) (lf 1564833)) (node (lf 122060556402848) (lf 693636813906198550) (lf 122060556402848) (lf 122060556402848)) (node (lf 3490139) (lf 7748542346939895201862) (lf 3490139) (lf 3490139))) (node (node (lf 1026919682362613892) (lf 1044923633363648520) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 50033081294923) (lf 1071939182068416524) (lf 50033081294923) (lf 50033081294923)) (node (lf 16175177933) (lf 1071939182606008342) (lf 16175177933) (lf 16175177933)) (node (lf 5829855753602429288464) (lf 1126029657402949740) (lf 5829855753602429288464) (lf 5829855753602429288464)))) (node (node (node (lf 110512261243017) (lf 8043492068447412797464) (lf 110512261243017) (lf 110512261243017)) (node (lf 105015105904783) (lf 909817295487451172) (lf 105015105904783) (lf 105015105904783)) (node (lf 119311307415701) (lf 8559982882616152113166) (lf 119311307415701) (lf 119311307415701)) (node (lf 115457138711704186097745982) (lf 1071946879187402788) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 99516339626117) (lf 8043699236229295472668) (lf 99516339626117) (lf 99516339626117)) (node (lf 12819325083) (lf 130852689199214) (lf 12819325083) (lf 12819325083)) (node (lf 6241869901) (lf 9224047658170929299476) (lf 6241869901) (lf 6241869901)) (node (lf 3522857) (lf 8781559999676346351658) (lf 3522857) (lf 3522857))) (node (node (lf 51129237069837) (lf 8043618180232095678508) (lf 51129237069837) (lf 51129237069837)) (node (lf 125907840344261) (lf 7748524298456525225992) (lf 125907840344261) (lf 125907840344261)) (node (lf 15638257863) (lf 9224119716864478986262) (lf 15638257863) (lf 15638257863)) (node (lf 3309933) (lf 1062958371496099910) (lf 3309933) (lf 3309933))) (node (node (lf 57727112241161) (lf 108856349040652) (lf 57727112241161) (lf 57727112241161)) (node (lf 42336231399437) (lf 945847186716147724) (lf 42336231399437) (lf 42336231399437)) (node (lf 140203907735783) (lf 8707628899397204787226) (lf 140203907735783) (lf 140203907735783)) (lf 7379400270195359711248))) (node (node (node (lf 42334217805837) (lf 8043681219631762702360) (lf 42334217805837) (lf 42334217805837)) (node (lf 7583703057) (lf 91270270599206) (lf 7583703057) (lf 7583703057)) (node (lf 122609976631495) (lf 7453232281387094294542) (lf 122609976631495) (lf 122609976631495)) (node (lf 3514795) (lf 8707745999584586399782) (lf 3514795) (lf 3514795))) (node (node (lf 10256777044239291973655) (lf 7822194193255813709854) (lf 10256777044239291973655) (lf 10256777044239291973655)) (node (lf 12685058205) (lf 5682236760618164142088) (lf 12685058205) (lf 12685058205)) (node (lf 6376087631) (lf 7453250299084138692628) (lf 6376087631) (lf 6376087631)) (node (lf 3506491) (lf 1071950177722286122) (lf 3506491) (lf 3506491))) (node (node (lf 86441664369572614550798358) (lf 9150539919346505515054) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 127008023060679) (lf 9224317867551502254088) (lf 127008023060679) (lf 127008023060679)) (node (lf 128108608430249) (lf 882787998121885718) (lf 128108608430249) (lf 128108608430249)) (node (lf 3506553) (lf 8781695125257353756746) (lf 3506553) (lf 3506553))) (node (node (lf 1044936279962468488) (lf 891801246435426318) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 43435743043599) (lf 909835981346619404) (lf 43435743043599) (lf 43435743043599)) (node (lf 1974385) (lf 8560235090792355086362) (lf 1974385) (lf 1974385)) (lf 6346436645261274316816)))) (node (node (node (node (lf 882795696851320965) (lf 7600977371862391160848) (lf 882795696851320965) (lf 882795696851320965)) (node (lf 24741897609229) (lf 81371645354004) (lf 24741897609229) (lf 24741897609229)) (node (lf 1071978770998050958) (lf 127551268519948) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 66528305913909) (lf 8707610890496253411364) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 96217938911371) (lf 8043537106642709839900) (lf 96217938911371) (lf 96217938911371)) (node (lf 12416639127) (lf 107759924707361) (lf 12416639127) (lf 12416639127)) (node (lf 14564270233) (lf 891790799330131982) (lf 14564270233) (lf 14564270233)) (node (lf 3424537) (lf 1062940779310055462) (lf 3424537) (lf 3424537))) (node (node (lf 7969822190145161560200) (lf 9371783745845017919518) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 17114325151) (lf 675614718815289352) (lf 17114325151) (lf 17114325151)) (node (lf 761937) (lf 945837293393559572) (lf 761937) (lf 761937)) (node (lf 3244363) (lf 8781596042767016542276) (lf 3244363) (lf 3244363))) (node (node (lf 160531650773029) (lf 74775447830536) (lf 160531650773029) (lf 160531650773029)) (node (lf 128107668906183) (lf 675621309442588684) (lf 128107668906183) (lf 128107668906183)) (node (lf 16846250155) (lf 8781596017478249103382) (lf 16846250155) (lf 16846250155)) (node (lf 900827138461597726) (lf 9224444009022999085138) (lf 900827138461597726) (lf 900827138461597726)))) (node (node (node (lf 22541666230281) (lf 9150287705672744402968) (lf 22541666230281) (lf 22541666230281)) (node (lf 34637770743847) (lf 909815645750247450) (lf 34637770743847) (lf 34637770743847)) (node (lf 1744981) (lf 7231799294908138962958) (lf 1744981) (lf 1744981)) (node (lf 16846119099) (lf 891802894092255268) (lf 16846119099) (lf 16846119099))) (node (node (lf 29139004497941) (lf 7379535384781250838556) (lf 29139004497941) (lf 29139004497941)) (node (lf 16711622837) (lf 1071967772794011722) (lf 16711622837) (lf 16711622837)) (node (lf 122610245066907) (lf 1125977980356427790) (lf 122610245066907) (lf 122610245066907)) (node (lf 3522847) (lf 9224254835848416624682) (lf 3522847) (lf 3522847))) (node (node (lf 120409073901723) (lf 7379517376979811090472) (lf 120409073901723) (lf 120409073901723)) (node (lf 104466222612640) (lf 7305676339897124077576) (lf 104466222612640) (lf 104466222612640)) (node (lf 1925351) (lf 7748371183765775745046) (lf 1925351) (lf 1925351)) (node (lf 3375457) (lf 909835984165224518) (lf 3375457) (lf 3375457))) (node (node (lf 1324087980348211239) (lf 88519813808136) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 120410416455883) (lf 891797393312530444) (lf 120410416455883) (lf 120410416455883)) (node (lf 15906676909) (lf 7748371185964799000602) (lf 15906676909) (lf 15906676909)) (node (lf 6641512492847125954576) (lf 137447141720180) (lf 6641512492847125954576) (lf 6641512492847125954576)))) (node (node (node (lf 900812294652502148) (lf 7379454317788934766616) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 131404458745999) (lf 1071946882073083940) (lf 131404458745999) (lf 131404458745999)) (node (lf 990910679573217428) (lf 6125057700878335901710) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 140203773386943) (lf 1125990074984349732) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 954848893111279748) (lf 7896161312436369653788) (lf 954848893111279748) (lf 954848893111279748)) (node (lf 16845856923) (lf 738665108095467528) (lf 16845856923) (lf 16845856923)) (node (lf 6241755165) (lf 6125057704176870785044) (lf 6241755165) (lf 6241755165)) (node (lf 3309867) (lf 8707809052178392956970) (lf 3309867) (lf 3309867))) (node (node (lf 121506572230805) (lf 8855355984270085161004) (lf 121506572230805) (lf 121506572230805)) (node (lf 8412670172896167502018) (lf 891787500929466376) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15503777959) (lf 7748398205363540017174) (lf 15503777959) (lf 15503777959)) (node (lf 3285391) (lf 1071965570885075014) (lf 3285391) (lf 3285391))) (node (node (lf 89464347826477860678565896) (lf 127554154201100) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 100344827939109294114947084) (lf 91267384262668) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 140203907735727) (lf 7748515301152875118618) (lf 140203907735727) (lf 140203907735727)) (lf 8043483056850111528976))) (node (node (node (lf 1207006484530167821) (lf 6198817663272125448220) (lf 1207006484530167821) (lf 1207006484530167821)) (node (lf 1523892) (lf 891806195512819754) (lf 1523892) (lf 1523892)) (node (lf 999917878962176198) (lf 747675611388231694) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 3260685) (lf 7453376409769309945894) (lf 3260685) (lf 3260685))) (node (node (lf 100066162573463) (lf 7379481342685233922078) (lf 100066162573463) (lf 100066162573463)) (node (lf 1548445) (lf 7748272096877392019464) (lf 1548445) (lf 1548445)) (node (lf 8523603999) (lf 7305793440084505690132) (lf 8523603999) (lf 8523603999)) (node (lf 3440961) (lf 1125993373519233066) (lf 3440961) (lf 3440961))) (node (node (lf 7010483411371519295630) (lf 8043618185729653817398) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 1035941177416278210) (lf 1062924286769856520) (lf 1035941177416278210) (lf 1035941177416278210)) (node (lf 132506789159081) (lf 7748524306153106620438) (lf 132506789159081) (lf 132506789159081)) (node (lf 3359103) (lf 1062960570519355466) (lf 3359103) (lf 3359103))) (node (node (lf 1342104577880981547) (lf 1062938032275816462) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 61029271330831) (lf 1071965570347876364) (lf 61029271330831) (lf 61029271330831)) (node (lf 111225898279995991998988336) (lf 945840592062660634) (lf 111225898279995991998988336) (lf 111225898279995991998988336)) (lf 8043537100045640073232)))) (node (node (node (node (lf 581641) (lf 6198808653873847435288) (lf 581641) (lf 581641)) (node (lf 90673421238059478307651620) (lf 765694402843910166) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 7583965257) (lf 130849803452428) (lf 7583965257) (lf 7583965257)) (node (lf 69827109511255) (lf 7231889378995314442276) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 927828394321764490) (lf 6862963500321660567580) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 105015642742935) (lf 909835981346619425) (lf 105015642742935) (lf 105015642742935)) (node (lf 52232909840411) (lf 909805197973864462) (lf 52232909840411) (lf 52232909840411)) (node (lf 3195163) (lf 1071947978699030566) (lf 3195163) (lf 3195163))) (node (node (lf 50031738724379) (lf 7600977379558972555294) (lf 50031738724379) (lf 50031738724379)) (node (lf 499769) (lf 693629117324804104) (lf 499769) (lf 499769)) (node (lf 663585) (lf 9224434967738883866644) (lf 663585) (lf 663585)) (node (lf 3457357) (lf 1044942873474957380) (lf 3457357) (lf 3457357))) (node (node (lf 95119098552453) (lf 747686057956655112) (lf 95119098552453) (lf 95119098552453)) (node (lf 119310502109321) (lf 81371645247500) (lf 119310502109321) (lf 119310502109321)) (node (lf 200118633340972) (lf 8781695096670051434518) (lf 200118633340972) (lf 200118633340972)) (node (lf 918841538044854318) (lf 1062977063193772136) (lf 918841538044854318) (lf 918841538044854318)))) (node (node (node (lf 84122371432581) (lf 6420178589958019465240) (lf 84122371432581) (lf 84122371432581)) (node (lf 61026049810447) (lf 1125988427864424474) (lf 61026049810447) (lf 61026049810447)) (node (lf 64327672045637) (lf 675618017215954958) (lf 64327672045637) (lf 64327672045637)) (node (lf 16846266557) (lf 8707809048879858073636) (lf 16846266557) (lf 16846266557))) (node (node (lf 1243022086335823893) (lf 8043618171436002656284) (lf 1243022086335823893) (lf 1243022086335823893)) (node (lf 34638576050203) (lf 111061479899210) (lf 34638576050203) (lf 34638576050203)) (node (lf 120410684874907) (lf 7231799298206673846292) (lf 120410684874907) (lf 120410684874907)) (node (lf 3260709) (lf 8707755008982864412714) (lf 3260709) (lf 3260709))) (node (node (lf 981886983952629915) (lf 8043681228427855724584) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 1728707) (lf 765686711228645384) (lf 1728707) (lf 1728707)) (node (lf 15906709733) (lf 738672810179985430) (lf 15906709733) (lf 15906709733)) (node (lf 3514795) (lf 8707809067571555745862) (lf 3514795) (lf 3514795))) (node (node (lf 127005875364007) (lf 88520752545804) (lf 127005875364007) (lf 127005875364007)) (node (lf 8634058124478226456770) (lf 747687700647411724) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 69826572574799) (lf 7231871359099246788634) (lf 69826572574799) (lf 69826572574799)) (lf 7822104113566684741648))) (node (node (node (lf 13624270987) (lf 7600842268271616311320) (lf 13624270987) (lf 13624270987)) (node (lf 1071961176664260750) (lf 882796797234806822) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1761367) (lf 7748371179367729233934) (lf 1761367) (lf 1761367)) (node (lf 140203706269886) (lf 8707628905994274553894) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 1237015) (lf 9371927859933582409756) (lf 1237015) (lf 1237015)) (node (lf 4094124061) (lf 909801896485683208) (lf 4094124061) (lf 4094124061)) (node (lf 14832853149) (lf 7748380189865518874644) (lf 14832853149) (lf 14832853149)) (node (lf 3457325) (lf 8707908131370195288106) (lf 3457325) (lf 3457325))) (node (node (lf 8117414157133615939732) (lf 7600959373956556062766) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 8412670172895966150788) (lf 909801899304763400) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 66528037642281) (lf 765694407944257558) (lf 66528037642281) (lf 66528037642281)) (node (lf 3408241) (lf 1126008766682021958) (lf 3408241) (lf 3408241))) (node (node (lf 101716168335497) (lf 137449758998540) (lf 101716168335497) (lf 101716168335497)) (node (lf 130306960629963) (lf 1044928579017981964) (lf 130306960629963) (lf 130306960629963)) (node (lf 131407143362735) (lf 8560181047596826542106) (lf 131407143362735) (lf 131407143362735)) (lf 6420178585559972954128))) (node (node (node (lf 25840603766799) (lf 6862900449926877265948) (lf 25840603766799) (lf 25840603766799)) (node (lf 64324987297813) (lf 945849391041364010) (lf 64324987297813) (lf 64324987297813)) (node (lf 999917328870719638) (lf 8707628892800135020558) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 3440913) (lf 891803993469665318) (lf 3440913) (lf 3440913))) (node (node (lf 1253401) (lf 9371729702649489375262) (lf 1253401) (lf 1253401)) (node (lf 8523341883) (lf 7748299118475156291592) (lf 8523341883) (lf 8523341883)) (node (lf 17114587355) (lf 7748524305053594992660) (lf 17114587355) (lf 17114587355)) (node (lf 3547567) (lf 8707755023276515573828) (lf 3547567) (lf 3547567))) (node (node (lf 8191210140627843072142) (lf 8043708259921224646714) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 44535120453701) (lf 1125974681821560840) (lf 44535120453701) (lf 44535120453701)) (node (lf 8855486620552901755048) (lf 891795197376643094) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 878285499884830736) (lf 111058594201674) (lf 878285499884830736) (lf 878285499884830736))) (node (node (lf 102816082665643) (lf 1125988427059118094) (lf 102816082665643) (lf 102816082665643)) (node (lf 131405532717255) (lf 945866977925742604) (lf 131405532717255) (lf 131405532717255)) (node (lf 132507124990184) (lf 1062934182374506522) (lf 132507124990184) (lf 132507124990184)) (lf 7600833256674315042832))))) (node (node (node (node (node (lf 13020250244) (lf 8855220860888101011472) (lf 13020250244) (lf 13020250244)) (node (lf 837765199746654346) (lf 882786895388745748) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 131406606491847) (lf 1044950569250865164) (lf 131406606491847) (lf 131406606491847)) (node (lf 1007733) (lf 1125984577426194458) (lf 1007733) (lf 1007733))) (node (node (lf 43433863667727) (lf 7895918118056491204636) (lf 43433863667727) (lf 43433863667727)) (node (lf 12148056213) (lf 1125993376136511530) (lf 12148056213) (lf 12148056213)) (node (lf 14564384969) (lf 7748515294555805351950) (lf 14564384969) (lf 14564384969)) (node (lf 3195157) (lf 909818392113397798) (lf 3195157) (lf 3195157))) (node (node (lf 84628054252200188107194376) (lf 7379535385880762466334) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 12819325103) (lf 7305586267904576503816) (lf 12819325103) (lf 12819325103)) (node (lf 17114587343) (lf 891794097999233044) (lf 17114587343) (lf 17114587343)) (node (lf 3342661) (lf 7748542345840383574084) (lf 3342661) (lf 3342661))) (node (node (lf 270353) (lf 7896134315027861192776) (lf 270353) (lf 270353)) (node (lf 57729796874309) (lf 765690004797243404) (lf 57729796874309) (lf 57729796874309)) (node (lf 16846266603) (lf 8707773012386257649686) (lf 16846266603) (lf 16846266603)) (node (lf 878288799225069596) (lf 1044950570056351826) (lf 878288799225069596) (lf 878288799225069596)))) (node (node (node (lf 581655) (lf 7379400274593406222360) (lf 581655) (lf 581655)) (node (lf 130304812884139) (lf 1071945232067444758) (lf 130304812884139) (lf 130304812884139)) (node (lf 6107603027) (lf 6124985643284297842702) (lf 6107603027) (lf 6107603027)) (node (lf 16712007864) (lf 882795694703280164) (lf 16712007864) (lf 16712007864))) (node (node (lf 9346855575561) (lf 7527055294175667142684) (lf 9346855575561) (lf 9346855575561)) (node (lf 8120639513) (lf 1071965573770756166) (lf 8120639513) (lf 8120639513)) (node (lf 121510733439179) (lf 945833994858676238) (lf 121510733439179) (lf 121510733439179)) (node (lf 3375389) (lf 7453367404769078444074) (lf 3375389) (lf 3375389))) (node (node (lf 87421711769739) (lf 8043744273325080887326) (lf 87421711769739) (lf 87421711769739)) (node (lf 96718788214909369626001440) (lf 7231871349203642138632) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 1810649) (lf 7748326147769501958166) (lf 1810649) (lf 1810649)) (node (lf 3490127) (lf 107760059318340) (lf 3490127) (lf 3490127))) (node (node (lf 810742502202318980) (lf 891787501667663880) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 1044953874296258696) (lf 945838390622994444) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 15906726061) (lf 1062931983351250966) (lf 15906726061) (lf 15906726061)) (node (lf 981891933633462330) (lf 1126027458379694184) (lf 981891933633462330) (lf 981891933633462330)))) (node (node (node (lf 92919001391241) (lf 7600770210677578252312) (lf 92919001391241) (lf 92919001391241)) (node (lf 105015105904807) (lf 882795697723179044) (lf 105015105904807) (lf 105015105904807)) (node (lf 121510330785989) (lf 7231817309306648477710) (lf 121510330785989) (lf 121510330785989)) (node (lf 15839494332) (lf 1062939679798427684) (lf 15839494332) (lf 15839494332))) (node (node (lf 99516071190661) (lf 8043681221830785957916) (lf 99516071190661) (lf 99516071190661)) (node (lf 12685107355) (lf 1126015366369067090) (lf 12685107355) (lf 12685107355)) (node (lf 9224371956933029675162) (lf 8781325800401094754324) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3227943) (lf 7748542331546732412970) (lf 3227943) (lf 3227943))) (node (node (lf 33537051025429) (lf 8043564137036567134252) (lf 33537051025429) (lf 33537051025429)) (node (lf 178126521434181) (lf 882780301540491272) (lf 178126521434181) (lf 178126521434181)) (node (lf 15369543845) (lf 7748380190965030502422) (lf 15369543845) (lf 15369543845)) (node (lf 3178861) (lf 1044943973120802886) (lf 3178861) (lf 3178861))) (node (node (lf 1384489) (lf 93469293232140) (lf 1384489) (lf 1384489)) (node (lf 1679437) (lf 90167872618508) (lf 1679437) (lf 1679437)) (node (lf 1648379043718479918) (lf 747682208457998362) (lf 1648379043718479918) (lf 1648379043718479918)) (lf 6198808649475800924176))) (node (node (node (lf 24740957921293) (lf 7527172385566955733016) (lf 24740957921293) (lf 24740957921293)) (node (lf 3288702993) (lf 1062940782329954342) (lf 3288702993) (lf 3288702993)) (node (lf 119311441748167) (lf 9224110705267177717774) (lf 119311441748167) (lf 119311441748167)) (node (lf 3252619) (lf 7305793449980110340134) (lf 3252619) (lf 3252619))) (node (node (lf 3691241495) (lf 6862963501421172195358) (lf 3691241495) (lf 3691241495)) (node (lf 12685107357) (lf 74774709633032) (lf 12685107357) (lf 12685107357)) (node (lf 14832738461) (lf 9224119715764967358484) (lf 14832738461) (lf 14832738461)) (node (lf 3506479) (lf 1062942978467528746) (lf 3506479) (lf 3506479))) (node (node (lf 52228882915343) (lf 9150512897748741242926) (lf 52228882915343) (lf 52228882915343)) (node (lf 1468220762757857351) (lf 8781596009781667708936) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 1621361843598065704) (lf 8560172038198548529174) (lf 1621361843598065704) (lf 1621361843598065704)) (node (lf 3178869) (lf 945866980341727306) (lf 3178869) (lf 3178869))) (node (node (lf 828755251310133384) (lf 747686058359308302) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 129757137707204) (lf 891820483057057804) (lf 129757137707204) (lf 129757137707204)) (node (lf 9372026984762365821102) (lf 9224263834251578359834) (lf 9372026984762365821102) (lf 9372026984762365821102)) (lf 7822131135164449013776)))) (node (node (node (node (lf 11074183301) (lf 7600959357463881646096) (lf 11074183301) (lf 11074183301)) (node (lf 1053944579064422538) (lf 945837291111456788) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 1071978770998051014) (lf 115456640434188) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 1007699) (lf 7305658340891777351716) (lf 1007699) (lf 1007699))) (node (node (lf 96217938927759) (lf 9371657643955939688476) (lf 96217938927759) (lf 96217938927759)) (node (lf 1499191) (lf 945863684692525124) (lf 1499191) (lf 1499191)) (node (lf 16711885013) (lf 8560181040999756775438) (lf 16711885013) (lf 16711885013)) (node (lf 3326229) (lf 945847189132427302) (lf 3326229) (lf 3326229))) (node (node (lf 6789122479188201341064) (lf 8043618172535514284062) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 17114325175) (lf 8707538817509052563464) (lf 17114325175) (lf 17114325175)) (node (lf 778321) (lf 8560235087493820203028) (lf 778321) (lf 778321)) (node (lf 3539273) (lf 9224281871739832057924) (lf 3539273) (lf 3539273))) (node (node (lf 1319057) (lf 93469293944874) (lf 1319057) (lf 1319057)) (node (lf 119310502125765) (lf 1062927584632881164) (lf 119310502125765) (lf 119310502125765)) (node (lf 16040943819) (lf 9224281846451064619030) (lf 16040943819) (lf 16040943819)) (node (lf 878296495940796446) (lf 1062964968700084306) (lf 878296495940796446) (lf 878296495940796446)))) (node (node (node (lf 4899086345) (lf 7895909108658213191704) (lf 4899086345) (lf 4899086345)) (node (lf 129754989961386) (lf 765696601867165722) (lf 129754989961386) (lf 129754989961386)) (node (lf 117661972979906) (lf 6051207674188580175886) (lf 117661972979906) (lf 117661972979906)) (node (lf 2056315) (lf 8707755005684329529380) (lf 2056315) (lf 2056315))) (node (node (lf 10738606222) (lf 6863008536317934354460) (lf 10738606222) (lf 10738606222)) (node (lf 16711622839) (lf 945866983227408458) (lf 16711622839) (lf 16711622839)) (node (lf 138003542139035) (lf 1062927585170522126) (lf 138003542139035) (lf 138003542139035)) (node (lf 3490077) (lf 8781532978078582079530) (lf 3490077) (lf 3490077))) (node (node (lf 120407060603019) (lf 7527046293573482151976) (lf 120407060603019) (lf 120407060603019)) (node (lf 1548473) (lf 747672312719130632) (lf 1548473) (lf 1548473)) (node (lf 1892581) (lf 6125057705276382412822) (lf 1892581) (lf 1892581)) (node (lf 3539291) (lf 8560199086184591867974) (lf 3539291) (lf 3539291))) (node (node (lf 1026919682631049348) (lf 1062938031873163272) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 181424653697099) (lf 82471156891660) (lf 181424653697099) (lf 181424653697099)) (node (lf 16175177901) (lf 82471291879446) (lf 16175177901) (lf 16175177901)) (node (lf 6198790635077291409424) (lf 130849803501678) (lf 6198790635077291409424) (lf 6198790635077291409424)))) (node (node (node (lf 756688309946753156) (lf 8855148807692109463576) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 131404458746027) (lf 945846087204503585) (lf 131404458746027) (lf 131404458746027)) (node (lf 121510330671253) (lf 8781343811501069385742) (lf 121510330671253) (lf 121510330671253)) (node (lf 115457138711701987074490430) (lf 9224443983734231646244) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 117108525670533) (lf 8855355975473992138780) (lf 117108525670533) (lf 117108525670533)) (node (lf 16845889723) (lf 10805493876) (lf 16845889723) (lf 16845889723)) (node (lf 6241869853) (lf 7305604288900155785236) (lf 6241869853) (lf 6241869853)) (node (lf 3162411) (lf 909820591002435626) (lf 3162411) (lf 3162411))) (node (node (lf 85835946946058649289785356) (lf 7527172396562072010796) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 125908377247941) (lf 8707754990291166740488) (lf 125908377247941) (lf 125908377247941)) (node (lf 15638257831) (lf 7231889371298733047830) (lf 15638257831) (lf 15638257831)) (node (lf 3342701) (lf 1062958371630317638) (lf 3342701) (lf 3342701))) (node (node (lf 31338833158153) (lf 108862456250380) (lf 31338833158153) (lf 31338833158153)) (node (lf 59928551710733) (lf 1062940778772611084) (lf 59928551710733) (lf 59928551710733)) (node (lf 132507192058063) (lf 765696606833295386) (lf 132507192058063) (lf 132507192058063)) (lf 7600761199080276983824))) (node (node (node (lf 1206988891270283277) (lf 9371846792941266337816) (lf 1206988891270283277) (lf 1206988891270283277)) (node (lf 12550856885) (lf 1125991177113255974) (lf 12550856885) (lf 12550856885)) (node (lf 122609976631447) (lf 7748380186566983991310) (lf 122609976631447) (lf 122609976631447)) (node (lf 3547567) (lf 882796794214907942) (lf 3547567) (lf 3547567))) (node (node (lf 100615985504407) (lf 7895981169550786134046) (lf 100615985504407) (lf 100615985504407)) (node (lf 1548469) (lf 6124958618387998687240) (lf 1548469) (lf 1548469)) (node (lf 8523604059) (lf 7748398204264028389396) (lf 8523604059) (lf 8523604059)) (node (lf 3350935) (lf 9224443987032766529578) (lf 3350935) (lf 3350935))) (node (node (lf 86441664369572614550765582) (lf 8855419035764380090414) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 127008023109831) (lf 1044909888126124040) (lf 127008023109831) (lf 127008023109831)) (node (lf 132506789388489) (lf 882787998256103446) (lf 132506789388489) (lf 132506789388489)) (node (lf 3187075) (lf 1044946172009840714) (lf 3187075) (lf 3187075))) (node (node (lf 1044936279962452104) (lf 909815644944941070) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 52232104534031) (lf 945864778902454284) (lf 52232104534031) (lf 52232104534031)) (node (lf 62129856946281) (lf 8707809043382299934746) (lf 62129856946281) (lf 62129856946281)) (lf 6420223621556246741008)))) (node (node (node (node (lf 122889) (lf 7896134284241535614992) (lf 122889) (lf 122889)) (node (lf 59926403964965) (lf 738672804677034006) (lf 59926403964965) (lf 59926403964965)) (node (lf 1071978770998018190) (lf 129750157590540) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 1675405039931916340) (lf 747687705881919524) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 113810124955787) (lf 9150341751067296202780) (lf 113810124955787) (lf 113810124955787)) (node (lf 12819292327) (lf 107762944999492) (lf 12819292327) (lf 12819292327)) (node (lf 16711884953) (lf 891790799464349710) (lf 16711884953) (lf 16711884953)) (node (lf 3490073) (lf 1062940779444273190) (lf 3490073) (lf 3490073))) (node (node (lf 1269787) (lf 7600959365160463040542) (lf 1269787) (lf 1269787)) (node (lf 516157) (lf 9224047651573859532808) (lf 516157) (lf 516157)) (node (lf 761889) (lf 945837293527777300) (lf 761889) (lf 761889)) (node (lf 3260747) (lf 945863681672626244) (lf 3260747) (lf 3260747))) (node (node (lf 160532187643941) (lf 725157614459142152) (lf 160532187643941) (lf 160532187643941)) (node (lf 119310502125705) (lf 891794094777597964) (lf 119310502125705) (lf 119310502125705)) (node (lf 15772246187) (lf 945838392905187350) (lf 15772246187) (lf 15772246187)) (node (lf 918841536971112478) (lf 115456640712786) (lf 918841536971112478) (lf 918841536971112478)))) (node (node (node (lf 40133852274697) (lf 9371648634557661675544) (lf 40133852274697) (lf 40133852274697)) (node (lf 25841409253391) (lf 945844442769276954) (lf 25841409253391) (lf 25841409253391)) (node (lf 64327135158341) (lf 7305586271203111387150) (lf 64327135158341) (lf 64327135158341)) (node (lf 138004481663163) (lf 909817292467552292) (lf 138004481663163) (lf 138004481663163))) (node (node (lf 46731190542357) (lf 7527109337371195686940) (lf 46731190542357) (lf 46731190542357)) (node (lf 12416524441) (lf 1071967770646528074) (lf 12416524441) (lf 12416524441)) (node (lf 138003676356811) (lf 1125977980356444174) (lf 138003676356811) (lf 138003676356811)) (node (lf 3178789) (lf 7453376411968333201450) (lf 3178789) (lf 3178789))) (node (node (lf 120409073868939) (lf 8043618178033072422952) (lf 120409073868939) (lf 120409073868939)) (node (lf 1614019) (lf 7748398197666958622728) (lf 1614019) (lf 1614019)) (node (lf 1892547) (lf 8560027923010472411158) (lf 1892547) (lf 1892547)) (node (lf 3440993) (lf 909835984299442246) (lf 3440993) (lf 3440993))) (node (node (lf 100617059377319) (lf 1125988426656464904) (lf 100617059377319) (lf 100617059377319)) (node (lf 113813212455051) (lf 945840589646282764) (lf 113813212455051) (lf 113813212455051)) (node (lf 15906480301) (lf 738675009069023258) (lf 15906480301) (lf 15906480301)) (lf 7379382255796850196496))) (node (node (node (lf 900812294652559497) (lf 6420241640352802766872) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 855780147877691534) (lf 90170758955044) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 972894631594852500) (lf 6272631653468280750094) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 140204511707358) (lf 7231889380094826070054) (lf 140204511707358) (lf 140204511707358))) (node (node (lf 954862087519273109) (lf 8043744272225569259548) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 138001260044443) (lf 747672307484426248) (lf 138001260044443) (lf 138001260044443)) (node (lf 14832853205) (lf 6272640663966070390804) (lf 14832853205) (lf 14832853205)) (node (lf 3326251) (lf 8781596028473365381162) (lf 3326251) (lf 3326251))) (node (node (lf 121508719730843) (lf 7600878309163263246382) (lf 121508719730843) (lf 121508719730843)) (node (lf 7822338331541218279556) (lf 9224263824355973709832) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1071984270166769830) (lf 8560054944608236683286) (lf 1071984270166769830) (lf 1071984270166769830)) (node (lf 3309935) (lf 9224444002425929318470) (lf 3309935) (lf 3309935))) (node (node (lf 101716168335525) (lf 130852689133580) (lf 101716168335525) (lf 101716168335525)) (node (lf 100344827939109294114897932) (lf 1125991174495322124) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 131407411798191) (lf 882790197145141274) (lf 131407411798191) (lf 131407411798191)) (lf 9371648630159615164432))) (node (node (node (lf 1171471) (lf 6346391615862070296604) (lf 1171471) (lf 1171471)) (node (lf 1523894) (lf 909820588183601185) (lf 1523894) (lf 1523894)) (node (lf 999917878962176150) (lf 7231889366900686536718) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 3293453) (lf 7748524314949199642662) (lf 3293453) (lf 3293453))) (node (node (lf 117658348617879) (lf 7600842271570151194654) (lf 117658348617879) (lf 117658348617879)) (node (lf 4228341815) (lf 639585921662042120) (lf 4228341815) (lf 4228341815)) (node (lf 105785658223678075989245982) (lf 7453367392674450538516) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3473729) (lf 7453376426261984362564) (lf 3473729) (lf 3473729))) (node (node (lf 8191075032088930599054) (lf 8043699250522946633782) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 1035945575462789314) (lf 1071931486024613896) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 136904835670185) (lf 8560181045397803286550) (lf 136904835670185) (lf 136904835670185)) (node (lf 3383707) (lf 1062960570653573194) (lf 3383707) (lf 3383707))) (node (node (lf 163830319906859) (lf 1071945231530573838) (lf 163830319906859) (lf 163830319906859)) (node (lf 100949364644900102929465358) (lf 108859436351500) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 111225898279995991730552880) (lf 1044919783730774042) (lf 111225898279995991730552880) (lf 111225898279995991730552880)) (lf 6420241635954756255760)))) (node (node (node (node (lf 188431) (lf 6346382606463792283672) (lf 188431) (lf 188431)) (node (lf 90673421238059478307651596) (lf 765700457405693974) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 5436416017) (lf 7919796236) (lf 5436416017) (lf 5436416017)) (node (lf 69827109511223) (lf 7305676355290286866468) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 927837190414786698) (lf 7379472334386467536924) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 855785096552431766) (lf 909835987185123398) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 67626072694859) (lf 9224281842053018107918) (lf 67626072694859) (lf 67626072694859)) (node (lf 3244315) (lf 91267384901670) (lf 3244315) (lf 3244315))) (node (node (lf 50031738740763) (lf 8043699237328807100446) (lf 50031738740763) (lf 50031738740763)) (node (lf 499761) (lf 6125057697579801018376) (lf 499761) (lf 499761)) (node (lf 106390194915959185433296928) (lf 81371780251668) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3490125) (lf 1062957271984472132) (lf 3490125) (lf 3490125))) (node (node (lf 125905692598437) (lf 765700456466169864) (lf 125905692598437) (lf 125905692598437)) (node (lf 128106595131529) (lf 738672804676943884) (lf 128106595131529) (lf 128106595131529)) (node (lf 1639371844329504812) (lf 1044917584707518486) (lf 1639371844329504812) (lf 1639371844329504812)) (node (lf 954870335063883822) (lf 1062977063327989864) (lf 954870335063883822) (lf 954870335063883822)))) (node (node (node (lf 92918464454789) (lf 6641539518842936737816) (lf 92918464454789) (lf 92918464454789)) (node (lf 34637770711055) (lf 747687700647411745) (lf 34637770711055) (lf 34637770711055)) (node (lf 64327135043605) (lf 675618017350172686) (lf 64327135043605) (lf 64327135043605)) (node (lf 16779149532) (lf 945846089486581796) (lf 16779149532) (lf 16779149532))) (node (node (lf 1243039678521868309) (lf 8855274910680699322396) (lf 1243039678521868309) (lf 1243039678521868309)) (node (lf 67623924883483) (lf 1126010968322555978) (lf 67623924883483) (lf 67623924883483)) (node (lf 138003407855771) (lf 7305586274501646270484) (lf 138003407855771) (lf 138003407855771)) (node (lf 3309861) (lf 8781541985277836836906) (lf 3309861) (lf 3309861))) (node (node (lf 981886983818403978) (lf 8855337967672552390696) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 1613893) (lf 765686711362863112) (lf 1613893) (lf 1613893)) (node (lf 15638241477) (lf 9224110709665224228886) (lf 15638241477) (lf 15638241477)) (node (lf 3539297) (lf 8781596043866528170054) (lf 3539297) (lf 3539297))) (node (node (lf 100067236446375) (lf 88521021014028) (lf 100067236446375) (lf 100067236446375)) (node (lf 8043708269824413548682) (lf 765702099425329164) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 69826572574767) (lf 7305658335394219212826) (lf 69826572574767) (lf 69826572574767)) (lf 7895891089861657165840))) (node (node (node (lf 11476885643) (lf 7379517368183718068248) (lf 11476885643) (lf 11476885643)) (node (lf 1071961176664227982) (lf 891803996489564198) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 65426781003847) (lf 8707601871202370748430) (lf 65426781003847) (lf 65426781003847)) (node (lf 1056895) (lf 8781415882289246978086) (lf 1056895) (lf 1056895))) (node (node (lf 2080579607) (lf 6862945487022662680606) (lf 2080579607) (lf 2080579607)) (node (lf 4094074909) (lf 945830694041518088) (lf 4094074909) (lf 4094074909)) (node (lf 14832804045) (lf 8560036929110215540756) (lf 14832804045) (lf 14832804045)) (node (lf 3506477) (lf 1044928579823796266) (lf 3506477) (lf 3506477))) (node (node (lf 990895282853224602) (lf 9150485876150976970798) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 1630279) (lf 909801899438981128) (lf 1630279) (lf 1630279)) (node (lf 62129453998121) (lf 9224137731262988501014) (lf 62129453998121) (lf 62129453998121)) (node (lf 3457393) (lf 8560235117180634153034) (lf 3457393) (lf 3457393))) (node (node (lf 128104447402121) (lf 725160913396727822) (lf 128104447402121) (lf 128104447402121)) (node (lf 130306960629957) (lf 1071950177184858124) (lf 130306960629957) (lf 130306960629957)) (node (lf 140203773255855) (lf 8707755000186771390490) (lf 140203773255855) (lf 140203773255855)) (lf 6862900443329807499280))) (node (node (node (lf 43432789811215) (lf 7379409283991684235292) (lf 43432789811215) (lf 43432789811215)) (node (lf 12416622757) (lf 1071950180607967274) (lf 12416622757) (lf 12416622757)) (node (lf 8120901719) (lf 8781415869095107444750) (lf 8120901719) (lf 8120901719)) (node (lf 3457297) (lf 891803993603883046) (lf 3457297) (lf 3457297))) (node (node (lf 13745439023113) (lf 6863008537417445982238) (lf 13745439023113) (lf 13745439023113)) (node (lf 4228309023) (lf 6051207670890045292552) (lf 4228309023) (lf 4228309023)) (node (lf 14967070879) (lf 8560181044298291658772) (lf 14967070879) (lf 14967070879)) (node (lf 3178821) (lf 8781541999571487998020) (lf 3178821) (lf 3178821))) (node (node (lf 1318945) (lf 8043735281518988918842) (lf 1318945) (lf 1318945)) (node (lf 48933166964805) (lf 675618010907656204) (lf 48933166964805) (lf 48933166964805)) (node (lf 9150634525732254580904) (lf 891795197510860822) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 878287698908119056) (lf 1126010965705261130) (lf 878287698908119056) (lf 878287698908119056))) (node (node (lf 96218878664843) (lf 738671705165406228) (lf 96218878664843) (lf 96218878664843)) (node (lf 113813078204559) (lf 1044946171204288524) (lf 113813078204559) (lf 113813078204559)) (node (lf 16175186156) (lf 9224434971037418749978) (lf 16175186156) (lf 16175186156)) (lf 7379481334988652527632))))))
set_option maxRecDepth 524288 in
private def p27371 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x62c86050998026426285cc2e5217142de19b90b6a153061c854507f8cc641fa847c337211d412e19b904aa09f12348275031866e40c2058c18f016105760c5815c86b30cdc1ac40af831e02ba0adc18b02b505660c5815887830cec1e0417d831205f20bcc18902f10d5e19b835686bb0cdc1ae442f867a10ba216c33d085909ae331826a86ab0cdc1aa437786720dda1b9c33906e50dd619c837488630cf42184433867a10ca1dec33b07790f1619d83c4822b063408a4111831a04421dfc33b077d0f0e19d83c282ef06240bb417b831205ea845c337211542ce0c690b2a06b0bc481a4ff580c63fd2365c76b0d9540662f683e90bc91bee193851f20321bea378c32705821ba437850dd864e1bf437d50db8aa2102c1bc50d982e241ca3bbc241047a3962371c7770dc542be02d90aea1af017c168820ea1ab09240e2495f819a0a32461c33b1185246e25e83c48193001c06480f69027246c4af807d10251d4e3b48752a1a7128c1d950d180120a3247dc6490b911d463b88750900f16f4403807f11f5433e1e78219131543361c083449fcf07640d5498b9fce07e24c4c801102a021c3f1480593121fac0438804931301fc04088f892bb25744c585bf1311432e48b880ea19300dc1338067212d1d5e06782f121750586295852705da05822e3c5c7075e1c643ab50c789fa1972862c29904ee0c2407a50c385ea1912860c00902b542fe26c852ca17b138432150bb8316058285cc1fd045d422e006853f211542ce07882ad216542de2a1835c8e5f14841f246b5890e19be280852c82df147c397816e81d7060c278811b01d605b4252866f0d69414e0079052a16b060c170806702a542ce2458110a1630044003435b86ae0d6c2a183e4a15f092410750ad853609ca354c6a9068d42ae14d80fa8d031cf434050a984da108405440c7818e001a853c47101ed261619c800d07260d62357c73d0d5d24b62a683a891bb0e4c02a48c38b2e14ea447c92d11ba230c08f888e925b24b448a811b130917de19c85f69fdb3fb42fc492d823a046449650a5857e07e2851c5510bc142860048006a13f003422d509d87b6116a84dc42b08ed42662a3835a8d27061434946958ed61a5237ac6f5064d425e0c28107015a425634a876b0cf91a5e39e86968e6f0174003472f8d621cd233fc51f0d2a1dac39b466b8cd619fa337c66f0e5d1ac63bb86b0a1270234003509180c6001a847c01106b91a4e083869302a5423608480f88e0b1c141a3508b873e0d62844c349210f1c140cb477380b6001a341c66f0d051d7e1a286a98e0a0652349c6a90ee61a4a2c1c66b0ebd16062c1852f0b01421600580068d9b19bc366508383ca06aa840c061000d41fe13684210bf141f61a4907b8e0e3f9635b81988e0b1afc360c7330e091a663608fe5069117a633786988bcf17a429a85e6a0f30b4413b507780be001a83ac2d504ed41ce02c8140a0e30b5409c506f8aa20de2836c171027541ae2388378a0d30164003506784fa06621bcc33906f141960968006a0c70acc13950618b6614ea82fc2e704e9417628f864b0eea1cd281dc2ed0316138c81d505b83160b9c82cc3050669057e0c5815ea0af0acc1568272a0ab151c0d650538a8206b2828c08100fe20f2827c34b0749413624684548ae715b42b9853aa097135c26c835ca093211c03e885c8de71bcc1935047861609da822c5ef0b8d245e48b808100fe23d248bc91700fa2572821c1e703de153c0e25041866e0d6a81fc30d061209da81ec19b03dd19b635782c10cda1bb281dc0d102c14066337873e829f40640a746d98ee61b6281cc2b1055609ca81ac18b20691cee336873b0a3d40de0c584e302bd40d6273815ea0670d2c22d471f8e7a1c7a3bac7770ee91a7634e86918ee21a4234fc7690d3d40c629f835aa05f091c107502d8aaa14ea815c2cf0c5b0a5c13b45778aee18b2814c5870b7127064e08334a04f0b9413a50258b2a14ea811c54f0a75408629e853aa03f0bac19a410f831a043a0bac18902e940761a583a8a037161c29d50198d5e0c9c33686f8a02f280419a501594b60cd2809c58d1ff540462728646a01f1824678500d9c7238de3028e36a01712448005009850e034a803ca05066940161d78fc503f1400e26f845a8227063424a8112a00306340894fff860e0b627fec189061205d27fdc5510a753fe613b8275061e3fde154829e9feb0cec2cb83c49fe716547f946e98eee1ba27f5c33d1fd53fce169820e9fe3163429d437186720dc2327c65f0c9d3fbe3b986a89fdb0c9c3af87610ded3fae22584308e471ddc391459d8b3a3fa636787478ede1d1a7f3cfc507611b5e15d82768cd319a436b4fe58cd21c1a7f1c3b31fc33f140fd4fdf801e001a38ac00d000d1b4e3b487148ccf1b4c0ca86670d751ade33486c08ccb199435b81989fbb06647edcfcd0d9d1ca637f87289fb3051409280c10d361a163b786849faf05140924fd5872215e27e9c23903ed3f460a280c09f9f001c10081ae9f9b1dbc35b46718ede19c27e5c0110896036a7e4c71907653f1e7e083449f8b1b5438cc7330e313f0e1d883491f831c4437fc76f0dfd3efe1f585c69f7b086c1e78fbb828a01d27dcc3cb06911c263b887088d8b1da436945f788e210ca20ec7710d8909ae20e826b0abe17da7dbc3690745) (q (ReplayFast.packedGroup 6 0x197431c51df8aa6477a922c54f03b60abc0e152438a8a16e2920c093015d48fe11283e6a47b165c1858305235948ee30185e0a47313e42968487090a426291bc59724323fd41ba8379240313e490052358bde167a919c3cd068945c62829170a4630f34883d107069148be2cb91af04160c1c19a522d89ce42ea915c4e3217548a60d782b10355489e00581e1035948961c58344a44710cc218848508f51a96352871aa443002c0ec921aa43f154c12981c4a43b137c296521b83560bac0d6521980c60f0290bc2e3035d48567f381d9242714bc0e151038016440a908c0470229483e1c18344a2ff141c8bf520d83ba06fa905c5550389482627d85010865481e25d8432a40b083c172820aa407077c0e05201890e42fa8ffc3f1076547f626c83e0a3f70f641c7852ca3f3082c18282ab23e547de10791f3041547d618680f30a0a05f28d7c597235d47ce1728334943307040df8535060a083a4ccca19133247b60c7818d23d947c64e191a7137928065168145140147b600591eca34f06240c691a6a3df06240c582d1027147b60ec804ea3d7063c0c491e8a013003c0c5818d201147a6124809aa3cf0dec02b48538522214a439c18b031a03523dfc18f0312063443987bf00fe212a8f2c5b905de139432151e38aaa0dd28f0c4850cdd477e30185e2a3bb12ec1e151db861213fc09a8178a3b31224315509b890a426a813c2eb204d15de15c8576a3af03bc08851d38a06474a8eac0a1013e1414079830d00b205e28e9c30f0cb147462cb91cf841e082c1728230a3030f6c8c0489f805a01c23fcc89f00d201b43fc489f913e01ac3e651cd801242ea8e5c4bb086147262718430a38f136426f8430a10f17ec2dc50218b0e408282ec1c1038a0aac19a4753a10e0d1a3a1c3ff078913d627a830320b9158e2f78563208a1d4c3a148cd919a247c08c897a929712fc09d48a19296228408c88eaa37746ec45051c584324012473c87711e2047447351c380fe01f488f51c18b2a0b5c10651bf802606aa8c8c595232146f602f8140a377046c47551b98e8e1c428dbc219223d46d62999068a36710dc1a351a1846646828d8c73f0b3d46be031820ca35b018c10751ab8c32192a7f3c00b1fcd46a67f083aea34f0a6c07a51a584fa065a8d1c3450dfe1b3a8d0c3e91fc5467e19e9184a33b161429d511fa23e0eba8cdc58b0a7546662c59184a32f010404e507ba0f60d128cac66703f1464e02080b09f933f2436a519180be0b5c107518f813610528c6c2151f9a06528c5c1d90381462609b8006a30f1b140fd51858a8a14ea8c1c28d04e946062c483c0a2ff177c32e517d855e18aa8bdc15b02be0bb406c517989c60b9c0af517789ae13228bac01306b145ce178822ea2e30c440bd404d809a0adc08a516f891a12141b8516d93d614b28b5c4bf086145a600d8b4ca2cf006c5a1516580360094583516387d60eba8b0c48b0229457e1e5834922bb0ec48adc435093210c2393c28704e9129616084a50e4e1bb28acc54b0a75455e25f8432a2ab0cf483451538aa20dd28a8c63909b644ba8a7c9d3066945363108566a29710dc6715149879e0f2c5e55147850644028a2c54f03b607028a1c6d3076145060a18074a27f180c2f2513d843201ca88fd11f0e3544ee29783748eb319a43ac5117873e445a89ac471226944e61a48435086115c62b885e4a26f08cc0fd513586ee10cc1ca9128a26710c42178467225144c631c82e90c8d44be1778646a25b0abc314512b8d761b140fc4449889210c246ec37b11b944a625484b30a59449e32383290cb944962f78564a24719e438351219f8e0eba88fc66903ed447600683932081446e2a6839106e9446611e81f6a22f003481851118a9a444288ac01d1601444e1f583668d671acc193511187220dda887c4890c5144367ed81f6a2170cdc29f853aa21304240048054a20f3f041d7510589320ec2808c2ef2021440e0ec81a6a2030b2413a47718a8e1dc2145c28b035d43fe27482f5217543f632885e0a1f70aec0fc50f9861a05f287bc0a700e543d610b90ee91bb23741ba50f3879643c621c8348a1df07440ca50ed83f206643b3c2bb0ecd43ae33b86d4a1d3094c0e050e785e6191a872c2bb21c70a6c13b50e1853641d286fc7030e7e1682864c1f7038e08cc0e0505185ca08ba824c10901a9246e10c83cf0b4123761f483ae900f0b5413a4771802606ba3b7c39300a11dae1e783ae8ed317942f6859e8ecf09e413a47618bea1d562c18730829f060c0a7474b883e43223a0c5c3100d0d6e19b835a81d7133c075473da0a24122399c06112351cb600688dc8dfb0ac480f46238cc2188a0a8c18302a1054e0c181528c97197c325464d8cbe1932056c187015902a60c380a88bf3198c2fc4107830a041a081c185020504160c281048beb198c2fa46e18dfa1b82393c73d0e591c3639e87268ddf1cf438646b38e7a1aca352c6ef0d491a3e377868e8cf31bbc33c44f78e6613da351c7330d451a36399868c8cef1ccc33b471d8ec21c72372c7610dc91b763b086dc8e171dac38546a18eaa1a82345c7550d151cfe3b4874a8ce71da433947398ee21d0239ac76f0ecd147e39f851e8e631ce428f46f98e6a147a27bc73109ed0c9e37c83268def1bdc193416d830205b20b5c18102d502ae0c380aaa183) (ReplayFast.packedGroup 6 0x1d56210875520fd23660c4818b11b2046449448db92ca236c4c152cd8a5644b413b4975865a0834104805b04bd23fe112820891b706240c588da915f25940c4818b12ea23fc08d88aea4d706240c680f6a0c3161c8304a3b8b0e49aa51cc54b221525960c4818b027a28e43028a3a9033063c0c48923103201f44b245e38b0a17ec2a585e2a597161493552c9865a095c2a9825ca58f09b42fa495b8312243c196807700fe01f44be895b0bba09723b0c26d08421d8205cc33d04ee14ec219829b01714b16119809a8c8b0cc42948644a5870fc411e911ea58308cc0c7818907d2028404089e2a56f27b401489e6956317a434192b68edb06241b483fd120e156c55846238eda188a95fc525065a197295ec189121e0bfc95d897489031a5c3408481083d4ad629583330c510a960c482f72576241205dc2a504d200d419380bb0d024ad295dc52b22594ae62ba8602883f00dc20f92b7820e4ad60a280aca567164c29d52b1866214a432340bb806a09a405d8106a55f00ac1d352ad8b761972955c18f03121f7c1368910918306240c5891302362302954c18f03121f7c21084191222174c485492b8312062c0c688250236210246dc8db023224aa426c18903160634426811910614a9e292805b00c61052952c3130bb61972951c4dd02b94a861638274a53f08540ca529d8306061c0c087c5009221fa94dc183030e01ba94cc2b301964a5e2488114a52b09240e0529389c20bd406290baa52304ac947c4dd02bd4a36079850502f148662cb9218a5170ad4315528987b60f0a943c59104a2083a942d06f2402454a7eecfdd03f14a0e2c38638a3e30a0c13a51e1801a0d5a8c0c7390d71423e2a3844b211d45fe1c98376a2db0b44393506d800241b244fc89f017d429e0058772a13712f4219424d849a0cd284cc275159f0aa413b492d8a460de44968372958f164c8984ac5871e410255fd1c7086647842184a3d8b1e0f1235ec33721311a2e10a8fd103321a2c35e49dba30213ec1e149bd8a9a0e4429f857c92e7086c0ca494980ae24d6028800b03d1240630689da91eb18344fd486f8c1a182456748638a52442c29d853d07cd217e0c781890139216e30389dc90ab14ac0c7818d009e015c00683a29013063c0c483ff01391f36563860b15891ede4fe860713f11bd651e860714711a9e4db86071365172e0e4875e860706240c690a6839f2afc3038aba829f05440b686b10d4d035e29585250a5245b421c89f081771a5437a40b98a5614942aa847a805b063c0c4802d0fc2062c43f80bb2506240406b814f11c206dc47a8001013601ec4dc402d81ae037c4de818b031e00b40e787cc805b06340c480d701be26f407a828f0b96272c0008333031e0cc41968973029e01e401689b91326026c0058057001227040db89bb0172270c36181b4839f469c05d40b98dfe3f341a380b9032d053e0c7818d038e00d402b899281af06340c5882701764a0c0c6885f031e1edc0c4884312e6216c0de8809036214ac292832d234e47c44ed814f08f6426c8f180d722fe0c0c437414f831a21ac1bb8465139d035e0c685cb139621a449a818f031a1edc05d928310be0624421897310b606dc42a826900ae264c199818b06620cb44dd800f01ae270413781cf10c604644dd800f131a00040c4818b066226fc0a7813905a20b7c170826f04562522941c189031a0a3c07a89bd0312063407380e510854a0605b80b50ea502ee0c7818d138602ec02b801b132525ce000818f03124a0249ac43f13b120260c68189108600040c5813b10da046c4df41a1831e063449a885f006a202205dc9c306660cc493e89bb01760a3c13981a1051902ee0e38001031e06240c689730f6e210c05d9281846601f404d89b88177172c4e5833306620cb400d8993001627040da86c90d861b047e683470176065a4b9c1c70b96272c295833303120cc4294832d031a02dc05a87531382002c0d0899312e603fc22889bd01ee11c493fc029139d49f6199800f0012079a2e5c00d13260cb419983310026270493e81c70392172c4e1527d801a264c00889bb24fa03fc0068993003647c293ec00d1326004c199818d10aa079c8d380191379172e19683330662004c4e080110362000c292818d24fe07444ea854f0a7e15f40e0927d13b614ec2e589d70bfe19742c3886f0c92277293ed27d137549fe4dd818d10aa49f607f91f0a4f709bc07a438b87160e044d2527985620aa40e15217871618841a387450acd414e143905283c314d429781e1066a088c90b820ca4ef0b1c19a527580b205c486c9273827249c626e90baa4df0e641ba429194c20a44511526d84e60b8c13b526b8a7a456284ac32f055206b40d38545045d11f61538483020a4254055447988fa148c23c526986720cec2808410a4cf0cdc19c852b074549962438474a4c70aac0db81eca4c3142c0be525fa4c209dc7fecffd061205ec237925ea4c30c348fa817b24bf13fc219525d891a12141bb422984520cd292dc30f0a06197285ec2ef21791d163608744a4b301741ff83c0a4af0de42f285e70b1a474a92ac55523c60de4929c487075143a62a990e8a4a30f3c1d8524f8b1e10141e0429d853a0712926c68f0e0d492e0e1830b0552407a909c00b24920acc156921303594926057804ea48f1904323852109b6))) (q (q (ReplayFast.packedGroup 6 0x41fc059855b08b60d2c45a4105831e062c3e5852b005600dc80e88b48177063c0c580a912ca046408d87cb015a22fc210826d0f1213c405a892b054e120c33092b10b3614ac199817f066214a40b387550a3e22442ac855b0d0622d43218587020a00ac05d4105820a02aa056c18b0152259408c811b09e202d449584830cc24ac42cd817f02d2052c44881630a3e1cc4341871d0b5e22740a4818f03161f2c295826700d602b41eb802b006e0cfc45a85750751058e05489650232046c0b192b082974ac44b280a9023605a40c7818b0f9613c405a892b054e120c330817f0296059a0b4c18b099a05220b3c03504d2041428f81658d0602aa0b1c18f03161f2c0a5c41b029316b445b41198292062408c88df031e1f7c05a80a912ca4ac40a5892b0312063c3ef803504d2062c43e84cf054e120c330859b0a4a05fc1968ab10eca147c276890b028e24442e9865c828f157483f411983121e4c0c787df25620464955826511e605240a385d50c01046608c81488297106c21089090b5a244208cc0a90312062c43e84cf0f26063c3ef80b512ca24ac15384830cc24ac42cd817f0232052c2ac81470eaa24420a3c525065a051a0a5c189031621f40c787df0a5605fc0b189110c02052c2dd92a90baa242c37c851f11e61c8c34185e9156202041fc841f00560d7c1d3890682c7166c292817f065a054e9568760823306244b280a9125602d4958859b0a4a0cb4287849d09da13ac485890d0232052c488865d0312062c43e818f0fbe0a9c241852b0b761db496387630eca120455892af120d052e2e98600828f17ec2b590210cb504660c487930a4a0cc4294832d0c8628ec32e40b592ca02a405a811d0312046c95a8912816b02a44b292b50312062c460811f111902a60548983016904160b181670cfe041205ad2b1031602a43c680b500ee0624444818f0faa01f4456807f11a60524081c525065a177c952865b04ba10548308587254e0f0a05ac18d031602a4418818f0faa02d401a8895006e231c015878d256214ac19980b90b0e15cc05dc3a703da07bc2aa918481730cc42948642816b14ac19980bb0316063c05487d5016a02ac34088bd0312222417d818d10624ac42958525066605fc1968661054e11f419380dd01c2038c16d88b311ae228c14f84770b4e16d405c40bb8c52236a05ac18b015222f40c4818f0faa25940a392b08153259405a884d0232052c0a980bb054a236c241818903160bf444782f911f20bdc48282bd031e1fac16e92b10b3614940bf810311b210840b288e70b6e247c03484d502d21d8c340871f0e7602a41ea83ef00ee0eac49185df082905a60c781890fd61084292832d255a4b1a0b2c42100ce087c36f86d90d021d7405685f9005600d42ac926311c5040e292832d0205054e0c7818912ca02d408c87eb2562198c46c85ad123e01a44c6414b831e06244b280b502321fac958818b04ce09b449488e68177259405a884d0176120c95a88da817706244b280b50232213405d82a1054e241495d88da82934ac419885292506190a05dc18f0312259405a81190fd60b7442692b10b3614ac0bf818b0dee1bcc19386dd0e3a160c7f78697090224640a580bb02a6059437d84d50292134c4668107124a16b4015834b11b20ea42ac8fec82cb259405a811903122464958859b0a1a05942fa88d9031e06244b280b502321fac16e884d2562166c0c585af0b5a239c48f8067044242d494083d682cb143403b818912ca02d408c879b031e1fac958859b0a4a062c19685bb07ea248c20a841707560da41b5892709e6223c32d9061123e01a41ea415382fe02d416e814b0dee19ac0c7818912ca04643f592b1031602a4033806911ce16dc466414b831e06244b280b502321fac958818b028f106c21088cd0b5a2362081c5d50cb902d60c688650a5602d415082a7115e44b446d40b5a5620cc429486430b0e063c405814b129a019c1338147031a21940c4890f0f4e25942cd852b0a4a0ccc0bf832d020602cc0a480b7016a25fc4b8845b051a150c966819111b614ec31c82210cc2120c36c865d0de616ec2ed85cd02d20c043b0896e8207063c405814b129a099c0a3818d10ca05fc08185190a26120c85a88db0d5e4af41934103a5620cc429486430b0e063c405814b129a019c133818d10ca1e9c4b2852b0312062c3a589790206145426a84d3212e23344bf802b006a0d2c49b85730751040e0c7880b031a21940a5894d0e9625e40338267028e062448789650a5605fc85a86930d561abc01a8695126e040c2bb816511b61984193414b828e063c405818d10ca4ac419885290b5e169c2db86430b6a26044bd826d084201a426a814b0d5a054c05980b712fe0b7c05a897085bf14a42958455031e202c0c688650f4e4ac41998331051a08940cd89370c7214ec96680b9006a256c46d8ff901ba11f20a5c18f1016108413692b10b361494335871d0b0642a41ea85f500ee0fc41d585bb082a25f20a3c96525620c7418f82e102960b7c0a3894d12e216bc4c092cf031e202c210818d10ca4ac42cd852b015a425c34084830ec6236c2fc855925154b3e4a692b10b4e25c40c7880b031a21943d38333005600d401b893712f2066c2b981ee9fdb09b42108fec9307062c0c787d5117a2594958826704da228c494c5af11b1) (ReplayFast.packedGroup 6 0x1aac1a448db8c1230aa2e3c3f10b8d012e86d840b04a6487c87491d500960dd246cc30b04ad235e3028f8e91a718247b748cd8c1237da3a5c74b0a7e150c7ce48bb9176151429e8e44918f3f0486648c19b4a14f46cf48bf8306061405e48bd9d2a14f474848bb9c8e15047ce48b99da614f476a48b79a3614f468c48b59ede14f47ba48b387023b22457c3d3115b3f449268348914b19dc35f48a3843207e244ed12300e9225629e8c129123086c7f2488f8a1205e2444cf170a7e3e1a43fcdf70a7a37ea43ecf870a7a3e3243dc1cb253d219610c8fba909b0854833480b84fa1a2a404c609175d1e9e3048b9c8f370564173879385e208323c6c25323bd1e2621c84371a351dee1e990cc8eeb00740138b048edb00740138b128ecb07b40d34763804e34ba3b0c4c107891d7610b8fdc8eaf085c35f86d5219206523aac023005231a23a5cf1f0a7a3c7239fc279032d1cee298852f24751cce298852f0492435494a91f9215d15c6298852f04a615c487441ef8382071415581ee8e530144027837b038e1d7a2efc5df0b3d1c8e21b86a88e4318246be471f9e8a14f47a6471d8c122d4a37dc6091e691be63048d8a8def18246db46f3887e3e32370c2d304191b7e3048d0c8dbb18246b646d98c122c6a357c60916b91ab63048d3a821f043c02746aba3621c0a34bc6071e2d1a4e3498f8a8d2b18147cc467f8cfe3e6a349c60b1f111a0e3038f908cff181c7cb442986921ca4214467d8c123c02188c31102f119be25090f30796450c38146618526071232dc025186d043e0878111092a014a326c4fb22ed192e29882cb04ee0c2c10746258566122c80045f5890a116a2f4c1c7032d177e39f86ba8bb30a341698ace893b0c2c80f4481890212722eac3050ba9173629785cc8bab0c1c90545d385ce05722dac6350b691736233925d085d16d617486428b5319bc1e245a78a42148c22d45a58a6214bc2d485e08aef09f46584575855a044228fc42f0a3e10ca2adc18d0316034a28fc4d708b5146626d863e8a2b4824208451387fa0f1494283c08a1f08e463d4395872a11ac1bb450d89ae137c1e144f5891e1892279c469085d13be169827489db12ec17e84eb957e0f1226ac4d70a5913361cc837688b30b4413a445788b2149c22b44cba4020f1224ecc29087e329a089d0010226122c1b8448981a6402c06d44838e7e1c0a240c437087230aa0f0c00b03c102e615580b888430c1493b441f830213d220dc54d22690fd60ec921287df154492b43d780c648ba1eac33724710bfe03191d081d70bfc07543278556425218fc3db13b50c761238a188633162c47f41078a86041a18bc58925110c0615691d685fb164c8ee42fb80b647aa17bc21903ed0b7e02d91e885b70b448de42bd867a1cca08fc597023d0a9e186928c854b0bc491642a180b64a1a136c05d101109a62aa837884cf15349374221862a498210fc05f23dd05a6244912c82cf017c8e041638b2e46b2026c4950099054e2a391748297138c3ab414989d2430a0a3c1ab0002083208fc0630785046619c902c820f0f6c4c24105a4f209ca081c27705c60a3205dc2c5049902e629a830b04b2097c19a805b058a09d437e820c816b136c32140ad8a4a0cb42a5865c815306240c589650206223c05480ad023e047495880bb09da220c083849d0a1e143405a818d10360a9c0c787c50f0e19842cd817f0172161c830853b110216d4473806b13a20f548d78721138e0af408241078a4a0cb42ec865c81774ac405a866112ca02a4056811d023e06240c6818b1036120c08c83170206223c17b887b05f221e40a4814b0dc20af418c818f0f8a166c292817f065a02ec3988583028e22040a9810711cd054e035821e828f02ec2cd8189031616b42d285b7028e222a0a4c18903161e1c1988529099a220495f85db20c2190a0a3c18b031e06243e2832d028e17d443a85bb036e25d412c41198312062c4b28103111e02d405480ad023a063408f881b0906063c3e286612562166c292832d02321d940a488e704ce052c28a84cd110216b444592ad0be9052e0bf80bb0a3d05260c5818f03121f140bf81490a3e106c21088810b62222a0a4c1890316052208cc0b512ca02a4056811d031206340c5811f10360a9c0c787c50cc24ac40bf810511ce04640a4c4cd0b6e220208cc9650316062405480ad023e05fc05a8661023a063c3e2818d10360a9c08288e70206223c24192b10b36149419681078b5e054c445410585b6099c86e4103815a0bf405484ef0c6602d44b2811d031206340c5811f10360a9c0c787c50cc24ac42cd852b02fe040c26684cb110222142d685b71116239c13682db1fda43742ac855b0ef621fc326864b069616f430e83a311060da44434103a562259405480ad023a047c05d82fd09de18cc05a8189031a062c40d84830cc205fc37c8775235502ee0c5818f03121f1420d8421110216b444540ad831e062c05489650232046c3e5892b256202ec26684cb116e22ec2d280ad006a041444840ada562259405480bb0232046c0c584cd116e169419885290c86132c45d818f0f9602b445f8789016a24ac2cd810700ee01f403f88a51172040c31c4105831622dc3c4818f0f9600dc08285731169041e0c7818b0f96108413682a7090614ac29480ab0cfa1a0434a8763020e)) (q (ReplayFast.packedGroup 6 0x4fa05dc30d02120ab402d869d0f2602ec04f8509140605e205dc24d01760a1413a469d801214e43b94043855a05fc34e830d060203bc291817d02f2280c29c88bf00861dca501c05b05a209d480f820c917f14d494a829e8f27016c04791f68d3b060c0c088bf14061a743c987870ee602ba3c9c4e302b642ec02f82e7000e14e43c9469d8306061c0c087810f8a001c271869c94074a4c8fc48bfa166061c0c088bf001a00f450a87e68fd7061c0c084e709ba1f8c3f589c58682109454648bf8306061c0c088bf0fce22143cc8049000e017c02d8a0f140522fe4e290b3085e281c820835d009222fa50ac42f140d283e859815b09ba10b24e2d0b30a661dcc21789c500be280c1bd929d05ea0562501ca03140e478405788be940f281c5468a0f087e2b0a503ca15140e10ec54a4a15886e10e450a4a03830e060405787e6938b14cc00348bf8306061c0c087810f8a001c273869d80be056a348c6730d111a1e17883348263416c13a40ed8aaa2e72068c0d114f6182454040d1851e04c43438a2f0d220a0414280ed0d3a034494784308d3b06140c1817f0302206c186833481db06140c18181019604242178431143a117424c80ed0d3a048a348c1310d0e09d4182800902fe0ba481b810d06691a1e098833d0d0e09d4950880723121124321468782620a142e984bf0169174e13784330862034409e813f00b247d2098c13104f2280c0c2818303020a3c45f86870d22174c4e2842f0862117485984ab01da472450e80f310352716501813104f222fc2e989c50d1219cc0c1817f030e3da425e84b5095629dc03883cd14e2110c29651c985da42ea7b4c5d3140604c413c88bf0d0e1a44137818503020a3c219845d01da2874079869b827a1a16176922a8ba7280c0988279117e1a2434f8185030606045178123093210cc21882a72166206c176815c8263060c0c08275057604c451781210d361a147b485d309ba47227b4ca030262484c1538f68a427280c0c281830302206c8598f69885e10d47b4413184ea0cf40989213026e04d48fc8006a42706140c1817f030210cc21890b3090a206c282920b89c214b2098c275254204c49158430a3f306140c181870302206c01e87c4a31300248c450598552416224ec2a90dc212747f9459f8b3e07da81bc0d3206e03628f5c2bb04e92d868f58b611b1d47be2a6853a96c3002c00c8b60a3d742b4744800b00362d828f4c0cb0221477e1278334a3bb0a5c14d8178a3af0a4c906502f8b2e018c165902ea3a317d42185055802641522d4c297037d143628685a8a383018c2cb820aa37b0a4c8d88272a2971d4447d45838b061baa7fbc2771fee09d23c9c05f0f2604e266eccdd1cd639bc21d8cd899bb46f48a58cdca37b10fc21c8e8ca3630a5415980f4a35b11e423b848706e946ae09c830d04ed223e04d888f013d4606118858b041d45d6274815ea28713a4321415d89c6057289ac29b037d4496168805f040d43f61858334880f154420390fc89d714d427583c28b5312142d4512389ae121427c852ca1bb437482050f3879a0ec286ec35d240210c2864c4fb0a59430e8208359090a487285ac237047a3a2a489c437122542a63068be2a12f183c61050958c1232c2848c53d20fd414e0f290528cbf033491640b9837a02e220fc65f083d391e2aa8e46a0ff0cec95944cb80ba132a276c59309d93e762a08f9c8447003c1115067867a4092370c5950dc10c7e2c4831e8edf00343b748f980c223e23b0c0610ec10e562a68394899b1534266506186764242025c555009540b601f81eea03b0014812473387fa41ba17dc2fb0e652b3e2a08acea0170ce48504ff9a002149c0af4fef8b1642ba7f6c1e51fcb002c0d64fc180b60832399c05b0e653e760018ace98d301741ff8c689c8f099c1cc81df0012391a7cdc33b0e6d3e661ff83789f27008461b431da44247b40ec831c91f3164c47c47618b261d822f4c2790bd13da60c18185017d0c7618e83348acb17042b24acf8a9e2b3a79ec54f03be4a5278ec6090c1a3812723c1c12482014a722c5030cad012e20590db0096494c1ba45fb8bf615f26cfc23719490c5618a865c9a5f0e5c1b94d1b879a2f3a68cc4c5015134360ed81aa995f0f3410a898a97570f345d545df8bbe06520d9c195036607da46ec7070e362372634c37509960de2145c60d0c123942111c22305152e768f68b9c899709b41ff84cb24b130ae2ca820e9853128c1d84b9da442462c0ec81c3035a0c2c93c833496d7102c13348dd87962372567d14503b606b492581aa957f49e480f45138b1e144a558ce8f0c0a3a3251dcd99143318146cb49db9db6181476c498d981e260e3028c0c8d071a0c7ca46958d2a3e6a4c0cd170c0a34524bfcdf30c0a37d233fc67f0c0a182c7cc497d9f2618147c8497b9ece25e63028f6492eb3da43038f6492e33cec29e8f3c92df10e44b2c4a11f85256e25083cb1f8525363048c3c926f0b9c0ac492b8e76140c23b459f9fd2167a494c3cd1811249e3028b6a924b242c3ab492384fa10fc456c3cd11592466864929e922710fc67749119dca14f476f490f995e14f4656490da3024492485c3cb11fd242611e81fa920f102429649058d7e23fe360871911bb23741a248f989820f0a479c6091bc5239e10d88e387a6051444e834891bf) (ReplayFast.packedGroup 6 0x61402482a91046026440f82ab103a064c0c387ab0302206c0448783052604ac0034099808607c404c832f01a102660248183030a060440d830d02fe409c19a404980920c340bf809905520bb419a412780164342062c12702f50266062804920be09d409480988257002c51f8025142d0346115800b064d031602480d1018a04a413a40d18186058418040c580920c3407781790a42056c061905f02bd01260c281810092031400581870f5a1e141218130818b010c0988049030206140f880d1107603143c29065008604c40248181030a07c4068883b018a061c3d68785015e04bc83940d185e208aa062c181030a061c3d6803f107201044218009001a00040bf8149018a055c17382ed1082050441f81f3032620f44ff9241108e0344424912310960dcc1b08a4881a306040c283410872211452784bd07c103160c28181030e1eb402088430012473491684e3108a0d0442440498262010c024800902aa030c062814b01a209d4096812a829701240c081870f0204c40049065049a0122095c14b000e0cec19b83e081a307c41078166809304ac023803d0262010c0f8821d044e034402481a7035a15148b940d18302138c85d82f1041e0342024c227043a04ac024803d0262010c0f8826b23c24a84916426ba166060413590bb05e21e3c476812f085a281a135d0b309ce13740ab842d0456060447788e911d623c44e288ec844f0ab4113421d855a0874113c2ed02c2089c0884243a0d202ba113c17f05320cd210ec131254204ac0988043217648b4271814b041f0164057412b855a061c0c0820f0fba04ac10e412f825e001a10ec30b02fe0cd2107d0b30262010c0c38181044e08743f08045041d087685d84e3245a0dec8f0821c844f0bc417387db03e61f7a10ec181030e1fa485d927109c61f9c21687ea841f06040c3878120ca1f7c0f987db05e213a485d41d5860a0a7a0b3c1810012030c068816705e2011c117822b0a8a06b20b3c18703021e04003414b8422060401e80470092069c1ab81490296059c1a08797000d059e3cc800682971e540034149939208545224131a2ea04ae17382ed04e9047e2a381aa81a31e3c00340998aba0562021c0d10086026402d811f030206140c380af0f59047e08f80d10132016c02f830d02f6148417a815e823f034404c805b008606140c180bb830e052204cc04301a21474192831b0a2206140c181870176026408f87830f5604c40a58077011e024485387730256464441082ff10560034020803f23a60f8c413881d106e20a42e182430dce1b8c386875b07ee09ac1d68833106217fc09a82a08297060c0c281870086047c0a4c0af0f5504c605d82a7030606140c38043023e1eac04c80d1015e04ae0c18185105e061c3d58783011e0244853877305fe20ac006804107c6209c1b9882906c2273455283cf1539047e05d830d01a205fc08f8149025600240a58159011e0b9c098412b8292047c05d804301a205fc09582e702b2416481b412b861a04aa0a4c0bb023e05fc068830d025204ae10e8130823f0264068811f029202ec0218185030e1df409582a702ce003400490c109c6160a0b3c043030a061c3be8006825704ac26e90c1000d052e0bd8521218105260b38148823f026405d830d008605fc08f804f05561a1a08fc2f1001608c204cc0bb061a010c068817f0b160754107820d044e0cd415782a90556142410e814b013200240274099a52206140c387c10f861ed415290bb0f72047c29084e302fa1ef404c86150f760eb455c414b808606140c380bb061a03440ea858b041e0834113817f066a0aac284821d0efa4a4407990a1009e00340a58583885a281c3de4509830a060c0c3821d0f550756068858b0176010c0c2818302fe061c0ea822720b2160c28487aa8b0704a43cd855da2f2002406c450981760c3406881d502fe089c19a82ab055e41641128043030a060c3c18823106a207428482a7015e02440038183030a20ac417851d0a360c8c01580090082209c1b9856106c228241c68a4904fa1bbc311450985a203420eac0d10b1602ec10581d5043b023c05741d5808606140c181870f5604a41739174817702ec284859b030a010c0c1818110360b9c068817f20b6416415782ab107e214441c81d5107607f40c281830302206c274815f2322190a0eac1850306060440d82e7030e1eb43c2832506460c840158193043a1b6c36581d50ac2210c274804120ca057a284c1850086060c0c0881b01760b9c3c942c3a0ca45e205dc043030206140bf80d10306206c05d85090b16083434e82f1055e0aac4288839228606140c088410c5e06140c1818110360bc42cd851d064a0c8418d84e90b5e057c42781170aba17e42c182c28a1306140c0804301a2060c40d8509041a0bc43c9c4e90c8d14260c081850306206c2ca81488263083c10385310b160bc411883350552489a05dc1850306060440d830b060a083c615858b0291010e068817f008602ec098832906160c14284820f0a724282284c05f00b602bc0c18187030245d43e2413181a21424021818702fe02ec0c081830f261f1406182ad02611e4e02d80ae8a1305fc068804301760ab40c181810a1214e43c3905b0d3b1a1c106450981a24284021424d818609d205dc109061a02ec0ba817d09fe017c16882750186)))) (q (q (q (ReplayFast.packedGroup 6 0xcb41998331202a00a453a418781c21494207885f030e29d401189e8830f1494070840f10be0cb412c8211031e062c31181870a222a9c53489f713ae0fb411b86408a23061c1968259031e062c245851113ce26e411c8641915201a44014511865a09640c7818b0a2222a4401863580d218ce93f89c2830f061c4f692c3154d188e530802113dd038619880e1045d187e19c90128b472a643068a8e81c30c942d1855d01c20ce4199818f03120cb40c690090a1215342a88acb04b229a45098acd004227dc050809b06d60dbc000805101ee26c40f6829f144e03fc0e688528abb14941988529065a15722d1c0e106720c9419886230c3e168a311c0e106720c94198802114d2187e2a885c28c2b15442e045f98b820cc411745c3845e17062c291848b5f063c0c4840b0139168e0c78189065a09644fb855f80b2026a28dca6d0c0a29aa070c339064a14941988529065a157c0708059045e146c8c285870abb0b6426480a88a37146c192855f01c201640c78189065a16ec12c80a1066208bc2ae836f1fee10cc31a82d88b0728145188fd9138d146e19282110abe038402c818f03120cb42dd825901420cc4117855d07d2146c2b0ca850c1a29f228dc5250a52131405482bb03f21b5438c84fd004a298428d83b28abb0ce42928189066214a4196818d060603dc262836f0152142416c40e181c215722afc0e1065a16ec12c818f0312026c2aec9e7004a278429bc30305fd147611785098b0e4612148c3250662461411740e18b760ce4192829101c218042ff854d0b464612148c5250b7601dc20a832d04b206240c6830301ea0a4413a8509092e147416a802114c2298c24f8a6e8a3b008428dca6114c6128451645098a4a14a426282d509850a4628883250422063c0c681a30336013c28481f70daa1c6413780210152298424c91fe81c30cb429285bb0cba144403b841504b214ac1998189031a0a7c148885d11ee25a44ab80e11456187c31489668a230ccc198832d0a21145e0c4818d06da03da284c5250b7601dc20a832d04b20ccc1988a79133e40541f882410a110a46199832d053e063c0c483f10e822af414889588a2308f412090148a13063c0c6885d100600d449944fd9452181451542f38a56046417944e98c42259a252ca830c0a2a1224bc18f0312201440c448b87d60fc44f6444f9f9207da1fcc6c523d607e21fbc9f9087e277a1c6c9b30c0a26d21c5ca630c1229aa1c1ca570c0a29621b0c04f03be0e8a1a0c5250312062c294813b02720b5c2614325866208aa179c54f074d048e29285290402017c68c4079831e062c0a280750cea1a840918079010a1f3a118c2f3067e14a491f83310b6e08c2191c9ed003e2882190c2790ab50c6e554860705a62ab2152c2a505fd0c0621b908885ff23d44f842f3866216dc11742f193f218144fd42af854a279c00d8996854b005c010899c84d70cec8c241f3831e06240f9424d8a560ccc315818f0312265c4d689b5136618844094243880a0962113c18f031a0142110c45b086108761c589ad07062a8a107caab0c0a2aa20f9c91703e61ffc04387e083e7063c0c490ca83a714940c7818901360274129840e8377289c50f92c313c1064e19c8ffa830f061c4fb89e704720fac88f418787da4b0c88f823714d106160c7818d0e510606226844f0a5905de2a08fec82eb137c22a416784fe09ca0b0c1bb04e5055613b8307218a44d4084904282970ec4369868882930f347e1413381760442098c01323e606ba097c4fd086504b62198431090a140423d412b8c82191c254812989c210c2079c62b23b203be247842e81a319748638503086502ee2458491085d025e24891e8812b121c7db40918a82420a024c4852415011e18680f902ed010e19d9080807b010c1868091055a03bc14f81870306012404880f30086011c0d880ef012a001c0068009007a42cc1808491142a1f4204ac30d00ee1474192831b0a22060c0c38095012e016404487c9054e05e43e987cf09fe142c21987d70b86091437386e50e1a1de41fc864f08be119451240478a6e1dfc023808f0381010e07980490306061c0c087c523f21e1c021808b000d010e0c18049030202440c387c5008e21d494e80d10302060c02480f323f2061c3e28787025204bc39280490306060443c8091030e1f14023887501e64a7403b80430a3a146c19283230a2200ac05d812d0e1e1b340e9823902560fe2097c18103060124015809101e647e494e81870f8a011c43a851d0a361c2c098812f110504c60c181810f0e061c84987c4825f02ec096c12b01a20e32095c2ad06be0d8444380f1091611ec23c829f09f20c1421891e904e904a6849888281e701240c18187030203cc05787c481e70244077830d02ea05f42918301001247d408b84ff0442012428b8321063614440c18187015e1dfc3e987d70faa001c09987cb0c661f2c156827523d2129421287d081a315642b0888d092e45f205dc183030221d443c81c10aa6153c300888b0b82157c56440998a8a06aa048c1850306012405d8183030a01240c387ab0302206c3c1804303e20244044882b013203cc003882f00160104413837306c227345248215103e0bcc11540998092060c0c281811036061c3d5808f10420c34021817f0132207c0f9882501a20ba419a40d18306) (ReplayFast.packedGroup 6 0xf0c1e2833b031a03dc05b85250a52105c32e836f0a7616cc56340b7831e0624196805d0136027420291a704b1010e0c78189065a469c2e1804300ba026c121809c8087469c0218303010200a402191a70606020e040802313cd020604189ec80870cb48d382570a561494199818f03160cc4294818d008649ac23a83b90ede002c004845304560e2c0408a7d13e2453c5088a51046e08544a28857016e226a1dcd1a7054909ae05382150fed0206306862a80870cb48d3825701020bfc2e18331045e162411585452012469c29585250666063c0c4818b0a520cb40c680f7008611d4263826b0c3e145c113886f14fa453c4d58a37216a284405381450f910206321832d234e095c2e1833b000e0ee41dd80810c1a27c2040c64100ff063c0c4818b00fe2624040894300ce229a040c07d01022472321d1a714da18ae01089fa8b87469c2928189031614a42e184c5098641c402c862a8baf12642eb46418c1a274a315c38b00420bfa2eec90113a5175e1d883b307d201fa2e1c5bd0606083a2dec0290b07469c28d4563831e062c3fc88c5101a019c4a7451d8a823432212c5250a52017c83084c886c314ac0c7818d06c20e9220fc54f22150eb6199818f031a2522192c61d083d0bce300833303da0cb412f81f313ce27dc4cb89f312ba073449f85bd12810a46030813883770c0c55541b98c3e15720d1c0010a4a06240c58529015204e426241a193de27a486789f4833f0f3c11b91b6833b216c4ec407f831e06240ce807f033e01b43ed80870fed067e0c7818903161f2404387c480ff06240c5806b00fe01a443b419d81fe01a432040ff831e062c3fe806d0f9d03ae2928189031614a4002833d098604ea03dc5ef0b3d00d6192807b23da063c0c4818b01fe03ac2ae80590136027409c813b234e08cc1f482bb093200d47f18a1f026f00644cf403581fe03ac2ae8035064a45540d18abd0c162d82075c035067a01ec07f832523da08442958525031e06241989009234e188c0cf81d308f608bc000842f086615141b385090b0e10d424c8137081e0bcc28f81ad01420d6413c81bd078e09dc15d85831316175c511403581fe06742928189031614a401a84c500b241c201ac07b01fe0674192819f01fe067403d91a7064a402431791ed0a5614940c78189066214a40e98005045e15141b385090b0e103c2a782f3014216dc22a81bd0372054c01a8a23004e2a7a01ac21d0a4a14ac23b85c1031e06240c5818d034206ec14883ad006a21a4421882710da21ac21280ea875b203c1d68810852324ec1d6893c8377063c0c6893910ce00d4406419f86620ce42aa851c833b14940c4818b0a521574261819b80b204ea07fc07b01fe155419c832506620cb40cd81c10b8609720cdc1bb00f603fc2aa8339234e0c948f68525033a067c0ed80070a760a4420a91e306f6175c0cd81870032161c4cf89b5135a26c44d989af07e208f431085628baf00644d4419b80321a9a07fc07b234e0c940c880ff1332007451040ff864a402403d91a7033614ac292847b082247b401380fe8b8326d4245c60d135503fe4d289ed1556282c55080ff08c61efa0cdc07b234e0c948f6819b0bad06ee03d91a709f9066e19290090a5614a403d91a70a4a11ec21784330822170422d8547067a47b4108818f0312001c09b819b0a6a154c96482f302a60f1c0c3848b0bba06ec2328921102e01f44b141bb8376288a2eecabd150a4b0c566419b865a0704148825c826f0cf403d83250336058413a81370a75170619e91a723da14ac198832d00260e94117836704ba451410e81f3030d087633a821d15110d9e2a985c0830f278400c899681c31554284407b80f603840c383671442009452f436780f603840c380290c85061e29585250312063423a80f680f701ec55e8605157501ee32786230a56061c19290090bba152c199862b00f600040708211031e0624198832d031a1a7414f80f708ba1a1c52d8a5f202e29b451689c314021b2c027805103360dec13a82bb03f21b4436a87090cee1a8c1b38075075a3f5a365ca6514be14ac0c583a7133a0e14535862111911a763278623030e0c9480485dd0a9614bc03d800101c208442958525031e06240c680f504e609dc23d827903360aec2178433009e147c21a8499074e0d642c183c713151a1e014820e8ceb087454883851341193e327807b000215748aa87b68c9f03842fc463780422982311c2d5097e02a22eec0e10bba17e6010802314bd122e2fc8a9f09162a9a2fcc3ed07e62ad22eec18f03121494207832d04b2028495b4187864a01ec00080e1031e06240c6818701ea09cc0cd804f0bba286c00c899c8bbb00a42ebca210a2300644d24137826e18dc2ae4187864a01ec148818706660cb40c6818901ee0a7a148c0050bf1061e07082110a4a063c196840f04b247540c380290a4a103c5308a5b0a2229a20c3c525081e29d454f8511154d01ee070852b0a4a063c0c4818d030e01ec311809b10be175c2ee80f7052211d2311c62301c2297c321c027143518d61968ff68c470384014802514410a4619e829080f701ec4f780e100462a7a03dc62301c21494208832d04ae0bc403d83ed0107008452f407b8422020c31a807b223d18d631a86418312062c454807d1105020e0c781891006020c3f2462381c2)) (q (ReplayFast.packedGroup 6 0x14a419d833d098900c600182d304ea00b41bd83330662049c113402f805a469c0c7818d005600c4019802f003a006c3d78a5f0312063407a8303067200b41bd91a70006087c2928333031e14a40f381ed0a9a15041ba9025098e02a41378fcf118614ec00082050b22463a016c079060600ec17f80790672000c02d802d000d01f6480914e8077005c01d4079a34e00ec2de801b14bd00ee2de91a7000614ac2928189031a01f452f89a501ee11d419e803b001a1dcc01089ec807716f401d85bd0636000a01dcaab139e02a401d80438c162ab201dc499151214ac292818d031203dc23a833d0006087c51985950976010c01d8515153e000400489ed079a1b84505821100f101f61998331060601f4000802d0a6e1704805800b2306469c00182d30106008453140838c1a183c568402d800206240c680f706060ce4001818f0a52217c04d836906de00b413681a303fa08142b1853b06a60f8203ec18d031203dc18183390006087c292818f0a52418400384c500b6048c05482d3040601f4113876f06d20f84178833306620cb403f8497229e274424f89dc80fb0c0c2e040438a56063c0c68227009e15cc1d1403b800614940c7818900b6217c04d8251081d000e01d91a7000618ca01dc00306061772001c0430a5614940c781890a520cb40c6803b01ee469c03e8003013609642d78475067a10c4850909f000d000e02180a9234e01f40c4818d01ea09bc07b80030a561494199818f0a520004113804f0ab607a41cc839f010502060c4818b033501f603e899d136a00a44d28303091501f600d851a8077067c01d8997234e006c4f3403b833e000c03e803500860374199818f031205fc0c58331065a06348d3825703ce00ec4c79015133e290c0e480a70fea1f1c3d787d90fde1fb426782e1023613c4130823f029e05b408086b28077000c199819f234e079c1968257015a020403e8035008602a415d818f031a03fc520899b005208dc0538a4b0fde1ecc01d81cd07221ffa07fc18f0312062c10a81f90daa1b3c33b8fcd01fe267411b87f711ca226c03491c281ff0854292818f03120634053826b21ee43bc3ed87b10fda021c11b83c701fe299401d84110722158a0cfc08100060ccc0c7818d001a089c027839f234e07a2056c07d13de469c31b4081800601f401a804301520aec0c78529065a0f848d38257010202b403f83e9043a067c53c8a6113520684526419f879a067a10ec18f14e629744d08a47034308dc135419f8666079c0c7819f1482266c5218237014e20020cfc333031e0cc41968185202a267c0e480a70fe5061610a9004815b0ccc0f3852907c200d44cb89e513ce27a44f789eb042a07241e6892e81030cb48d382570a5201f41f08003006a010c05482bb031e06240c5808113ca27a44f789eb042a32bc1e681850ff6250c8dd9005000204ec9604081831a062403e80f700860cb48d382570a520f8400180350a4a062c03f83e924d2104420a830306d2089c1d6800100124b2c09d838b010228d45068a8b155e2acc526843911cd0206294852b08a6168c2b083cd033e08dc560878912c1000e8d380ad00fa00d402180a9057614ac0c78189031a000c07a800b044e013c0f280f7051e0dec04a9267038e0e8c003826f060606bc2a2808100ee019416a8644810317740c7818905e20284119851b036a1b2436386c10d8a02040fd8a78810348cc2d14003815a14ac0c4818b0086020409d800306be40242928529031a03dc041c22108e9020603e8035008602a41998189031a000407a826f035e069c2a081ec800701f401a8333066214a4041800303da06a42a286468007010c054832d00fa15740568035057614940c781890a5215040d78001000602dc1f082590136105404083030a9a40842ee807f13de27c40d084a113c507ce5058145139d02de2a58ff0815b01f401a80130a8e06bc041c043015206240c6927a80fb469c05b82af008602a419683310106018416c859300fa0ef40c4818d000203dc8d380b7044e0da42fc92b680fb010c054832d0662020c03082d90312063407a826f0002156c07b91a7067614ac2928333031e02b403e83ad009e07a40f9847507460d2c21841f3831e14a40c685170ede14241f3407d808606340c480f7015203d4041826f0002156c196833100c20b6405683b70a5201f41bd81f322a608741ed864683e7469c021818d031203dc05480f5010609bc000855b065a0cc403082d9015a01f42c980b7067607cc18182a483e714ac29284750aae0874218834f0a7502b62c9833b0a56149429488630a9a02b423a8431213a2b1a03ec083076e010c054832d0662018416c85930312063407a826f0002156c07b80b7234e095c19d852b0a4a01f4431854d08ea4adc218904f03e501f60c4818d01ea03dc29585250a520cb403e865d05e62b1c1ed83a880fb0ccc0f6852b048641541ed860307de0e9c0f9824d00fa279a121c52b0a4a14a422d83a90862454c23a4083808602a40c4818d01ee0cb405b91a704ae0cec295852503160cc4294813b000e0b642c983c3078a090c1fe847508620d441dc9009214249f41f3904f25960874126808300fb063c0c481cd00521fc449888e100fa27b20e6c1c9039a294a1dcc3510a5614a422d4243808602a419683310312062c09d82d90b26) (ReplayFast.packedGroup 6 0x20c02f82d70271020e0a7803513d2009400c89e7132e47b403389e501be08540c24067831e063442c80670f7102060a781890316063444080df105101fe0c78189031601fc44080670fc501fe0c78189031601b403587c4806701e40a78333031e0cc4196818d004a006403f802f006a039404082bb0066270c4c991ed138209d413c828d001221cc0278051086a048a019c02f094a0aec0c4818b079a228408b80a90066053c00c8027042a086404180e7134a266c07089ae81cf47b41c140e5831e00d40a78019004a063453c89d1135229848f68a4d042a061406f8204810301e403f802f006a053c00c8025022e02044e18a5b133a068c1e68221042a08645208a670016161c2a280910b7206e43004081831e01e403f802f029e006429581890a52020404d809d03a608cc1f480e5079a271c4c98fe3093212844e984312016116a072c233029e00640c78189031a03948d4899f075e1c4437f834506f6015c0db890301be2182040c07900fe00bc01a814f0032009c00080810a3a47b44c9899f134a0f34110804b043218044d785872485020603c807f005e00d40a780190102264c4cf899b079a08541104081800201e403f802f022e063c0c6804f00a2071c0ef837b06c2012c000833306620cb404089d91382275407386b90d7e1ce436085670c220d1a073c9d9234a065c19089ba81030f341a287010e061c1c39c86c50da61adc0408a4314aa294c1d7856503f50206000833306620cb40c6929f032e2a0c13c827d206e401a03fc14f003e0064012818f031a279c4cb89ef23da279403f8001009e01440e3837b13f226e41e68923068a277c383855b0d6e1cfa03fc14f003e00944f38019132e009c4f68339137247b44f289f9124642844ef407980f201fc04089c6815b006400f89968103053c0c78189003e26e416f8025138501fe073807f0aba02b40a7818f0312020416f817f004a28b20bfc0e700fe157405680810a4a14a4264817f0336063c0c482df029e000c199832d004a039453784a3053e25da0cdc0e7039d05fe1e681ce8103053c04083cd033d04de00f89e28103053c0cf85250a5213240a78189031a02040e689e30946247c06f8870810304dc0a7407f81ce02b403c8525065a087c543803514f20f340bf808113d2097420a807e8103087c53f8a79031e062402c808110be12641f483b10e26026c3a8823311f62a120bfc0e702fe01642d781d3034505fe03c821f0335039e03c820304da039c0a7818f03120b7c0bf423f80ba493a073c0e7040507f60048f9a81cf09b40d140ad9536181c54b407981ce07c403c818f031207f42ae8a8b039a02b44f54205840a1ec20c2c18f0312062c475887700d21f6a075c14f04da009c54440e780f2039c0fe81cd039e07c42ae8035079a088411f83af030a1c6c0758669226d08fe0c7818907d208fc04080a1093208cc7f090f2847f08540a789e50032265c8f6802513cd08860a78189031a216406f88ea830b063c0c5881512a2019c46540eb83e21574075818f03120fa40c290050432157c2928411082a279430a89f4843b0854895929e840b062c0c6881f00d22162101c1cd0f6d07f60a7801f0f6e01e40c7818900ba4b14136805d031e06240fd86d10ea2058c55681a3013a026c12983e9154e23ec55540e780f2053c0e689b901ce068601389ce82c7009c0a740e783e2063c0c4826d0aba2744056c0590102027404d8499234101e60a782bb02c602b403c801f137101e615d80a901ce058c05380ad093201e40d081cf079a07344f2900907ee3f0a0e6c01f029d06860a7819d803e27aa03cc2bb015212640738079000210940b180a7015a066c01a827704ea0cf4295818f065a06340ce89cb13d62a2c10a81a107620ecc2eb83cf07d20fb446c81b704ba2a4c54491e3009e4b2c1d441a184f21994388419d84f206840ce41bb8b0a3fea0d0c0a70932053c10a81990d7e1c64879819f803e27ba0cdc19f029d058e15d80a900f2000421285250a52053c264805d033e053c37a82bf026f007c4fe40798576039c19e8189031604e40cd8079214204dc37a814f057e00644db4137826e053a03cc5250a5202a40c4818b0272132490c8163034201e40d1c14f004a009c52f41a18312053c0c782df003e1eda0cdc5250a520aec05481890316039c09c84c900060cb40cd921903423fda03cc32d04da01e20d0c1630312000c13b814f0a5614940c7818d05be06dc12584170a3e0da402b801f030d066e15d8189031604e437a82bb0312062c09c85250a5202a4264814f03360afc00f89fd04da009c556419b829e066c136819f803e27a20cdc14f02ff009c53a40e7815214940c4818b0a52131c14884c281cb053c0c4818d01ca039c422416d842a07da0a7c00309f9049e15d8fdc8247071c1bd8752820314f48cd40a78312062c05340ad8312062c05640ff909a085489540ad80b204e2053c4bd00c204ea04cc6051531020e001863480f30ff412f4043844a026201dc333031e063449a81ec8063112c217402f831e062416f8333065a000c14f802d85a609da001c5250a52000c10f802f0b060084014802d00760b4c01880a9132e269442f83ff06061312016c583004200bc016837b0006000402d8227132d00ee01d858300520c0c02181ba8077020c3e640338a4a))) (q (q (ReplayFast.packedGroup 6 0xed615580d6875b0b3c31c830f04ed0976194825c873726141c9913a872b13ec20a4313862619621c6c44708610e2e223844301be11b439942b98a7e3f544de82b9221e44421c1c3fd078a0ef415283dd0b5641bc8a9840706d7121c06f4361873640c21a9c3a5081224b21a8c4ff02f50d3e8369068868f137c06f4341868e0d0475e821b17b10d1e7178bc10432387a1a0c217042a2fca19acc6f216a396a199c1c524f209dc171c2e3060e035a198c21b079e0cb62f785de841f102c8ea90da823f004c2aa81c10386415408f830b041d0c8e1ae90b70e750c860e8890d21e90c7e194820d040e164412f431b8a9614f42fd43179a8a352c22f8d4686071c140cc4047808e05ea17fc9131d5210ec67441258daa1a8c09242fd99f21e2468842f39d960f3475642f18022112c00142e1897e41d42e9880685af1c1c35b87030d8a0abe10a8918855b13ec496426984d213ec06f42a5800a404a148c44301bd020e07b80fb0922020a136c17101ed09ae2a6906b0bee11c4075839509f6093425580de84c313fc282843284a3042407b41dd83ba035a101c50104050936217864d0865092e19e902084870e640294231865e0ac481b42299c4a183471042278b2631a2001c003085d088625680de843f09dc13985d505c6035a001c00321b9083e0018abe840b000c8ef42038006430a0c0c00303010126001804883e7000c87e41e1800614320e9c00309d5073e001849c839b000c8914131800604c20dcc0031f39068e0018ace8343000c483419f800613b20cec0030a2502e600180b88337000c210418f800607820c6c0030451062e00192008313000c8fb418780060f5a0c2c00323e505fe00183d482c7000c8fd414f800648da09bc00320b9048e001901e81d7000c20d40e9800644ca073c0032251039600190be81c7000c35a40e180061bf206fc0030a59035e0018334815b454413a40a99c46181471240a7800614bc1bc84fb085e173426a4099800601741b991230789025600183db0a8642dc1aa8001071e0c7c18b84db0a590246009811f20aa15040a990410b62160424782b50c51020e156811480fb000c006839308e20dcc1bb852f00fa41042fb91c708864322040c8a521ed01fe826835c80fb14bc1b5835880db151c8df406b8a864672034c00d1f35019e1f683ae8007053c0138003041d00d62a6902080070634001818f0ede053c00c838c80671534885402f87d6434a001c06d00d615341998555006a0cb4001829f04e606240c5806900c241c401780330462154429483e70a5e180403391e480d700bc0348189031600d4030813b076a063c04e806a80db01a40178189031600d4030813b076a029c001852b0a4a063c04e806b08ee0de2035c14f004e007c4f6406780d200bc294803b8b120f9a01ac069067600bc036807d0b1200d42a68862806b01a4036826d006a0dec01d822700d500ee034806d04da01ac01a837b029e01b40c7818d00ae002c00481c70076478c00f802f00d20ed4036826d00660f1c4ef89e500ce1afc3608349086a10c406b40358066053c03f8069005e01b41368231078e062c0c680830102002c004801f068a00d44dc89df0e060514339869f00ea08544f491af05763f5c090849901d2037c7fa882f012a209a041c06900da09b40354081829e01a4017806d04da00cc1e3818d2492071c040801f068a00944ef870713ce1adc8f68067006902060c68069005e01b41369249038e00cc1e3814f004a007c1a289e70e0e47b435b89e50642065a03fc069029e01b4136813680fb00bc29483e680db00bc29483e700da058c0a78511006600bc118852b031e063403c800b07460142036c16300da292c0d1814f00d202040e380830daa273c03f8a75042a4294556851100fa2152041c033005e0f1c0a7818f031a1b0400c834523ce2692040c033139e053c01783c7031e06340d1807f14ea4a7c10a86bf0ebe19dc00c837b00ea2694028800903e501fe001818f03120b7c191407980160242036c083029d01ae056814e80d314a41f0802e80cf46944fc4035829e007c4f2403381322a5a017c14f0066067401980eb006601e40a7818f031a07344f5802f006a01fc4e580df00ce01ac034806d0f6101ae0c7818b031a019c40f806b0f5501fe019807f139500ce0e68079006623e40a7808113c609b4041c0271465020604080790066020c000805d01520384071852b0a521142071c14f000614ac29281890316063406a89df028a20b444280e308ee2352070c18b031a10d406b80d513bd02a62c980030a4a063c0c684bb240e0ef4054841706d201440c340a989760ff40964083829e01e401982fd010627c413680271541020e019808304da23d2041c14f004e182455440818066053c0e689b904da068203ec54f212100ce0198081137e020c040833306620cb403e80790a5614a422d916a810701e43118082810301e40c4818b010202a402f894b068102a60a7803300f2020401781368103053c01a807f0102037c0334083810601e2040c081006601e41e68a350c46020e2958189031614a40c6845101aa00048384081806601e4295852901020f3451a845b157645ac3048aae810301e40a78081005e00d403380df00ff01fc0c240678316063403388288103053c03c8033003e06240c589e30102) (ReplayFast.packedGroup 6 0x192a2e9c43104ee09d409f85d30d091a6e17082d5097e43fc09f42c380c2067a06cc0010a660a1c06c82750586034a325c431086609dc13a91f50ba61a6a17dc2af121e0bec01088bc85f70abc48787bb003e2302157c64b117a0bec48887b9116a22ec3a587bf079a1f0438f82af0d821c641a28363075d0abe29786bf0daa0aba3e0c3cd0a5e1ef63de88ff038e1b540e0823302d9192e3dc88b50e9614bc014871f0f7e0f34325891111fe1f0a325c7b9116a1d2c00d87c10f7e0f34014871f004a230420a887d00b6402c45b896f0c951f0e36a86bf0f6e22ea3dec52f079a241494f47b98a6214bc3dc88bd0042243c63480290e3d1ee63de85310a5e007c01387b88f832dbc29e8b728c97192c43f47bf912a305a3dec8c10f770a6c3d947b9921e31a438f464b8a62017c325820c8f6f085487647b58e0e457a3d9c52f05c51ec615b921083cf0aac0f347af81c209ca3d6c68f028a227a040c3d3043602044b947ab8b0a14f484347418e8209ca2cfc3f1047a3f8a10fc2190b3d0416082821e8f330f3c4324797a20209cc14980d68f2b09dc13a82ef0552035a3c9c63701ae0a0414a82728f1f0f7406f4789803a00a458f44038806037a366c2bf0d991e1e1c7846706ed1e163068f588803100406f47838f0a00943c147858f0a30c400d8aea8f0b008400f801716011e0e00f801915dd1e06678860519e51dfe3048f268b4b14bc1ba8379090e46b428185a512551df63048f0c8d4f0fc435347798c12183479345798bfe15e21eac3d501b51d7e26c872f09911d6e5c6821518b9079e0db81e686a70d1c1a5835284d3135c92e82688a23144413a475983a2065a24ec00d0939055614c81548707164c1c1409987fe02623a9c48d20651af600686bc83db0cac0f641938b26064a3a1c2cd235504c62a381308e830ac481e45638c12158a245c53f091503b600580ec880f1634203473f858a47c239ec00b17391bc62059152868f12341a345b589b616d2285c54f24050c56285831485470cdc858427b84e6032c07a4263842e1afc36a8195033207e40fb82a304c609ec17c86f08e7315441bb46e18dc2085410b8b8e8e53140428185ea8e4b085410d8c7c8bc3140428185e08e1f31ac11c8c788e1b2bdc3028af888cb30643028c1688c7182460f44618c12303a18bc31708c639fc2308e8e88c7118c2328e768613039c219417b8972037a09ac4ff061204d40bd470b860e048a382c4d909f2037a043c73d0f761eb404387b28e0313ec11046fd843243da25ac623096a037a35ec39d0d7a124402846f58e3619a43888fcd042e43b2293c4f908f6149c26443bb805a073e0e784ee841b017c16883bb04190f561ea842e8ddf00248aa46e78b2612ec1de46e19706086462f46db80ba0672366c909047a452c3684125a14a0afc09240978566025a216c0e708591b2e6a486051a951b2616884a48ceb163c33a46b5861606dc12c409183ca0e7c04842b98a9a0ae2359c1090d0d0c4604e8311013d1a9e11e91190eb2411234fc69f199235b421c8d968d3f1a7c661843f1ac91a7e21d843719791a0634080aa8d3b0ef41e08061098d1a1e00080508ceb100491d4665861a035a32fc1c903962ce2327c2ed0cbd1936301854b0bfd191614d82e28c871c0c36991628bf317e43934333800213ec27f80a2839b0ef40e6837885c70ccc13941e183c20bc201dc0610962148415e803b077d07160e2927905c5190629f82f08c6f0a14880463587a6086c86f83488c6701740cf462b88e2020c2174623886610c430ac46d0c23111c06f45fb8022151c2fcc2870a23144413945df885e11b421885cd0bbb129c06f45d78c122cf22eac469021603e22e1c10901e91706243842e8b7b0d3c86c82e7217516ce33980708b63486c11745af82ce0a1c2c1827504e6416c24445a3964a18145914583850e42b22b9c60d15cd125e24b80068acf18143058b7a8acb0cf405b41ed852e07b22b1c60f0c1a3ed22b0c5611e52183c78b45618c0e182478d455f8c123de22aec6051be5156e37d8f2c8a6f358400f8c848a5b47c406b452b8c123b020b3c29302cd14a613f81228a1b077c286452580ba1d0a28ec4330a3710bc1bc84fb09ae497406f43e1892a1244293835b07c1145e06b852f031a0bbc0d74493892618a228ac53f099a445c4c28267090a137c28080de837315040dc90228a270ce48f74511860a06bc0d682ab03090fee23983fb06e514362a781c1066e0e7c0068053000e022e04580ae826704cc248857520c513f65a48605168d13ce194825689e30f4c10c85a089db0b4c252c275094a09da245d11122360e44280848a87b31114279413b897a0f64030844b0886037c09d84eb8a0a426a09dc14102760b9c91644d587a6483a0a7c55107fa053a267c0b1041d130e1f883cd075d129615491af247a048a138c299059609c224fc22301ad127682a8055012e1af224bc5390a66083410581af24520b8a247c3db1ac9122e0088181208111d627380d488bf018c0cf445387962eaa212c499227110861e9821b20f5106e0e5819683c312f40f08432882b11c40534409895611221fbc44b22d50fbe6c684711e6d0f5e8bd80d487ab189406a41e18a6212f403081e0814f029c21943c5886607860f08430877709d484c81228773017c83a81cf08b1)) (q (ReplayFast.packedGroup 6 0xef41bd80611fea025406e81931006070c239880503161e3c24784e70bda068c1c141c387fa15440ce8a3d06ea1ccc243858f077a0dec1e38061012a037419f81930db610ec1d482d703b203b40e1854523a61cea16bc3450e061b1423184ad098e0b5c6da44c7803e32ac3ad90a4895b0b5c69a4463971a007c5d3443b87fa15440ce837506f6163c1de83c7012a037440186db0ffe068c19183450d820b5c3ab8c08885716c40d5436b87a60daa1c1c38308563b545ed8379087510ae2158695042a10ec6f78f8d057e429407f86cf1a223f3406d827903310e0e71e8bc31c420e0c10c834688770f4c1a3442b982230245db83790b3a42920cec0dd033a064c030873309f2136c263438b8aa246b21c1ce3d07a62f0a1bcc21b042e2f6a0cec3fd0b1e0f0426c8095067e06741f343478d560d12191cd35003e3172189cb6d0c0e2da20cec3fd0b1e0f0419d818b0b5606ea0c5c19307fa15442c785e5214617841894095812a03760c580dd0861053e25885dc81bb12c42538346812b064c1fe858f01ba0ef439984f90d3a135c0a780950875053e1fe858f01ba0ef40c9873309f21a7426b843b07fa163c1de873309f215440c988030ff6118c19140dd8e660de406e83fd029e35942569152829f0de41e3819307fa15442c786db06ea0674239814f095a01847548f13190e3c6c5f48dd504320afc0fc86d50d9e19dc3a386fd0c4a2d0a1bcc0dd07fa15442cd83dd07060de4235880481bb1b6c06e838b08560f6c272442b81ba0e2c0c983fd0b1e0ef439984f90d3a135c04a856087170ff42a8858f06ea1ccc243846d0f1e17741de434781be119c217418b87fa15442c783750e6611b421583470779037606e818b0716200c1fe855106ea1ccc2ef84ad06b9062e1fe85510b1e062c1de84a706ea1ccc24381cc83171ccc1fe915308da062c1a384308c4b099c91d83130ed103761fe85510db603741ba8733095a139600f8c86895b15443fd81630a0619d2247d23b08c70c4c89f443b8d2e3c6a06ec3fd0b1e0ef439984f90aa203748d64383891e364a1a6c60d102108862a4853a8327163c1fe873303261fec3ff855106ea121c0e684ad09ca0ef20e6c0df07ce13e41de419387fa15441ba8733090e163c0c981cd069a150c91d83bd0ca208820e6c3fd0aa20dd43998487039a0e0c8e590030dcd0e0e1fe855106760e0c284814f039a1d84312843b0aa20dd41bd84630c1a203a3bfc89d0689118e40684630efe2004408c6091a3d200621c86091c0a2004778480d9db6303c78c8d171bea20347cb480f9306203c3028f16901f0d1438186730c0a3b6468a88651be5203621f88018432238a312c55107fa0dd439984870b1e0f1c31283bc8e4b183423146f38c122d1a21dc43b0dc3235c7c6443b8c1218347d442fd85fa1b84789843b1e3d1b8621c86f28707064c1fe855106ea1ccc24385490706189625b822088ef3aa476a8e211b96239c677436ba3460bda0e6c3fd0aa2163c0e683bd096e12b41ba836b0e6511d63028ca68697182417ac60d1de1044e1598112839b11dc17a81cd07fa1d8440187330696189423a83d688ef0ff42a8837908d6139440244078dc22e1c3928c5685eb0ff4401855106ea1ccc24383930696472c17a80df09ce0354084847685eb148420385ad07cd07364018801039a0bd406d480586f211cc06f41cd87fa15442c78733039a0d2e2a8837506962012400c551100620041fe858f06ea20341a581cc901b1544401880107fa45bc399858f100a1b9c1de84d708a120162a8837522de0d1c26f846d08a1200e000819c90030ff43b0858f01b6057c94784e707791ffe29e833b037517862c785e10e651ff68c686ce8ff70ff488d47f986160c141949181040d1fde0eb80d68feb0e4437847f3879616821fcc34920fa1c0c13c83f880731b5436786770d823f340398345007206523f8c19920fa1afc21a8719220a10c23f7c5ad20211ad6820817506b1063e155926306161ad40f4825f00b6063a3f6c53122a11fae29882cf04ee09d418791508fd318143068f168fcf35b43028d6e8fcb18346024209858a0bac10447e38c162fe23f0c6071819069e1da81a68fbf2f8c3028be08fbb2f1c3edc60517891f5610b91948f9f2e4c3028b908f971f6c5d847c997c6182c5f247b3842e44340cc44618f66181423047b38f92307a229cba108a62e920f9c7b3052614bc8c587cb050607ca3e5d103217209d22d7c00f0b5d1f0e3e187cb0c1a307a3e5c6090f871f0c4c647c7811a02ba3e1c7c30f8e1f3c3e5843108ce1f523edc60b17651f663028bae8faf18145e947d581ce1f4e30287c88f9710c4236846701be307c25487ca8fa311b423380de8f9f1f0c3e3846d00911f365d8801915cd1f2e3038c228f93182c61047c7814e1f0a0e8c1d1242d1f1613a82771fee0aa4194828c852312c42538291085d192e25f864a8f871f0c3e28bf70f76009c5d747c58f8618145fc87bb004e2ec23e1c7b90052034a3e0c2c501ad00f601e89908f7f018c1e247b997a61d2e3028bd48d6709dc13982bb04f2065c8c386ba81a72fdc062c60517f1022608486b300aa02240f4832b05620314069471f8a66421234dc37b0de1022e000808b009d1a1609582ef2201193e00082d5100e23e4260864f027d192e16a869b00b2) (ReplayFast.packedGroup 6 0x1f1e00c8b1a8aeb0b8c3c38337001a07241c980070aea478c3e380508f7b18540744729900234b22fdc5fb1ba119d610d907c8c4b3c7431246438c864332312c97f0c4a19d439d429d85be092402d9295205a001a09bc58b0492016c14e9205026d19d634b8625839e18946dc86851bb2143c4068dd11c0a2eec1e682150fe2184c1fc444989521122312c7fb0f7a1ca43de850f039e191440784e70c4a19d43ff847f1023009c694480f89ce189430285fb124a37ea3dec1cf0f7a2036277902b24f2201631e80d68f7b18940e787bd0c8a18146f18803804e34aa3dec1cf0a1e0cf42c3853b09ce17ec3e183cd0f7920063028d2a8ff71fec39d87fb0d2d1ffe0138d208ff71ed44bf47d580322c723dac24b0d091e0e3048bb88d2b0b4c05645df873e177a33acddf08fe3722333cde70c0e378a2ecc1cb0cce3f4a2aecfb90d82098a0e7c1cf04071c3c6e341cf839e080c39d44dd8aba1372282c37b011317640444203839e1a5a0e4c0d5040645fc2e6846d0e0a0722044c5c3211a141404444dd8022112c7f5842f0a4e11a423784c9238e13741ab9049074d157606a844b1fd6471c217846d099101ae19b806a839f073c2ae8e050cea18246fa46758ed21a122aec60d0ab9080e006917f0726080c1ba455d8cea157428d86948eef3f6c7e94769866e150c80d435b873a0d6a34ec3cd11fd073e0e7869d0e7738243038e048d3b073c34bc6050c16381a0e7c1cf0c4a37620e7c1cf0d2e18340e7c50f039e36e46e38df50e76374434e90668e77371c19e847f1bfa161c29d869d805200946f284151a5917e610a8bba839f1c3c2fc850f0d3a073c02d873b0eaf0084625473b8bf2073c02d873b00521bf60108c488d3b139c34e870f0c0a1bf46f9847f1b9d1a7638785870d3a19d234ac6050d291d163b381fa8dfb37bc01286fd0a3634a239dc2d320ce165428d85cd1fee1ce607383ac8e6740740e7447f87961bd410b847e8dfb00a46ef447fa2ba0fe21bbc47f06ed1aae83382d30fd63fda2fcc5f90d56379436bc0291b8d1aae2fc870f0ceb18140148de2824f09cc13b8279024d17e678e85f91b8e37d428d86748bf317e46de8dd50a36009469145f98bf2143c37e84e70d56370c6e083cb005a09cc6dd8279042e1fc2355c02d0d561ccc6f68def03961b5c3ea473384e609dc28d827905763f7410b80251a511ca62a490668dfb1bf4387c6051b891bf62c3869d8c0a1a72355cdcb004a146c690469d867237cc29d84150d2b009469545f98bf21a5434bc6091c091a5630685f98bf2371c6fa80eb0ceb0094696463f8cd23f4a2fcc50f0bf218963028dd68bf318fc2fc86250796139c30282171be609cc13c87f08c7f00b42fd46258c0a37ea2fdc6051b9d17e619c90208bcb03d48b880f88bc317ec39345df801a442402a810b0d69127e1c9847284e30a1c138849e8bbb0b2c3e042438016079413387c7048517662ec910888e7442423985d9855607a2239d00b001242342e18473011117068d98745229916ae00785f88b3b076490a870b037d163e23481928adf016c1dd4529a28e035a23fc47f06e9148e0d083728a3711c428d85f68a33169c8bb450f9bd218146f544ff81ce188a1cec39d01bd13ce10a8fdc89cf36e43028db681170774006800701ae06fc159808a89cb1244246805088ff119c0d04401808e03da0cac3cf0432065435f91950cee1c6403a811d07610e3e1128fc0871b18fc28c838c86db411c294432588fe0c9219ac58f08020ef206ac011089600c41ab839300220e3c225846d08e20d5c1b4836d0c46037c26e80d4848316ec19a82410a1d136602e80630eee1c3a265c48d0b811156290852308a9131e253838c895b020c27f85f686e3111c30a8309096a09341b8438f88860e3c2e6835487f70fec92c448f8c0a326a243c739072a17da231c00d22a900fe01f80b088a340fc0bc443b8886053a1fec52507f714d47cc4125828a04921eec4850c210ea62f78bf08717119c30a814f086107360e68c09042a38f20e6c21906f22f0a0c2c1850949061e29085230a0207320c2d039058a0b2c0c28186870700341c98357238e0d6a0d1d127226102662c9805d0a4a0ffc63484cb013213e4260852f0346447413443239f7633f216bc6d50cee3eea134c0b1062101ee11c807a8443153412541d389f214041de41c9871a037a04ed06900b2464c04e41c3a4b2136429241a387fe0fec1b9846b01bd067622384a90861064e06f80e708de10ca0c5c2ef0bb1044e38d87b48223155421782690865036e03084bd03a502060e48080812b02540c9856281ab036c08980d481bb182465a409587fa15442c78095067e03740ce83bd06ea1ccc243811109be1142088c18b07fa06747fa80dd0db6044463d801f1aa9044619d855107fa06742c783bd0e66025406e833f022246141f38521071504460c581a307fa15440ce8a3d06ea1ccc243858f077a0dec1e380611fea025406e833f10061b6c19d81c3075208841ee878f0e5213cc12b815f065607a4924811101b609e4191907b042a118a110c33f0441070e1fe818b03461b6c133878283170ff42a8819d147a0dd439984870b1e0ef41bd80611fea025406e8193100611cc402818b0f1e123c27385ed257215bc215838283470ff42a8819d147a0dd439984870b1e))))) (q (q (q (ReplayFast.packedGroup 6 0x12dc2e5457780362c621e1c06107850e5e1cb84b70b1e01842bb458f896e0f0c2bbc02100362bb21e1c33b0c9e001a1e0c0210aed0e5e25b83970c1201840108c50872f12dc19d858f000e176c327833b21420e5c21c86fd07820f1c1a487030e0e1b1435b80210f6e2e021e0c59307860f0427d80890e01176e25b864f0b9718242768dce8b1f0cec003864f0c5115de2768c44872f008461240e5872e039229ec54d18d1141601c84b708d711ac71f44b780720a2a235c6051c8110a6632860518c5101e3f48f1885ff0b3c13b422789763faa0c3c2ff0d09041e2818ac6807300a42768038811311ac08584008073022408382270072058e30480210c1a32ca083c089007215340838163012a061c00d8573042a17643068b76830f006c3068b7082c7006c2eb40998b26149425b81c307fe496404c816306e5041e044854d012a00e42c9833b020e017492c83ff038614941e38499096e037c1cb837308ba026423585c1069600940c38d6b0e522e820c3c4230852428434f4107811214bc04a80390a0a261408383c70b1e072c0108407030e176484a4187970e31fc0c38c7c8a0b02242a680950a0a14f40108c7717121ca4645453d80423222282c089012a00e4282853d0872172c01085db0f9e085434585d90aed176e64186051901172e01c80890a9a1706304860d1f4514162a681b1201600242c781cb004a00842e58505042a2e4c5c885c116fd14160e58009036217646588c3b0a0a1c8a2e5c009190630cc64085c18a0a17022c7c54d004215663048cac8a7b008446d453b9a0a181468344d980362bca23bc60900362d4a1d1c11d00e90cb63048bf6846f499402b412997f23b0c10a8fd2811300e4040c6090f0900e60408089025215442a6803900ba018c11b8208807315442c984ed00720cb492c8237846e1cb2196c1cb06760f1c1968c0b1dae4a7c10a86bf0cee3eec68990a106df006c5b3432d846e0cb419a85d9042a006c56f433580362cda196c5930a4a12dc0e183ff01be0e5c1b9846b048200942ec8215174d09060128d54846f00843ad8c7a807315342a8833b180e3e1476982151fa600e41e392590413008465040398daa19dc7dd8d0f21420a8c5b180391e21061e10d832c82bf00946ba412981121b5a08dc4bb09c20cd2044c4bb0102164c2198431090a02241b7846d077a1e3c34240898102061c25d84330862121421a8593078a1efc319852f0362046c75f8c791d821594094815f1d863aec22d8ea5003e07446a880891669046e0c384bb086610c424284350c6609041048129066a0f1c0af811b191e2e2c642869910f5057e09484bb086610c4242861105fe1944563411b846e164c25d8633030e09042198431090a045c92f87bf0362155c23b846f02520cd422d878f0c6e2b1c0af85db023504a625d8128811300041d1808888ef06c42ab84bb086610c42428593075a1efc319847b025a14840e98651158e16b412b85e68483152c1044187897610cc2188593078a00041d68633022e497c3df81b10b76096c0c384d901a218e4164917909c2046c17f824118f2007c2c78d508483121422d82bb022e497c0fd86d50d8209041399037004203c432d424184f209bc12042ff897610cc21884850b260f6c0e986108483121421a845b04f611ec0e983c706921fec5f3411b845a046a0c3c593097606c42198431090a0eb42fb836f08da3fdc1de82c90f1e04aa040c593067614ec0c3873b0d2e02045f786970e7615640c3808112e214fc77c8f410e1e184c3fd4081844e18d408b84ed0a7a14fc2ac85bb0362090475488b904b631ec76c8bdb045a0f4c1bc89430b960bfc8058081166d0bfe17f84768b970edc1ba826706f6172c59b46358a7a14fc0f881cd0eee00846538ca3190e2e34309c6130c69061e2c981870e771a5c39d88011e761c3c2ec821517dd20061138801004213b463d4801844e0084650875b8eb617623ffcc070ff708543bbc77703311cee39d87d5a40e11b402491ca8e77117c319873b004231e239dc021191e2e2c394c2150bb1046e1a0889b128e046c47241878976092c885920723961ca404a818709c2068a394d1cb086a117c319834100422e2c63c8c8519220f4c1fc46978d2e025411387290e5b00846524729844e025428d8021004a30ea34bc6970dad1c3e2768eb88daf3d0c3028f408d2f18cc2fdc5fb0042325a2fdc60509cf008464a42098042324a0f4c6051d8104ce03e911d02661cb481c81e8839f073c39d8697039f073c36b84e70bf608222fcc2ef05190a8681580d6841308242a985f905a60a8438742098e52155c29a802d09de40ac0de82930412035a394c555040517ee27383bb00b617ea314c021188d17ee01087288bf3154c2a88dbe89cf17e427385fb0052080c8158629042a049c3cac2930f2a0b2406b4625842a0f341fc45f98c4a073c2aa8203039e1b5c27385510faa18142fd8e031bf217e42ec47d5839e1b5c27385510bf637dc70085d9042a18a2387c0231885062e0c584ee8daf073c2a6854f0c4a1b5c2a7870f0a9a1f1e01486248e53314c3028c508c532ee43028bba8aeb18a489682b504e50b7e86a80b1054e0b7a0e7cf1d039e15d43228729004e34b2394c605100515d62ba86259bca18146f14575839e1894322897f0e5215d43e386050fa9) (q (ReplayFast.packedGroup 6 0x422c1e383710472009424582d717ee2e8c13e83510f662fca16bc21505ae05b2245c3710f0a18143e740c1a22e10d429f82f106e20cfc5ec86fd1d82051413e80c1004a1a246a8867306a23ef438e43a38a7e0cfc75b87fd1006122a191c02906450dbe10a83a303f10c8e01981cf025200e435583230a7e0cdc05b836f00362d3459b8adf223600d411c821507d22d941e7911e864714fc19b851521163ae41e38bef042a2fbc05b8f3f1fa6009436a8d750cee163c19146ab9e5a145424542218daa1afc3db40eb9836181460e403980521c3c39080390066088407544fd803613f2110c01b0a9a08840d880250d551c8601c81290db7006c36d470f80721c3a38ec6051e9d1c3e00d870196a619f63028b548a973b040d9c6051d8500e60758129011200e40d98b6b04ce0e641f483790ade152a1bcc54d06f1152e2a683391d523c545f482150472447c1e790211e2506ce1528039811215bc0758089007215341cc81b306f30ddc27080e88367099c1f4854d02520de401a81cd03661c6c46e8929075d0de62a68bdb006a0f3476a88ff06f21d343f940398066073c0758129004a00e42a586d704960d0433e81b302261b745f941b38d6e19a40d94039806604a4075802500721c0436e80d28e03073c33ecbd90cfa248c76040398066073c0948eb91e7e35d411c858f19fa2fbc01c83cd042a0b5a36ec62522b6200233ecd510b1e1d82075c033025203ac245c01b004a122a2d0d0db07de3d9a245c70f16b103ae044856f025200cc04486dd0cfa03ac2a58b6b0f6a3cb2075c03302521c040758f63004a1c8a075c3390a9a408407582151fa60094367848b0e8e0f4c2d040eb97fa00940758ba48e0300cc37ccf370de7181479a46dd9d8e3adc07580251aa519f67838ef701d620322b9c63d0519122e7b08f3101d6361a094c7ff025215cc014801b004a19f4390848b0db919f62c7871d09161bca31fc0251682163c6b045738066073c31f84a11002009440484a11002163c00d85728c7f006c01286f90d5e163e08490c50f2504a60148128896f006c5a84477804a1c82094c58f096e1ffc09484770b1a28e440744778ffe12dc2c7867d025200cc0e784a108ee203c88d83e90c1a0ecc380801b0e36085c31f8b76901f183400d8b488cfb00d423bc477025302240948b6b0b1a28e433e41298066073c25081f10ef2145484583c707621c6c306866902523d52406c0251ac614546b9458f896e00cc0e787ff0052163c00d86ae8efb006c5a5458f8b1e200c28a877c90073bdc19b853f211602dc5f683c71e6608547dd90eb1fa512de01981cf0ffe12dc01484a11002200c21c895b0c1a0cb401a8c18900712843d38801a1e61c4438d8fcd0df719a43db44b7805200cc0e784b70fc91b7e01986fa896f200401a86df0872239c25b480199f610e4345827d1e691ffe044856f06951ff679682f119f51fb679f86411a051f3e7a186411a0d1e167a086411a091e0e3fe816c8eef006c57a476199d633bc1358cba828349cc0a0453d8a2614f22acc55919411d6e1dc8ed3100e09e43ff455d886e157238ac3370e29022601080330112073c36c81630a791d5e2838eb08db3201c83a82e105520a3431e86848bc70a64185830f0bc6361a2fdcf3b0c3e3e122c7ccfb0a2a33da200c48f19390d460068543033a000c0c5c44303250226014801b0111020e2fb8471096610bc2008083252e0cac1a8408980421c34044858f0042045c2fd80470ead0226044858f0066062c08b86d8811300842c781170e5a02243abc0250e7730fc3028c3c8e5b3254394c605192d02262fb8471095212cc217808908b51c8e799826b1b111aae13586ab161e2c1423f8b028e1f2d2c1358b0886e315341c880e908860dc2380c01b16e91bf6675851519d11b6619e86d88d3f1a7c76846f7889603a22e6cf230c0a3c92152cf030c0a3c02053c2a50b9a029c15240478bee11c408482510966011a128c47104a1029e053846d01bd1b9e3f682748db7249c5b446d980ca1c5234fc6051d9d191e26d86468d33194c14f46978c122de232dc0330c69193e2a189848c6b18343048f7c8c53072c7c143558a860d52309c53f06a9172e30f8f6c8b1f058c2bbc0210a7b11d465445138c1a182465945078c0a3aca282c021171913063f28bfc806b0ce401a44b78c123dd21e0c8b50a263dba01cc16d17dd00ce019863300710e5e71386051c5100e601480390faa00ca01cc03900423162019c039006614141e18db480730f041cb83c10c6600e401983c109da372c5db8593096e085436d853d1be217646f644b78052376a1e0c3c3078200e40198029096e00843ea8c48896f009469343c180520f0c01c80330eae12ec2fb86fc847f481c373846908de1e3a019c3c3096e1bdc0198397005200cc11f84b700d202642bb423f806608fc1cbc33b0c9e41a211fc4b70f0600a401984b70b1e08541cb84c107820854466887b0bb21afc3608507047e1b6c1e390f11ba5141e3068e0289830cec02e90a100361b621e0cccf19a21b6c2ec8cd2872f164c29e88f2806700a41e18397096e164c4798095078200845c08c4f042a17640198c4c878312dc1e04397872e172c03084c10ec2164c16a86130a0e18e2309d07505aa43e40a045db877235422e5c397096e00840128c2c8b1f) (ReplayFast.packedGroup 6 0x1bc05e80a501fa083c3b78b6685f720041e6836e84833e142fd8f890aa2301c110860505f6242c44441eb807a1b5a0adc03302b6073c36c803302b6073c01e803905ae08e4403907504f20a3c3ad81cb036a1b0c7e6819682b709040e5832d02b5062e2fb84a90315056e1a78241014e02241c383a30736056c2b787de82b7006c0448039074615bc0e5811703620cc40a2815b1ab22c0c0f58d4f0267150c09941eb9246356a0adc0890ade072c2dd8039036211c42fb842f093212a421a84f502b605241e081eb0c562cfc44b8893062a187444c43c180fa1d5a1d1c56f0fbe15bc1d183b19ab618146ae43a38ade11c420a85f7085e0bc424c843502921d5a1cdc56f0f010e1e2b7854a869f09040e5832d05af022401e856f13b50906053803d007202242b78241069e0de411c803903620e1c1cd8cc500362c345d486dd05ae359c1e781330a86366a1cdcba90dba1bdc6b3438780720bd42fb84a9093211c411c8215089e0fa41b984cb03250bd617a8c1486f33d1c3028f44869f022401c803d014e15bc12082391e7636441a78d0f00362d8c60382d7078e0f341e78f110c9e3e0a1a7cf3b047206c4603816d0daa1b0400d8b63093e11cc788837b246509067698d571d7611c42fb842f093210d400d8bdd167201f40a48eaa814f00f4044803304820d3c2b78379014e073c02c801b0db2360c7968b59201604a2053c03d011200cc0538f370b423dea053c01b070e00cc1cd80a7074630042a8851b17490e8e43d86bf0d460e2423883718c0a362a053c3a31b1233041b88449014d0e8e28d84710bee154421784a91a1611140c9439b80661bca1c4c433085e126421a8fd70ece1a2a1c3c03d011200cc7968f6312f216821bccec71d6e354c76685510a350d3e1208033011215bc34f81cb065b08e4359828f036a1b0c3638fcd0d8a1d140cb4241807a00cc01c80891b0a3cbc7af856f0a3611c476485351ee210bc21a801b17fe2d6c10a807d1e120fe41e98605078106ee3068696807b009401e4121867206ea01ec029011215bc01e812106960904040430380b21c52120c241060318243068dae8483022401983a304821c9410a887b0442176435d860d0036049c38c86c507660ec40b683e9078e08cc1cd84cf16ed0bd63028c12848300e42e042358a5e44720b7cee10c0a3b7a090c03d0602022436f80330072234c00d87e5042a176435783930de2157a01ec77904820de4196803d05ea1c9201ec379007a00cc3f240b38f86187a01ec033007210e40598089042a0d3c01e81cf100e04a413c8d890d360c0a01ec215087201dc0a288e70d1609e413e827304ea0a3c15d803d039621ec35486b90d7e0dec1c38389083a19dc35186f1036a4a6c7dd8fd702422adc11a83d1093605ba01ec8b500790cb61bc86df05ea0cb21d1c4990942073c16a90d886f30c048548439016600e40448033079a0d247e1870709421adc0e78807025209e420d8d56860300cc34f424184821de217ac3cd0442200436083228483006c32d83790e4a00e404483cd05ea0164403824104f214ac805865f06022cf217ac6090066073c250880105e90de632d87a7011200cc1bc81cf00b204a41208cba86f31284400900e86e32c248058d72869f1764469403d8b963cba01cc039077200e436c803c819f41a4067834e81830d3c27185bc816f0e641bc403d807a02dc01c808900b20a8a05bc03d016e030219ac025161502de044803900b21c5429f8337100e02dc09482790036098c0128ad284c71fec0128b108183022401c8059007a1c5419a801b007a022401c80590e2a175a01ec0c1007a203c8b3403d818200e40448033007a006c02c8b3716b2090456f403d803600f204ec171013900f61b88029007202241d18059022e18bc83a8241084e10dc2a6803d132a2b84572890b04c510de4d18b53134e15745a74427806a2b6a1d1cb35006a201c59d8ad904f20f2c10d8b3d086e41f21b8c0330d5d0c8e213834886370aec2794241842a0b541e68322818300a4060803901120164120900b0b1e0c6c0128ba28637016480582d506363be475c83cd06e10c6e403858f00b2402c13c802b0c7e0f3418d82151002109c83e431b804a3542120c0c100720224120831b011200e40948025174d0c6e044803902520c6c0128ba08637022401c812900660c6c21c80251746099c01a83e908a6441a18dc089007204a40128b94848304a418d8241004a3592120c12905aa01641e6824106e30854191c8010442126433b9141027d0c6e18d8129100e09e40128d611a9e2dac3fd8d6a863704a44038279079a0c6c21c907d004a085410d8d59006a176a18dc025197e32ec5b587fb198d03060198089007200a4060412985aa201c02c817124ea0bb483840c180b20304805855a8183201c13c90750182130413c812916d600d418d8ec70ff63d8a18dc31b06461fec7854323842a10e483e87fb07a63dca18dcea71d9610e41e98674825309e477b8f2d1d6e10e410a87fb20fa0c0c7998025078e0f4c1bd8f310bc61eac070831a818333b467d8b9916d61fec6854039811215bc01480390a7e0c8c2b282f100660dc409481cf01820e8c25b823900362bec56d816d0d9e3f344268b528747006c59a40c186e214fc2b283a3222e10d4060848b0fda2fd44058f528917))) (q (q (ReplayFast.packedGroup 6 0xa461c5829108651a1e343808309d61a6c343c0830d0d1a5e04181d08d0f155432286868ceb020c71c44eb8c163a221e8c2bf1211011e1e880470abd05f692f903f09d612f42fb817c8caf181472543d180420f44023844e8b5f3914097865687a3011c2aa864507a2007c2d043d18aaa191433a40478faa011a135cf810c0e3df20e8c60b0d51011e34b8047010611c40888e110042316a023c69708e2044404185af0d2e11c40888083008e1b6434f860b03a1011e34b84710222020c02381d180423a1a023c69708e2044404186a301061a5c135847102221a64217843506de3a04023836f01062ca40e88e84808f011c1e846ab9c76182c71c46a98c0a3dfa34bc0830d2e316c00f8d328d2f020c34b86a90d5616be2d78c9f0c0e326a355c01f1b191aa634b80830d5216bc3058c9e8d531a5c041869b0d47182c34fc0211d111a6e041836f0bc51a66734836f0c163c3a34bc08306be044434b8c9d07df007c1f746978106123c0418687803e0dc2249c4930af518fe74385e38c0a3a122d7c08918d9047e2aa82e3023e0a5c3fb422f845e09da295c5ab0c7e07cc2d740ed83e603b2117d1f50279069e8a385ab050e15143f584ef045e069a28cc3f7060a0a7c19782d887ef09cc936828d06560b621eac4330a3210ba11ace4d0c16393a0eac27303aa09d20e4c44907ee112c7f5842f07aa0f5c233928f065e4002065c44b046a0722041c6870a56032c23891570105032e06585e30e751a362a382f08197009406541a7850e003c0d382728107497c2388415010617dc07b842f0b5612a422dc0bb08b51236057876e87a311c4217851f091a0f441b9463f8b560a1c393800f0a6210541398305053e0cbc82b8327001e0a1c106903689eb13d431f46878a56032c1b785e30851157669e86051a7514ae2f1855d0bc614aa128c4710bee03dc21780bb22ee147c12882ac8ceb007c272465f804a139232dc1b51ca2181c72a464f8c0e3caa31fcf2b0c3b181c79346159d62181c75a46118bf63bcc3028ef48bf7182c3038ef08bd73eac3028fac89c7182c27145e38042032a2edc60b162d175e00c8b3e8b9b00645ba40cb83d6032a177c293052e0ec417780d68b97085c35345c18e7e035a16dc2d100be45b416d873f24e516f600f85a589ca16866d986071b5d157e295855d996e181c659413389ca04ca2adc01915f214ae302860b196913d6302860b1e511396302860b1b61138e3038fa888373ba43058ee68197113c065841b0106136e73884cf8c0a39ba260c6051d3912de3028e70895b398c250c6051cc1032e256844f0672128420d84710a6a12d492f80f7017610bc19f83ab0a3e032406584ef00c912d625f915705aa41d492d8638895f31cc3028c74895b1544250c51b08371b2c20d801f0c0a31ca20ec41d1d2d127e36c849b8a121a12245c605165d0e36238842f0bee45dc26e807d0719121e3058ea088e7181c3028ea2889f0cb475186071d3d0cb6305832c888b0b4483c87f91fed10de3028b12810711c420a807d22ae0bc404142d785ae3992213c3cd1851090e19c800b0486001a20ec6051d29106e00f8c7487b3110c30843d188e2121a08dc11b239507360f881cc871b11c42564231856e08c20aac58302a90db6342838c836f0db413a418f836e063a123c2470f8107ce2a281f28783110c30a41058aaa04121d8d02b0f2d0d4e2468352855b13e4156431d8e3e0c721c7c58b071d0e8e19e8ff087370cf400343898b2e1efa1c3c4df0ea50dbe0c88038857317fc15c434f8c163a5a18fc28d05d60c7a106d079041a0c2c86b42ed867a0b4402f845920ee04e4176895e865b181475042d78c16398a107c20f05ae0bee3058c6485af007c157c60b1a790a3e620860b187d098e70d860b1c310906739860b1ce1083e633801f1a7d07ae088804988da119c06f84db009210c20dac60b0c0a394a0cacd3d00322c920b6c46702b712d4255862282672c5400b8c3e81d70bdc69c40cf8c0a389a060c03908d50236272808d06e502ce4918dae814f132c1d3406fa1320a3201cc025007100f606780c0807300a4053815b007a00e4044806f01d606d40f5813301662eb2099c1cb011200e436c81b50066073c0d886dd10f608540ca86bb024e465400d86c5057605b413a823304f20aa4107813304c5083e2c6855108161a642f541339ad6368c37b813283d7367437890db0c3e132c3de8da11ace11fc30282ae836b15bc1d840fd8c0a356a075c06f0a3615440448471085e062c07e80eb0dba173207ec471085e062c21a851b0aa217dc2b78eaf17be12640a4406f80de038e6bf80bd8c0a35f2037c0bd01fa034c0e586d90066073c04486dd10f608540ca82210d72049c8ca801b0cee1a8c20e828f057606d413a823304f21c04037844907b2064a037c21503d605141c4868b00de0a9c0788435014a10c48ea809b0952038c34341eb99ea0d4468040fd80720de205ec387011100f60ad803d0072022401981eb067202f40e7906901fa201c16a805902e2436483884af019a472205ec089014e056c16b81eb007a00e405e80fd9b2a102c2d2861e817b00f401c8241131a072c01c8089007a06c443d821504421ae435d91950cee1a3400d8127083a1b1415d828f036a09d4119827905f6101c05e8981093e133c5b340bd828a) (ReplayFast.packedGroup 6 0x16d406ac431078210ca067c0b300721554088878708da188c06f84a902ad032e85b835500020da413440b3808e00e414883830726111c22181a107820dca037c04700720a4417882a3019603547f5854300b207243af40498202090201cc0490071012e3038b7c8073012c0598101016600e40da81190096033c0378240819f011c2b7822d089d02ce07680470072016c1cd81b5023215bc025800b019e04cc22781c3016600946c640b3836a011c02d839b0016073c13580251a7a02cc66540ed8096011c01c856f00b60ce47ef90a1045a0a742274039809600e40768101804a006c58a40ed809600e40f582408073011c01c804b001603b48aa8f9b020214ac14e814284d700945d841439ce22f5474f8dc71d0e3a8c0a18ce4827f2d7c00c8d8c8073012c01c81eb04d604fc14ec0250b4104fe025836f027d09ae0238e191cc62f5474f86dd1d0e18cc239403980963c9c71481eb1ce200e432742419a96006459841c3804a35ba09fc0251a79012e09f804b0386006c21b41c3804a04fa025c13f0096040432f419b8ade113a037c0470672429c2aa806f05bd050e251843f029104fe0a1813f02ad050e09f804b03a21b2c00c848a827f012c076844f0203011c005839b034e040409f842f011b147c265808c827f002c297851104fe14d48a38467020b1ce406b41018672126a05bc27f01ad01be2aa816705c6066c14b852c80af128c15f90ce8097012c02b80470ade197a02bc13f009606d408c80b7008e1f44037856f08da040402b810509d5015e02b84ea820306d40e780470ade0ce42a6810100b6050c082860b1a9a006459941438a9a0ce4850805704c6182c5eb8ce71d323ef433c88dc827f012c023856f0286012c0da81190fa2070c037c04705a21164204813f00dd070e0e1804b036a0464023846d0ade0904082c04700b6092408291dd0135070e02581b5023202dc023856f00ae050c1204119808e016c1cd856f086610bc28e84d70a6a083412684c906e609848cb82ac816f012c0e18119008e15bc05b4119809606d4023856f038606c409981cf023209ac30580251a7d09ae02381b50ade09ac305839084d7182c023833900b642842b78025199a2ecc4918db08387012c023856f0232070c116832c838706d4023856f00b6033c22281cf04c6011c0da856f09d6182c023856f0672016c8508ce717ae248c75041b5808e016c1ff85971fea06d410684b10622070c058413385a23fdc84c903f05d904660258119008e15bc0a141198266011c025856f023208b60238555049207ba099c047009615bc0998111048104ce023804b0ade0904067c047067215540829295053a04cc14b81dd027e0a9a05bc01b004a176a025c04b016e197c1b780ce816f012405b41578ace0064272413f80b212ac1638157027d01262a680490a3902de05b804b019f181469d8019164502de0258047016e18cc067844e81fb14643e240b7816e012c07e822d0fb21b741b8422d809602dc07e860500322d7436e8ae481fb1f9c3028019168d033e02383ff24a902de07e804b0c0a006459e404b809602dc067822d0c0a09aa116c1b506de08b430582bd042a0e4431283cd086a1fc42188279093209d415d8cae857b00945d9422d86de0b5a0dac22d008d02de02580b7019e0af416b81b5042a0ddc1e9847f07f2182c21a842f0862119c0a78391804a363a1bbc60b004a36a216bc60b004a357a15ec60506de09ae0128d3a819f012c06781438c1600946b840cf86de033a05bc04b0fa60dbc3ed404b808e012c05b844f00af0e6413384cd0a9a011c17181df0a16391c85980568097011c0258143045b01742c4826a828707ac2f181eb0286133c11686dd0573181470b422d83d612820a1c1eb0fad012e023804b03d6178c08ec633089d04663058e7280970ce41d581eb0096428408e8119079a0ae408982bd0cf219a403a8143045a3eec0e786d90e863fdc15d81f905ad08b666b847f19a904761d58377039e1b64120404b875607ac0238059039e012c11686f106f60ddc08c83cd068a1c0c36086730d8a0e4415e80831f761dfc08e81f919ad0e4672e82211c290dde72b8e6d1c1a2f2c66c87990cee0882116c3ab039e0f8c11685fd099e04641e682b9022619e415e8fbb12aa337c2f78ce0857b086410d8e0a8573397436e8e1480970eac2a4804b051f1a14227411997922f3c23f8bbc8097011c2aa8119009604cc22485988387011c02d87150b2e49640e183e684d7011c1ff82bd04d5026e058809a82fb011c2a6839102fa44420e4c011039109ae29284b1029e09a42338d2e82fb0ddc1e0861307be0ae2099c7d10a39024e2c48c6881070f347e390f280af024c02b4047810605f41488047026611c420a85f701ee10bc2d584a708b504ce135855f003e04cc01086ca84d71f5404141338106011c3ea80ed0266156c1474133808e020c07687d5003e04ca072c37309620392041c08308020084135438b893e14d425a426b87de0e2c041826a87170fbc041838b1d0d0fbe34b80830bc60e2e02381d1a28e059c1504047808e0a440e88083193a0744041848e83a3011c14881d1010638e40418e3703a3011c148838b010607441b7826a83a3020c1c5836f03a10e2e023808305220e2c71b86748717011c148808306be1a1c74383ef0221)) (q (ReplayFast.packedGroup 6 0x2b7a035c55300d505b61738488807f00fc7cd40fd81fa38aa0b0c05b0492058429a854f215e082c90282cb01ae0a4c9068741037d058602d824921aa198414b80d7058a09d41758206824b0854092415d87020c8209acd931b22355409a8b0a8287158c33f4139892615f201fc55300ba1014129803e826b0e14190403f813e00fc0e0411f82ba10c208cc0390223044471a40e181fe00e42dd80e11c6a00e4088c6051c65042e16890e28207128c87986a51fad0396070801501ca15bc0118c6081db190426e40e5846a038600a80e10ade046400a80e10ade039401640e181c2046407080fd002a03b492f8111053646f413b926d0596035a076d07901cb0a6c08840e181ca0eac0818015021603b407081cf005e1c4437f80271a62007457f8b9f079a43340808f3d1a6d038600a80e10201042e00a811f0329033602d833d000e0b4422c817121b204e406684ab23910396072810b0d5603f400a8389030a129409a820f226a46f4123410b802a042c355411f80b6047a070c249041a41e422c91250a6a0a5c070929482070054081856f02220054169856f21c60462081c103028604420abc05f05a2116484c831e8287040c07e8015023204ce3dd82f1215a0a6c13b907924da3ff40994103802a016c38a8789002a016c08f8102826f0cf439b410b8b2e018c817810b0492435c902888f0162475c06b410ba05e092414d91c10f5e44d207ec01501fa04dc016810b004e34d2085c29b021504de07e8015004e15bc09b860d1c320084632413785a6438c356411f823e3fbc12481370bba44d41588160823f0a6c12490d50a6a473a085c0c11c2500560ab8015015103ae2a78644802b0054011842880c3153c1254015802a03fc0a180610202042c08180eb004e34c2075c027173e0f348b187110e361bfc33490cd1a6e142c2a7824b046603aa030c01507d60eac07f814306be05b408f8061032a1b640e78029177a0f348b187110e2e19c4350858f19aa1e6470a81b509323f5c15d827704ea0a542b940618536018413b85d524da0aec0c5902b03ba1e4c89a82331fc612640da418b853649b413b83ab03160b6481f8307218a16a485587b108de103c05041b5886610c427085f482db050c1cb4015a01a05b400a811882db005407f8633020703b401382ae81db009c69f403b897a10c4219848508f6140401d4015802a4032030c6ef02e20a6c8de81032159005600a80ff01da018492f81b5038605b20dac1b503930a6c85691bd24da170c146416d8046319a030c06101b6067c322816d0387008c17d40ed802a03fc3198195067a0174850817d01d9033613a80cd0271005600a801d164106d6019802318a9005607f8143002a1e240d0c645053642b406d925f215646f407a8469253204548e5818a81db18cc14d80ec802b0cf402e80070c6605f400a818b0f110656014826283170a6c856827724da0a040aa82d882fb0cf425e803d086105b60148e1a82b7000419984510145055e32b8e4c8287050c01480ce8287047c07f813b027f009c2ae413b866e42b414d87bb24da0bc4146832b011504ce8de828c823f00742d141198046009c6174111804600a462a410b803a009c57f410180521d8a07fc28b08d503f607e860b0c1a390a07ece550c1e3902076c3f704ed03a6221830881cb403407280ce81cf181470c40e58066039407386051ca9039e0198e5281cb181c3058e5081ab12f42188433090a0184223813b08060efa067c2b91c3103263f08c10816700e45b4408d842a0f34961407d87e248c2037ce170a8a3a52023c7190ed501162f7821e8073011c01c8471085e01141ff83fb019e0d4c1b94045807211c421780470672011404680450072146c2a68471085e10cc03780c8808b00e42388433085e135c037804700fa011405940cf807211c402383ff07fa03941fd40c9871a0ab48bb4045807211c4023833920d209b408580450a4502ce8bb817304a102360b88059019218aa037c0470ade1f5403780b306de403404680cf00362d7a067c7d500de02cc1b7900d011a181400d8b5c816700e423887d500de044431f406f80de02cc04680cf007211c42178435086612640a480d50c0a006c57340d580362b92067c03908e210bc21a8433093204440a487b8816701bc05980cf00720dbc238842f086a10cc24c81490fb9033e01c8471085e044421a84330932033c0a4874a819f385c065c6dd17a502ce059836f015102ce01c8471022212b2037c03908e210bc0c5811100de02cc27e808d808e00e4238842f0316105419c800b000e16ac04640b3807211c4088842f0316136a037c4db06de0e5a024d1491a3500e602480470ade01bc01c85a080df011c024856f09ca00e601c80470092016c1cd8013019602cc116856f019d012601c806f0a8e004c2888283023e02cc024806f01ce035427240e78072151c0098003088613fa06ac03900de151c00980030a220a0c08f84430c46039c067c025089d032e02387f502f901be05980390522033c09f803900de05b407e406f807201bc07680d5096612a406f844301d101be01c8291039e033c02380b300de1554088878708da188c1e087050f9a065424c80e7019604046ae8ccb1b6636bc15f80fe8203175c2e686f524a103f6217844302b503b603780fc819f01bc06780390f8a) (ReplayFast.packedGroup 6 0x85406440e38022038a06ec0dd1955085e0f2839f0939083e01484d88417151c0f285de840f165434a4049867e01220fac039244507c60b385c082ab0cac0aa412d807204b20aec02702b907ae19e838a83d30fd406341d381ca38c20e4c08f1c25018e0c88062811f023c063408b866e022a0d0c6091f49033e067842883030b54056413385ee04567f484f081c706041b080de819f031c01080ce81c3039407040c780c610a4063802300c60462063c06301fd02f664c86071929018e0fa806301c6018c2af81f5067a018c099925f034207c405e80c70e7502f60d0813303ea497c08a8063007212ec8e58593017a04b41de843516fe08dc61a41a183ea018c099925f0342007411a8c3303922bc20d0c03918f230dc0c4c29b00590456031855f00c604cc0fa86d924be045439d413383ea018c013810b80721cb2071c6d90abd036e183824705b1031e14d90ad237a03d4936828d00ca031a05ec1332155023631882c080c7008c0fa80630aa6191401c801f01c50216116827280c7021405e80db00c607d401c8f5500723b0c0468bf8810b02f4042806303ea00e400f810b03120fc47aa410b8072042c6bf418983ea06241d5803924be073c86987111f9a35fc14d91bd041607aa05ec08503ea02f400f803903d102f604281f5007204ec00f808503ea00e405e810b04b902f6031801f010a036c0fa803924be097414d91bd04ee091c0f586bf0e32182c2618bfa810b036c0fa80630db2497c042801f007235fc14d90ad237a005c936828d0b862d52042c039046a007c0428ebf0dba2fd2042c33f017a438c85582bb010a167c24c8133842e10c2042c235010902f601c80bc81b707d400f80db037a04cc0d080391afe0a6c856827704f20c6c5fc4133807204cc6bf40db803e036c0fa803903a607a60f4829b215a09dc13c82bb0c163b142798bfa83d300e412e41d381b607d401c824103ea036c00f8039026609720dec0391e05062601c8f5c8277182c7ab40db83ea1b6492f801f01b600e478181151afd036e0fa80390db2497c00f80db1dfe04546bd40db80c607d401c83ab0db2497c209801f046a036c00b813b0a6e07245a0413b802e08f41f883ab031209cc13b82790576167c48484990da21b3c21887510e6a10d42e4813b0c32185a09dc0391afa04ec5a9418980720a4c14d8b070a1a35dc10380f31afa06f427440db8072354408a8ea4810b00e40f4406383ea00e40c4801f00c6092479b40638072021403180db0c8a35fa031c08500c6068401c8f5d1afe379485682bf17f209e427940858072021406d864504b9021601c826303a6021414d827724da0aec16c83070b5207ac0e386bb043a1b145fd8bf507a22ed20e9c263041d068601c8ec2831306840fa86d924be007c13581d3031109ae00f80390de6074e19f80390976472c2c984ed240e10d410b9223174635440e98237842a0f1c1fc421789c20a6c13d85f4834307d401c801f042e3cdc78181f500c600e40d08d7e80c700e40318d7e842f085c00f81f5007209240fa803904c609040fa803903420972042c0391af636042d7925f1a4a0afc3668085046d068609d81a084c700e4031825d8c16360210bc01f03ea1b6492f8039046a085c77b8d73022b04ec14d87bb215646f407a82f108d2045210bc039030e3a945f38d61042a085a128cec50497181c76042498c163ce2120c60b1e0908de11e864911fa245412e8ffe841f00e4107423585de00b210fc5530c89062679b85550c8a3632031c5970d920a6c25290ad043e018c15881be80c7042c031902f043e0622107c60b1d8907d60fa820f004632a40118474845b09dc13c82bb0eb9087e14d824705661792107c20f03e9085e14d8126841f008c289420d8c1a183c5be41f583ea14f2105c24704ed081e32287691ae635ec6bb85cb1af107d60fa85550c8a081c00f8a3a840f007c18041f581021b5a0eec3cf2389073626a81c3890613c20cac01d15d505f63058f4e808b0f4c11e804482e72244089415d803e0064579412589460492070c0e11c6104d66b98019169503f62a983a2807705f401d40f9879a1f0a047c08f02861554815879505c5023e047824900b63fcc0a1408f811e04d407c8142811f05cc4ed81730dae009c0b98a3b028640ac0b980fd21c642b415d82c904f2023c279801d15bd04d609a817302ba154c3228027147506167c885ef1f0d04d60b989db02e604d436b415d82e61b5a09ac17301fa04d47c78217024e0a6c0138d98826b009c0b980fd038604d40ae81851b22364c6c18d95032a35920c2c17301fa050c81590e3215a0aec1648279011e3f7410b801d16c905760e6815d1b26360c6ca8ba7008f0fac023822082bb0cdc0a1902b21c60a6c85682bb059209e404581f90d9e3f340c2413582e603f40e18143026a286481590e3215a0b2404786050fd23e447c68b6902ba3e1a09acf9b0386050c03481cd002204d487190ad05760b2413c828d030a0ac435d91350d8a08cc0fa4135826a36520e1c54f0c8a009c50c41738386020207cd0e9243e40ac31e83b4811f0a6c0ee80d7037e0acc8de80f902e6023c11b41c383860d2a0f5d0ad0bd244d20e1c28b0c1a070c87190ad057609e430484f3183d070e30480271b5d06561e58642831748d48dc9162830b066410a8c070eb2)))) (q (q (q (ReplayFast.packedGroup 6 0x3c9a094c07b0516002c040833920d2058a040c029010101ee162812905160a0c015805702b201ec6778ec71daa3b4c5ed8dcb1dae0f3c0a285ef00523ae412885fd07c6233a03dc05702520a0c0ac82c500560a2c13c807b00ae0a9c783825100523cb203dc02b00ae01ec0c0898d04a20abc2fe83e3056205141e688ad119e10fc0c282fc80f734446878d1300f62e6a162c18f0c3e0af6015818180521b5a094c02b12f600ac4ed818100560a2c0948605131a3e1c7c6807b1f2104a6005818f0056015c0148021004a0ae40948ca8857335d461c833920d106060c79075005609fc02b81b10b1a0604329829f025215da145c01b03760a2a157cded1bde01ec6f8428b8516063c30f802b00360aba158cf111e262fa478a807b1d510abe59b8b6516b22d8c56f807b16cd0a9e2878f651ec234241538bfc851700ac0f14271804a360a127c5450b16089400581e100f206bc14191e501ae1804165824f063109464c2911d09be0f92117c2db0e7e0b4483c90990cc901fe03f8358841f3e6c107422780360cd2109c33b0e6e089a103c00b0a8e0e4c03486b5015e1af20f1c02922d1078613f9226835b150413f81e3035906f63049096831f00ac0a1416988aa1cbc1ae414ba45648b41ae402b80ae00ac05b82ad023f0b548b584bf22ae174c9158059045d03be2ba910f01dd02de14192a080570cf4015854700261444141827f023e02dc01580130a8e047c0c380290a2209e400184350072015c0a58de31d8234145fb8f351fa2006c012868916a635f433983510f323d320a5c0290072052c3028de4829700ac08f81a70056047c0c380290072015c0a58169031e33ac5cb8cff19f6340403d8d02831f00e4014802b0026151c08f81870a2209e40018435018a3f4434486730c0a3cdc7a787991d8505a601580130296047c0c3839b031e01920a5c02b0026151c08f81870052144413c8003086a00e402b80bb0a76052c7e8801b05161a2415c8b348297006c56d411f805200ac00985470a2209e400184350072015c0de8169023e07846f18f5b1a0a2fdc79a8f4d1fa2128c1e7814a837b00a401580130a8e144413c8003086a00e402b82b11bc63b047ad8d0517ee0afc7ec8021094632547cd8f3482d305a400140b785a600b405b80b906d9069e2c380130a8e144413f8283000604162218104831f004c2a3851104fe0a0c0018443088e180c06f825101ad05a621d8388823f004c2a3851104fe0a0c19e82250b16466402191e50ad618042e880d705960c6205dc547034d00ae015833d0176451c1dd82d3005a13bc000827f016e047a05dc039005200ac19e80bb00161dcc273833d00161dcc01c80210c0e326205dc0290175020e2518082823f02e4103830f01ad02e68cc8043063208140c740b7867a150405b83bb05a600b4399868500020c6405c8042816f16448ac402b805600e4014854a80e3181c5f2402b80721f1c157800b0072015c014802b1e0234145fb80711eb602dc79a863309cd02de01c800b00ae34145fb80711eb6451c0128d7d0522040c05b8f4c8207044c05fc6790f3101c615f81031e6a3e6c273402b80ae00e401482af0562451c08f853b005600e401080710c661ca2038c0390c0a3cda015c1bd087e015c01582bd028a0f34456814900420d24883802504f21264381870704e610cc13886730d1e05a48e38fbb00e202fc4688213083211f215ec03901890ac601481e0816f151405b8510855f00a415882ae85732d3c3398798856300a400d80390cf902ee05d82af803600e45a940bb8072181c05d42ad805208c20f0c03903c10a9e21f88ae854700a48b2429d9eae181c7a9429185320bfa0dec6050379047e951811e851310c42d381f484e34744219425587aa00e412a8527086109562d3917703e9094612a840d0caa179a11acb7b0c162de2025c605009508c601c81fd83c23d6c3058f5883c318143038f5c80f708641e7807a834f024409ec00b03ca16c403c410d878e3eea06cc639062a04f205ec001033d027619c86f10816027202bc727050e09cc18281e100ae45b408687c080af078414885ab0a8a069c01c833d005208d41288021017a07f485086ef01b2199c0848057004a360202bc6071e6a015c7a641e1852200e419e800f03c21dcc10741e1834e0a442d58727050e09cc18281b1001e1504193823105b20cf483481e084630b943b242278052089a111c00f050e45b4111823104e209ee13d90368463003c144823103590436007832f021a40da148c1a702850a2e014877c84f73fe424442638d821c6413141a38b262b1c28181a284db0bdc334811284d7194c0604263879a1094879425d85a61c9a124c225092d091e0108776844f00846464111831a06aa060c6470c7100c6018836f01820bc42a38039044e168c00e8110844f3fac25984490896089c008835a848300442268ac4846f08e46cf40c180620dbc2f0828b018103b68478547002206bc81a8fca8177006c5ab403183c2050c1788543017614fc00880ed00620cdc83441e18042157a076c0bb0286112c217843109f2004407684ab06b502ee0a181e1098e112c218801107ae02ec0a740318062112c01c8011046e11a47f5875f074e0d5a11bc0391fd6149c01842358fc62fea116c029004a3e4a0d0c60f0341083e010820e843b) (ReplayFast.packedGroup 6 0x387c1b78ec48013008c00e8c73165e00243b940f99562037630480408193154c06e80250191037606e80b701fd03762a980c9813a154c30480bf8c0a3a3a059ce7f0c0a39f204fc60519c9027674f860d1d19025625d80390866472c242847b0a42041a049c023003e3512034c21b025101063068e9e803703e404080bf010203e400d80dd00820dbc307860d00d202541ff8267013a08547d985d91f4d01a6306860f06de027411086c10e323e041e6832321e5010604080f90036037404080f9007201a41ff826701920854059809306ea0dec02e8f9b04420104360809f068a08cc1e986290f0503261b78039019101a604080f900d20854059836f0072088434e897481670dbc01c854d0aa21a4c2ec868280d3020401c80f906de118200dc08101f2006c06e806906de0502034c069017d02761b781bc80d30e4c378836f037a085428a86090c1e0dbc0d085d91f61006e04080f900360dbc01c8561013a00e428a8069041208dc0e587830a0901a601c8031001a14541b78339004a01a483481cf028e02cc0908f8b1a1e04947af414780720872059c1cb06de17648ca82bf1f29006e04080f900360dbc01c8b6d0c0e02ca0a0c0390ac1027604e80be824300e45f48515180d02fe1b78039017d037600d836f0072037204ec03906de1bc404e83930ac1027601c836f013a00c42b0409d8072025400d8b59007202541b7802515be2bf45b68125039e027411340f98102009401c80fe81bb083418940bf817e008406e40bf8042181c3078ca6816f0dbc0a14081810200941b780b70c0a00a471940b7804a0dbc0148e34810300a40fe404b809608d203dc1e502ee0e7c0c082b50b0219342bf40579f761a447e84035856e06a2015c587233d00960d8818f00f615142c3802505a61cfc112838f063209dc0a3830b0556081412f4025806a058c012818f00f601440058f9b02e900960c7807b02c601440158025147500d601a826a80a315140f082910a5100d60c7807b00a200d4040818f00f615140b181e100a201e40c68035052200ac0a0405182c6063c03d80510a8a07848a380f901ad01460af805102c602dc090802b00ae063c03d854503c2161c8a380d7059e0a441d6827504e247f413c80bf0c76131427c84fb0c020dcc814837b04223f4c36a80250d8235949198ba682bf015c028802b00f615140b181e1031e02dc313812108ae161c31781b10aae14248a380d7059e0a441d6827504ee11e4203827123fa09e4185830f061a02fc11c879f0f461e943c887a10f3a13441e48324824301ec0c7854502420784015914701ae0a440a0802908ed0506014815e816f063c03d8163028215140f080b701ae0a4402b81b100b205d601080251299050601581630016063c03d854503c202dc06b8291051502fe78a8f911816344c6f8843f115a3d8a028c18f00f615140158057002601441ed863b00fd01460c7807b0ed2004c2a28051017e078428b80f98522009418040bf8376014202cc2d5228e49d402c80f880a3063c03d876900260cdc2a2802b00ae06c405f81410122155c4c2911d07260f1c21a81750922014405280af20d216dc3b8827912fe26344c08fd1028a16cc3444141802602640c791470056089c14880d6817f063c03d802b00ae050405f41598a8a078440241418a8a078409080130b0e451c06b82cf0ca60eb413a827720960c2c0a084c508aa13ec1ae87ef0bcd05068258303097210441ce85e70b5a0d6205fc02b00f6151409081e2813309fc193827280f7063c03d84ed01320d2c05f809982b2015c1a6815902c606941218141001617f404c80570056115c03d81b10c1a18243bc8faf1f463ea421c82390bde3e6c12d896a82b300ac02b8981028200ac04c81a500ae115c0c7807b0b260f0c0d881af0a5e31a48a3818504b608dc0ac897f131a00840a28481115506be0b181a50486078431381410056002c02b809908ae01ec0d8802112fa08e42038f9b04b615646538ca9090218844b641a5810200ac03d81a502c706ec1534099828201ec0c7802b00ae06c42a3907f013202ec1038556813301ec0c781af0132058c0c7807b035e02640158246835f01ec009820e830b00ac2034141835e002c0c2814100f506be0dd818580f602540158185034b002c1094185805601ec04a81e28283008419d87370a2501ee0c7807b0b2a1cfc16980c1030a050492341698b2a0b4c39f80c1030a151c0098169028219720c2c30f00590506169873f09de09fc0c280d6817f00ac4ed407b817e01ec0a08243010104f62a0813c8303082c10b4141837602fa07cd14720ea201c16a814104fe0c3414f40bf80f60a9c12182bc80f700ac128802b035e01ec02b80bf01f206043068609069a38143378fa8830306ec00591b502c503e603d80bf0a8e1de205fc07b0a8e14bc0158057054e03e42038981034a0bf421f8df30302263405f88dc834b25fc3708fb90e0619cc3cc898c81f3002c02b802b0a8e115c0c78807236a069420383e301f20abc0108480855f254c4c682190042328a153c02b0db50a2e0148021004a0ae2135c02b04a30d2c4ed41af8c6a25ea03dc07b035e0a2a0ddc01b037506be00581af20a209d20c5c2cf030b16341354129879e062a03dc07b0c6a04a403d828b0c1a015c0408251069a18247028fa90cde)) (q (ReplayFast.packedGroup 6 0xdc0128031078618fc0158cdd021e01640b184af0c1239ac5e6807d1d1500de018802521c203e2018c4bf036900462a1801105e21b648a3811e80231da42a18337100e41d415482d50b0e058c31d80310022155c07184b9006d004601880110b0e201c83a82d50a860cdc0b1863b0552090402380df006f18e41d680d9062a140c14f80c301ed00c640390750552161c16a87690a860cdc0b1863d006218ec1dc83c3051a004c037814b00b216dc06c825b072a011c0d5817f07c200dc2a6848d03da0ed201bc4af0aae046c03d856d01ae03040588299061a0c5c0438817006e261a018c02500620a32037c07f09c20d7202fc02501b9016e67286050009015e922857a80a70a8c0139114809f007456b4047a09605ea016c60500570274002c05b005a3a6c00280531d21001601c8e7d009e00e473e802b1cde0e0402d80051cc2015c6e280471c2e008c00e84af165e002c5e98f9b0c7e020c9198ea10e0619cc2d5805119c61e6474a405b807239f40158e6f008e385c0168e9b000a3984297853100de15047488381004600742578b2f00162f4c09b821906d60f4c31f8347046640648904057807239f40238e1701722cbc0059155031100ae04e802b01722cba029c565089d00ae04e80391cfa00ac6e28463031100ae015863f030a0272015c09d008e385c3468ce30a8e014c74a8013000a3984288800304f210d40154053808e385c0098547066e00b474d80050b0a4614064844f0132000c8a38104808f01040028e6101ba113c74680391cfa007459780270046352425783510c6639bc065863e808303741478e8c805f0854093402d813a002601c8e7d003a2f4c597844f005a39bc01c8e7d000a39840048e170b7600bc6a486dd052218fc06884bb0b2618cc31c803505d204aa017c039004e39f2016c0391cfa002470b8005030a00b431f8e61004e35245e98215005e3a841a880471d2900be0178fc5214900b62278dc500121b6404e4009801218fc02d8b2f00160104746802d026e12ba027c0271a9100b622780090c7e010474684bb02d239f42dd8077003e352401a9207239613840d1400981da0024737802d079a2f4a016c1691cfa0fac00580091cde113c1d787130e221c2433886ff219a3a440f2807904222f4c03980a5009e014c24a837b22260d0c013845d086a3524216810919b900260ca801d165e0d7c0098547089e16ec0028e610bc2338c0208e8d030e14440f580030c7e09e46e2843500123a54015cbd304320f3c02b4009805602442ab4005801237141dc8ea1032600246e283b91d42063c00280091b8a017c19e801d165e009c6a480cd2142055a004c1691cfa00247468023095e183c2b78ea0801300b40c681691cfa001470b833d0012066c0af402d805a03b6597805b81720272016c09d001a0cdc01c8e7d0ee60622002c00522da0a1c12e8ea1005a03b40c7402d800a2f4c12e8ea122da37140c6863f1cde109c1e687110dfe00b45978223244a1504748402d800a45b46e28bd304ba3a840c6863f1cde109c38886ff20a6093c7488e950ef6064a002c19100b62f4c0168b2f045e002c0028dc50a660664037402d831a18fc0168dc507723a8405c818e805b39bc1e6802d017300e400e8e7c805b39bc7468cdd12c900165e9805b19c608bc0f08dc5028a00b429c8005067a1e6c66e84570f1500b61178dc50016016c0cc8e95049e08941699147005a01e405c41999cde063431f8773095e008c73e80391d1a33744ad405b80b6065673e81698072027202dc01302d2008c1cd805b095d05a60b48189804612ba0b4ce8d0026063402d824902d206220c6ce9f090e063422f8e8c832739f401c818f8c1e3a320c6c4ed0313183c7504185830e113a086c27d021901ee2a3809100f505de006810c82eb086491a411b823639d41f88e7a82370fcc1f68e82821f0cf419b8339021d042e195825881fb0fac89040f183e605d205ec167053642b42ce8276815f14440b380af1fce076489a870b036d02be0b381d902ea0a1c057409780ca144c6534065800e157a021c2cf05921fda01ad20708de117c2c980890072166c11f811b082d001e00380c702ed001e0bb8007058600d40038185007206040ec8175017a492404b91ca800f001c08580270e75001e0c281890e7a14d40ba804301fa0cf4005800703b207a4924806522d6455c25f903b01e2167406c418980721cb400e870c806b497c01a4043830a16540218039031206020c2c0390e5a009c3dd873a830305740ca8c368247451c2d581f3024100d681581670f7642b487185830536048c2ce803482ef12bc044c025011105d60ec8fe4828f00fc06341118a8a059c0a38110820f15142d540fb820e396207ac19308d203a201ac0f501f64584159803482c703247f841618c6606e4063412182ce003c143827a80c706440318633011d03060908b2a80670094019404382c207a400581d900863f9c91081ff0402035c0df830f018105860f4831c82bf008c3aa8c6d170a309c4918c72821f115c23c8cdd062e1ea2057c0af021d051e31e87f681d303a4217411ba39618cc0cf9207090a046c1db8147004631c20a3c11b09761e3c32886390b5a179c1838256828305840634125a1ce44bc3b841218c1a2cc2086c21503321a2c35f84350cee04341ae4107804a) (ReplayFast.packedGroup 6 0x43940fc407f8112024403080a300c200741e980a70112024400680b30daa1b0413190cd01f201fc5af40b3a1ca228a053c055014e00745be40a780c20154006808901223eb4051c0c10c8a0a6c05e8553010a0052048c0550122009c6d940918112018408b800d004e369c01180650c66363436e81031a7a048c665408980c2003400d80890c7e1b7474b8e190432040c0898ce50cd243ec393408980c2006c040c087089d018601480c1095a016419f800d018202040308edd010e3b2c179808901220fac10f8ee280c3016403080878c66008c003406181820184043860500f9018604080590052030485682790116018421081731165022e87182c90522059c06b408181d60202044c00d0182009c6ac4081810e181404040878182009c6ae4081818201f60138d5a80c3039410f8e0a80ab015406085fa80ab015400684e280ab0afc08a88a28043009c2d2400d80420034030801b089e009c2d2829b00a901e6066824c80ef0cac19782d921310156139926d00a901ce3028dc680df03047764061801a0166060861080ab003403c405184c2476c0fa4035806a42b414d8171236249b406b4035859a18b2010c00d046100460608039049603ea006c0350c7a01dc02883b104e60a5402a80210a86016400682f1006a18f403b805104e60a541d881870022073c1b780b300fa022202cc63d00ee014413982950762016402980b280b300d431e807700a209cc14a83b100ab040401c842300b1014601080350846067401c805100aa03d40808059810201ca02ac0590042150c17880350c7a01dc15990390b0e0304030800d0006015411583870b710186010805101660674030406b8072029a030c0f500a50146010854305e200d4028863d00ee0aa413c909905760674060803900d6038404580f500c201bc06f80c480df030401c876d1d81018601c80610eda13cc5fb406189e618143e640598042150c178803500a218f403b82a904f2426415d90390072021c07080cf020e016403081bf011608cc0fd84f30d9e18147e68ae70eb2305202cc0c9010e00842a1876905e200d4028863d00ee061c0ce8011018200e42ab810b00b215a407a80e9019601bc28080a30fde0d62083c039006a021c07080cf06de18f403b82a92072030408381bf006d041e06780c90042150c1788035010e014431e807705520304085808b01bf181400e8b3e819f0324010854305e200e401a808701c20dbc2f680510c7a01dc154827921320aec81c8187018200ac0df808b0466033c00e8b3c819f07ec368875109e6306c7df8c02819300e401a808701c202cc0308600818b030401c80c509e606ca059c36f0191021e00880210a860bc401a8051033a03d406587690b9e17442a98039010e020405940878042067407a87690aa6150c0c38011006a073c17880590146033c043836f0111021e0438cd4819f040403ec36f00f9028e00080a280fb00ac06080270f7204346a040778042150c178803500a2035a037c03907ba07d4207815b00050146194832b20560a4414681d4806b069c010c01100720cf4010810700a200d41b381b5019e12ec25980010b6a438c03b40358042041c01a8051004a0044037802b013e01f41e6863f097606d203ec02b087e0d2430282030e0e01f4598406f804200940158021004a1d2a028c021020e05648158039004a00d401580510512126425d863f0e96052421f808919b500d6084802100de00e406f80350022041c14480cf097612cc0008077881e09a403b4109804201bc084800f036a16d4871410980de033c01040df80de008400580cfa0560442037c021004a00e473380271a86014400e8b26806b00840128587067a46142a984da80430304084802101be008401a80c10072006c0148e1e806b046c01080cf021200e470780e304c601ba010c11b021203041b7811d006a008431f802b0c0a1b747314021807218cc01040358212046c08e836f0056030401c86051cfe398c36e863f01c600d208ec10906de136a08dc11d0236030400d8bbe823f00e4023411d86de046e08487b8821f04b427d840e821340ac1d882ef24da09dc06b82810b6a06d2082c0c1089e006c30840f99f3e13545b840f795ba067c57440ed8e3a3d32071c11d0c7d0086010822d095d037e706801b1c39036600d86dd08fe2f3a066c0390a4e04b2065c26102f1032601c80b28187154c90f90e904a60e6c14b902d111d03060498029012602e41b782308173024c01280cf0ade196a052c17d1ea1024e052809303e20a5c1658276816b2fcc1d48bf4814b0504049405780ae15040ed854f013b17fc09c40578a8217fc02b409381ba2ac401c80b30046066c2574091918e0eba044c0271971015e0eb854f00ad021e1af808081070ca40c5405386be014a03fc59302c10086010809280fb19e43d6407b804a0dbc07240778302005e03b802302ba005c5834079a17a02d42184073839200e4707406f80561814037801d004e2cc40288d4a80df18145ea8e1900460884257856f1cc501660448188808f181473f40318c0a2cc2008c0310ed200442a9902b03d6023c009811080630ee416a80310e4e0b84023803105c20b54393808f01f1011e00d836f045100de3028e62806300c42a2880720ea0aa42fc4031900e41d415485f9228e201c83a82a90542))) (q (q (ReplayFast.packedGroup 6 0x15e401c8010802b001400680568023132c1d24009809a0042002c039000a00ec00d804b001200640098547000a00e400a806503fa022c0578016802b002400a8018801300e40028379003e00ec00d8035001200ec00d8005023d00d60208035038e00ec00c8005001a030401c834103fa40ac0c380d101a601143678747246a0f3c37c404583f207dc15d8233015a14d40e04041801a00e400280ec806b003401c800501da001400c801f007207f40c380350c0a38cc5fb83311e6900d671a8bf906623cda00fc00500723d4c3028f548033018c01d8005001a00e400c8065018e007c77d8efd1dfe3c0c5f382190c161a9c78280771ded007e01c80630076001400c8065018e003400f8bf5016a2fcc5fc823d0c162fec03b803517d9007e01c8063000a006403280c700820a7401c808b003e35ea020c03900c60064063800500ca00ec0068041008a022c00f8d78808b003401c80a4808308f401c804504da3d1c797860b00ee3d2200cc0630076001401c80191dfe3d545fa813b001a00e47a586330c963ccc6f086dd0206074c681808b024500660028039054a019c031803b000a00e40348019008218cc0fe4041800a00e437c4019801a00e413183cd0daa1d3400c8f4902ea3d4200cc6dd001a00e40358e2f0082022c5a780191af101ae32583cd0dba00e410c8113114648d433c82bb1c5a37743cc872719fd01a6006803917e62fec3198bed08fe2f04020808b15b600645d14067800a18bc118406380760014026c0390036012e73d811f001100ee0608039000a152a01ac3cb0b8d00be2d280190095005600980411f36151c0098003088e003403583e502a50016002800d06d9001601a80050c3a182c002c03b002a001401a804d01ca019c006802f1e42009c0518d70805f018c017800d00d2009c6b44069804e2e846b180691acd019e3ba800d053642b413b827905761d74033402f853609dc15d90ad04f200343ae8f21005e2faa026c03b006a0104026806d01163ca2036c0350ee9019e00e8b44809b0104302801d1691010600680c1001607640f9842a8077013401d803500821814738800d0026151c00184470249013601d8041009a015600686051d2d013601d804d0c7e0104302801500760394749806917a9013601d8080809300940154041805600ee00d8004802b001400a8faf0c0e3ecc00d8e9d183a00bc0138dac802b001400686050c16006c7d88041183600bc0138daa800b030401d8049002a01340028eeb0c0a3bb2002c0250182015401b800480ab151c009800d018218440c38511050640ac3fb806d042201543028ee51d9e04a45f04055801a03047738ed102522f8a026c03501823ac40608506809300d401d80c1009201340c880c7001a1814308806f17c63b9c31980691da1013600680c11dd63b947588be100d23b3c0c3861080930124002836f01820152024c0c1009a01240148188809b397c1b7804c8093003406080490052397403480e280932f241b78070807703040b74035807600d417a403b807600d403a801d0046009c032807f00920eac319805d00ce1f2c1d580a315ce182c07b406780ea006c071404980360e04006808500ce18fc02480fc810b0cfc5d2845301f9019e051806715aa022c025407f80362f4457180a3175901de045807680eb03043ef40678536021201dc035001a119201ac33f001a0304003803d00ce01d406380e50076073c01a807f1ed61b7476e407f807a0cfc00680c100fa3b8c17986431d9501f601e800d0dba009c6c3403b801a00e4319803b00fa37fa03ac067007a001c006807500fe37fc045881080ff003403ec60b1bf901d6325803d001a138c00685ea80cf00a401e8007001a019c03a864b1d3101d601e800d069d019e00680c11b9a006c6e1403d800e0f4c01e8061043201f430380670692237c38185f30be219cc362913d00ea0bdc451911905ba08ec160801d0d021bb203ec0610036086401e83d3000e181c03383490e0619cc362913d00ea0bdc451826505ba0be416086eb0dca008c122406784320f4c21e843f026613c43a6874f0cee19a403a88a305ba0be4336815080c3003406086850c2101363038eee807b001c060804d1b9e00f476782c300ab3bcc3058ef0807b01341e98055086a0d2438186d30182001c6e78061067a019c04b803d00f901860608499097a43cc7674055809a001c06085fb01823bcc8b58dce809b0f4c10c804d00ea19dc3a684f0809b013421a83d3000e060c26981cd026613c43a4874d0e9e1d4433b86c10cd244f41a288a304ca0dfc1be82dd05f2009c011802901560d8c1b2867b0cd61ac437186e902d60914218849900aa02342e240558cc616fc27b8730809b0f4c02a400780c201341e9800700ab070c1a4400780c2001c02683d3084601540e1834480ab181400e83d306fe0df402a874f09e1015610c86790cd244f47dd807505ee09940a6844100460594395404d80c2001c00d802d009a01540034077801a025202ac605001a009c6d2404d800e018402a8117001a0304075829b24da09dc0178fa100ee0b6406d838101e6055486285a9126e347402681451162186c464402f853619142a9808b005e0392003c0890daa01fc053800d0046001c13186331eed022603f80a701120244030800d016608540458e488167) (ReplayFast.packedGroup 5 0xc005800d0182002404c80830a51000e00380130a8e1444060800d000e004c2a38001005600e413c800905e2038c00187b9086a016c325803100e63f44344801d0ce639643cc8e788013000422740078002003401c80071cf200745964007800200ac25b80010056000401c8047000200f43a54001800200142a986450c960084000864b046100060038297000a154c322800d019600240a380c704a6000403c80190a16180c2f391d3025e1962000c0050012031c8748007052e000431b83b4800300142c6833d0aa63fc400480c704a6051c322800d001e14fc061878d000219440fa84a903de0f641ad400f800a0cf42a98ff10012031c87481c7028e191400685490512077c2b8849907620fa413c800f0512126409f81970d7e1c641d9801d004e2c22007c0390232065c35f8719076604d2004c00705260a5c00285530c8a002413a8131001e0044032803f21d2010c12a4011801200142a98645076216f2007c0f10242003c0b64009800e0a5c149828301ad001e002855305c50016002800704ee09cc004854f0389002600480c1020a01ec01580370012041403d800d083a0044004810500f618fc00a83eb000e09dc15d81dd17aa0024082807b00590056004810500f613040154011802200cc1564011889e021c0044007802a003400b80c1000e006c00480e506de18543e4803d0835001e00883ab000e0024071802300c900460048029002e00240038011000e005c26d80070c7e002400a80e5001a036200bc009002a0394060801700360dbc30840178012005407280070056001429f82f10182113c0c3864b039e027c256827d003a1814598817717a900560028541002a004c0d685110506035c00380050182005405d80090532014a00ac007004a001400680c109b604f4004800d003a013c01e8b2c802300340608e5d1cae00f45e44007800a03ac008827500a20a5c1498015018e035c95083b1007203bc00f8017000e077c0f380192412103c02e809a800f031c00487c3005e073c00384f4805f14c4002800d00ba0f1401d814e80230a5c068800d018209bc00f801700221b9c308401f8526001400a80c7052e03ac2a7800d007214fc286803480230a4c14b801501ae03bc142826f00120394068800d002e1b9c27a800d000a03ac2ff82890012007c008858107421f0c0a7807c803f077c0174017852600142a7800d013a077c00b4009803e0014004854f05c500ee2ff84cb0b0100d620f809d03ce02c401a80cb111e006402e810e806b003406080d50c961662008c005001a00e42ff80110b01007e01c800905de07f200cc0b10141005e0778005001a)) (q (ReplayFast.packedGroup 2 0x122003c00101fd001600d80050002024c05b80b8800b0d2c00089da80070374558800180c2006c0008003007200ac30281891cfd000e0028003004a0304054800306de0164002c01b0007000400180550055000e0608001095a0004015800301ce00040718001005618145ea891b0e9e1adc37d4003800a) (ReplayFast.packedGroup 1 0x50006001c000808e800f06440038009000207440a14009800e017c0008025017e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27371 : (runProg 6 (evenMask 217) (s27371,get4 s27371 0) p27371).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1.H3 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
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
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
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
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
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
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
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
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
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
  have Z1466 := (m.sepC 28 (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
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
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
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
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
  have Z1637 := (m.upC 31 0 [27, 15] (by decide))
  have Z1639 := (m.upC 31 0 [23, 15] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1646 := (m.upC 31 1 [30, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1650 := (m.upC 31 1 [29, 15] (by decide))
  have Z1653 := (m.upC 31 1 [27, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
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
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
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
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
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
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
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
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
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
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2464 := (m.upC 47 0 [45, 15] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [39, 15] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2480 := (m.upC 47 1 [45, 15] (by decide))
  have Z2483 := (m.upC 47 1 [43, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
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
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2904 := (m.upC 56 0 [58, 60, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2910 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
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
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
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
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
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
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5907 := (m.poolC false [20] [15, 63] 1 0 (by decide))
  have Z5953 := (m.poolC false [3, 5] [15] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [63] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5993 := (m.poolC false [3, 34] [15] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [63] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 53] [15] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6053 := (m.poolC false [5, 20] [15] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6061 := (m.poolC false [5, 33] [15] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6065 := (m.poolC false [5, 34] [15] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6177 := (m.poolC false [9, 17] [15] 0 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6185 := (m.poolC false [9, 20] [15] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6193 := (m.poolC false [9, 33] [15] 0 0 (by decide))
  have Z6197 := (m.poolC false [9, 34] [15] 0 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6205 := (m.poolC false [9, 40] [15] 0 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [15] 1 0 (by decide))
  have Z6221 := (m.poolC false [9, 57] [15] 0 0 (by decide))
  have Z6237 := (m.poolC false [10, 17] [15] 0 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6245 := (m.poolC false [10, 20] [15] 0 0 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6265 := (m.poolC false [10, 40] [15] 0 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6301 := (m.poolC false [12, 20] [15] 0 0 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6349 := (m.poolC false [17, 18] [15] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 33] [15] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6373 := (m.poolC false [17, 40] [15] 0 0 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [15] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [15] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [15] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [15] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6453 := (m.poolC false [20, 33] [15] 0 0 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6461 := (m.poolC false [20, 36] [15] 0 0 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6465 := (m.poolC false [20, 40] [15] 0 0 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 54] [15] 1 0 (by decide))
  have Z6481 := (m.poolC false [20, 57] [15] 0 0 (by decide))
  have Z6482 := (m.poolC false [20, 57] [15] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 58] [15] 1 0 (by decide))
  have Z6490 := (m.poolC false [20, 60] [15] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [15] 1 0 (by decide))
  have Z6557 := (m.poolC false [33, 57] [15] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [15] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6581 := (m.poolC false [34, 53] [15] 0 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6610 := (m.poolC false [36, 53] [15] 1 0 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6615 := (m.poolC false [36, 54] [63] 0 0 (by decide))
  have Z6617 := (m.poolC false [36, 57] [15] 0 0 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6634 := (m.poolC false [40, 53] [15] 1 0 (by decide))
  have Z6641 := (m.poolC false [40, 57] [15] 0 0 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6657 := (m.poolC false [51, 54] [15] 0 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [15] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [15] 1 0 (by decide))
  have Z6702 := (m.poolC false [57, 58] [15] 1 0 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 60] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 20, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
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
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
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
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 60] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 60] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 60] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h3 h5 h9 h50 h57 h70 h73 h88 h89 h104 h122 h123 h126
  have u3 := posOk (f:=f) (i:=3) ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mpr h3)
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u3 (R u1 Z3 1) 3)
  have u17 := (R u3 (R u1 Z10 1) 3)
  have u33 := (R u3 (R u1 Z11 1) 3)
  have u67 := (R u3 Z88 3)
  have u25 := (R u89 Z1254 89)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u51 := (R u57 (R u49 Z2496 49) 57)
  have u53 := (R u57 (R u49 Z2499 49) 57)
  have u121 := (R u57 Z2893 57)
  have u62 := (R u126 Z3158 126)
  have u128 := (R u126 (R u112 (R u96 Z3306 96) 112) 126)
  have u81 := (R u113 (R u89 (R u65 Z876 65) 89) 113)
  have good : Claims4 f s27371 := ⟨⟨⟨⟨⟨⟨(R u65 Z20 65),Z4817,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1076,Z6182,Z1076,Z1076⟩,⟨Z2017,(R Z7012 u70 70),Z2017,Z2017⟩,⟨(R (R (R Z2891 u88 88) u104 104) u128 128),(R Z7483 u122 122),(R (R (R Z2891 u88 88) u104 104) u128 128),(R (R (R Z2891 u88 88) u104 104) u128 128)⟩⟩,⟨⟨Z310,Z5064,Z310,Z310⟩,⟨(R u89 Z1336 89),(R Z6481 u122 122),(R u89 Z1336 89),(R u89 Z1336 89)⟩,⟨(R u48 Z2260 48),(R Z7115 u122 122),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3397,Z7606,Z3397,Z3397⟩⟩,⟨⟨Z579,Z5248,Z579,Z579⟩,⟨(R u32 Z1580 32),Z6766,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2432 112),Z7260,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3633,(R Z7738 u122 122),Z3633,Z3633⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5743,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1821,(R Z6886 u70 70),Z1821,Z1821⟩,⟨Z2679,Z7369,Z2679,Z2679⟩,⟨Z3984,(R Z7817 u123 123),Z3984,Z3984⟩⟩⟩,⟨⟨⟨(R u3 (R u1 Z100 1) 3),Z4907,(R u3 (R u1 Z100 1) 3),(R u3 (R u1 Z100 1) 3)⟩,⟨Z1121,Z6258,Z1121,Z1121⟩,⟨(R u48 Z2050 48),(R (R Z7035 u70 70) u122 122),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z3054,Z7505,Z3054,Z3054⟩⟩,⟨⟨(R Z351 u67 67),Z5093,(R Z351 u67 67),(R Z351 u67 67)⟩,⟨(R u32 Z1419 32),Z6574,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2313,Z7152,Z2313,Z2313⟩,⟨Z3446,(R Z7631 u122 122),Z3446,Z3446⟩⟩,⟨⟨(R (R Z639 u5 5) u9 9),Z5286,(R (R Z639 u5 5) u9 9),(R (R Z639 u5 5) u9 9)⟩,⟨(R u32 Z1634 32),Z6798,(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨(R u112 Z2472 112),Z7295,(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3679,Z7762,Z3679,Z3679⟩⟩,⟨⟨Z923,Z5990,Z923,Z923⟩,⟨Z1864,(R Z6922 u70 70),Z1864,Z1864⟩,⟨(R (R (R Z2759 u50 50) u53 53) u62 62),(R Z7386 u123 123),(R (R (R Z2759 u50 50) u53 53) u62 62),(R (R (R Z2759 u50 50) u53 53) u62 62)⟩,⟨Z4400,Z7836,Z4400,Z4400⟩⟩⟩,⟨⟨⟨Z180,Z4926,Z180,Z180⟩,⟨Z1167,Z6350,Z1167,Z1167⟩,⟨Z2159,Z7067,Z2159,Z2159⟩,⟨(R (R u126 (R Z3206 u122 122) 126) u128 128),(R Z7550 u123 123),(R (R u126 (R Z3206 u122 122) 126) u128 128),(R (R u126 (R Z3206 u122 122) 126) u128 128)⟩⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z5145,(R (R Z484 u2 2) u9 9),(R (R Z484 u2 2) u9 9)⟩,⟨(R Z1489 u25 25),Z6634,(R Z1489 u25 25),(R Z1489 u25 25)⟩,⟨Z2341,Z7180,Z2341,Z2341⟩,⟨Z3496,(R Z7657 u122 122),Z3496,Z3496⟩⟩,⟨⟨(R Z670 u73 73),Z5381,(R Z670 u73 73),(R Z670 u73 73)⟩,⟨Z1723,Z6839,Z1723,Z1723⟩,⟨(R u113 Z2552 113),Z7320,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3794,(R Z7779 u122 122),Z3794,Z3794⟩⟩,⟨⟨(R (R Z985 u67 67) u81 81),(R Z6046 u70 70),(R (R Z985 u67 67) u81 81),(R (R Z985 u67 67) u81 81)⟩,⟨Z1920,(R Z6950 u70 70),Z1920,Z1920⟩,⟨Z2797,Z7416,Z2797,Z2797⟩,Z4746⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4993,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u32 Z1203 32),Z6418,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z2204,Z7091,Z2204,Z2204⟩,⟨(R u48 (R u32 Z3283 32) 48),(R Z7575 u122 122),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z518,Z5198,Z518,Z518⟩,⟨(R u32 Z1533 32),(R Z6726 u70 70),(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u126 (R u112 Z2386 112) 126),Z7223,(R u126 (R u112 Z2386 112) 126),(R u126 (R u112 Z2386 112) 126)⟩,⟨Z3534,(R Z7676 u123 123),Z3534,Z3534⟩⟩,⟨⟨(R Z723 u70 70),Z5552,(R Z723 u70 70),(R Z723 u70 70)⟩,⟨Z1770,Z6862,Z1770,Z1770⟩,⟨Z2648,Z7353,Z2648,Z2648⟩,⟨Z3830,Z7798,Z3830,Z3830⟩⟩,⟨⟨Z1029,Z6106,Z1029,Z1029⟩,⟨(R (R Z1972 u70 70) u104 104),(R (R Z6979 u70 70) u122 122),(R (R Z1972 u70 70) u104 104),(R (R Z1972 u70 70) u104 104)⟩,⟨Z2834,Z7457,Z2834,Z2834⟩,Z4774⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z4839,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1090 u81 81),Z6197,(R Z1090 u81 81),(R Z1090 u81 81)⟩,⟨Z2021,(R Z7017 u70 70),Z2021,Z2021⟩,⟨(R u57 (R u49 Z2901 49) 57),(R Z7488 u123 123),(R u57 (R u49 Z2901 49) 57),(R u57 (R u49 Z2901 49) 57)⟩⟩,⟨⟨Z328,Z5068,Z328,Z328⟩,⟨Z1347,Z6534,Z1347,Z1347⟩,⟨(R u112 Z2274 112),Z7131,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3415,Z7611,Z3415,Z3415⟩⟩,⟨⟨Z593,Z5259,Z593,Z593⟩,⟨(R u96 Z1601 96),Z6771,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2436 112),Z7265,(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3644,Z7742,Z3644,Z3644⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5764,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1832,(R Z6891 u70 70),Z1832,Z1832⟩,⟨(R u113 Z2713 113),Z7373,(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z4148,(R Z7821 u123 123),Z4148,Z4148⟩⟩⟩,⟨⟨⟨(R u3 (R u1 Z104 1) 3),Z4912,(R u3 (R u1 Z104 1) 3),(R u3 (R u1 Z104 1) 3)⟩,⟨Z1139,(R Z6282 u122 122),Z1139,Z1139⟩,⟨(R (R Z2105 u9 9) u33 33),Z7046,(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨(R (R (R Z3101 u122 122) u123 123) u128 128),(R Z7529 u123 123),(R (R (R Z3101 u122 122) u123 123) u128 128),(R (R (R Z3101 u122 122) u123 123) u128 128)⟩⟩,⟨⟨Z377,Z5107,Z377,Z377⟩,⟨(R u96 Z1440 96),(R Z6590 u122 122),(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2327,(R Z7156 u123 123),Z2327,Z2327⟩,⟨Z3452,Z7645,Z3452,Z3452⟩⟩,⟨⟨Z647,Z5303,Z647,Z647⟩,⟨(R u96 Z1643 96),Z6810,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2480 112),Z7302,(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3697,(R Z7767 u122 122),Z3697,Z3697⟩⟩,⟨⟨(R Z931 u81 81),Z5998,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨(R Z1870 u104 104),(R Z6926 u70 70),(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨(R u126 Z2771 126),Z7391,(R u126 Z2771 126),(R u126 Z2771 126)⟩,⟨Z4652,(R (R Z7846 u122 122) u123 123),Z4652,Z4652⟩⟩⟩,⟨⟨⟨Z185,Z4930,Z185,Z185⟩,⟨Z1186,Z6365,Z1186,Z1186⟩,⟨Z2169,Z7073,Z2169,Z2169⟩,⟨Z3222,(R Z7559 u123 123),Z3222,Z3222⟩⟩,⟨⟨Z500,Z5154,Z500,Z500⟩,⟨(R u89 Z1499 89),Z6657,(R u89 Z1499 89),(R u89 Z1499 89)⟩,⟨Z2345,(R Z7185 u122 122),Z2345,Z2345⟩,⟨Z3505,Z7661,Z3505,Z3505⟩⟩,⟨⟨Z678,Z5433,Z678,Z678⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),(R Z6846 u123 123),(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨(R Z2574 u122 122),(R Z7329 u122 122),(R Z2574 u122 122),(R Z2574 u122 122)⟩,⟨Z3811,Z7786,Z3811,Z3811⟩⟩,⟨⟨Z992,(R Z6061 u70 70),Z992,Z992⟩,⟨Z1925,(R Z6959 u70 70),Z1925,Z1925⟩,⟨(R (R Z2813 u51 51) u53 53),Z7425,(R (R Z2813 u51 51) u53 53),(R (R Z2813 u51 51) u53 53)⟩,Z4754⟩⟩,⟨⟨⟨Z262,Z5014,Z262,Z262⟩,⟨(R u32 Z1218 32),Z6434,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2219,Z7097,Z2219,Z2219⟩,⟨Z3328,Z7589,Z3328,Z3328⟩⟩,⟨⟨(R u3 Z530 3),Z5212,(R u3 Z530 3),(R u3 Z530 3)⟩,⟨(R u126 (R u96 Z1549 96) 126),(R Z6730 u70 70),(R u126 (R u96 Z1549 96) 126),(R u126 (R u96 Z1549 96) 126)⟩,⟨(R u126 (R u112 Z2390 112) 126),Z7228,(R u126 (R u112 Z2390 112) 126),(R u126 (R u112 Z2390 112) 126)⟩,⟨Z3589,Z7681,Z3589,Z3589⟩⟩,⟨⟨Z740,Z5565,Z740,Z740⟩,⟨Z1796,(R Z6866 u122 122),Z1796,Z1796⟩,⟨Z2660,Z7357,Z2660,Z2660⟩,⟨Z3854,Z7802,Z3854,Z3854⟩⟩,⟨⟨(R Z1037 u88 88),Z6122,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1977,(R Z6994 u70 70),Z1977,Z1977⟩,⟨Z2838,(R Z7465 u122 122),Z2838,Z2838⟩,Z4778⟩⟩⟩,⟨⟨⟨⟨(R u65 Z70 65),Z4863,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1095,Z6206,Z1095,Z1095⟩,⟨(R Z2025 u104 104),(R Z7021 u70 70),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u57 Z2949 57),Z7493,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z335,Z5077,Z335,Z335⟩,⟨Z1380,Z6546,Z1380,Z1380⟩,⟨(R u112 Z2281 112),Z7140,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3424,(R Z7620 u122 122),Z3424,Z3424⟩⟩,⟨⟨Z614,Z5264,Z614,Z614⟩,⟨(R u96 Z1606 96),Z6775,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2460 48),Z7273,(R u48 Z2460 48),(R u48 Z2460 48)⟩,⟨Z3661,Z7748,Z3661,Z3661⟩⟩,⟨⟨Z883,(R Z5953 u70 70),Z883,Z883⟩,⟨Z1847,(R (R Z6898 u70 70) u122 122),Z1847,Z1847⟩,⟨(R u113 Z2720 113),Z7377,(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z4200,(R Z7827 u122 122),Z4200,Z4200⟩⟩⟩,⟨⟨⟨(R u3 Z150 3),Z4916,(R u3 Z150 3),(R u3 Z150 3)⟩,⟨(R (R Z1147 u70 70) u88 88),Z6302,(R (R Z1147 u70 70) u88 88),(R (R Z1147 u70 70) u88 88)⟩,⟨(R (R Z2134 u73 73) u121 121),Z7055,(R (R Z2134 u73 73) u121 121),(R (R Z2134 u73 73) u121 121)⟩,⟨(R u57 Z3118 57),Z7535,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨(R (R (R Z405 u70 70) u88 88) u104 104),Z5128,(R (R (R Z405 u70 70) u88 88) u104 104),(R (R (R Z405 u70 70) u88 88) u104 104)⟩,⟨(R u96 Z1450 96),Z6606,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2332,(R Z7167 u122 122),Z2332,Z2332⟩,⟨Z3460,(R Z7649 u122 122),Z3460,Z3460⟩⟩,⟨⟨Z654,Z5330,Z654,Z654⟩,⟨(R u96 Z1650 96),(R Z6816 u123 123),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u113 Z2507 113),Z7310,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3755,Z7771,Z3755,Z3755⟩⟩,⟨⟨Z936,Z6014,Z936,Z936⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R Z6930 u70 70) u123 123),(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,⟨Z2776,(R Z7396 u122 122),Z2776,Z2776⟩,⟨Z4736,(R Z7850 u122 122),Z4736,Z4736⟩⟩⟩,⟨⟨⟨(R Z189 u67 67),Z4934,(R Z189 u67 67),(R Z189 u67 67)⟩,⟨Z1190,Z6374,Z1190,Z1190⟩,⟨(R Z2183 u122 122),(R Z7079 u122 122),(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨Z3251,(R (R Z7564 u122 122) u123 123),Z3251,Z3251⟩⟩,⟨⟨Z504,Z5162,Z504,Z504⟩,⟨(R u89 Z1509 89),(R Z6710 u123 123),(R u89 Z1509 89),(R u89 Z1509 89)⟩,⟨(R u48 Z2359 48),Z7196,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3519,(R Z7665 u123 123),Z3519,Z3519⟩⟩,⟨⟨Z694,Z5473,Z694,Z694⟩,⟨Z1756,Z6852,Z1756,Z1756⟩,⟨(R u113 Z2613 113),Z7334,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3820,Z7790,Z3820,Z3820⟩⟩,⟨⟨Z1005,(R Z6070 u70 70),Z1005,Z1005⟩,⟨Z1942,(R Z6967 u70 70),Z1942,Z1942⟩,⟨Z2820,(R Z7432 u123 123),Z2820,Z2820⟩,Z4761⟩⟩,⟨⟨⟨(R (R Z269 u2 2) u5 5),Z5024,(R (R Z269 u2 2) u5 5),(R (R Z269 u2 2) u5 5)⟩,⟨(R u89 (R (R Z1301 u73 73) u81 81) 89),Z6453,(R u89 (R (R Z1301 u73 73) u81 81) 89),(R u89 (R (R Z1301 u73 73) u81 81) 89)⟩,⟨Z2230,Z7102,Z2230,Z2230⟩,⟨Z3372,(R Z7595 u123 123),Z3372,Z3372⟩⟩,⟨⟨Z548,Z5217,Z548,Z548⟩,⟨(R u96 Z1559 96),Z6736,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2405 48),(R Z7235 u122 122),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3614,(R (R Z7685 u122 122) u123 123),Z3614,Z3614⟩⟩,⟨⟨Z761,Z5603,Z761,Z761⟩,⟨Z1812,(R Z6872 u123 123),Z1812,Z1812⟩,⟨Z2667,Z7361,Z2667,Z2667⟩,⟨Z3868,(R Z7806 u123 123),Z3868,Z3868⟩⟩,⟨⟨Z1042,Z6142,Z1042,Z1042⟩,⟨Z1993,(R Z7003 u70 70),Z1993,Z1993⟩,⟨Z2843,Z7470,Z2843,Z2843⟩,Z4789⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z90 1) 3),Z4878,(R u3 (R u1 Z90 1) 3),(R u3 (R u1 Z90 1) 3)⟩,⟨Z1105,Z6238,Z1105,Z1105⟩,⟨(R u48 Z2039 48),(R (R Z7029 u70 70) u123 123),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R u57 Z3000 57),(R Z7499 u123 123),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨Z346,Z5087,Z346,Z346⟩,⟨(R u89 Z1398 89),(R Z6562 u123 123),(R u89 Z1398 89),(R u89 Z1398 89)⟩,⟨Z2295,Z7144,Z2295,Z2295⟩,⟨Z3439,Z7626,Z3439,Z3439⟩⟩,⟨⟨Z621,Z5272,Z621,Z621⟩,⟨(R u32 Z1629 32),Z6784,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2466 48),(R Z7280 u122 122),(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3668,(R Z7752 u123 123),Z3668,Z3668⟩⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z5966,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨Z1854,(R Z6909 u70 70),Z1854,Z1854⟩,⟨Z2731,(R Z7381 u123 123),Z2731,Z2731⟩,⟨Z4228,(R Z7831 u122 122),Z4228,Z4228⟩⟩⟩,⟨⟨⟨Z160,Z4921,Z160,Z160⟩,⟨Z1161,(R Z6338 u122 122),Z1161,Z1161⟩,⟨Z2145,Z7061,Z2145,Z2145⟩,⟨(R Z3157 u121 121),(R Z7544 u123 123),(R Z3157 u121 121),(R Z3157 u121 121)⟩⟩,⟨⟨Z475,Z5140,Z475,Z475⟩,⟨(R u96 Z1457 96),(R Z6617 u122 122),(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2337,Z7175,Z2337,Z2337⟩,⟨Z3489,Z7653,Z3489,Z3489⟩⟩,⟨⟨(R Z665 u73 73),Z5373,(R Z665 u73 73),(R Z665 u73 73)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6823,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2516 113),Z7315,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3761,Z7775,Z3761,Z3761⟩⟩,⟨⟨Z969,(R Z6030 u70 70),Z969,Z969⟩,⟨Z1906,(R (R Z6943 u70 70) u122 122),Z1906,Z1906⟩,⟨Z2783,(R Z7409 u123 123),Z2783,Z2783⟩,Z4742⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4957,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R Z1196 u88 88),(R Z6394 u123 123),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R Z2187 u122 122),Z7086,(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨(R (R Z3260 u123 123) u128 128),Z7569,(R (R Z3260 u123 123) u128 128),(R (R Z3260 u123 123) u128 128)⟩⟩,⟨⟨(R Z509 u73 73),Z5183,(R Z509 u73 73),(R Z509 u73 73)⟩,⟨Z1516,(R Z6719 u70 70),Z1516,Z1516⟩,⟨(R u112 Z2376 112),Z7217,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3528,(R Z7670 u122 122),Z3528,Z3528⟩⟩,⟨⟨(R Z718 u70 70),Z5531,(R Z718 u70 70),(R Z718 u70 70)⟩,⟨Z1761,Z6856,Z1761,Z1761⟩,⟨Z2628,Z7338,Z2628,Z2628⟩,⟨Z3825,(R (R Z7794 u122 122) u123 123),Z3825,Z3825⟩⟩,⟨⟨Z1018,(R (R Z6090 u70 70) u122 122),Z1018,Z1018⟩,⟨Z1955,(R Z6973 u70 70),Z1955,Z1955⟩,⟨Z2830,(R Z7451 u123 123),Z2830,Z2830⟩,Z4768⟩⟩,⟨⟨⟨(R u3 Z305 3),Z5059,(R u3 Z305 3),(R u3 Z305 3)⟩,⟨Z1307,Z6462,Z1307,Z1307⟩,⟨(R Z2239 u123 123),Z7109,(R Z2239 u123 123),(R Z2239 u123 123)⟩,⟨Z3380,Z7600,Z3380,Z3380⟩⟩,⟨⟨(R (R Z562 u67 67) u73 73),Z5230,(R (R Z562 u67 67) u73 73),(R (R Z562 u67 67) u73 73)⟩,⟨(R u32 Z1574 32),(R Z6746 u123 123),(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u112 Z2428 112),Z7252,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3618,Z7734,Z3618,Z3618⟩⟩,⟨⟨Z773,Z5712,Z773,Z773⟩,⟨(R Z1817 u67 67),(R (R Z6881 u122 122) u123 123),(R Z1817 u67 67),(R Z1817 u67 67)⟩,⟨Z2675,Z7365,Z2675,Z2675⟩,⟨Z3884,(R Z7812 u122 122),Z3884,Z3884⟩⟩,⟨⟨(R (R (R Z1067 u5 5) u17 17) u53 53),(R Z6158 u122 122),(R (R (R Z1067 u5 5) u17 17) u53 53),(R (R (R Z1067 u5 5) u17 17) u53 53)⟩,⟨Z2002,(R (R Z7007 u70 70) u123 123),Z2002,Z2002⟩,⟨Z2866,(R Z7477 u123 123),Z2866,Z2866⟩,Z4803⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z4818,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1082,Z6185,Z1082,Z1082⟩,⟨Z2018,(R (R Z7013 u70 70) u122 122),Z2018,Z2018⟩,⟨(R (R (R Z2892 u88 88) u104 104) u128 128),(R Z7484 u123 123),(R (R (R Z2892 u88 88) u104 104) u128 128),(R (R (R Z2892 u88 88) u104 104) u128 128)⟩⟩,⟨⟨(R u3 Z317 3),Z5065,(R u3 Z317 3),(R u3 Z317 3)⟩,⟨(R u89 Z1338 89),(R Z6482 u122 122),(R u89 Z1338 89),(R u89 Z1338 89)⟩,⟨(R u48 Z2261 48),(R Z7116 u123 123),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3399,Z7608,Z3399,Z3399⟩⟩,⟨⟨Z588,Z5249,Z588,Z588⟩,⟨(R u32 Z1582 32),Z6767,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2433 112),Z7261,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3635,(R Z7739 u123 123),Z3635,Z3635⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5744,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1822,(R Z6887 u70 70),Z1822,Z1822⟩,⟨Z2680,Z7370,Z2680,Z2680⟩,⟨Z4052,Z7818,Z4052,Z4052⟩⟩⟩,⟨⟨⟨(R u3 (R u1 Z101 1) 3),Z4908,(R u3 (R u1 Z101 1) 3),(R u3 (R u1 Z101 1) 3)⟩,⟨Z1126,Z6262,Z1126,Z1126⟩,⟨Z2083,(R (R Z7036 u70 70) u123 123),Z2083,Z2083⟩,⟨Z3078,(R Z7509 u122 122),Z3078,Z3078⟩⟩,⟨⟨(R Z352 u67 67),Z5097,(R Z352 u67 67),(R Z352 u67 67)⟩,⟨(R u32 Z1424 32),Z6578,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2315,Z7153,Z2315,Z2315⟩,⟨Z3447,(R Z7632 u123 123),Z3447,Z3447⟩⟩,⟨⟨(R (R Z640 u5 5) u9 9),Z5287,(R (R Z640 u5 5) u9 9),(R (R Z640 u5 5) u9 9)⟩,⟨(R u32 Z1637 32),(R Z6803 u122 122),(R u32 Z1637 32),(R u32 Z1637 32)⟩,⟨(R u112 Z2473 112),Z7297,(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3680,(R Z7763 u122 122),Z3680,Z3680⟩⟩,⟨⟨Z926,Z5993,Z926,Z926⟩,⟨(R Z1865 u104 104),(R Z6923 u70 70),(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨Z2764,Z7388,Z2764,Z2764⟩,⟨Z4412,(R (R Z7840 u122 122) u123 123),Z4412,Z4412⟩⟩⟩,⟨⟨⟨Z181,Z4927,Z181,Z181⟩,⟨Z1172,Z6354,Z1172,Z1172⟩,⟨Z2164,Z7069,Z2164,Z2164⟩,⟨(R (R u126 (R Z3207 u122 122) 126) u128 128),Z7551,(R (R u126 (R Z3207 u122 122) 126) u128 128),(R (R u126 (R Z3207 u122 122) 126) u128 128)⟩⟩,⟨⟨Z497,Z5147,Z497,Z497⟩,⟨Z1490,(R Z6641 u122 122),Z1490,Z1490⟩,⟨Z2342,Z7181,Z2342,Z2342⟩,⟨Z3498,(R Z7658 u123 123),Z3498,Z3498⟩⟩,⟨⟨Z671,Z5422,Z671,Z671⟩,⟨(R (R Z1734 u2 2) u33 33),Z6841,(R (R Z1734 u2 2) u33 33),(R (R Z1734 u2 2) u33 33)⟩,⟨(R u113 Z2554 113),Z7322,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3795,(R Z7780 u123 123),Z3795,Z3795⟩⟩,⟨⟨(R (R Z986 u67 67) u81 81),(R Z6050 u70 70),(R (R Z986 u67 67) u81 81),(R (R Z986 u67 67) u81 81)⟩,⟨Z1922,(R Z6952 u70 70),Z1922,Z1922⟩,⟨Z2807,Z7418,Z2807,Z2807⟩,Z4748⟩⟩,⟨⟨⟨(R u65 Z239 65),Z5002,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u32 Z1206 32),Z6422,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z2205,(R Z7092 u122 122),Z2205,Z2205⟩,⟨(R u48 (R u32 Z3284 32) 48),(R Z7576 u123 123),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z519,Z5203,Z519,Z519⟩,⟨(R u96 Z1546 96),(R Z6727 u70 70),(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u112 Z2387 112),(R Z7224 u122 122),(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3536,Z7678,Z3536,Z3536⟩⟩,⟨⟨Z735,Z5560,Z735,Z735⟩,⟨(R u3 Z1772 3),Z6863,(R u3 Z1772 3),(R u3 Z1772 3)⟩,⟨(R (R Z2649 u50 50) u51 51),Z7354,(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩,⟨Z3831,Z7799,Z3831,Z3831⟩⟩,⟨⟨Z1030,Z6110,Z1030,Z1030⟩,⟨(R (R Z1973 u70 70) u104 104),(R (R Z6980 u70 70) u123 123),(R (R Z1973 u70 70) u104 104),(R (R Z1973 u70 70) u104 104)⟩,⟨Z2835,(R Z7458 u122 122),Z2835,Z2835⟩,Z4775⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z4854,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1091 u81 81),Z6198,(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨Z2022,(R Z7018 u70 70),Z2022,Z2022⟩,⟨(R u57 (R u49 Z2904 49) 57),Z7489,(R u57 (R u49 Z2904 49) 57),(R u57 (R u49 Z2904 49) 57)⟩⟩,⟨⟨Z329,Z5069,Z329,Z329⟩,⟨Z1350,Z6538,Z1350,Z1350⟩,⟨(R u112 Z2275 112),Z7133,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3417,Z7614,Z3417,Z3417⟩⟩,⟨⟨Z600,Z5260,Z600,Z600⟩,⟨(R u96 Z1603 96),Z6772,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2437 112),Z7268,(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3654,Z7744,Z3654,Z3654⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5767,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1834,(R Z6892 u70 70),Z1834,Z1834⟩,⟨(R u113 Z2714 113),(R Z7374 u122 122),(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z4164,Z7822,Z4164,Z4164⟩⟩⟩,⟨⟨⟨Z141,Z4913,Z141,Z141⟩,⟨(R (R Z1142 u70 70) u88 88),(R Z6286 u123 123),(R (R Z1142 u70 70) u88 88),(R (R Z1142 u70 70) u88 88)⟩,⟨Z2110,(R Z7050 u122 122),Z2110,Z2110⟩,⟨(R (R Z3103 u123 123) u128 128),Z7532,(R (R Z3103 u123 123) u128 128),(R (R Z3103 u123 123) u128 128)⟩⟩,⟨⟨Z378,Z5108,Z378,Z378⟩,⟨(R u96 Z1444 96),(R Z6594 u123 123),(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2328,Z7157,Z2328,Z2328⟩,⟨Z3454,Z7646,Z3454,Z3454⟩⟩,⟨⟨Z648,Z5304,Z648,Z648⟩,⟨(R u96 Z1644 96),Z6811,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2483 112),(R Z7304 u122 122),(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3715,(R Z7768 u123 123),Z3715,Z3715⟩⟩,⟨⟨(R Z932 u81 81),Z6002,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨Z1871,(R Z6927 u70 70),Z1871,Z1871⟩,⟨Z2772,(R Z7392 u122 122),Z2772,Z2772⟩,⟨Z4733,(R Z7847 u122 122),Z4733,Z4733⟩⟩⟩,⟨⟨⟨Z186,Z4931,Z186,Z186⟩,⟨Z1187,Z6366,Z1187,Z1187⟩,⟨Z2171,Z7075,Z2171,Z2171⟩,⟨Z3234,(R Z7561 u122 122),Z3234,Z3234⟩⟩,⟨⟨Z501,Z5157,Z501,Z501⟩,⟨(R u89 Z1503 89),Z6658,(R u89 Z1503 89),(R u89 Z1503 89)⟩,⟨(R u48 Z2349 48),(R Z7186 u123 123),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3510,Z7662,Z3510,Z3510⟩⟩,⟨⟨Z679,Z5455,Z679,Z679⟩,⟨Z1749,Z6848,Z1749,Z1749⟩,⟨(R u113 Z2602 113),(R Z7330 u123 123),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3813,Z7787,Z3813,Z3813⟩⟩,⟨⟨Z993,(R Z6062 u70 70),Z993,Z993⟩,⟨Z1930,(R Z6961 u70 70),Z1930,Z1930⟩,⟨Z2817,Z7427,Z2817,Z2817⟩,Z4757⟩⟩,⟨⟨⟨Z263,Z5015,Z263,Z263⟩,⟨(R u32 Z1219 32),(R Z6438 u122 122),(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2224,Z7098,Z2224,Z2224⟩,⟨Z3335,Z7590,Z3335,Z3335⟩⟩,⟨⟨Z531,Z5213,Z531,Z531⟩,⟨(R u96 Z1556 96),Z6732,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2402 48),Z7229,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3594,(R Z7682 u122 122),Z3594,Z3594⟩⟩,⟨⟨Z745,Z5568,Z745,Z745⟩,⟨Z1797,(R Z6867 u123 123),Z1797,Z1797⟩,⟨Z2661,Z7358,Z2661,Z2661⟩,⟨Z3861,Z7803,Z3861,Z3861⟩⟩,⟨⟨(R Z1038 u88 88),Z6130,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1989,(R Z6996 u70 70),Z1989,Z1989⟩,⟨Z2839,(R Z7466 u123 123),Z2839,Z2839⟩,Z4779⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),Z4865,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1098,Z6218,Z1098,Z1098⟩,⟨(R Z2026 u104 104),(R (R Z7024 u70 70) u122 122),(R Z2026 u104 104),(R Z2026 u104 104)⟩,⟨(R u57 Z2956 57),Z7494,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z336,Z5082,Z336,Z336⟩,⟨(R u89 Z1388 89),Z6550,(R u89 Z1388 89),(R u89 Z1388 89)⟩,⟨(R u112 Z2285 112),Z7141,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3433,(R Z7621 u123 123),Z3433,Z3433⟩⟩,⟨⟨Z616,Z5265,Z616,Z616⟩,⟨(R u96 Z1607 96),(R Z6776 u122 122),(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u48 Z2461 48),Z7274,(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3663,Z7749,Z3663,Z3663⟩⟩,⟨⟨Z894,(R Z5954 u70 70),Z894,Z894⟩,⟨Z1848,(R (R Z6899 u70 70) u123 123),Z1848,Z1848⟩,⟨(R u113 Z2724 113),Z7378,(R u113 Z2724 113),(R u113 Z2724 113)⟩,⟨Z4212,(R Z7828 u123 123),Z4212,Z4212⟩⟩⟩,⟨⟨⟨(R u3 Z151 3),Z4917,(R u3 Z151 3),(R u3 Z151 3)⟩,⟨Z1148,Z6314,Z1148,Z1148⟩,⟨(R (R Z2135 u73 73) u121 121),Z7056,(R (R Z2135 u73 73) u121 121),(R (R Z2135 u73 73) u121 121)⟩,⟨Z3121,(R Z7536 u122 122),Z3121,Z3121⟩⟩,⟨⟨Z459,Z5133,Z459,Z459⟩,⟨(R u96 Z1451 96),Z6610,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2333,(R (R Z7170 u122 122) u123 123),Z2333,Z2333⟩,⟨Z3465,(R Z7650 u123 123),Z3465,Z3465⟩⟩,⟨⟨Z658,Z5332,Z658,Z658⟩,⟨(R u96 Z1653 96),Z6817,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u113 Z2509 113),Z7312,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3756,Z7772,Z3756,Z3756⟩⟩,⟨⟨(R u3 Z942 3),(R Z6018 u122 122),(R u3 Z942 3),(R u3 Z942 3)⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),(R Z6931 u70 70),(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,⟨(R u126 Z2777 126),(R Z7397 u123 123),(R u126 Z2777 126),(R u126 Z2777 126)⟩,⟨Z4737,(R Z7851 u123 123),Z4737,Z4737⟩⟩⟩,⟨⟨⟨(R Z190 u67 67),Z4940,(R Z190 u67 67),(R Z190 u67 67)⟩,⟨Z1193,Z6378,Z1193,Z1193⟩,⟨Z2184,(R Z7080 u123 123),Z2184,Z2184⟩,⟨Z3252,(R Z7565 u122 122),Z3252,Z3252⟩⟩,⟨⟨(R Z506 u73 73),Z5167,(R Z506 u73 73),(R Z506 u73 73)⟩,⟨(R u89 Z1510 89),(R Z6715 u70 70),(R u89 Z1510 89),(R u89 Z1510 89)⟩,⟨(R u48 Z2361 48),Z7198,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3521,Z7667,Z3521,Z3521⟩⟩,⟨⟨Z697,Z5474,Z697,Z697⟩,⟨Z1757,(R Z6853 u122 122),Z1757,Z1757⟩,⟨(R u113 Z2614 113),Z7335,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3821,(R Z7791 u122 122),Z3821,Z3821⟩⟩,⟨⟨Z1014,(R Z6074 u70 70),Z1014,Z1014⟩,⟨Z1943,(R (R Z6968 u70 70) u122 122),Z1943,Z1943⟩,⟨Z2821,Z7444,Z2821,Z2821⟩,Z4762⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),Z5030,(R (R Z270 u2 2) u5 5),(R (R Z270 u2 2) u5 5)⟩,⟨(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),Z6454,(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121)⟩,⟨Z2233,(R Z7104 u122 122),Z2233,Z2233⟩,⟨Z3375,Z7596,Z3375,Z3375⟩⟩,⟨⟨Z557,Z5224,Z557,Z557⟩,⟨(R u126 (R u96 Z1560 96) 126),Z6739,(R u126 (R u96 Z1560 96) 126),(R u126 (R u96 Z1560 96) 126)⟩,⟨(R u48 Z2407 48),(R Z7236 u123 123),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3615,(R Z7686 u122 122),Z3615,Z3615⟩⟩,⟨⟨Z768,Z5610,Z768,Z768⟩,⟨(R Z1813 u67 67),(R Z6875 u122 122),(R Z1813 u67 67),(R Z1813 u67 67)⟩,⟨Z2670,Z7362,Z2670,Z2670⟩,⟨Z3875,Z7808,Z3875,Z3875⟩⟩,⟨⟨Z1044,Z6146,Z1044,Z1044⟩,⟨Z1996,(R Z7004 u70 70),Z1996,Z1996⟩,⟨Z2844,(R Z7471 u122 122),Z2844,Z2844⟩,Z4790⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z91 1) 3),Z4904,(R u3 (R u1 Z91 1) 3),(R u3 (R u1 Z91 1) 3)⟩,⟨Z1114,Z6242,Z1114,Z1114⟩,⟨(R u48 Z2045 48),(R (R Z7031 u70 70) u122 122),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R u57 Z3003 57),Z7500,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R Z347 u67 67),Z5088,(R Z347 u67 67),(R Z347 u67 67)⟩,⟨(R u89 Z1400 89),Z6566,(R u89 Z1400 89),(R u89 Z1400 89)⟩,⟨Z2308,(R Z7149 u122 122),Z2308,Z2308⟩,⟨Z3441,(R Z7627 u122 122),Z3441,Z3441⟩⟩,⟨⟨Z622,Z5274,Z622,Z622⟩,⟨(R u32 Z1630 32),(R Z6790 u122 122),(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨(R u48 Z2467 48),(R Z7284 u122 122),(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3670,Z7753,Z3670,Z3670⟩⟩,⟨⟨Z920,Z5974,Z920,Z920⟩,⟨Z1858,(R Z6910 u70 70),Z1858,Z1858⟩,⟨Z2734,Z7383,Z2734,Z2734⟩,⟨Z4236,(R Z7832 u123 123),Z4236,Z4236⟩⟩⟩,⟨⟨⟨Z161,Z4922,Z161,Z161⟩,⟨Z1163,(R Z6342 u123 123),Z1163,Z1163⟩,⟨Z2146,Z7064,Z2146,Z2146⟩,⟨(R u126 Z3192 126),Z7545,(R u126 Z3192 126),(R u126 Z3192 126)⟩⟩,⟨⟨Z478,Z5141,Z478,Z478⟩,⟨Z1466,(R Z6618 u122 122),Z1466,Z1466⟩,⟨Z2338,Z7176,Z2338,Z2338⟩,⟨Z3491,Z7654,Z3491,Z3491⟩⟩,⟨⟨(R Z666 u73 73),Z5374,(R Z666 u73 73),(R Z666 u73 73)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6824,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R (R u113 (R Z2521 u81 81) 113) u121 121),(R Z7317 u122 122),(R (R u113 (R Z2521 u81 81) 113) u121 121),(R (R u113 (R Z2521 u81 81) 113) u121 121)⟩,⟨Z3762,Z7776,Z3762,Z3762⟩⟩,⟨⟨Z971,(R Z6034 u70 70),Z971,Z971⟩,⟨Z1912,(R (R Z6944 u70 70) u123 123),Z1912,Z1912⟩,⟨Z2787,Z7411,Z2787,Z2787⟩,Z4743⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4969,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1197 u88 88),Z6402,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R Z2188 u122 122),Z7087,(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨(R Z3261 u128 128),Z7571,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨(R Z510 u73 73),Z5184,(R Z510 u73 73),(R Z510 u73 73)⟩,⟨(R u32 Z1521 32),(R Z6722 u70 70),(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u126 (R u112 Z2377 112) 126),Z7218,(R u126 (R u112 Z2377 112) 126),(R u126 (R u112 Z2377 112) 126)⟩,⟨Z3530,(R Z7671 u123 123),Z3530,Z3530⟩⟩,⟨⟨(R Z719 u70 70),Z5537,(R Z719 u70 70),(R Z719 u70 70)⟩,⟨Z1762,Z6857,Z1762,Z1762⟩,⟨Z2645,(R Z7340 u122 122),Z2645,Z2645⟩,⟨Z3826,(R Z7795 u122 122),Z3826,Z3826⟩⟩,⟨⟨Z1019,(R (R Z6094 u70 70) u123 123),Z1019,Z1019⟩,⟨Z1956,(R Z6975 u70 70),Z1956,Z1956⟩,⟨Z2831,Z7454,Z2831,Z2831⟩,Z4769⟩⟩,⟨⟨⟨(R u3 Z306 3),Z5061,(R u3 Z306 3),(R u3 Z306 3)⟩,⟨Z1325,Z6465,Z1325,Z1325⟩,⟨(R Z2240 u123 123),Z7111,(R Z2240 u123 123),(R Z2240 u123 123)⟩,⟨Z3392,Z7601,Z3392,Z3392⟩⟩,⟨⟨(R (R Z564 u67 67) u73 73),Z5231,(R (R Z564 u67 67) u73 73),(R (R Z564 u67 67) u73 73)⟩,⟨(R u32 Z1575 32),Z6755,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2429 112),Z7257,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3619,Z7735,Z3619,Z3619⟩⟩,⟨⟨Z774,Z5720,Z774,Z774⟩,⟨Z1818,(R Z6882 u122 122),Z1818,Z1818⟩,⟨Z2676,Z7366,Z2676,Z2676⟩,⟨Z3886,(R Z7813 u123 123),Z3886,Z3886⟩⟩,⟨⟨(R (R (R Z1068 u5 5) u17 17) u53 53),(R Z6162 u123 123),(R (R (R Z1068 u5 5) u17 17) u53 53),(R (R (R Z1068 u5 5) u17 17) u53 53)⟩,⟨Z2014,(R Z7008 u70 70),Z2014,Z2014⟩,⟨Z2867,(R Z7480 u122 122),Z2867,Z2867⟩,Z4804⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z30 65),Z4821,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1083,Z6186,Z1083,Z1083⟩,⟨Z2019,(R (R Z7014 u70 70) u123 123),Z2019,Z2019⟩,⟨(R u57 (R u49 Z2895 49) 57),(R (R Z7486 u122 122) u123 123),(R u57 (R u49 Z2895 49) 57),(R u57 (R u49 Z2895 49) 57)⟩⟩,⟨⟨(R u3 Z318 3),Z5066,(R u3 Z318 3),(R u3 Z318 3)⟩,⟨(R u89 Z1339 89),(R Z6486 u123 123),(R u89 Z1339 89),(R u89 Z1339 89)⟩,⟨(R u112 Z2269 112),Z7128,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3412,(R Z7609 u122 122),Z3412,Z3412⟩⟩,⟨⟨Z590,Z5253,Z590,Z590⟩,⟨(R u96 Z1599 96),Z6769,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2434 112),(R Z7262 u122 122),(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3639,Z7740,Z3639,Z3639⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5746,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1828,(R Z6888 u70 70),Z1828,Z1828⟩,⟨(R u113 Z2708 113),Z7371,(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z4056,Z7819,Z4056,Z4056⟩⟩⟩,⟨⟨⟨(R u3 (R u1 Z102 1) 3),Z4910,(R u3 (R u1 Z102 1) 3),(R u3 (R u1 Z102 1) 3)⟩,⟨Z1128,Z6265,Z1128,Z1128⟩,⟨Z2084,Z7038,Z2084,Z2084⟩,⟨(R (R (R Z3099 u122 122) u123 123) u128 128),(R Z7510 u123 123),(R (R (R Z3099 u122 122) u123 123) u128 128),(R (R (R Z3099 u122 122) u123 123) u128 128)⟩⟩,⟨⟨Z353,Z5104,Z353,Z353⟩,⟨(R u32 Z1430 32),Z6581,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2318,Z7154,Z2318,Z2318⟩,⟨Z3449,Z7643,Z3449,Z3449⟩⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z5293,(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,⟨(R u32 Z1639 32),(R Z6804 u123 123),(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨(R u112 Z2476 112),Z7298,(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3683,(R Z7764 u123 123),Z3683,Z3683⟩⟩,⟨⟨Z927,Z5994,Z927,Z927⟩,⟨(R Z1866 u104 104),(R Z6924 u70 70),(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R u126 Z2768 126),(R Z7389 u122 122),(R u126 Z2768 126),(R u126 Z2768 126)⟩,⟨Z4420,(R Z7841 u122 122),Z4420,Z4420⟩⟩⟩,⟨⟨⟨Z182,Z4928,Z182,Z182⟩,⟨Z1173,Z6361,Z1173,Z1173⟩,⟨Z2166,Z7070,Z2166,Z2166⟩,⟨(R (R u126 Z3208 126) u128 128),(R Z7554 u122 122),(R (R u126 Z3208 126) u128 128),(R (R u126 Z3208 126) u128 128)⟩⟩,⟨⟨Z498,Z5148,Z498,Z498⟩,⟨(R u89 Z1497 89),(R Z6646 u123 123),(R u89 Z1497 89),(R u89 Z1497 89)⟩,⟨Z2343,Z7182,Z2343,Z2343⟩,⟨Z3500,Z7659,Z3500,Z3500⟩⟩,⟨⟨Z676,Z5424,Z676,Z676⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),Z6843,(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨(R u113 Z2555 113),Z7323,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3799,(R Z7784 u122 122),Z3799,Z3799⟩⟩,⟨⟨(R (R Z988 u67 67) u81 81),(R Z6053 u70 70),(R (R Z988 u67 67) u81 81),(R (R Z988 u67 67) u81 81)⟩,⟨Z1923,(R (R Z6956 u70 70) u122 122),Z1923,Z1923⟩,⟨(R (R Z2808 u51 51) u53 53),(R Z7420 u122 122),(R (R Z2808 u51 51) u53 53),(R (R Z2808 u51 51) u53 53)⟩,Z4751⟩⟩,⟨⟨⟨(R Z244 u70 70),Z5007,(R Z244 u70 70),(R Z244 u70 70)⟩,⟨(R u32 Z1209 32),Z6426,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2209,(R Z7093 u123 123),Z2209,Z2209⟩,⟨Z3318,Z7577,Z3318,Z3318⟩⟩,⟨⟨(R u3 Z520 3),Z5208,(R u3 Z520 3),(R u3 Z520 3)⟩,⟨(R u96 Z1547 96),(R (R Z6728 u70 70) u122 122),(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u126 (R u112 Z2388 112) 126),(R Z7225 u123 123),(R u126 (R u112 Z2388 112) 126),(R u126 (R u112 Z2388 112) 126)⟩,⟨Z3540,(R Z7679 u122 122),Z3540,Z3540⟩⟩,⟨⟨Z736,Z5561,Z736,Z736⟩,⟨(R u3 Z1774 3),Z6864,(R u3 Z1774 3),(R u3 Z1774 3)⟩,⟨(R (R Z2651 u50 50) u51 51),Z7355,(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,⟨Z3832,(R Z7800 u122 122),Z3832,Z3832⟩⟩,⟨⟨Z1031,Z6114,Z1031,Z1031⟩,⟨(R (R Z1974 u70 70) u104 104),(R Z6981 u70 70),(R (R Z1974 u70 70) u104 104),(R (R Z1974 u70 70) u104 104)⟩,⟨Z2836,(R Z7459 u123 123),Z2836,Z2836⟩,Z4776⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z4859,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1093 u81 81),Z6202,(R Z1093 u81 81),(R Z1093 u81 81)⟩,⟨Z2023,(R (R Z7019 u70 70) u122 122),Z2023,Z2023⟩,⟨(R u57 (R u49 Z2907 49) 57),Z7491,(R u57 (R u49 Z2907 49) 57),(R u57 (R u49 Z2907 49) 57)⟩⟩,⟨⟨Z330,Z5070,Z330,Z330⟩,⟨(R Z1359 u122 122),Z6541,(R Z1359 u122 122),(R Z1359 u122 122)⟩,⟨(R u112 Z2279 112),Z7138,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3418,(R Z7615 u122 122),Z3418,Z3418⟩⟩,⟨⟨Z605,Z5262,Z605,Z605⟩,⟨(R u96 Z1604 96),Z6773,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2456 48),(R Z7269 u122 122),(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3658,(R Z7745 u122 122),Z3658,Z3658⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),(R Z5879 u70 70),(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1843,(R Z6894 u70 70),Z1843,Z1843⟩,⟨(R u113 Z2718 113),(R Z7375 u123 123),(R u113 Z2718 113),(R u113 Z2718 113)⟩,⟨Z4172,(R Z7824 u122 122),Z4172,Z4172⟩⟩⟩,⟨⟨⟨(R u3 Z146 3),Z4914,(R u3 Z146 3),(R u3 Z146 3)⟩,⟨(R (R Z1144 u70 70) u88 88),Z6298,(R (R Z1144 u70 70) u88 88),(R (R Z1144 u70 70) u88 88)⟩,⟨(R Z2130 u121 121),Z7053,(R Z2130 u121 121),(R Z2130 u121 121)⟩,⟨(R (R Z3104 u122 122) u128 128),Z7533,(R (R Z3104 u122 122) u128 128),(R (R Z3104 u122 122) u128 128)⟩⟩,⟨⟨Z379,Z5110,Z379,Z379⟩,⟨(R u96 Z1445 96),Z6598,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2329,(R Z7160 u122 122),Z2329,Z2329⟩,⟨Z3455,Z7647,Z3455,Z3455⟩⟩,⟨⟨Z652,Z5306,Z652,Z652⟩,⟨(R u96 Z1646 96),Z6813,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R (R u112 (R Z2487 u104 104) 112) u128 128),(R Z7305 u123 123),(R (R u112 (R Z2487 u104 104) 112) u128 128),(R (R u112 (R Z2487 u104 104) 112) u128 128)⟩,⟨Z3739,Z7769,Z3739,Z3739⟩⟩,⟨⟨(R Z933 u81 81),Z6006,(R Z933 u81 81),(R Z933 u81 81)⟩,⟨Z1873,(R Z6928 u70 70),Z1873,Z1873⟩,⟨(R u126 Z2774 126),(R Z7393 u123 123),(R u126 Z2774 126),(R u126 Z2774 126)⟩,⟨Z4734,(R Z7848 u123 123),Z4734,Z4734⟩⟩⟩,⟨⟨⟨Z187,Z4932,Z187,Z187⟩,⟨Z1188,Z6370,Z1188,Z1188⟩,⟨Z2177,Z7076,Z2177,Z2177⟩,⟨Z3235,(R Z7562 u123 123),Z3235,Z3235⟩⟩,⟨⟨Z502,Z5160,Z502,Z502⟩,⟨(R u89 Z1504 89),(R Z6694 u123 123),(R u89 Z1504 89),(R u89 Z1504 89)⟩,⟨(R u48 Z2350 48),Z7187,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3515,Z7663,Z3515,Z3515⟩⟩,⟨⟨Z680,Z5459,Z680,Z680⟩,⟨Z1750,Z6849,Z1750,Z1750⟩,⟨(R u113 Z2604 113),Z7331,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3816,(R Z7788 u122 122),Z3816,Z3816⟩⟩,⟨⟨Z999,(R Z6065 u70 70),Z999,Z999⟩,⟨Z1931,(R Z6964 u70 70),Z1931,Z1931⟩,⟨Z2818,Z7429,Z2818,Z2818⟩,Z4758⟩⟩,⟨⟨⟨Z267,Z5016,Z267,Z267⟩,⟨(R u32 Z1221 32),(R Z6442 u123 123),(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2226,Z7099,Z2226,Z2226⟩,⟨Z3337,Z7592,Z3337,Z3337⟩⟩,⟨⟨(R Z535 u9 9),Z5215,(R Z535 u9 9),(R Z535 u9 9)⟩,⟨(R u96 Z1557 96),Z6733,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u48 Z2403 48),Z7230,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3595,(R Z7683 u123 123),Z3595,Z3595⟩⟩,⟨⟨Z747,Z5569,Z747,Z747⟩,⟨Z1799,Z6868,Z1799,Z1799⟩,⟨Z2664,(R Z7359 u122 122),Z2664,Z2664⟩,⟨Z3863,Z7804,Z3863,Z3863⟩⟩,⟨⟨(R Z1040 u88 88),Z6134,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1990,(R Z7001 u70 70),Z1990,Z1990⟩,⟨Z2840,Z7468,Z2840,Z2840⟩,Z4784⟩⟩⟩,⟨⟨⟨⟨(R Z87 u70 70),Z4868,(R Z87 u70 70),(R Z87 u70 70)⟩,⟨Z1101,(R Z6221 u122 122),Z1101,Z1101⟩,⟨(R Z2027 u104 104),(R (R Z7025 u70 70) u123 123),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨Z2962,Z7496,Z2962,Z2962⟩⟩,⟨⟨Z340,Z5083,Z340,Z340⟩,⟨(R u89 Z1389 89),(R Z6557 u122 122),(R u89 Z1389 89),(R u89 Z1389 89)⟩,⟨(R u112 Z2286 112),(R Z7142 u122 122),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3434,(R Z7624 u122 122),Z3434,Z3434⟩⟩,⟨⟨Z617,Z5267,Z617,Z617⟩,⟨(R u96 Z1608 96),(R Z6777 u123 123),(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u48 Z2462 48),(R Z7275 u122 122),(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3665,Z7750,Z3665,Z3665⟩⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),(R Z5955 u70 70),(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨Z1852,(R Z6901 u70 70),Z1852,Z1852⟩,⟨(R u113 Z2725 113),Z7379,(R u113 Z2725 113),(R u113 Z2725 113)⟩,⟨Z4216,Z7829,Z4216,Z4216⟩⟩⟩,⟨⟨⟨Z158,Z4918,Z158,Z158⟩,⟨Z1159,Z6318,Z1159,Z1159⟩,⟨Z2136,Z7058,Z2136,Z2136⟩,⟨(R u126 Z3141 126),(R Z7537 u123 123),(R u126 Z3141 126),(R u126 Z3141 126)⟩⟩,⟨⟨Z471,Z5138,Z471,Z471⟩,⟨(R u96 Z1452 96),Z6614,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2334,(R Z7171 u122 122),Z2334,Z2334⟩,⟨Z3467,Z7651,Z3467,Z3467⟩⟩,⟨⟨Z660,Z5353,Z660,Z660⟩,⟨(R (R u96 (R Z1658 u88 88) 96) u128 128),Z6820,(R (R u96 (R Z1658 u88 88) 96) u128 128),(R (R u96 (R Z1658 u88 88) 96) u128 128)⟩,⟨(R u113 Z2511 113),Z7313,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3758,(R Z7773 u122 122),Z3758,Z3758⟩⟩,⟨⟨(R (R Z958 u17 17) u51 51),(R Z6022 u123 123),(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨Z1899,(R Z6937 u70 70),Z1899,Z1899⟩,⟨(R u126 Z2778 126),Z7404,(R u126 Z2778 126),(R u126 Z2778 126)⟩,⟨Z4738,(R (R Z7852 u122 122) u123 123),Z4738,Z4738⟩⟩⟩,⟨⟨⟨(R Z191 u67 67),Z4942,(R Z191 u67 67),(R Z191 u67 67)⟩,⟨Z1194,Z6386,Z1194,Z1194⟩,⟨(R Z2185 u122 122),Z7082,(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨Z3257,(R Z7566 u123 123),Z3257,Z3257⟩⟩,⟨⟨(R Z507 u73 73),Z5172,(R Z507 u73 73),(R Z507 u73 73)⟩,⟨(R u89 Z1511 89),(R Z6717 u70 70),(R u89 Z1511 89),(R u89 Z1511 89)⟩,⟨(R u48 Z2363 48),Z7202,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3524,Z7668,Z3524,Z3524⟩⟩,⟨⟨Z704,Z5477,Z704,Z704⟩,⟨Z1759,(R Z6854 u123 123),Z1759,Z1759⟩,⟨(R u113 Z2617 113),Z7336,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3823,(R Z7792 u123 123),Z3823,Z3823⟩⟩,⟨⟨Z1015,(R Z6078 u70 70),Z1015,Z1015⟩,⟨Z1948,(R (R Z6969 u70 70) u123 123),Z1948,Z1948⟩,⟨Z2822,Z7446,Z2822,Z2822⟩,Z4763⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u5 5),Z5057,(R (R Z272 u2 2) u5 5),(R (R Z272 u2 2) u5 5)⟩,⟨(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),Z6458,(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121)⟩,⟨(R Z2236 u123 123),(R Z7105 u123 123),(R Z2236 u123 123),(R Z2236 u123 123)⟩,⟨Z3376,Z7597,Z3376,Z3376⟩⟩,⟨⟨(R (R Z559 u67 67) u73 73),Z5225,(R (R Z559 u67 67) u73 73),(R (R Z559 u67 67) u73 73)⟩,⟨(R u126 (R u96 Z1561 96) 126),Z6741,(R u126 (R u96 Z1561 96) 126),(R u126 (R u96 Z1561 96) 126)⟩,⟨(R u48 Z2411 48),Z7248,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3616,(R Z7687 u123 123),Z3616,Z3616⟩⟩,⟨⟨Z771,Z5658,Z771,Z771⟩,⟨(R Z1814 u67 67),(R Z6876 u123 123),(R Z1814 u67 67),(R Z1814 u67 67)⟩,⟨Z2673,Z7363,Z2673,Z2673⟩,⟨Z3880,(R Z7809 u122 122),Z3880,Z3880⟩⟩,⟨⟨(R (R Z1064 u17 17) u53 53),Z6150,(R (R Z1064 u17 17) u53 53),(R (R Z1064 u17 17) u53 53)⟩,⟨Z1997,(R Z7005 u70 70),Z1997,Z1997⟩,⟨Z2864,(R Z7472 u123 123),Z2864,Z2864⟩,Z4794⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z92 1) 3),Z4905,(R u3 (R u1 Z92 1) 3),(R u3 (R u1 Z92 1) 3)⟩,⟨Z1117,Z6245,Z1117,Z1117⟩,⟨(R u48 Z2047 48),(R (R Z7032 u70 70) u123 123),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z3005,Z7502,Z3005,Z3005⟩⟩,⟨⟨(R Z348 u67 67),Z5091,(R Z348 u67 67),(R Z348 u67 67)⟩,⟨Z1403,Z6569,Z1403,Z1403⟩,⟨Z2310,(R Z7150 u123 123),Z2310,Z2310⟩,⟨Z3443,(R Z7628 u123 123),Z3443,Z3443⟩⟩,⟨⟨Z628,Z5277,Z628,Z628⟩,⟨(R u32 Z1632 32),(R Z6791 u123 123),(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u48 Z2469 48),Z7286,(R u48 Z2469 48),(R u48 Z2469 48)⟩,⟨Z3675,(R Z7756 u122 122),Z3675,Z3675⟩⟩,⟨⟨Z921,Z5978,Z921,Z921⟩,⟨Z1859,(R (R Z6914 u70 70) u122 122),Z1859,Z1859⟩,⟨(R (R (R Z2756 u50 50) u53 53) u62 62),Z7384,(R (R (R Z2756 u50 50) u53 53) u62 62),(R (R (R Z2756 u50 50) u53 53) u62 62)⟩,⟨Z4388,(R Z7834 u122 122),Z4388,Z4388⟩⟩⟩,⟨⟨⟨Z178,Z4923,Z178,Z178⟩,⟨Z1164,Z6346,Z1164,Z1164⟩,⟨Z2153,(R Z7065 u122 122),Z2153,Z2153⟩,⟨(R u126 Z3193 126),Z7547,(R u126 Z3193 126),(R u126 Z3193 126)⟩⟩,⟨⟨(R (R Z480 u2 2) u9 9),Z5143,(R (R Z480 u2 2) u9 9),(R (R Z480 u2 2) u9 9)⟩,⟨Z1480,(R Z6622 u123 123),Z1480,Z1480⟩,⟨Z2339,Z7178,Z2339,Z2339⟩,⟨Z3493,Z7655,Z3493,Z3493⟩⟩,⟨⟨(R Z667 u73 73),Z5377,(R Z667 u73 73),(R Z667 u73 73)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6826 u122 122),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2549 113),(R Z7318 u123 123),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3763,Z7777,Z3763,Z3763⟩⟩,⟨⟨Z980,(R Z6038 u70 70),Z980,Z980⟩,⟨Z1918,(R Z6946 u70 70),Z1918,Z1918⟩,⟨Z2795,Z7413,Z2795,Z2795⟩,Z4744⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4971,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1198 u88 88),Z6410,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2189,Z7088,Z2189,Z2189⟩,⟨(R (R Z3262 u123 123) u128 128),Z7573,(R (R Z3262 u123 123) u128 128),(R (R Z3262 u123 123) u128 128)⟩⟩,⟨⟨Z512,Z5186,Z512,Z512⟩,⟨(R u32 Z1522 32),(R Z6723 u70 70),(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u112 Z2378 112),Z7220,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3531,Z7673,Z3531,Z3531⟩⟩,⟨⟨Z720,Z5543,Z720,Z720⟩,⟨Z1763,(R Z6860 u122 122),Z1763,Z1763⟩,⟨Z2646,(R Z7341 u123 123),Z2646,Z2646⟩,⟨Z3827,(R Z7796 u123 123),Z3827,Z3827⟩⟩,⟨⟨Z1023,(R Z6098 u70 70),Z1023,Z1023⟩,⟨Z1958,(R Z6976 u70 70),Z1958,Z1958⟩,⟨Z2832,Z7455,Z2832,Z2832⟩,Z4770⟩⟩,⟨⟨⟨Z308,Z5062,Z308,Z308⟩,⟨Z1327,Z6466,Z1327,Z1327⟩,⟨(R Z2241 u123 123),Z7113,(R Z2241 u123 123),(R Z2241 u123 123)⟩,⟨Z3394,(R Z7602 u122 122),Z3394,Z3394⟩⟩,⟨⟨Z565,Z5234,Z565,Z565⟩,⟨(R u32 Z1576 32),Z6757,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u112 Z2430 112),Z7258,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3620,Z7736,Z3620,Z3620⟩⟩,⟨⟨Z775,Z5727,Z775,Z775⟩,⟨Z1819,(R Z6883 u123 123),Z1819,Z1819⟩,⟨Z2677,(R Z7367 u122 122),Z2677,Z2677⟩,⟨Z3976,(R (R Z7815 u122 122) u123 123),Z3976,Z3976⟩⟩,⟨⟨Z1070,Z6166,Z1070,Z1070⟩,⟨Z2015,(R Z7009 u70 70),Z2015,Z2015⟩,⟨(R (R Z2887 u104 104) u128 128),(R Z7481 u123 123),(R (R Z2887 u104 104) u128 128),(R (R Z2887 u104 104) u128 128)⟩,Z4805⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u73 73) u81 81),Z4822,(R (R (R (R u65 Z34 65) u67 67) u73 73) u81 81),(R (R (R (R u65 Z34 65) u67 67) u73 73) u81 81)⟩,⟨(R Z1089 u81 81),Z6193,(R Z1089 u81 81),(R Z1089 u81 81)⟩,⟨Z2020,(R Z7016 u70 70),Z2020,Z2020⟩,⟨(R u57 (R u49 Z2898 49) 57),(R Z7487 u122 122),(R u57 (R u49 Z2898 49) 57),(R u57 (R u49 Z2898 49) 57)⟩⟩,⟨⟨Z320,Z5067,Z320,Z320⟩,⟨(R u89 Z1341 89),Z6490,(R u89 Z1341 89),(R u89 Z1341 89)⟩,⟨(R u112 Z2273 112),Z7130,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3413,(R Z7610 u123 123),Z3413,Z3413⟩⟩,⟨⟨Z591,Z5258,Z591,Z591⟩,⟨(R u96 Z1600 96),Z6770,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2435 112),(R Z7263 u123 123),(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3641,Z7741,Z3641,Z3641⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5762,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1830,(R Z6889 u70 70),Z1830,Z1830⟩,⟨(R u113 Z2712 113),Z7372,(R u113 Z2712 113),(R u113 Z2712 113)⟩,⟨Z4124,(R Z7820 u122 122),Z4124,Z4124⟩⟩⟩,⟨⟨⟨(R u3 (R u1 Z103 1) 3),Z4911,(R u3 (R u1 Z103 1) 3),(R u3 (R u1 Z103 1) 3)⟩,⟨Z1130,Z6278,Z1130,Z1130⟩,⟨(R u57 Z2089 57),Z7040,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R (R Z3100 u122 122) u123 123) u128 128),(R Z7528 u122 122),(R (R (R Z3100 u122 122) u123 123) u128 128),(R (R (R Z3100 u122 122) u123 123) u128 128)⟩⟩,⟨⟨Z354,Z5106,Z354,Z354⟩,⟨(R u32 Z1432 32),Z6586,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2326,(R Z7155 u122 122),Z2326,Z2326⟩,⟨Z3451,Z7644,Z3451,Z3451⟩⟩,⟨⟨Z646,Z5298,Z646,Z646⟩,⟨(R u32 Z1642 32),Z6808,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2477 112),Z7300,(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3686,(R (R Z7766 u122 122) u123 123),Z3686,Z3686⟩⟩,⟨⟨(R Z930 u81 81),Z5995,(R Z930 u81 81),(R Z930 u81 81)⟩,⟨(R Z1869 u104 104),(R Z6925 u70 70),(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨(R u126 Z2769 126),(R Z7390 u123 123),(R u126 Z2769 126),(R u126 Z2769 126)⟩,⟨Z4536,(R Z7842 u123 123),Z4536,Z4536⟩⟩⟩,⟨⟨⟨Z184,Z4929,Z184,Z184⟩,⟨Z1185,Z6362,Z1185,Z1185⟩,⟨Z2167,Z7072,Z2167,Z2167⟩,⟨(R (R u126 (R Z3210 u122 122) 126) u128 128),(R Z7558 u122 122),(R (R u126 (R Z3210 u122 122) 126) u128 128),(R (R u126 (R Z3210 u122 122) 126) u128 128)⟩⟩,⟨⟨Z499,Z5152,Z499,Z499⟩,⟨(R u89 Z1498 89),Z6650,(R u89 Z1498 89),(R u89 Z1498 89)⟩,⟨Z2344,Z7184,Z2344,Z2344⟩,⟨Z3501,Z7660,Z3501,Z3501⟩⟩,⟨⟨Z677,Z5426,Z677,Z677⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),(R Z6845 u122 122),(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨(R u113 Z2558 113),Z7325,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3810,(R Z7785 u123 123),Z3810,Z3810⟩⟩,⟨⟨Z989,(R Z6054 u70 70),Z989,Z989⟩,⟨Z1924,(R (R Z6957 u70 70) u123 123),Z1924,Z1924⟩,⟨(R (R Z2810 u51 51) u53 53),(R Z7421 u123 123),(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩,Z4752⟩⟩,⟨⟨⟨Z261,Z5012,Z261,Z261⟩,⟨(R u32 Z1215 32),Z6430,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2217,Z7094,Z2217,Z2217⟩,⟨Z3322,Z7588,Z3322,Z3322⟩⟩,⟨⟨(R u3 Z529 3),Z5211,(R u3 Z529 3),(R u3 Z529 3)⟩,⟨(R u96 Z1548 96),(R (R Z6729 u70 70) u123 123),(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u112 Z2389 112),Z7226,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3542,(R Z7680 u123 123),Z3542,Z3542⟩⟩,⟨⟨Z739,Z5563,Z739,Z739⟩,⟨(R (R Z1786 u33 33) u51 51),Z6865,(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨(R (R Z2652 u50 50) u51 51),Z7356,(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,⟨Z3842,(R Z7801 u123 123),Z3842,Z3842⟩⟩,⟨⟨(R Z1036 u88 88),Z6118,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R (R Z1976 u70 70) u104 104),(R Z6992 u70 70),(R (R Z1976 u70 70) u104 104),(R (R Z1976 u70 70) u104 104)⟩,⟨Z2837,Z7460,Z2837,Z2837⟩,Z4777⟩⟩⟩,⟨⟨⟨⟨(R u65 Z69 65),Z4860,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1094 u81 81),Z6205,(R Z1094 u81 81),(R Z1094 u81 81)⟩,⟨(R Z2024 u104 104),(R (R Z7020 u70 70) u123 123),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u57 (R u49 Z2910 49) 57),Z7492,(R u57 (R u49 Z2910 49) 57),(R u57 (R u49 Z2910 49) 57)⟩⟩,⟨⟨Z334,Z5072,Z334,Z334⟩,⟨Z1360,Z6542,Z1360,Z1360⟩,⟨(R u112 Z2280 112),Z7139,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3420,(R Z7616 u123 123),Z3420,Z3420⟩⟩,⟨⟨Z612,Z5263,Z612,Z612⟩,⟨(R u96 Z1605 96),Z6774,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u48 Z2458 48),Z7272,(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3660,Z7747,Z3660,Z3660⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5907,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1846,(R Z6896 u70 70),Z1846,Z1846⟩,⟨(R u113 Z2719 113),Z7376,(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z4196,(R Z7825 u123 123),Z4196,Z4196⟩⟩⟩,⟨⟨⟨(R u3 Z148 3),Z4915,(R u3 Z148 3),(R u3 Z148 3)⟩,⟨(R (R Z1145 u70 70) u88 88),Z6301,(R (R Z1145 u70 70) u88 88),(R (R Z1145 u70 70) u88 88)⟩,⟨(R (R Z2133 u73 73) u121 121),Z7054,(R (R Z2133 u73 73) u121 121),(R (R Z2133 u73 73) u121 121)⟩,⟨Z3105,Z7534,Z3105,Z3105⟩⟩,⟨⟨(R (R (R Z403 u70 70) u88 88) u104 104),Z5127,(R (R (R Z403 u70 70) u88 88) u104 104),(R (R (R Z403 u70 70) u88 88) u104 104)⟩,⟨(R u96 Z1446 96),Z6602,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2331,(R Z7164 u122 122),Z2331,Z2331⟩,⟨Z3456,Z7648,Z3456,Z3456⟩⟩,⟨⟨Z653,Z5318,Z653,Z653⟩,⟨(R u96 Z1648 96),(R Z6815 u122 122),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u113 Z2506 113),Z7307,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3741,Z7770,Z3741,Z3741⟩⟩,⟨⟨(R Z934 u81 81),Z6010,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R Z6929 u70 70) u122 122),(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,⟨(R u126 Z2775 126),(R (R Z7395 u122 122) u123 123),(R u126 Z2775 126),(R u126 Z2775 126)⟩,⟨Z4735,(R (R Z7849 u122 122) u123 123),Z4735,Z4735⟩⟩⟩,⟨⟨⟨(R Z188 u67 67),Z4933,(R Z188 u67 67),(R Z188 u67 67)⟩,⟨Z1189,Z6373,Z1189,Z1189⟩,⟨Z2180,Z7078,Z2180,Z2180⟩,⟨Z3236,Z7563,Z3236,Z3236⟩⟩,⟨⟨Z503,Z5161,Z503,Z503⟩,⟨(R u89 Z1505 89),(R (R Z6702 u122 122) u123 123),(R u89 Z1505 89),(R u89 Z1505 89)⟩,⟨(R u48 Z2352 48),Z7193,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3517,(R Z7664 u122 122),Z3517,Z3517⟩⟩,⟨⟨Z692,Z5464,Z692,Z692⟩,⟨Z1755,Z6851,Z1755,Z1755⟩,⟨(R u113 Z2605 113),Z7333,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3817,(R Z7789 u123 123),Z3817,Z3817⟩⟩,⟨⟨Z1003,(R Z6066 u70 70),Z1003,Z1003⟩,⟨Z1934,(R Z6966 u70 70),Z1934,Z1934⟩,⟨Z2819,(R Z7431 u122 122),Z2819,Z2819⟩,Z4760⟩⟩,⟨⟨⟨(R (R Z268 u2 2) u5 5),Z5020,(R (R Z268 u2 2) u5 5),(R (R Z268 u2 2) u5 5)⟩,⟨(R u89 Z1281 89),Z6446,(R u89 Z1281 89),(R u89 Z1281 89)⟩,⟨Z2228,Z7100,Z2228,Z2228⟩,⟨Z3339,(R Z7594 u122 122),Z3339,Z3339⟩⟩,⟨⟨Z544,Z5216,Z544,Z544⟩,⟨(R u126 (R u96 Z1558 96) 126),Z6735,(R u126 (R u96 Z1558 96) 126),(R u126 (R u96 Z1558 96) 126)⟩,⟨(R u48 Z2404 48),Z7231,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3613,Z7684,Z3613,Z3613⟩⟩,⟨⟨Z749,Z5577,Z749,Z749⟩,⟨Z1808,(R Z6871 u122 122),Z1808,Z1808⟩,⟨Z2666,(R Z7360 u123 123),Z2666,Z2666⟩,⟨Z3866,(R Z7805 u122 122),Z3866,Z3866⟩⟩,⟨⟨(R Z1041 u88 88),Z6138,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1992,(R Z7002 u70 70),Z1992,Z1992⟩,⟨Z2841,Z7469,Z2841,Z2841⟩,Z4785⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z89 1) 3),Z4877,(R u3 (R u1 Z89 1) 3),(R u3 (R u1 Z89 1) 3)⟩,⟨Z1102,Z6237,Z1102,Z1102⟩,⟨(R Z2028 u104 104),(R (R Z7028 u70 70) u122 122),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R (R Z2972 u50 50) u62 62),(R Z7498 u122 122),(R (R Z2972 u50 50) u62 62),(R (R Z2972 u50 50) u62 62)⟩⟩,⟨⟨Z341,Z5085,Z341,Z341⟩,⟨(R u89 Z1397 89),(R Z6558 u122 122),(R u89 Z1397 89),(R u89 Z1397 89)⟩,⟨(R u112 Z2287 112),(R Z7143 u123 123),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3437,(R Z7625 u123 123),Z3437,Z3437⟩⟩,⟨⟨Z618,Z5269,Z618,Z618⟩,⟨(R u32 Z1627 32),Z6778,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u48 Z2464 48),(R Z7276 u123 123),(R u48 Z2464 48),(R u48 Z2464 48)⟩,⟨Z3666,(R Z7751 u122 122),Z3666,Z3666⟩⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z5958,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨Z1853,(R Z6908 u70 70),Z1853,Z1853⟩,⟨(R u113 Z2726 113),(R Z7380 u122 122),(R u113 Z2726 113),(R u113 Z2726 113)⟩,⟨Z4220,(R (R Z7830 u122 122) u123 123),Z4220,Z4220⟩⟩⟩,⟨⟨⟨Z159,Z4920,Z159,Z159⟩,⟨Z1160,Z6322,Z1160,Z1160⟩,⟨Z2144,Z7059,Z2144,Z2144⟩,⟨Z3151,(R Z7543 u122 122),Z3151,Z3151⟩⟩,⟨⟨Z472,Z5139,Z472,Z472⟩,⟨(R u96 Z1456 96),Z6615,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2335,(R Z7172 u123 123),Z2335,Z2335⟩,⟨Z3488,Z7652,Z3488,Z3488⟩⟩,⟨⟨Z664,Z5368,Z664,Z664⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6822,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2513 113),Z7314,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3760,(R Z7774 u123 123),Z3760,Z3760⟩⟩,⟨⟨Z967,Z6026,Z967,Z967⟩,⟨Z1901,(R Z6939 u70 70),Z1901,Z1901⟩,⟨(R u126 Z2780 126),(R Z7408 u122 122),(R u126 Z2780 126),(R u126 Z2780 126)⟩,Z4741⟩⟩,⟨⟨⟨(R Z192 u67 67),Z4952,(R Z192 u67 67),(R Z192 u67 67)⟩,⟨(R Z1195 u88 88),(R Z6390 u122 122),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R Z2186 u122 122),Z7083,(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨(R (R Z3258 u123 123) u128 128),Z7568,(R (R Z3258 u123 123) u128 128),(R (R Z3258 u123 123) u128 128)⟩⟩,⟨⟨(R Z508 u73 73),Z5178,(R Z508 u73 73),(R Z508 u73 73)⟩,⟨Z1512,(R Z6718 u70 70),Z1512,Z1512⟩,⟨(R u112 Z2375 112),Z7215,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3525,Z7669,Z3525,Z3525⟩⟩,⟨⟨Z707,Z5524,Z707,Z707⟩,⟨Z1760,Z6855,Z1760,Z1760⟩,⟨(R Z2626 u123 123),Z7337,(R Z2626 u123 123),(R Z2626 u123 123)⟩,⟨Z3824,Z7793,Z3824,Z3824⟩⟩,⟨⟨Z1017,(R Z6086 u70 70),Z1017,Z1017⟩,⟨Z1950,(R Z6970 u70 70),Z1950,Z1950⟩,⟨Z2829,(R Z7450 u122 122),Z2829,Z2829⟩,Z4767⟩⟩,⟨⟨⟨Z300,Z5058,Z300,Z300⟩,⟨(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),Z6461,(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121)⟩,⟨(R Z2238 u123 123),Z7108,(R Z2238 u123 123),(R Z2238 u123 123)⟩,⟨Z3378,Z7598,Z3378,Z3378⟩⟩,⟨⟨(R (R Z560 u67 67) u73 73),Z5227,(R (R Z560 u67 67) u73 73),(R (R Z560 u67 67) u73 73)⟩,⟨(R u32 Z1573 32),(R Z6745 u122 122),(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2427,Z7249,Z2427,Z2427⟩,⟨Z3617,Z7733,Z3617,Z3617⟩⟩,⟨⟨Z772,Z5675,Z772,Z772⟩,⟨(R Z1815 u67 67),(R Z6879 u123 123),(R Z1815 u67 67),(R Z1815 u67 67)⟩,⟨Z2674,Z7364,Z2674,Z2674⟩,⟨Z3881,(R Z7810 u123 123),Z3881,Z3881⟩⟩,⟨⟨(R (R (R Z1065 u5 5) u17 17) u53 53),Z6154,(R (R (R Z1065 u5 5) u17 17) u53 53),(R (R (R Z1065 u5 5) u17 17) u53 53)⟩,⟨Z2001,(R (R Z7006 u70 70) u122 122),Z2001,Z2001⟩,⟨Z2865,(R Z7476 u122 122),Z2865,Z2865⟩,Z4799⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z99 1) 3),Z4906,(R u3 (R u1 Z99 1) 3),(R u3 (R u1 Z99 1) 3)⟩,⟨Z1119,Z6246,Z1119,Z1119⟩,⟨(R u48 Z2048 48),(R (R (R Z7034 u70 70) u122 122) u123 123),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z3006,Z7503,Z3006,Z3006⟩⟩,⟨⟨(R Z349 u67 67),Z5092,(R Z349 u67 67),(R Z349 u67 67)⟩,⟨(R Z1411 u123 123),Z6570,(R Z1411 u123 123),(R Z1411 u123 123)⟩,⟨Z2312,Z7151,Z2312,Z2312⟩,⟨Z3445,(R (R Z7630 u122 122) u123 123),Z3445,Z3445⟩⟩,⟨⟨Z634,Z5280,Z634,Z634⟩,⟨(R u32 Z1633 32),Z6793,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u48 Z2471 48),(R (R Z7290 u122 122) u123 123),(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3677,(R Z7760 u122 122),Z3677,Z3677⟩⟩,⟨⟨Z922,Z5982,Z922,Z922⟩,⟨Z1860,(R Z6918 u70 70),Z1860,Z1860⟩,⟨(R (R Z2757 u50 50) u53 53),(R Z7385 u122 122),(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩,⟨Z4396,(R Z7835 u123 123),Z4396,Z4396⟩⟩⟩,⟨⟨⟨Z179,Z4924,Z179,Z179⟩,⟨Z1165,Z6349,Z1165,Z1165⟩,⟨Z2156,(R Z7066 u123 123),Z2156,Z2156⟩,⟨(R (R u126 (R Z3205 u122 122) 126) u128 128),(R Z7549 u122 122),(R (R u126 (R Z3205 u122 122) 126) u128 128),(R (R u126 (R Z3205 u122 122) 126) u128 128)⟩⟩,⟨⟨(R (R Z481 u2 2) u9 9),Z5144,(R (R Z481 u2 2) u9 9),(R (R Z481 u2 2) u9 9)⟩,⟨Z1486,Z6626,Z1486,Z1486⟩,⟨Z2340,Z7179,Z2340,Z2340⟩,⟨Z3495,Z7656,Z3495,Z3495⟩⟩,⟨⟨(R Z669 u73 73),Z5378,(R Z669 u73 73),(R Z669 u73 73)⟩,⟨Z1712,(R Z6827 u123 123),Z1712,Z1712⟩,⟨(R u113 Z2551 113),Z7319,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3764,Z7778,Z3764,Z3764⟩⟩,⟨⟨(R (R Z983 u67 67) u81 81),(R Z6042 u70 70),(R (R Z983 u67 67) u81 81),(R (R Z983 u67 67) u81 81)⟩,⟨Z1919,(R Z6947 u70 70),Z1919,Z1919⟩,⟨Z2796,Z7414,Z2796,Z2796⟩,Z4745⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4992,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R Z1199 u88 88),Z6414,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2203,Z7090,Z2203,Z2203⟩,⟨(R u48 (R u32 Z3274 32) 48),Z7574,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨(R u3 Z517 3),Z5197,(R u3 Z517 3),(R u3 Z517 3)⟩,⟨(R u32 Z1531 32),(R Z6724 u70 70),(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u112 Z2385 112),Z7221,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3533,(R Z7675 u122 122),Z3533,Z3533⟩⟩,⟨⟨(R Z721 u70 70),Z5548,(R Z721 u70 70),(R Z721 u70 70)⟩,⟨Z1765,(R Z6861 u123 123),Z1765,Z1765⟩,⟨Z2647,Z7342,Z2647,Z2647⟩,⟨Z3829,Z7797,Z3829,Z3829⟩⟩,⟨⟨Z1025,Z6102,Z1025,Z1025⟩,⟨Z1967,(R Z6978 u70 70),Z1967,Z1967⟩,⟨Z2833,Z7456,Z2833,Z2833⟩,Z4773⟩⟩,⟨⟨⟨Z309,Z5063,Z309,Z309⟩,⟨(R u89 Z1335 89),Z6478,(R u89 Z1335 89),(R u89 Z1335 89)⟩,⟨(R u48 Z2248 48),Z7114,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3395,(R Z7603 u123 123),Z3395,Z3395⟩⟩,⟨⟨Z567,Z5247,Z567,Z567⟩,⟨(R u32 Z1578 32),Z6765,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2431 112),Z7259,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3632,Z7737,Z3632,Z3632⟩⟩,⟨⟨Z777,Z5733,Z777,Z777⟩,⟨Z1820,(R Z6885 u70 70),Z1820,Z1820⟩,⟨Z2678,(R Z7368 u123 123),Z2678,Z2678⟩,⟨Z3980,(R Z7816 u122 122),Z3980,Z3980⟩⟩,⟨⟨Z1071,Z6177,Z1071,Z1071⟩,⟨Z2016,(R Z7010 u70 70),Z2016,Z2016⟩,⟨(R (R (R Z2890 u88 88) u104 104) u128 128),Z7482,(R (R (R Z2890 u88 88) u104 104) u128 128),(R (R (R Z2890 u88 88) u104 104) u128 128)⟩,Z4816⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27371 ok27371)
