import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1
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
private def s29862 : Store4 := (node (node (node (node (node (node (lf 1106053) (lf 9371873810140984098832) (lf 1106053) (lf 1106053)) (node (lf 24741897609229) (lf 141303619682337) (lf 24741897609229) (lf 24741897609229)) (node (lf 8043708269824413548682) (lf 7305793435686459179020) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 69276749652046)) (node (node (lf 112709673787531) (lf 8043564129339985739806) (lf 112709673787531) (lf 112709673787531)) (node (lf 12483739828) (lf 108862456250388) (lf 12483739828) (lf 12483739828)) (node (lf 14027432081) (lf 107756703137812) (lf 14027432081) (lf 14027432081)) (lf 13872528070710125068344)) (node (node (lf 5704687637) (lf 9371927868729675431980) (lf 5704687637) (lf 5704687637)) (node (lf 4094009373) (lf 1157536168062566468) (lf 4094009373) (lf 4094009373)) (node (lf 16711884953) (lf 909818389160312858) (lf 16711884953) (lf 16711884953)) (lf 3440925)) (node (node (lf 99517413531813) (lf 8855419042361449857082) (lf 99517413531813) (lf 99517413531813)) (node (lf 117111478853765) (lf 9076536749378697986056) (lf 117111478853765) (lf 117111478853765)) (node (lf 1810649) (lf 7305676356389798494246) (lf 1810649) (lf 1810649)) (lf 927848737836482614))) (node (node (node (lf 1171591) (lf 9371765728147973521432) (lf 1171591) (lf 1171591)) (node (lf 846773498580123812) (lf 141296639574028) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 121509793849485) (lf 1071934784021889038) (lf 121509793849485) (lf 121509793849485)) (lf 9372026984762097385646)) (node (node (lf 7527046286980976582794) (lf 8043708244528061857822) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 16443220149) (lf 141298653020186) (lf 16443220149) (lf 16443220149)) (node (lf 46734814781461) (lf 765703198936973332) (lf 46734814781461) (lf 46734814781461)) (lf 2072701)) (node (node (lf 117659959279750) (lf 8855337970971087274030) (lf 117659959279750) (lf 117659959279750)) (node (lf 8523341883) (lf 1157560358258262098) (lf 8523341883) (lf 8523341883)) (node (lf 122060556427466) (lf 1098986069003108378) (lf 122060556427466) (lf 122060556427466)) (lf 3359031)) (node (node (lf 100617059377319) (lf 9298086866831360507980) (lf 100617059377319) (lf 100617059377319)) (node (lf 118211393167559) (lf 7748542312855034740744) (lf 118211393167559) (lf 118211393167559)) (node (lf 128658297356482) (lf 8781559997477323096102) (lf 128658297356482) (lf 128658297356482)) (lf 1144046259834699888))) (node (node (node (lf 110512261111943) (lf 9297933718055750565916) (lf 110512261111943) (lf 110512261111943)) (node (lf 96218744414351) (lf 141296773791758) (lf 96218744414351) (lf 96218744414351)) (node (lf 114912858300615) (lf 7453223274187839537166) (lf 114912858300615) (lf 114912858300615)) (lf 68177774944308)) (node (node (lf 113811198697607) (lf 9371864816135868874792) (lf 113811198697607) (lf 113811198697607)) (node (lf 2023607) (lf 134151224066074) (lf 2023607) (lf 2023607)) (node (lf 1098999269653364932) (lf 909834881834975252) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 1153061708313116862)) (node (node (lf 33537051025429) (lf 8855401021365870575662) (lf 33537051025429) (lf 33537051025429)) (node (lf 516145) (lf 7305550239107557474312) (lf 516145) (lf 516145)) (node (lf 14832853149) (lf 1108019656671526938) (lf 14832853149) (lf 14832853149)) (lf 3408225)) (node (node (lf 92919941079177) (lf 8043744299713359953998) (lf 92919941079177) (lf 92919941079177)) (node (lf 44535120453641) (lf 909804095509004300) (lf 44535120453641) (lf 44535120453641)) (node (lf 15503777959) (lf 8781559999676346351658) (lf 15503777959) (lf 15503777959)) (lf 9371648630159615164432))) (node (node (node (lf 7379454317793767399556) (lf 8043708243428550230044) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 3288703017) (lf 909805198712061966) (lf 3288703017) (lf 3288703017)) (node (lf 5436465229) (lf 7453367389375915655182) (lf 5436465229) (lf 5436465229)) (lf 69277286588502)) (node (node (lf 79724190736521) (lf 9371783753541599313964) (lf 79724190736521) (lf 79724190736521)) (node (lf 16711622837) (lf 1157518573862993958) (lf 16711622837) (lf 16711622837)) (node (lf 9076798002144061571270) (lf 1108000964973576212) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3375377)) (node (node (lf 14966841503) (lf 9372080995515052818484) (lf 14966841503) (lf 14966841503)) (node (lf 2105521) (lf 1107960283042840584) (lf 2105521) (lf 2105521)) (node (lf 17114587355) (lf 7453367401470543560740) (lf 17114587355) (lf 17114587355)) (lf 3506553)) (node (node (lf 3892690987) (lf 9150666042126304673878) (lf 3892690987) (lf 3892690987)) (node (lf 1663051) (lf 6272631652368769122316) (lf 1663051) (lf 1663051)) (lf 16040943787) (lf 7822203192758487072784)))) (node (node (node (node (lf 1597579) (lf 9372026932528314974224) (lf 1597579) (lf 1597579)) (node (lf 3288703013) (lf 141296371138568) (lf 3288703013) (lf 3288703013)) (node (lf 1679437) (lf 7748524300655548481548) (lf 1679437) (lf 1679437)) (lf 140203907735759)) (node (node (lf 95117487743109) (lf 9297978755151535980574) (lf 95117487743109) (lf 95117487743109)) (node (lf 1482805) (lf 141301337702420) (lf 1482805) (lf 1482805)) (node (lf 1728595) (lf 130849265893396) (lf 1728595) (lf 1728595)) (lf 16712114393)) (node (node (lf 46732801187861) (lf 7600869301964008489006) (lf 46732801187861) (lf 46732801187861)) (node (lf 12685107373) (lf 1157560357318737988) (lf 12685107373) (lf 12685107373)) (node (lf 6241869851) (lf 1107976775717404698) (lf 6241869851) (lf 6241869851)) (lf 3408159)) (node (node (lf 99517413499013) (lf 9372026955618059157562) (lf 99517413499013) (lf 99517413499013)) (node (lf 125908377182341) (lf 7231889363602151653384) (lf 125908377182341) (lf 125908377182341)) (node (lf 1777873) (lf 9002776811174164250662) (lf 1777873) (lf 1777873)) (lf 927853686511222860))) (node (node (node (lf 1630343) (lf 9298077831044803428376) (lf 1630343) (lf 1630343)) (node (lf 26941189316623) (lf 1157515273583230988) (lf 26941189316623) (lf 26941189316623)) (node (lf 8117504253868195217548) (lf 747675606019424270) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 7584210993)) (node (node (lf 25840603766799) (lf 9371873817837565493278) (lf 25840603766799) (lf 25840603766799)) (node (lf 1098981675520925860) (lf 141300532297754) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 64327135043605) (lf 945847186716147732) (lf 64327135043605) (lf 64327135043605)) (lf 139104664395965)) (node (node (lf 84628054252200188107194376) (lf 9150503890549486485550) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 8523341871) (lf 630578715964833800) (lf 8523341871) (lf 8523341871)) (node (lf 6241869901) (lf 1071965570347876378) (lf 6241869901) (lf 6241869901)) (lf 3473729)) (node (node (lf 1035923583082487942) (lf 8855401037858544992332) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 127008023109831) (lf 639588114645499916) (lf 127008023109831) (lf 127008023109831)) (node (lf 16443547845) (lf 7305793452179133595690) (lf 16443547845) (lf 16443547845)) (lf 6862873421732043227152))) (node (node (node (lf 92919001325701) (lf 7600842270470639566876) (lf 92919001325701) (lf 92919001325701)) (node (lf 131403384971407) (lf 1157515273717448718) (lf 131403384971407) (lf 131403384971407)) (node (lf 131405532717255) (lf 7231871352502177021966) (lf 131405532717255) (lf 131405532717255)) (lf 136905641205941)) (node (node (lf 7600842263877932630150) (lf 6862972516317008347180) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 8120639543) (lf 1157518573728776228) (lf 8120639543) (lf 8120639543)) (node (lf 65426781003847) (lf 1107993268392067092) (lf 65426781003847) (lf 65426781003847)) (lf 1056889)) (node (node (lf 85837127663781805736280076) (lf 9298140893534214635566) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1564857) (lf 9002650693891923230728) (lf 1564857) (lf 1564857)) (node (lf 16980353229) (lf 7453232293481722200100) (lf 16980353229) (lf 16980353229)) (lf 3514795)) (node (node (lf 97318121808009) (lf 9298140911126400680014) (lf 97318121808009) (lf 97318121808009)) (node (lf 114912455614661) (lf 1107962482066096140) (lf 114912455614661) (lf 114912455614661)) (node (lf 16175112393) (lf 9003083058147849257002) (lf 16175112393) (lf 16175112393)) (lf 6862900443329807499280))) (node (node (node (lf 11476787339) (lf 9298140883638609985564) (lf 11476787339) (lf 11476787339)) (node (lf 7583703057) (lf 1157555955648282638) (lf 7583703057) (lf 7583703057)) (node (lf 5436448841) (lf 7748524301755060109326) (lf 5436448841) (lf 5436448841)) (lf 140204444672215)) (node (node (lf 114910844559497) (lf 9150503889449974857772) (lf 114910844559497) (lf 114910844559497)) (node (lf 1531963) (lf 1157540564095877158) (lf 1531963) (lf 1531963)) (node (lf 5973401625) (lf 747687700647411738) (lf 5973401625) (lf 5973401625)) (lf 3490065)) (node (node (lf 270365) (lf 8855401025763917086774) (lf 270365) (lf 270365)) (node (lf 1630403) (lf 882780298318921736) (lf 1630403) (lf 1630403)) (node (lf 14967038111) (lf 7453376408669798318116) (lf 14967038111) (lf 14967038111)) (lf 927848735286345744)) (node (node (lf 102815948431499) (lf 9298239996915272777818) (lf 102815948431499) (lf 102815948431499)) (node (lf 49483258363979) (lf 9076536751577721241612) (lf 49483258363979) (lf 49483258363979)) (lf 8389533741) (lf 9371765723749927010320)))) (node (node (node (node (lf 13221568645) (lf 8043483061248158040088) (lf 13221568645) (lf 13221568645)) (node (lf 97318390292645) (lf 1157533965012746248) (lf 97318390292645) (lf 97318390292645)) (node (lf 5436448781) (lf 78067070566414) (lf 5436448781) (lf 5436448781)) (lf 140203773452495)) (node (node (lf 112711552868493) (lf 8043618172535514284062) (lf 112711552868493) (lf 112711552868493)) (node (lf 64325524299797) (lf 141303619682324) (lf 64325524299797) (lf 64325524299797)) (node (lf 49483795300435) (lf 765702099425329172) (lf 49483795300435) (lf 49483795300435)) (lf 8523849819)) (node (node (lf 14429659271) (lf 7600896323561772761134) (lf 14429659271) (lf 14429659271)) (node (lf 12685058205) (lf 1157559257941311558) (lf 12685058205) (lf 12685058205)) (node (lf 6107586635) (lf 945849385739436058) (lf 6107586635) (lf 6107586635)) (lf 3457321)) (node (node (lf 1026915284316102788) (lf 8855365006862502707272) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 8412670170696942895236) (lf 8781415865796572561416) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1712289) (lf 7748515307749944885286) (lf 1712289) (lf 1712289)) (lf 954876383787122766))) (node (node (node (lf 40133852274697) (lf 6862900449926877265948) (lf 40133852274697) (lf 40133852274697)) (node (lf 34637770711055) (lf 1157532865769537548) (lf 34637770711055) (lf 34637770711055)) (node (lf 990906280989720716) (lf 909805195020681230) (lf 990906280989720716) (lf 990906280989720716)) (lf 16174948529)) (node (node (lf 42884040736783) (lf 9371927861033094037534) (lf 42884040736783) (lf 42884040736783)) (node (lf 1396149973103861798) (lf 141300800765978) (lf 1396149973103861798) (lf 1396149973103861798)) (node (lf 134704738771155) (lf 882798990016725012) (lf 134704738771155) (lf 134704738771155)) (lf 8523800687)) (node (node (lf 2080612379) (lf 7896134300734210031662) (lf 2080612379) (lf 2080612379)) (node (lf 12819325087) (lf 7305541231908302716936) (lf 12819325087) (lf 12819325087)) (node (lf 8389369941) (lf 1071967769371164698) (lf 8389369941) (lf 8389369941)) (lf 3375433)) (node (node (lf 26940786663461) (lf 9371927886321861476428) (lf 26940786663461) (lf 26940786663461)) (node (lf 7896134315035445444742) (lf 7453124193896525578252) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 2023655) (lf 9002893906963499352106) (lf 2023655) (lf 2023655)) (lf 9371630615761105649680))) (node (node (node (lf 110511187435657) (lf 8043618171436002656284) (lf 110511187435657) (lf 110511187435657)) (node (lf 8781505959783715651750) (lf 1157516373229092878) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 131405532717199) (lf 9002758783581515202574) (lf 131405532717199) (lf 131405532717199)) (lf 1135043461982617780)) (node (node (lf 1187857) (lf 9297942734051098345516) (lf 1187857) (lf 1187857)) (node (lf 8120639529) (lf 1157533966891794468) (lf 8120639529) (lf 8120639529)) (node (lf 135804250415303) (lf 1098987168514752532) (lf 135804250415303) (lf 135804250415303)) (lf 2105593)) (node (node (lf 990895282853224588) (lf 9372062977818008420398) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 1548473) (lf 747672307484491784) (lf 1548473) (lf 1548473)) (node (lf 6376054863) (lf 7231889378995314442276) (lf 6376054863) (lf 6376054863)) (lf 3482023)) (node (node (lf 11342749833) (lf 9372026966613175435342) (lf 11342749833) (lf 11342749833)) (node (lf 14564270279) (lf 882782497342177292) (lf 14564270279) (lf 14564270279)) (node (lf 16711753897) (lf 7748542345840383574084) (lf 16711753897) (lf 16711753897)) (lf 9297870661063897497616))) (node (node (node (lf 24740957921293) (lf 6862963501421172195358) (lf 24740957921293) (lf 24740957921293)) (node (lf 16174686383) (lf 10804740116) (lf 16174686383) (lf 16174686383)) (node (lf 5436416017) (lf 8781559984283183562766) (lf 5436416017) (lf 5436416017)) (lf 135805189939383)) (node (node (lf 7674638256168252833928) (lf 8855364991469339918380) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 3959775259) (lf 1157532867782803498) (lf 3959775259) (lf 3959775259)) (node (lf 14564384981) (lf 909817289648668698) (lf 14564384981) (lf 14564384981)) (lf 3375385)) (node (node (lf 1319069) (lf 9372080996614564446262) (lf 1319069) (lf 1319069)) (node (lf 46734412161093) (lf 1071931485487054856) (lf 46734412161093) (lf 46734412161093)) (node (lf 761937) (lf 9076689887159191650340) (lf 761937) (lf 761937)) (lf 954870333855924252)) (node (node (lf 129205167022219) (lf 9372081016405773746266) (lf 129205167022219) (lf 129205167022219)) (node (lf 129206509478091) (lf 8781397853597086302220) (lf 129206509478091) (lf 129206509478091)) (lf 8322416684) (lf 9371783738148436525072)))) (node (node (node (node (lf 882795696314450053) (lf 8043492068447412797464) (lf 882795696314450053) (lf 882795696314450053)) (node (lf 103915460059277) (lf 1098953084527083528) (lf 103915460059277) (lf 103915460059277)) (node (lf 114912724082885) (lf 882783596853755918) (lf 114912724082885) (lf 114912724082885)) (lf 9372026984762366017742)) (node (node (lf 112711552966797) (lf 9371783745845017919518) (lf 112711552966797) (lf 112711552966797)) (node (lf 93091568025198314593222676) (lf 91270269943834) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 119860996235458) (lf 945846087204503572) (lf 119860996235458) (lf 119860996235458)) (lf 8456732762)) (node (node (lf 100066162573446) (lf 9150422825756193669166) (lf 100066162573446) (lf 100066162573446)) (node (lf 1564735) (lf 1157559258209747018) (lf 1564735) (lf 1564735)) (node (lf 122610245066955) (lf 891820483057057818) (lf 122610245066955) (lf 122610245066955)) (lf 3359023)) (node (node (lf 29689901285415) (lf 7822347340931912024140) (lf 29689901285415) (lf 29689901285415)) (node (lf 47284235075655) (lf 7748515291257270468616) (lf 47284235075655) (lf 47284235075655)) (node (lf 1876163) (lf 7453376409769309945894) (lf 1876163) (lf 1876163)) (lf 1144027568137027662))) (node (node (node (lf 39585103151113) (lf 6862963500321660567580) (lf 39585103151113) (lf 39585103151113)) (node (lf 97318524510351) (lf 1071933684510367756) (lf 97318524510351) (lf 97318524510351)) (node (lf 43435743043599) (lf 1107963581577773070) (lf 43435743043599) (lf 43435743043599)) (lf 68727597867061)) (node (node (lf 113811198713999) (lf 9372080983420424912926) (lf 113811198713999) (lf 113811198713999)) (node (lf 16577405111) (lf 141301337702426) (lf 16577405111) (lf 16577405111)) (node (lf 9003002018649834406084) (lf 1071950177184858132) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 8523735103)) (node (node (lf 50031738724379) (lf 9298086850338686091310) (lf 50031738724379) (lf 50031738724379)) (node (lf 17114325175) (lf 639585915219591176) (lf 17114325175) (lf 17114325175)) (node (lf 8389369885) (lf 1098993765584617498) (lf 8389369885) (lf 8389369885)) (lf 3391821)) (node (node (lf 31338833174537) (lf 9298276018015710412876) (lf 31338833174537) (lf 31338833174537)) (node (lf 1646665) (lf 747674506507747340) (lf 1646665) (lf 1646665)) (node (lf 16040911047) (lf 8781541985277836836906) (lf 16040911047) (lf 16040911047)) (lf 6862891436130552741904))) (node (node (node (lf 7379382255801213173892) (lf 9371783744745506291740) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 8781505959233624260750) (lf 882794047180668942) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 8781587041621250719886) (lf 7748398200965493506062) (lf 8781587041621250719886) (lf 8781587041621250719886)) (lf 69827109511255)) (node (node (lf 82208726765350394861289480) (lf 7527109346167288709164) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 12416639129) (lf 1157555957124677668) (lf 12416639129) (lf 12416639129)) (node (lf 135804116164807) (lf 1098989367538040852) (lf 135804116164807) (lf 135804116164807)) (lf 3482023)) (node (node (lf 86441664369572614550798350) (lf 9371864822732938641460) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 1515697) (lf 909801896485748744) (lf 1515697) (lf 1515697)) (node (lf 6375989279) (lf 8781415881189735350308) (lf 6375989279) (lf 6375989279)) (lf 3408249)) (node (node (lf 32438747504683) (lf 9298239993616737894484) (lf 32438747504683) (lf 32438747504683)) (node (lf 119310502109321) (lf 1071933684510310412) (lf 119310502109321) (lf 119310502109321)) (node (lf 1117019166727536808) (lf 9002956972751445442630) (lf 1117019166727536808) (lf 1117019166727536808)) (lf 8043555114444149587984))) (node (node (node (lf 41783321034765) (lf 9371720695450234617886) (lf 41783321034765) (lf 41783321034765)) (node (lf 11879653521) (lf 93461307203604) (lf 11879653521) (lf 11879653521)) (node (lf 16174948559) (lf 9003083042754686468110) (lf 16174948559) (lf 16174948559)) (lf 1117028512710705334)) (node (node (lf 150638596145172) (lf 8855401020266358947884) (lf 150638596145172) (lf 150638596145172)) (node (lf 4094124061) (lf 1157555957527330858) (lf 4094124061) (lf 4094124061)) (node (lf 14564368585) (lf 1107975676205760538) (lf 14564368585) (lf 14564368585)) (lf 3490073)) (node (node (lf 29140078370853) (lf 9371864826031473524794) (lf 29140078370853) (lf 29140078370853)) (node (lf 5637767237) (lf 6272631650169745866760) (lf 5637767237) (lf 5637767237)) (node (lf 1827033) (lf 9002956954059747770404) (lf 1827033) (lf 1827033)) (lf 954870334661230632)) (node (node (lf 1053944578930204810) (lf 9372081032898448162936) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 129206375243915) (lf 7453250294686092181516) (lf 129206375243915) (lf 129206375243915)) (lf 69826572574799) (lf 7896134284241535614992))))) (node (node (node (node (node (lf 1138821) (lf 9298113855443775946768) (lf 1138821) (lf 1138821)) (node (lf 3020251173) (lf 1157502079175065608) (lf 3020251173) (lf 3020251173)) (node (lf 8634004080183119200394) (lf 7748515293456293724172) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 61580100878382)) (node (node (lf 95118293049483) (lf 8855220868584682405918) (lf 95118293049483) (lf 95118293049483)) (node (lf 1491124) (lf 141300532297748) (lf 1491124) (lf 1491124)) (node (lf 16174948553) (lf 108856348983316) (lf 16174948553) (lf 16174948553)) (lf 16712130805)) (node (node (lf 29139004497941) (lf 9298239971626505338924) (lf 29139004497941) (lf 29139004497941)) (node (lf 8389107757) (lf 1157540566109143108) (lf 8389107757) (lf 8389107757)) (node (lf 9150562459341049888920) (lf 945847186716147738) (lf 9150562459341049888920) (lf 9150562459341049888920)) (lf 3490077)) (node (node (lf 95119098552453) (lf 9150566947541339553850) (lf 95119098552453) (lf 95119098552453)) (node (lf 125908377247941) (lf 6272640657369000624136) (lf 125908377247941) (lf 125908377247941)) (node (lf 1810641) (lf 7453250308979743342630) (lf 1810641) (lf 1810641)) (lf 1144021519950659638))) (node (node (node (lf 11208351879) (lf 7527109335172172431384) (lf 11208351879) (lf 11208351879)) (node (lf 846773498580123788) (lf 88520081489932) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 114912724033677) (lf 1098956382188765198) (lf 114912724033677) (lf 114912724033677)) (lf 9372022478413690945710)) (node (node (lf 7527046286980775231620) (lf 8855364983772758523934) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 16443154597) (lf 107762944606234) (lf 16443154597) (lf 16443154597)) (node (lf 64327135158293) (lf 882796790993436692) (lf 64327135158293) (lf 64327135158293)) (lf 1024117)) (node (node (lf 1253401) (lf 9371846805035894243374) (lf 1253401) (lf 1253401)) (node (lf 4228309039) (lf 1157559260625666158) (lf 4228309039) (lf 4228309039)) (node (lf 120960977617098) (lf 1107993268392067098) (lf 120960977617098) (lf 120960977617098)) (lf 3375425)) (node (node (lf 96218610196615) (lf 9371873843126332932172) (lf 96218610196615) (lf 96218610196615)) (node (lf 127007486189767) (lf 9002956938666584981512) (lf 127007486189767) (lf 127007486189767)) (node (lf 2007269) (lf 8781596026274342125606) (lf 2007269) (lf 2007269)) (lf 1144052856904466556))) (node (node (node (lf 84122371432581) (lf 9371720694350722990108) (lf 84122371432581) (lf 84122371432581)) (node (lf 131403384971431) (lf 88520215707662) (lf 131403384971431) (lf 131403384971431)) (node (lf 131405666967755) (lf 7748371179367729233934) (lf 131405666967755) (lf 131405666967755)) (lf 65978550091828)) (node (node (lf 113811198828687) (lf 9298239969427482083368) (lf 113811198828687) (lf 113811198828687)) (node (lf 16577454263) (lf 141303619682330) (lf 16577454263) (lf 16577454263)) (node (lf 1098999269854716100) (lf 945863679390810132) (lf 1098999269854716100) (lf 1098999269854716100)) (lf 2105473)) (node (node (lf 51129237069845) (lf 9150548926545760272430) (lf 51129237069845) (lf 51129237069845)) (node (lf 499761) (lf 7453124191697502322696) (lf 499761) (lf 499761)) (node (lf 14832804045) (lf 6272640672762163413028) (lf 14832804045) (lf 14832804045)) (lf 3440993)) (node (node (lf 11342766245) (lf 9298122896727891165262) (lf 11342766245) (lf 11342766245)) (node (lf 48933166964745) (lf 945832893064839180) (lf 48933166964745) (lf 48933166964745)) (node (lf 16711999689) (lf 9002920928561263624234) (lf 16711999689) (lf 16711999689)) (lf 6198817656675055681552))) (node (node (node (lf 9597722763) (lf 8043744272225569259548) (lf 9597722763) (lf 9597722763)) (node (lf 3288702993) (lf 1157536164438687758) (lf 3288702993) (lf 3288702993)) (node (lf 5436465225) (lf 7748515294555805351950) (lf 5436465225) (lf 5436465225)) (lf 69277286588470)) (node (node (lf 114908697059465) (lf 7600977387255553949740) (lf 114908697059465) (lf 114908697059465)) (node (lf 12416524441) (lf 1157532867514368038) (lf 12416524441) (lf 12416524441)) (node (lf 1777753) (lf 1099009158747635732) (lf 1777753) (lf 1777753)) (lf 3408145)) (node (node (lf 999903581619609742) (lf 9371846809433940754486) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 2105505) (lf 738665108095582216) (lf 2105505) (lf 2105505)) (node (lf 14967070879) (lf 7748515306650433257508) (lf 14967070879) (lf 14967070879)) (lf 3539321)) (node (node (lf 102816082665643) (lf 9298239994716249522262) (lf 102816082665643) (lf 102816082665643)) (node (lf 50033081294923) (lf 7305649320498383061004) (lf 50033081294923) (lf 50033081294923)) (lf 15772246187) (lf 8043564121643404345360)))) (node (node (node (node (lf 106661890015364) (lf 9372080975723843518480) (lf 106661890015364) (lf 106661890015364)) (node (lf 4094009381) (lf 88519813054472) (lf 4094009381) (lf 4094009381)) (node (lf 5167996997) (lf 7748542315054057996300) (lf 5167996997) (lf 5167996997)) (lf 140203907735727)) (node (node (lf 112709673787525) (lf 9371765731446508404766) (lf 112709673787525) (lf 112709673787525)) (node (lf 64325255864357) (lf 130849265950740) (lf 64325255864357) (lf 64325255864357)) (node (lf 5839167571) (lf 134148203429908) (lf 5839167571) (lf 5839167571)) (lf 16712114361)) (node (node (lf 12282224793) (lf 7600878309163263246382) (lf 12282224793) (lf 12282224793)) (node (lf 12685107357) (lf 1157536168196784198) (lf 12685107357) (lf 12685107357)) (node (lf 52232909905995) (lf 882798990016725018) (lf 52232909905995) (lf 52232909905995)) (lf 3440927)) (node (node (lf 125906229502117) (lf 9372080998813587701818) (lf 125906229502117) (lf 125906229502117)) (node (lf 8412670172896167502018) (lf 7305676339897124077576) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 2105561) (lf 9076563787469136674854) (lf 2105561) (lf 2105561)) (lf 954875284275494988))) (node (node (node (lf 13356032135) (lf 9371864807339775852568) (lf 13356032135) (lf 13356032135)) (node (lf 25841409253391) (lf 1157516373094875148) (lf 25841409253391) (lf 25841409253391)) (node (lf 936861435992506508) (lf 765690004797341710) (lf 936861435992506508) (lf 936861435992506508)) (lf 13577380161132323012656)) (node (node (lf 43432789811215) (lf 8855419026968287068190) (lf 43432789811215) (lf 43432789811215)) (node (lf 1499191) (lf 111055640731674) (lf 1499191) (lf 1499191)) (node (lf 102762974726248130400632852) (lf 1071947978161569812) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 140754468896956)) (node (node (lf 12416393353) (lf 9298077843139431333934) (lf 12416393353) (lf 12416393353)) (node (lf 8523341855) (lf 630578716367486984) (lf 8523341855) (lf 8523341855)) (node (lf 8389369947) (lf 1098987168514752538) (lf 8389369947) (lf 8389369947)) (lf 3506497)) (node (node (lf 1035927981128999046) (lf 9298122895628379537484) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 118211393151111) (lf 6051171644292049518604) (lf 118211393151111) (lf 118211393151111)) (node (lf 16443547813) (lf 7453367404769078444074) (lf 16443547813) (lf 16443547813)) (lf 7526956208386795044880))) (node (node (node (lf 110511187370117) (lf 9371765730346996776988) (lf 110511187370117) (lf 110511187370117)) (node (lf 131403384938639) (lf 747675606019481614) (lf 131403384938639) (lf 131403384938639)) (node (lf 113813078204559) (lf 7305658328797149446158) (lf 113813078204559) (lf 113813078204559)) (lf 136905641074869)) (node (node (lf 7600842271574581174410) (lf 7527055302971760164908) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 3825639465) (lf 882795697723179044) (lf 3825639465) (lf 3825639465)) (node (lf 119311441748167) (lf 909835981346619412) (lf 119311441748167) (lf 119311441748167)) (lf 1056881)) (node (node (lf 85837127663781805736230924) (lf 9371927869829187059758) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1564849) (lf 9076437670186895654920) (lf 1564849) (lf 1564849)) (node (lf 14832738461) (lf 7748380198661611896868) (lf 14832738461) (lf 14832738461)) (lf 3539297)) (node (node (lf 11879653541) (lf 9371927887421373104206) (lf 11879653541) (lf 11879653541)) (node (lf 119310502125765) (lf 738667307118837772) (lf 119310502125765) (lf 119310502125765)) (node (lf 15369576617) (lf 7453376426261984362564) (lf 15369576617) (lf 15369576617)) (lf 8043492064049366286352))) (node (node (node (lf 13624270987) (lf 9371927859933582409756) (lf 13624270987) (lf 13624270987)) (node (lf 11879702701) (lf 1098966829294845966) (lf 11879702701) (lf 11879702701)) (node (lf 7583965261) (lf 8781541969884674048014) (lf 7583965261) (lf 7583965261)) (lf 140204444672183)) (node (node (lf 7674566190327676371080) (lf 9298077842039919706156) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 4094124059) (lf 1157555957258895398) (lf 4094124059) (lf 4094124059)) (node (lf 8120901717) (lf 765702099425329178) (lf 8120901717) (lf 8120901717)) (lf 3522833)) (node (node (lf 270361) (lf 9371909859828724056118) (lf 270361) (lf 270361)) (node (lf 1663171) (lf 891787497707880456) (lf 1663171) (lf 1663171)) (node (lf 17114587343) (lf 7748524313849688014884) (lf 17114587343) (lf 17114587343)) (lf 981891930814890000)) (node (node (lf 129205167038635) (lf 9372026973210245202010) (lf 129205167038635) (lf 129205167038635)) (node (lf 6040420427) (lf 6272640659568023879692) (lf 6040420427) (lf 6040420427)) (lf 7583932461) (lf 7527109330774125920272)))) (node (node (node (node (lf 11074117765) (lf 9297861658262689251352) (lf 11074117765) (lf 11074117765)) (node (lf 97318390292621) (lf 1157536164036034568) (lf 97318390292621) (lf 97318390292621)) (node (lf 6241755205) (lf 738668406630416398) (lf 6241755205) (lf 6241755205)) (lf 140203773452463)) (node (node (lf 95118293049477) (lf 8855274911780210950174) (lf 95118293049477) (lf 95118293049477)) (node (lf 64324987297813) (lf 135250735710228) (lf 64324987297813) (lf 64324987297813)) (node (lf 120410953392339) (lf 882795691481792532) (lf 120410953392339) (lf 120410953392339)) (lf 8523849787)) (node (node (lf 14429905049) (lf 7896044228741662457902) (lf 14429905049) (lf 14429905049)) (node (lf 16980091061) (lf 1157560357452955718) (lf 16980091061) (lf 16980091061)) (node (lf 6107586587) (lf 1071950177184858138) (lf 6107586587) (lf 6107586587)) (lf 3506473)) (node (node (lf 1026919682362613892) (lf 9371873840927309676616) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 8412670172895966150788) (lf 9002776794681489833992) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 9445732885817342951584) (lf 8781532975879558823974) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 963883583041880142))) (node (node (node (lf 40134926016521) (lf 8043492070646436053020) (lf 40134926016521) (lf 40134926016521)) (node (lf 61026049777679) (lf 891801246301208588) (lf 61026049777679) (lf 61026049777679)) (node (lf 1695823) (lf 945833992576516110) (lf 1695823) (lf 1695823)) (lf 1153054011731607728)) (node (node (lf 96216999387271) (lf 9298239963929923944478) (lf 96216999387271) (lf 96216999387271)) (node (lf 1396180759832100919) (lf 115454224113690) (lf 1396180759832100919) (lf 1396180759832100919)) (node (lf 121510330785989) (lf 891806189405683732) (lf 121510330785989) (lf 121510330785989)) (lf 8523800671)) (node (node (lf 32437673631771) (lf 8043708253324154880046) (lf 32437673631771) (lf 32437673631771)) (node (lf 17114325179) (lf 7748263089678137262088) (lf 17114325179) (lf 17114325179)) (node (lf 6241820701) (lf 1098989367538040858) (lf 6241820701) (lf 6241820701)) (lf 3457353)) (node (node (lf 31338833174565) (lf 9150666036628746534988) (lf 31338833174565) (lf 31338833174565)) (node (lf 8486430125394151096454) (lf 9076437672385918910476) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1892551) (lf 9076680883258471776298) (lf 1892551) (lf 1892551)) (lf 5829873768000938803216))) (node (node (node (lf 110512261177481) (lf 8855274910680699322396) (lf 110512261177481) (lf 110512261177481)) (node (lf 8781442908838841073806) (lf 765690004797399054) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 131405532684431) (lf 7231889366900686536718) (lf 131405532684431) (lf 131405532684431)) (lf 1117027413064843444)) (node (node (lf 9346855575561) (lf 9371729710346070769708) (lf 9346855575561) (lf 9346855575561)) (node (lf 8120639513) (lf 1157536165915082788) (lf 8120639513) (lf 8120639513)) (node (lf 14564384967) (lf 1107994367903711252) (lf 14564384967) (lf 14564384967)) (lf 2105585)) (node (node (lf 52228882915343) (lf 9372080992216517935150) (lf 52228882915343) (lf 52228882915343)) (node (lf 1548465) (lf 765686706262409224) (lf 1548465) (lf 1548465)) (node (lf 8523604055) (lf 7305676355290286866468) (lf 8523604055) (lf 8523604055)) (lf 3506545)) (node (node (lf 11879653513) (lf 9298276019115222040654) (lf 11879653513) (lf 11879653513)) (node (lf 13490512009) (lf 891789696731136012) (lf 13490512009) (lf 13490512009)) (node (lf 1117024664420122824) (lf 9002956971651933814852) (lf 1117024664420122824) (lf 1117024664420122824)) (lf 9371657637358869921808))) (node (node (node (lf 42333143965709) (lf 7527046288075924013086) (lf 42333143965709) (lf 42333143965709)) (node (lf 11879686313) (lf 90170758299668) (lf 11879686313) (lf 11879686313)) (node (lf 7583965201) (lf 9002920913168100835342) (lf 7583965201) (lf 7583965201)) (lf 1144050661371723990)) (node (node (lf 221205) (lf 9298086849239174463532) (lf 221205) (lf 221205)) (node (lf 12685107371) (lf 1157533967294447658) (lf 12685107371) (lf 12685107371)) (node (lf 14564384969) (lf 945846087204503578) (lf 14564384969) (lf 14564384969)) (lf 3408153)) (node (node (lf 1319065) (lf 8043699252721969889338) (lf 1319065) (lf 1319065)) (node (lf 46184589230149) (lf 1098953083653931016) (lf 46184589230149) (lf 46184589230149)) (node (lf 729169) (lf 7748542328248197529636) (lf 729169) (lf 729169)) (lf 878304192522305566)) (node (node (lf 837765199746654346) (lf 9298276037806919712880) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 113813212455051) (lf 9076545758776975998988) (lf 113813212455051) (lf 113813212455051)) (lf 7516815404) (lf 8043699229632225706000)))) (node (node (node (node (lf 9597689991) (lf 9297870665461944008728) (lf 9597689991) (lf 9597689991)) (node (lf 97318390243469) (lf 1157559253780561928) (lf 97318390243469) (lf 97318390243469)) (node (lf 114912724082829) (lf 891790796242714638) (lf 114912724082829) (lf 114912724082829)) (lf 9372026984762366017710)) (node (node (lf 6346382602072256233604) (lf 8043699237328807100446) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 12416622757) (lf 141298384551962) (lf 12416622757) (lf 12416622757)) (node (lf 119861130453186) (lf 1071946878649925652) (lf 119861130453186) (lf 119861130453186)) (lf 8456732730)) (node (node (lf 117658348617862) (lf 9297996778346138517550) (lf 117658348617862) (lf 117658348617862)) (node (lf 4228341815) (lf 1157560357721391178) (lf 4228341815) (lf 4228341815)) (node (lf 999920078253867210) (lf 909834881834975258) (lf 999920078253867210) (lf 999920078253867210)) (lf 3391797)) (node (node (lf 3087335463) (lf 8043708269816829296716) (lf 3087335463) (lf 3087335463)) (node (lf 5235081287) (lf 9002893888271801679880) (lf 5235081287) (lf 5235081287)) (node (lf 1925351) (lf 8781541983078813581350) (lf 1925351) (lf 1925351)) (lf 981901280086278228))) (node (node (node (lf 92918464454791) (lf 7527046286976412385308) (lf 92918464454791) (lf 92918464454791)) (node (lf 131403519221931) (lf 1157555955514064908) (lf 131403519221931) (lf 131403519221931)) (node (lf 61028197556239) (lf 6125057700878335901710) (lf 61028197556239) (lf 61028197556239)) (lf 66528305913909)) (node (node (lf 96217938911371) (lf 9371765736944066543656) (lf 96217938911371) (lf 96217938911371)) (node (lf 1564855) (lf 130849265950746) (lf 1564855) (lf 1564855)) (node (lf 990910679573217476) (lf 1098971775351734292) (lf 990910679573217476) (lf 990910679573217476)) (lf 140204310388927)) (node (node (lf 6107160603) (lf 9371873826633658515502) (lf 6107160603) (lf 6107160603)) (node (lf 12819226783) (lf 639585915622244360) (lf 12819226783) (lf 12819226783)) (node (lf 14832853205) (lf 1108000964973576218) (lf 14832853205) (lf 14832853205)) (lf 3391829)) (node (node (lf 89462576903014139050622984) (lf 9372062994310682837068) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 44535120453701) (lf 765688905285664780) (lf 44535120453701) (lf 44535120453701)) (node (lf 16040911015) (lf 9002902914162754109482) (lf 16040911015) (lf 16040911015)) (lf 7526974222785304559632))) (node (node (node (lf 7379454313395251101828) (lf 8043699236229295472668) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 3288719405) (lf 1157532865903755278) (lf 3288719405) (lf 3288719405)) (node (lf 8781650092566125297806) (lf 8781415869095107444750) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 69827109511223)) (node (node (lf 82209907429036952849072140) (lf 7600896322462261133356) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 16711622839) (lf 1157559255659610148) (lf 16711622839) (lf 16711622839)) (node (lf 14430134471) (lf 1107996566926999572) (lf 14430134471) (lf 14430134471)) (lf 3514795)) (node (node (lf 10551960982613844549646) (lf 9298140896832749518900) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 1515681) (lf 945830694041583624) (lf 1515681) (lf 1515681)) (node (lf 8523603999) (lf 9002776810074652622884) (lf 8523603999) (lf 8523603999)) (lf 3424633)) (node (node (lf 31888924573739) (lf 9372026969911710318676) (lf 31888924573739) (lf 31888924573739)) (node (lf 13490495625) (lf 1098955282677186572) (lf 13490495625) (lf 13490495625)) (node (lf 1117024664419893416) (lf 9002956974950468698186) (lf 1117024664419893416) (lf 1117024664419893416)) (lf 9297933711458680799248))) (node (node (node (lf 41784394776589) (lf 6862972508620426952734) (lf 41784394776589) (lf 41784394776589)) (node (lf 16174686377) (lf 93469293232148) (lf 16174686377) (lf 16174686377)) (node (lf 14027448465) (lf 90162369609748) (lf 14027448465) (lf 14027448465)) (lf 1144050110474928310)) (node (node (lf 1946361877) (lf 9298122878036193493036) (lf 1946361877) (lf 1946361877)) (node (lf 8389107771) (lf 1157559256062263338) (lf 8389107771) (lf 8389107771)) (node (lf 16711885013) (lf 765703198936973338) (lf 16711885013) (lf 16711885013)) (lf 3522841)) (node (node (lf 2953117733) (lf 8043708259921224646714) (lf 2953117733) (lf 2953117733)) (node (lf 117111747322053) (lf 7453223270889304653832) (lf 117111747322053) (lf 117111747322053)) (node (lf 1827025) (lf 9076743930354720194596) (lf 1827025) (lf 1827025)) (lf 878297596391964716)) (node (node (lf 1053944579064422538) (lf 141296371245064) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 129207314800843) (lf 7748398199865981878284) (lf 129207314800843) (lf 129207314800843)) (lf 69826572574767) (lf 8043708236831480463376))))) (node (node (node (node (node (lf 1138823) (lf 9298140877041540218896) (lf 1138823) (lf 1138823)) (node (lf 4094009387) (lf 1157503178686709768) (lf 4094009387) (lf 4094009387)) (node (lf 8634058123378647646346) (lf 8781532961585907662860) (lf 8634058123378647646346) (lf 8634058123378647646346)) (lf 69276682272814)) (node (node (lf 112710479093899) (lf 9297942726354516951070) (lf 112710479093899) (lf 112710479093899)) (node (lf 1523892) (lf 141300800765972) (lf 1523892) (lf 1523892)) (node (lf 14027399313) (lf 111055640674324) (lf 14027399313) (lf 14027399313)) (lf 16712130777)) (node (node (lf 46731190542357) (lf 9372026947921477763116) (lf 46731190542357) (lf 46731190542357)) (node (lf 8389107741) (lf 1157555959272161348) (lf 8389107741) (lf 8389107741)) (node (lf 1794139) (lf 1071947978161569818) (lf 1794139) (lf 1794139)) (lf 3522845)) (node (node (lf 125905692598437) (lf 9298140900131284402234) (lf 125905692598437) (lf 125905692598437)) (node (lf 117111747289221) (lf 8781397851398063046664) (lf 117111747289221) (lf 117111747289221)) (node (lf 2105565) (lf 7748398214159633039398) (lf 2105565) (lf 2105565)) (lf 918841538850160698))) (node (node (node (lf 13355835527) (lf 8043618169236979400728) (lf 13355835527) (lf 13355835527)) (node (lf 846773498580074636) (lf 141296639623180) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 121509793800333) (lf 1107963581577723918) (lf 121509793800333) (lf 121509793800333)) (lf 1974385)) (node (node (lf 7527046286980976582788) (lf 9150512888952648220702) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 134702591025317) (lf 141300398063642) (lf 134702591025317) (lf 134702591025317)) (node (lf 64327403610181) (lf 891803990382395412) (lf 64327403610181) (lf 64327403610181)) (lf 1024093)) (node (node (lf 10330573028833030774804) (lf 7600977388355065577518) (lf 10330573028833030774804) (lf 10330573028833030774804)) (node (lf 4228309023) (lf 1157560360137310318) (lf 4228309023) (lf 4228309023)) (node (lf 122060489244874) (lf 909835981346619418) (lf 122060489244874) (lf 122060489244874)) (lf 3408193)) (node (node (lf 100617059360903) (lf 9298113888429124780108) (lf 100617059360903) (lf 100617059360903)) (node (lf 113812943986823) (lf 9076897037348888281096) (lf 113812943986823) (lf 113812943986823)) (node (lf 1876165) (lf 9002956955159259398182) (lf 1876165) (lf 1876165)) (lf 5756068777307456864272))) (node (node (node (lf 92918464454789) (lf 6715398554930970476572) (lf 92918464454789) (lf 92918464454789)) (node (lf 105015105904783) (lf 141296773840910) (lf 105015105904783) (lf 105015105904783)) (node (lf 114912858300559) (lf 9002749776382260445198) (lf 114912858300559) (lf 114912858300559)) (lf 68177573347380)) (node (node (lf 6420178585566483398790) (lf 9372026945722454507560) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 16577388711) (lf 141303753916442) (lf 16577388711) (lf 16577388711)) (node (lf 1761367) (lf 1071964470836232212) (lf 1761367) (lf 1761367)) (lf 1056895)) (node (node (lf 33537051025421) (lf 9371909855430677545006) (lf 33537051025421) (lf 33537051025421)) (node (lf 96718788214909369626001440) (lf 7748272096877392019464) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 16980353237) (lf 7231871364596804927524) (lf 16980353237) (lf 16980353237)) (lf 3473761)) (node (node (lf 97318121824393) (lf 9371909873022863589454) (lf 97318121824393) (lf 97318121824393)) (node (lf 12101460473106039095304) (lf 1071933684510261260) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 16711999657) (lf 8781596028473365381162) (lf 16711999657) (lf 16711999657)) (lf 6641539514444890226704))) (node (node (node (lf 11476770955) (lf 8855419025868775440412) (lf 11476770955) (lf 11476770955)) (node (lf 3288670225) (lf 945833992576573454) (lf 3288670225) (lf 3288670225)) (node (lf 7583965263) (lf 8781532962685419290638) (lf 7583965263) (lf 7583965263)) (lf 65978684325942)) (node (node (lf 114910844559503) (lf 8043699245025388494892) (lf 114910844559503) (lf 114910844559503)) (node (lf 16711622825) (lf 1157533967026012198) (lf 16711622825) (lf 16711622825)) (node (lf 5973401685) (lf 1108016358136594452) (lf 5973401685) (lf 5973401685)) (lf 3440913)) (node (node (lf 1318945) (lf 9371864823832450269238) (lf 1318945) (lf 1318945)) (node (lf 9445588753034933305504) (lf 747672307484540936) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 14967038159) (lf 9002893903664964468772) (lf 14967038159) (lf 14967038159)) (lf 3416479)) (node (node (lf 96218878664843) (lf 9372026971011221946454) (lf 96218878664843) (lf 96218878664843)) (node (lf 49483258363979) (lf 7453223273088327909388) (lf 49483258363979) (lf 49483258363979)) (lf 130857655943338) (lf 8855220860888101011472)))) (node (node (node (node (lf 9463472261) (lf 6198808653873847435288) (lf 9463472261) (lf 9463472261)) (node (lf 3020201997) (lf 765686712101060616) (lf 3020201997) (lf 3020201997)) (node (lf 42336231399437) (lf 9002956940865608237068) (lf 42336231399437) (lf 42336231399437)) (lf 140203773485263)) (node (node (lf 95118293082253) (lf 7527109338470707314718) (lf 95118293082253) (lf 95118293082253)) (node (lf 64325255864341) (lf 130852689133588) (lf 64325255864341) (lf 64325255864341)) (node (lf 6107603027) (lf 135247849275412) (lf 6107603027) (lf 6107603027)) (lf 16711884985)) (node (node (lf 14429708441) (lf 7896026214343152943150) (lf 14429708441) (lf 14429708441)) (node (lf 16980091067) (lf 1157540566243360838) (lf 16980091067) (lf 16980091067)) (node (lf 52232909840411) (lf 891806189405683738) (lf 52232909840411) (lf 52232909840411)) (lf 3522847)) (node (node (lf 125906229436549) (lf 9298077857433082495048) (lf 125906229436549) (lf 125906229436549)) (node (lf 7822338331541218279556) (lf 7453250292487068925960) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1777825) (lf 7305793449980110340134) (lf 1777825) (lf 1777825)) (lf 981896882039767116))) (node (node (node (lf 1122313) (lf 9372026936926361485336) (lf 1122313) (lf 1122313)) (node (lf 61026049810471) (lf 1157518572118163468) (lf 61026049810471) (lf 61026049810471)) (node (lf 990906280989769868) (lf 882783596853805070) (lf 990906280989769868) (lf 990906280989769868)) (lf 16175194321)) (node (node (lf 43433863553039) (lf 9150566932148176764958) (lf 43433863553039) (lf 43433863553039)) (node (lf 65424767508519) (lf 111061479538714) (lf 65424767508519) (lf 65424767508519)) (node (lf 102762974726248130400518164) (lf 1098969576328445972) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 140754468700348)) (node (node (lf 14563877001) (lf 9371864819434403758126) (lf 14563877001) (lf 14563877001)) (node (lf 12819325111) (lf 6124949611188743929864) (lf 12819325111) (lf 12819325111)) (node (lf 6241869853) (lf 1107994367903711258) (lf 6241869853) (lf 6241869853)) (lf 3522881)) (node (node (lf 1035927981531652230) (lf 8855419052257054507084) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 127007486173319) (lf 6272532573176966791180) (lf 127007486173319) (lf 127007486173319)) (node (lf 15369543845) (lf 7748515309948968140842) (lf 15369543845) (lf 15369543845)) (lf 8043465042451602014224))) (node (node (node (lf 110512261111941) (lf 7527109337371195686940) (lf 110512261111941) (lf 110512261111941)) (node (lf 131404458745999) (lf 747686058359308302) (lf 131404458745999) (lf 131404458745999)) (node (lf 131406606491851) (lf 7453232281387094294542) (lf 131406606491851) (lf 131406606491851)) (lf 1135043461982748884)) (node (node (lf 7600842271574581174406) (lf 7600842279266732589100) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 8120639541) (lf 1157532867380150308) (lf 8120639541) (lf 8120639541)) (node (lf 135804250415315) (lf 945864778902454292) (lf 135804250415315) (lf 135804250415315)) (lf 2105599)) (node (node (lf 120958896832669) (lf 9298239972726016966702) (lf 120958896832669) (lf 120958896832669)) (node (lf 1564833) (lf 74768535683080) (lf 1564833) (lf 1564833)) (node (lf 6376087631) (lf 9002758795676143108132) (lf 6376087631) (lf 6376087631)) (lf 3441009)) (node (node (lf 101716168319113) (lf 9150666037728258162766) (lf 101716168319113) (lf 101716168319113)) (node (lf 13490512069) (lf 747674506507796492) (lf 13490512069) (lf 13490512069)) (node (lf 16712081609) (lf 7748524331441874059332) (lf 16712081609) (lf 16712081609)) (lf 8855148803294062952464))) (node (node (node (lf 13624500363) (lf 9372026939125384740892) (lf 13624500363) (lf 13624500363)) (node (lf 11879702697) (lf 1157559254183215118) (lf 11879702697) (lf 11879702697)) (node (lf 5436448785) (lf 9002902898769591320590) (lf 5436448785) (lf 5436448785)) (lf 136905775308983)) (node (node (lf 7674638256168252850316) (lf 9371864818334892130348) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 4228341803) (lf 1157559255793827878) (lf 4228341803) (lf 4228341803)) (node (lf 8120901705) (lf 882795691481792538) (lf 8120901705) (lf 8120901705)) (lf 3358995)) (node (node (lf 270353) (lf 9372026953419035902006) (lf 270353) (lf 270353)) (node (lf 1728707) (lf 909801896485797896) (lf 1728707) (lf 1728707)) (node (lf 14966972575) (lf 8781541981979301953572) (lf 14966972575) (lf 14966972575)) (lf 927848735823216664)) (node (node (lf 102816082649227) (lf 9298276025712291807322) (lf 102816082649227) (lf 102816082649227)) (node (lf 6040436811) (lf 7231871351402665394188) (lf 6040436811) (lf 6040436811)) (lf 8389238829) (lf 8043618164838932889616)))) (node (node (node (node (lf 13221601413) (lf 6198817661073102192664) (lf 13221601413) (lf 13221601413)) (node (lf 103915460059301) (lf 1157555955245629448) (lf 103915460059301) (lf 103915460059301)) (node (lf 5167947789) (lf 747675606019375118) (lf 5167947789) (lf 5167947789)) (lf 131407143362735)) (node (node (lf 112710479093893) (lf 9150422816960100646942) (lf 112710479093893) (lf 112710479093893)) (node (lf 11363716799950966136868) (lf 90170758299674) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 981902380739748034) (lf 891802890870751252) (lf 981902380739748034) (lf 981902380739748034)) (lf 8389353531)) (node (node (lf 14429905055) (lf 8043618181331607306286) (lf 14429905055) (lf 14429905055)) (node (lf 12684992669) (lf 1157540566511796298) (lf 12684992669) (lf 12684992669)) (node (lf 6107521051) (lf 1098971775351734298) (lf 6107521051) (lf 6107521051)) (lf 3522857)) (node (node (lf 1026919682631049348) (lf 9372026963314640552008) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 1630279) (lf 9076563770976462258184) (lf 1630279) (lf 1630279)) (node (lf 1892581) (lf 9002893904764476096550) (lf 1892581) (lf 1892581)) (lf 981897981551394894))) (node (node (node (lf 40134926082057) (lf 9297870667660967264284) (lf 40134926082057) (lf 40134926082057)) (node (lf 61027123585039) (lf 1157533965281181708) (lf 61027123585039) (lf 61027123585039)) (node (lf 44535523106831) (lf 1071934784021938190) (lf 44535523106831) (lf 44535523106831)) (lf 2007157)) (node (node (lf 113809185431687) (lf 9372026940224896368670) (lf 113809185431687) (lf 113809185431687)) (node (lf 11437512784544570728486) (lf 115459526115354) (lf 11437512784544570728486) (lf 11437512784544570728486)) (node (lf 134705007206611) (lf 909820588183601172) (lf 134705007206611) (lf 134705007206611)) (lf 8523800639)) (node (node (lf 50029859676187) (lf 8855364992568851546158) (lf 50029859676187) (lf 50029859676187)) (node (lf 12819292335) (lf 8781280757807751200776) (lf 12819292335) (lf 12819292335)) (node (lf 8389369933) (lf 1107996566926999578) (lf 8389369933) (lf 8389369933)) (lf 3490121)) (node (node (lf 22542605918217) (lf 9298239989218691383372) (lf 22542605918217) (lf 22542605918217)) (node (lf 8486466154191170060422) (lf 76967558938636) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1892519) (lf 7453376411968333201450) (lf 1892519) (lf 1892519)) (lf 6198808649475800924176))) (node (node (node (lf 110512261243017) (lf 9150422815860589019164) (lf 110512261243017) (lf 110512261243017)) (node (lf 8781505959783715651726) (lf 765690010635943950) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 8781650092566125297862) (lf 7305676343195658960910) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 1135041811574325428)) (node (node (lf 26939175854093) (lf 9297969755648862617644) (lf 26939175854093) (lf 26939175854093)) (node (lf 12416639157) (lf 945846087204503585) (lf 12416639157) (lf 12416639157)) (node (lf 135804653068499) (lf 945866977925742612) (lf 135804653068499) (lf 135804653068499)) (lf 3416479)) (node (node (lf 10551960966121102983182) (lf 9371765743541136310324) (lf 10551960966121102983182) (lf 10551960966121102983182)) (node (lf 1548449) (lf 882780298318872584) (lf 1548449) (lf 1548449)) (node (lf 6376054815) (lf 7453250307880231714852) (lf 6376054815) (lf 6376054815)) (lf 3539313)) (node (node (lf 6789194545579406164104) (lf 9372081009808703979598) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 14027399365) (lf 909804095509053452) (lf 14027399365) (lf 14027399365)) (node (lf 1117024664420122792) (lf 7748542346939895201862) (lf 1117024664420122792) (lf 1117024664420122792)) (lf 6862963493724590800912))) (node (node (node (lf 42334217707533) (lf 7600833264370896437278) (lf 42334217707533) (lf 42334217707533)) (node (lf 11879686289) (lf 91270269943828) (lf 11879686289) (lf 11879686289)) (node (lf 14027448525) (lf 8781596013080202592270) (lf 14027448525) (lf 14027448525)) (lf 1144050661371723958)) (node (node (lf 679957) (lf 9371873825534146887724) (lf 679957) (lf 679957)) (node (lf 12819325099) (lf 1157536166317735978) (lf 12819325099) (lf 12819325099)) (node (lf 16711885015) (lf 1071946878649925658) (lf 16711885015) (lf 16711885015)) (lf 3424537)) (node (node (lf 1319057) (lf 8855355991966666555450) (lf 1319057) (lf 1319057)) (node (lf 5100863557) (lf 1107960283042889736) (lf 5100863557) (lf 5100863557)) (node (lf 106390194915959185433296928) (lf 9002920925262728740900) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 927848736225869854)) (node (node (lf 1053944579064430763) (lf 9372063014101892137072) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 129207314784459) (lf 7231889365801174908940) (lf 129207314784459) (lf 129207314784459)) (lf 8322121772) (lf 9298077826646756917264)))) (node (node (node (node (lf 1122439) (lf 7527046284777389129752) (lf 1122439) (lf 1122439)) (node (lf 103915460010125) (lf 1157503178955145228) (lf 103915460010125) (lf 103915460010125)) (node (lf 121509793849541) (lf 909805195020632078) (lf 121509793849541) (lf 121509793849541)) (lf 8855513644349823500462)) (node (node (lf 7526974222789667537028) (lf 9298077834343338311710) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 16443187381) (lf 93461307203610) (lf 16443187381) (lf 16443187381)) (node (lf 1744981) (lf 1098968476816801812) (lf 1744981) (lf 1744981)) (lf 8322236474)) (node (node (lf 117659959279768) (lf 9371783754641110941742) (lf 117659959279768) (lf 117659959279768)) (node (lf 4228341807) (lf 1157555960211685458) (lf 4228341807) (lf 4228341807)) (node (lf 999920078253867210) (lf 945863679390810138) (lf 999920078253867210) (lf 999920078253867210)) (lf 3424565)) (node (node (lf 3624206375) (lf 8855365009061525962828) (lf 3624206375) (lf 3624206375)) (node (lf 5771952199) (lf 7453376393276635529224) (lf 5771952199) (lf 5771952199)) (node (lf 1892547) (lf 9076689888258703278118) (lf 1892547) (lf 1892547)) (lf 1117009268907638868))) (node (node (node (lf 110510650499207) (lf 7600833263271384809500) (lf 110510650499207) (lf 110510650499207)) (node (lf 97318524477583) (lf 1157559254048997388) (lf 97318524477583) (lf 97318524477583)) (node (lf 61029271330887) (lf 6272631653468280750094) (lf 61029271330887) (lf 61029271330887)) (lf 68727329169461)) (node (node (lf 113810124955787) (lf 7527109343968265453608) (lf 113810124955787) (lf 113810124955787)) (node (lf 16577454263) (lf 130852689133594) (lf 16577454263) (lf 16577454263)) (node (lf 1098999269854716114) (lf 1107978974740693012) (lf 1098999269854716114) (lf 1098999269854716114)) (lf 1153061708850118878)) (node (node (lf 50031738740763) (lf 9298113871936450363438) (lf 50031738740763) (lf 50031738740763)) (node (lf 17114325167) (lf 6272532570977943535624) (lf 17114325167) (lf 17114325167)) (node (lf 14832853197) (lf 1099009158747635738) (lf 14832853197) (lf 14832853197)) (lf 3490133)) (node (node (lf 10920724719606218145800) (lf 9372081008709192351820) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 48933166964805) (lf 882782497342128140) (lf 48933166964805) (lf 48933166964805)) (node (lf 16577781959) (lf 9076689890457726533674) (lf 16577781959) (lf 16577781959)) (lf 8043483056850111528976))) (node (node (node (lf 7379454317793297612932) (lf 9298077833243826683932) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 3288719377) (lf 1157533965415399438) (lf 3288719377) (lf 3288719377)) (node (lf 8781650092566125265038) (lf 9002776797980024717326) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 66528440148023)) (node (node (lf 82209907429036952849072136) (lf 8043618180232095678508) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 12416622761) (lf 1157560355171254308) (lf 12416622761) (lf 12416622761)) (node (lf 16577650899) (lf 1071972167417741332) (lf 16577650899) (lf 16577650899)) (lf 3547567)) (node (node (lf 12819095695) (lf 9298239976024551850036) (lf 12819095695) (lf 12819095695)) (node (lf 2105529) (lf 1071931485487005704) (lf 2105529) (lf 2105529)) (node (lf 14967070935) (lf 9076563786369625047076) (lf 14967070935) (lf 14967070935)) (lf 3449251)) (node (node (lf 3087368235) (lf 9372081013107238862932) (lf 3087368235) (lf 3087368235)) (node (lf 14027399305) (lf 1107962482066145292) (lf 14027399305) (lf 14027399305)) (lf 1117024664285675688) (lf 9371720687753653223440))) (node (node (node (lf 41784394874893) (lf 7527055295275178770462) (lf 41784394874893) (lf 41784394874893)) (node (lf 16174686353) (lf 107762944606228) (lf 16174686353) (lf 16174686353)) (node (lf 14027432137) (lf 91262015455252) (lf 14027432137) (lf 14027432137)) (lf 2039929)) (node (node (lf 5704458261) (lf 8855419034664868462636) (lf 5704458261) (lf 5704458261)) (node (lf 4094074925) (lf 1157560355573907498) (lf 4094074925) (lf 4094074925)) (node (lf 14564368537) (lf 882796790993436698) (lf 14564368537) (lf 14564368537)) (lf 3375389)) (node (node (lf 3489988645) (lf 9298086856935755857978) (lf 3489988645) (lf 3489988645)) (node (lf 125907840344261) (lf 7748371176069194350600) (lf 125907840344261) (lf 125907840344261)) (node (lf 2105567) (lf 9076897052742051069988) (lf 2105567) (lf 2105567)) (lf 927848737299611694)) (node (node (lf 1417261) (lf 10805583898) (lf 1417261) (lf 1417261)) (node (lf 120410416439435) (lf 8781415867995595816972) (lf 120410416439435) (lf 120410416439435)) (lf 62129856700463) (lf 9150512881256066826256))))) (node (node (node (node (node (lf 1597575) (lf 9371927853336512643088) (lf 1597575) (lf 1597575)) (node (lf 3020251149) (lf 88519813005320) (lf 3020251149) (lf 3020251149)) (node (lf 8634058124478159274122) (lf 7453376395475658784780) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 140203907735787)) (node (node (lf 112711552835723) (lf 9371729702649489375262) (lf 112711552835723) (lf 112711552835723)) (node (lf 1523894) (lf 115459526115348) (lf 1523894) (lf 1523894)) (node (lf 16174948497) (lf 115454224056340) (lf 16174948497) (lf 16174948497)) (lf 16712130745)) (node (node (lf 46732801155093) (lf 9372080991117006307372) (lf 46732801155093) (lf 46732801155093)) (node (lf 12685107381) (lf 1157559257807093828) (lf 12685107381) (lf 12685107381)) (node (lf 6241869899) (lf 1098969576328445978) (lf 6241869899) (lf 6241869899)) (lf 3359007)) (node (node (lf 99517145063557) (lf 9371927876426256826426) (lf 99517145063557) (lf 99517145063557)) (node (lf 125907840311429) (lf 9076545756577952743432) (lf 125907840311429) (lf 125907840311429)) (node (lf 1810593) (lf 8781415882289246978086) (lf 1810593) (lf 1810593)) (lf 927851487487967304))) (node (node (node (lf 1368199) (lf 8043699234030272217112) (lf 1368199) (lf 1368199)) (node (lf 1433647) (lf 738678858970333196) (lf 1433647) (lf 1433647)) (node (lf 990906280989769924) (lf 738668406630465550) (lf 990906280989769924) (lf 990906280989769924)) (lf 7584211025)) (node (node (lf 1171471) (lf 9298086841542593069086) (lf 1171471) (lf 1171471)) (node (lf 134702859460773) (lf 108862456250394) (lf 134702859460773) (lf 134702859460773)) (node (lf 64327672045637) (lf 909818389160312852) (lf 64327672045637) (lf 64327672045637)) (lf 1024061)) (node (node (lf 10330573028833030774792) (lf 8043699246124900122670) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 4228243487) (lf 1157560360539963508) (lf 4228243487) (lf 4228243487)) (node (lf 1810525) (lf 945864778902454298) (lf 1810525) (lf 1810525)) (lf 3440961)) (node (node (lf 819750800968704134) (lf 9371900864724097204300) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 118210990497927) (lf 639588114242846732) (lf 118210990497927) (lf 118210990497927)) (node (lf 1876133) (lf 9076870032243798425638) (lf 1876133) (lf 1876133)) (lf 5829855753602429288464))) (node (node (node (lf 110510650499205) (lf 7527055294175667142684) (lf 110510650499205) (lf 110510650499205)) (node (lf 131404458746027) (lf 738678859104550926) (lf 131404458746027) (lf 131404458746027)) (node (lf 122609439695047) (lf 9076536752677232869390) (lf 122609439695047) (lf 122609439695047)) (lf 139104933028021)) (node (node (lf 7600770206283894702214) (lf 9372080988917983051816) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 3825655833) (lf 1157516374705487908) (lf 3825655833) (lf 3825655833)) (node (lf 65426915254343) (lf 1098986069003108372) (lf 65426915254343) (lf 65426915254343)) (lf 1056893)) (node (node (lf 85837127663781805736280084) (lf 8855419035764380090414) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1564861) (lf 8781289765007005958152) (lf 1564861) (lf 1564861)) (node (lf 14832803997) (lf 7305658340891777351716) (lf 14832803997) (lf 14832803997)) (lf 3490145)) (node (node (lf 11342766217) (lf 8855419053356566134862) (lf 11342766217) (lf 11342766217)) (node (lf 12101460473106039078920) (lf 1098955282677137420) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 15503794345) (lf 9002956957358282653738) (lf 15503794345) (lf 15503794345)) (lf 6715326490739862650896))) (node (node (node (lf 13624254603) (lf 9150566931048665137180) (lf 13624254603) (lf 13624254603)) (node (lf 7583703081) (lf 945833995731091470) (lf 7583703081) (lf 7583703081)) (node (lf 5436465169) (lf 7453376396575170412558) (lf 5436465169) (lf 5436465169)) (lf 69277219209270)) (node (node (lf 97316510998665) (lf 8855355984270085161004) (lf 97316510998665) (lf 97316510998665)) (node (lf 16711622809) (lf 1157536166049300518) (lf 16711622809) (lf 16711622809)) (node (lf 8120901719) (lf 1108019656671526932) (lf 8120901719) (lf 8120901719)) (lf 3457297)) (node (node (lf 270367) (lf 9371900852629469298742) (lf 270367) (lf 270367)) (node (lf 1614019) (lf 765686706262458376) (lf 1614019) (lf 1614019)) (node (lf 17114587351) (lf 9076680879959936892964) (lf 17114587351) (lf 17114587351)) (lf 3383707)) (node (node (lf 129204361732267) (lf 9298276023513268551766) (lf 129204361732267) (lf 129204361732267)) (node (lf 5235114059) (lf 7748371178268217606156) (lf 5235114059) (lf 5235114059)) (lf 8389533773) (lf 9371729694952907980816)))) (node (node (node (node (lf 11074084997) (lf 6862891440528599253016) (lf 11074084997) (lf 11074084997)) (node (lf 90671650296583557193433100) (lf 1157532865501102088) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 5167996941) (lf 9003083041655174840332) (lf 5167996941) (lf 5167996941)) (lf 140203773485231)) (node (node (lf 112710479126669) (lf 7600896314765679738910) (lf 112710479126669) (lf 112710479126669)) (node (lf 64325524299813) (lf 141303216979988) (lf 64325524299813) (lf 64325524299813)) (node (lf 6107619411) (lf 747687700647411732) (lf 6107619411) (lf 6107619411)) (lf 9445854497302812229816)) (node (node (lf 12282175623) (lf 9150404811357684154414) (lf 12282175623) (lf 12282175623)) (node (lf 12685058221) (lf 1157555959406379078) (lf 12685058221) (lf 12685058221)) (node (lf 6376087579) (lf 909820588183601178) (lf 6376087579) (lf 6376087579)) (lf 3424553)) (node (node (lf 1026919682631073957) (lf 9371864833728054919240) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 8412634141899923931268) (lf 7748398197666958622728) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 2105553) (lf 7453367402570055188518) (lf 2105553) (lf 2105553)) (lf 1144026468625399884))) (node (node (node (lf 22541666230281) (lf 9372080980121890029592) (lf 22541666230281) (lf 22541666230281)) (node (lf 61026049810447) (lf 882794047046451212) (lf 61026049810447) (lf 61026049810447)) (node (lf 990904631520952460) (lf 891790796242763790) (lf 990904631520952460) (lf 990904631520952460)) (lf 16175194289)) (node (node (lf 43433863667727) (lf 9298140884738121613342) (lf 43433863667727) (lf 43433863667727)) (node (lf 65425170161703) (lf 111059332055066) (lf 65425170161703) (lf 65425170161703)) (node (lf 119311307530437) (lf 1107976775717404692) (lf 119311307530437) (lf 119311307530437)) (lf 2089087)) (node (node (lf 972878685320454280) (lf 7822347324439237607470) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 12819325103) (lf 6272523563778688778248) (lf 12819325103) (lf 12819325103)) (node (lf 6241820749) (lf 945866977925742618) (lf 6241820749) (lf 6241820749)) (lf 3547567)) (node (node (lf 1384489) (lf 9298140910026889052236) (lf 1384489) (lf 1384489)) (node (lf 8486466157489772093634) (lf 7305550241306580729868) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 1958119) (lf 8781532978078582079530) (lf 1958119) (lf 1958119)) (lf 9297843639466133225488))) (node (node (node (lf 92919001391241) (lf 7600896313666168111132) (lf 92919001391241) (lf 92919001391241)) (node (lf 7010555477762724118670) (lf 747675612126429198) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 122609439694991) (lf 7748380186566983991310) (lf 122609439694991) (lf 122609439694991)) (lf 1135043461982748852)) (node (node (lf 7600842271574514024582) (lf 8855220876281263800364) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 3825541145) (lf 891802896977936420) (lf 3825541145) (lf 3825541145)) (node (lf 14564384979) (lf 1071965570347876372) (lf 14564384979) (lf 14564384979)) (lf 2105597)) (node (node (lf 990895282853224588) (lf 9372026949020989390894) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 2105535) (lf 738665108095533064) (lf 2105535) (lf 2105535)) (node (lf 6376087583) (lf 9076545771971115532324) (lf 6376087583) (lf 6376087583)) (lf 3457393)) (node (node (lf 12416524453) (lf 9298239990318203011150) (lf 12416524453) (lf 12416524453)) (node (lf 110514274869385) (lf 765688905285713932) (lf 110514274869385) (lf 110514274869385)) (node (lf 16712081577) (lf 8781541999571487998020) (lf 16712081577) (lf 16712081577)) (lf 9150296708473952649232))) (node (node (node (lf 1155085) (lf 9372080982320913285148) (lf 1155085) (lf 1155085)) (node (lf 11879702673) (lf 1157560353694859278) (lf 11879702673) (lf 11879702673)) (node (lf 7583965257) (lf 7748542316153569624078) (lf 7583965257) (lf 7583965257)) (lf 140204310192311)) (node (node (lf 7674638256168252850312) (lf 8043708252224643252268) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 4228341787) (lf 1157560355305472038) (lf 4228341787) (lf 4228341787)) (node (lf 8120901657) (lf 891802890870751258) (lf 8120901657) (lf 8120901657)) (lf 3424531)) (node (node (lf 1319071) (lf 9372062982216054931510) (lf 1319071) (lf 1319071)) (node (lf 1613893) (lf 945830694041632776) (lf 1613893) (lf 1613893)) (node (lf 778329) (lf 9002902910864219226148) (lf 778329) (lf 778329)) (lf 954870333587488792)) (node (node (lf 129205167055019) (lf 9372063002007264231514) (lf 129205167055019) (lf 129205167055019)) (node (lf 120410416455883) (lf 7305658327697637818380) (lf 120410416455883) (lf 120410416455883)) (lf 8322416716) (lf 9297996761853464100880)))) (node (node (node (node (lf 13221798021) (lf 6862900447727854010392) (lf 13221798021) (lf 13221798021)) (node (lf 95119232770189) (lf 1098953083653988360) (lf 95119232770189) (lf 95119232770189)) (node (lf 100344237589254090412032012) (lf 765690004797292558) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 140203773255855)) (node (node (lf 112711552835717) (lf 9297996769550045495326) (lf 112711552835717) (lf 112711552835717)) (node (lf 11363716799950966136852) (lf 141298250317850) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 117661972979906) (lf 909817289648668692) (lf 117661972979906) (lf 117661972979906)) (lf 8523571259)) (node (node (lf 14429905031) (lf 8855274920576303972398) (lf 14429905031) (lf 14429905031)) (node (lf 16980091053) (lf 1157555959674814538) (lf 16980091053) (lf 16980091053)) (node (lf 121510733439179) (lf 1107978974740693018) (lf 121510733439179) (lf 121510733439179)) (lf 3391789)) (node (node (lf 1368103) (lf 9372081006510169096264) (lf 1368103) (lf 1368103)) (node (lf 47834058006599) (lf 7305793433487435923464) (lf 47834058006599) (lf 47834058006599)) (node (lf 1925349) (lf 9076680881059448520742) (lf 1925349) (lf 1925349)) (lf 1117005970372755534))) (node (node (node (lf 39585103085577) (lf 9371657643955939688476) (lf 39585103085577) (lf 39585103085577)) (node (lf 91277957943850287122169870) (lf 1157536164304470028) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 61028197556295) (lf 1098956382188814350) (lf 61028197556295) (lf 61028197556295)) (lf 68727597867093)) (node (node (lf 113810124972175) (lf 9298275992726942973982) (lf 113810124972175) (lf 113810124972175)) (node (lf 1515703) (lf 115457378631706) (lf 1515703) (lf 1515703)) (node (lf 134704470319301) (lf 945849385739436052) (lf 134704470319301) (lf 134704470319301)) (lf 8523735135)) (node (node (lf 6107144219) (lf 9150512897748741242926) (lf 6107144219) (lf 6107144219)) (node (lf 12819292319) (lf 9002641686692668473352) (lf 12819292319) (lf 12819292319)) (node (lf 6241755165) (lf 1071972167417741338) (lf 6241755165) (lf 6241755165)) (lf 3539273)) (node (node (lf 26940786663433) (lf 9372026965513663807564) (lf 26940786663433) (lf 26940786663433)) (node (lf 8486466157489704943750) (lf 738667307118788620) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16577847527) (lf 7748524317148222898218) (lf 16577847527) (lf 16577847527)) (lf 6346382602065745772560))) (node (node (node (lf 6198790635083801870468) (lf 9297996768450533867548) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 8781505959783715618958) (lf 1157518572252381198) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 8191291231262545068174) (lf 7453250295785603809294) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 2023543)) (node (node (lf 26939175854089) (lf 9371765739143089799212) (lf 26939175854089) (lf 26939175854089)) (node (lf 12416639145) (lf 1157540563961659428) (lf 12416639145) (lf 12416639145)) (node (lf 14967038163) (lf 1071967769371164692) (lf 14967038163) (lf 14967038163)) (lf 3449251)) (node (node (lf 10551960982613844549658) (lf 8855355988668131672116) (lf 10551960982613844549658) (lf 10551960982613844549658)) (node (lf 2105533) (lf 891787497707831304) (lf 2105533) (lf 2105533)) (node (lf 8523604047) (lf 7748398213060121411620) (lf 8523604047) (lf 8523604047)) (lf 3375481)) (node (node (lf 1400875) (lf 9298140914424935563348) (lf 1400875) (lf 1400875)) (node (lf 14564270277) (lf 945832893064888332) (lf 14564270277) (lf 14564270277)) (node (lf 1080990369708572840) (lf 9002920943954426413126) (lf 1080990369708572840) (lf 1080990369708572840)) (lf 7527046280379342618640))) (node (node (node (lf 42334217805837) (lf 8043555122140730982430) (lf 42334217805837) (lf 42334217805837)) (node (lf 16174686381) (lf 141298384551956) (lf 16174686381) (lf 16174686381)) (node (lf 14027448521) (lf 9002956941965119864846) (lf 14027448521) (lf 14027448521)) (lf 1144050661371592886)) (node (node (lf 679963) (lf 9298113870836938735660) (lf 679963) (lf 679963)) (node (lf 104466222637226) (lf 1157540564364312618) (lf 104466222637226) (lf 104466222637226)) (node (lf 14564384921) (lf 1098968476816801818) (lf 14564384921) (lf 14564384921)) (lf 3473689)) (node (node (lf 1351717) (lf 9298077849736501100602) (lf 1351717) (lf 1351717)) (node (lf 5637734469) (lf 6125057697579801018376) (lf 5637734469) (lf 5637734469)) (node (lf 1827037) (lf 8781596025174830497828) (lf 1827037) (lf 1827037)) (lf 981891931754414110)) (node (node (lf 1053937981860438154) (lf 9372081028500401651824) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 120410282221707) (lf 7305676342096147333132) (lf 120410282221707) (lf 120410282221707)) (lf 1957999) (lf 9371864802941729341456)))) (node (node (node (node (lf 13355786375) (lf 7600842268271616311320) (lf 13355786375) (lf 13355786375)) (node (lf 6936768500368374268044) (lf 88520081440780) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 112713566560397) (lf 945833992576466958) (lf 112713566560397) (lf 112713566560397)) (lf 9372026984762365821102)) (node (node (lf 7527046280383705464964) (lf 7896134291938117009438) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 12685058213) (lf 93469293232154) (lf 12685058213) (lf 12685058213)) (node (lf 64327135158341) (lf 1107975676205760532) (lf 64327135158341) (lf 64327135158341)) (lf 8456454202)) (node (node (lf 117659959230598) (lf 7600959373956556062766) (lf 117659959230598) (lf 117659959230598)) (node (lf 4228341791) (lf 1157559258746617938) (lf 4228341791) (lf 4228341791)) (node (lf 122060556427474) (lf 1071964470836232218) (lf 122060556427474) (lf 122060556427474)) (lf 3506485)) (node (node (lf 3624255527) (lf 9150512914241415659596) (lf 3624255527) (lf 3624255527)) (node (lf 5772001351) (lf 7748524298456525225992) (lf 5772001351) (lf 5772001351)) (node (lf 1925315) (lf 7748542329347709157414) (lf 1925315) (lf 1925315)) (lf 1144034165206794330))) (node (node (node (lf 92919001325703) (lf 8043555121041219354652) (lf 92919001325703) (lf 92919001325703)) (node (lf 131403519221903) (lf 88520215658510) (lf 131403519221903) (lf 131403519221903)) (node (lf 61028197523471) (lf 7305649321597894688782) (lf 61028197523471) (lf 61028197523471)) (lf 68177774944340)) (node (node (lf 113811198697611) (lf 9298077839840896450600) (lf 113811198697611) (lf 113811198697611)) (node (lf 1499303) (lf 141303216979994) (lf 1499303) (lf 1499303)) (node (lf 1098997070630109380) (lf 891820483057057812) (lf 1098997070630109380) (lf 1098997070630109380)) (lf 1153061708849987774)) (node (node (lf 15944730714125) (lf 9371900848231422787630) (lf 15944730714125) (lf 15944730714125)) (node (lf 17114325151) (lf 7231763262812585050120) (lf 17114325151) (lf 17114325151)) (node (lf 16980353243) (lf 1108016358136594458) (lf 16980353243) (lf 16980353243)) (lf 3539285)) (node (node (lf 10920724719606218129416) (lf 8855392031758801862734) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 40136939708425) (lf 891789696731086860) (lf 40136939708425) (lf 40136939708425)) (node (lf 16577781927) (lf 7748542331546732412970) (lf 16577781927) (lf 16577781927)) (lf 9297861653864642740240))) (node (node (node (lf 7379454317793767399558) (lf 9371864809538799108124) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 7583703087) (lf 909805195020738574) (lf 7583703087) (lf 7583703087)) (node (lf 8781650092016033906830) (lf 7305793436785970806798) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 69826975031351)) (node (node (lf 82209907429036952849055752) (lf 9297996777246626889772) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 12416622745) (lf 765703206922960934) (lf 12416622745) (lf 12416622745)) (node (lf 16577650887) (lf 1098993765584617492) (lf 16577650887) (lf 16577650887)) (lf 3383707)) (node (node (lf 14966579343) (lf 9372026952319524274228) (lf 14966579343) (lf 14966579343)) (node (lf 1450145) (lf 1098953083653881864) (lf 1450145) (lf 1450145)) (node (lf 14967070927) (lf 7305793448880598712356) (lf 14967070927) (lf 14967070927)) (lf 3473785)) (node (node (lf 3892674603) (lf 9371927891819419615318) (lf 3892674603) (lf 3892674603)) (node (lf 7969930299079227113608) (lf 6125057699778824273932) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 16040943819) (lf 7600842263873569800208))) (node (node (node (lf 95117487743115) (lf 7600842271570151194654) (lf 95117487743115) (lf 95117487743115)) (node (lf 12550856885) (lf 141300398063636) (lf 12550856885) (lf 12550856885)) (node (lf 16174948557) (lf 93461307146260) (lf 16174948557) (lf 16174948557)) (lf 13872528070710259286072)) (node (node (lf 5704491029) (lf 9298140892434703007788) (lf 5704491029) (lf 5704491029)) (node (lf 8389107765) (lf 1157533969039278148) (lf 8389107765) (lf 8389107765)) (node (lf 14564270233) (lf 891803990382395418) (lf 14564270233) (lf 14564270233)) (lf 3391773)) (node (node (lf 3490021413) (lf 9371873833230728282170) (lf 3490021413) (lf 3490021413)) (node (lf 112713432342661) (lf 9002749773083725561864) (lf 112713432342661) (lf 112713432342661)) (node (lf 1826977) (lf 7231889380094826070054) (lf 1826977) (lf 1826977)) (lf 981891932828155950)) (node (node (lf 3288703019) (lf 141303216980001) (lf 3288703019) (lf 3288703019)) (node (lf 8634058124478226456770) (lf 9076563773175485513740) (lf 8634058124478226456770) (lf 8634058124478226456770)) (lf 69826438094895) (lf 9298086833846011674640))))))
set_option maxRecDepth 524288 in
private def p29862 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1b34369896d0d9e25c44258e9f0bce25944b3803f0f06162c2c284c31d36390c00580871d393a7e4b3884b007e14c436686d112de1b3c4b887830b1616141b0835d06ae18e44aa84c30552390c2d6888b050e0e3c04381e90445259e36686d312da1b3c04c897091af07440c8484b8d9a1b4c4b686cf12e202642d186d10d9e1b4c29885d30c9e16d42ee86350d9a1e0c1b0835d06ae3a240c0802d04420894032800d02a6222c410415380de1b34369896d0da225bc298896309da11bc36182d30d021d6c36b815302d61b94425808d0fd209a406f415380de1b34369896d0da225bc298896309da1b3c4b881530bce1fa4048896491173a6c005403f8d9a1b4c4b685310d9e25c43c1803f1cbe390c04cc5e911ad00fe36786cd12e21b444b789670da625b43c1858f0b0a0d742f38965084e10c4033806f0bd2235c048809701321fa4425888b05a20b4c16688bb10422554005803f004e3a22298c6cd0da625b436789710a623aaa731c6d10d9e16a43264e59897625ae26d811e8a631b34369896d0a6222ec754802d0d9e25c42c5836306ba17a475088d68a633aa401686cd0da225bc369896d0d9e25c43c1858f0b1616141ae85e91d3e235c73087e90a62109c21883df00ce01bc04b8099109625ac0a9863912aa3964744496b8d9a1b444b7878309ce25ac1d3800a82a71b3c3668971060a14e4369896d08e609a40b686d112de1b0c1b1815291171b3c3668971060a14e4369896d08e609a40b686d112de1b0c1b1863709d6054e34087590eb61b5436b86ff0dca1d0c0a480db0aea054c0538e81111514c636686d312da1b3c4b885e911ae3a7c754802d0da225bc361858b0b0a0d8c1ae835706de0dec4b3863709d614c434087590daa1cec256812f104204147314eb383020892758c6e50dae3ab637a81269d531b34368896f0da625b436789710f06163c2c285e90bce235c4b28e9f1d623ab4213843100ce01bc04880990fd2212c0b682690a720c1475386e30daa1bfc0a4814b1d5213bc4108e451d5d3a7e36686d112de162c1b1835d05a63acc74f4eb5810e002a758c6cd0da225bc4b386cf12e218dc7588a1b0b461932758c6cd0da225bc4b384eb0d9e25c431b86c30d021d6c36b86e50da625b42f389650bd2235c2c785851d623a9c1ed84309d4f01bc04887e902da3a9a759c2d105a622ec02a88209d63099c13488bb00a61fa2757c58b06c60d740974ead8d9a1b4c4b686cf12e20dec755c5e712c93aa636686d112de1b4c4b686cf12e21b0c2c7858b0b0a0d8c1ab84c3029a18d44258681027e1d6c2f485e70dae235c4b286e5086202443f482691d4f11cc06f4ea58a2a2c52751c6f30249398e731884a9d4339843f4802f1d3f04bc4104e618b1e0d8c1b0809101e1188631b84eb0a621a042558e610eb101362e385a080830104026800a8c3f18842cd861e9d3b1b341ab858506c605444258a3d152204fc5614e9b8b160d8c1ae801d025d3a662d58e009d2f16dc30c4e958b723a12749c40d07d53a461b0834f004e00841274e8f89b63a12746c29302fd3a2e19881629d1309cc0c081d49d0f139c36482c9064619741a2867f1cce1c9a742c369076d39ee23e8e7a9cdb15f43668e6c9d0711dc0058e6f06ce0f7a740c34f0afa058a73fc4970a3939f613582229cf70dec1ef4e7989f212f21e5c36708ee157c73a83cb0b260fbc27c83929463068c0ea4a2f945e28c41b24e7786f6150c2144e758a7614f41c94e7387de115a1e5c4770796164a738c36707210f2e1e584569cdf0da41d2800a9cdb115c22e85df0c3539ae2f285a09cd31b743a54e678dae1d6a732c1710a96398e04c814e9cc31d9439d47478db61d1c2ba4acb959a2b2c1b24e5f8b4a0e4272ec273061e0604513ca29144e0d9238ec273061e060410f470182960a64380875d0e39396e2d6842694ef29d453b836495bf2b7c57083649cb300ac0054e578bc239562db85a09ca70dac2f18406875f0da41d747298d9618ac1a2874f0ea21ca2728c065042e026a727c5ab0b41393636986cf0d9a27542fd89ce9c971b3c468892a9c9308b41198a569c8f1b4c36786cd12a6253c2f3892c9c8b163c2c2801d0016004400684309c870d841ab8017002a0892720c58f06c60d8404880ec9c7f08ac0f04e2380c6388a71ec00f032138ee21c83ec9c731b4c36885d31c6f0ee41cd4e358b5e174a719c0111be938c655f80f7163938be1b58015083e0e4a716c49f06f138ae00e800a9c530f342e94e27845a0772712c233033d388e00a800a9c43041c5484e1f881e0faa70ec5950da61b442c7858b0b660f7c2ee4e1b8b16161400b84c29c33002c0f481949c2f12dc3264e15807a03ba709c0e10036018c0644e118b622c92707c65f12a119de16086769c031b4436782a30c9d234636986cf1c022342706c063004a002a705c40b07d5382636886cd09b219ca703c1af03353816025812e9c070aac0cf4e018da61b3c2f585ed1299234646885e7119d37fe0798a8e9bfb018c6fdc021001537e609f807c9bef018c6fac01b001537ce1018ad89be3018c0054def88160de26f6c20302fd37ae36886cf121224dc31c89389bd3272c2fd89c69bcf136c24d4de58bd617b44f442438da61b34121861a9bc708b40f04de1845a067a6efc43707d9377623782670c55) (ReplayFast.packedGroup 6 0x1b9a4fdc7670e0d26ee036800a92cb04a44b2814a936f16ac32747f780fe002a0f3c6d30d9e1b340f387f713ed263e11281e71055258e036822292b3004c496c067001517762ee800a91db16ac0c948c19612102c58d485f92a617f44ea482b8d9e1b3436989f706c20d5c11287f78bd6241a0f3c6d30d9a079a3c7c6d30da2054a0f3c5e70bda24120c5c6d30da2163c2c5836106ba07541ef85b50ba5043e08789590c6a269c037818b0da21b344dd86d3136e1b0c2c7857d06c20d740f38e9b105605ac27786810eb61b5c372874d0f1e212c3fb826908e6037c06d862b005a029c2fb81d50056068c22e89628f1f079c4ac85a303161b3436989b70d9e26f42f488ed0bba0d5c1b082210da20d3c2ea859b0b6a16bc327878f04fe008412b81fa8f1f0d5c0c589590da21b3c36986cd136e230413389bb0c6a043c36181e71d3620ac27786810eb61b5c393816b06c226f42f488ed044216141b1803f050e078c496814d0646217c182834483cf062c36686d3136e1b3c4de85e911da17740f3878f0015043e0c586cd0da626dc36789bd0bd223b42ee81e70f1e043c00549798c7238824acc18b0d9a1b4c4db86cf137a17a447685dd06ae079c3c786d113761b0c2c2836306ba002c74d82a91056256427782d31c8e0bfa425c58f06c60d841ae803b1096075217fc63905fe0a5c340871b0eca1d62087c6d10d9a26ec16982c91056043c01f497187b60e3a4b7c6d30da216d40e385d492db01a46fa41e783161b3436789bd0da626dc1b0835703ce25c24b3c045008e054a0f3c1e703161b4436689bb0d9e26f436989b70d86162c1b1835d00de00344b389fb025e17a441588ed09de0b4c04486810fee1d8c134847301be1b7437541e78d9a1b3c4de86d3136e269c4b686d10d9a26ec1b1835d005a162c4d3812f10560b4c277816b06c2062c4b788c103aa16d436789bd0da626dc1348031131e172c2f488ed0126217c18281e712b21c0431c81031521079e1ab836103160884366878f0da226ec361835d055218d434085a10eb6079c0f586d7125a25e4393831d0689269e1b0818b0d9a1b3c4de86d3136e0d5c4b8c2251c3525be01686cd0b1e162c1b1836106ba25bc078897092df1b3401686cf137a1b4c4db858b06c60d74097882b005e25b63fb80891c350a66006800a83171b3436789bd0da626dc70d8e99031508d617481de83171b3436789bd0d4625bc0c58235042e1b443698299140217542d7896c92df0a6411a80131177169c0c9429982ee1b3436889bb0d9e26f436989b70d860a644c784ed0bd223b40c089590c720bfc1668681134e1d62380c6d10d9e193a14cc6cd0d9e26f436989b712de1b3438080551056014c3fb86d113761b3c4de863905311c0611a80130d9a1b444dd86cf137a16141b183570e0218e44ac8181029a163c1b18361014a028c03180ee8e0308d4009806f02ee1b4436689bb0d9e26f42c7858b06c60d841ae8e610fee03bc0318e9d10be028c29c8305030225641668701020622ea380c1690e013a7611a86cd0d9e26f436989b7011a386a730c235002616141b1835701a239840c0814d01493986366858b06c60d744ac88bb05331b342c2836306ae0a64723c103029a217a4d3c6d50e360a5214cc6d10d9a26ec27782cd0d9e26f417f816d02ee0a6438d86d51d45090e2f0824292df39844ac4235934e1b3436789bd0d461b4c2d386d10baa16bc36689bb11820b440a98a0102ee1b3436789bd06ae16141b1815110be0c140b4858b06ba3a743fb8235005a25ba11ac6d30d9a26dc23982670d860d841a781bf0e1e1b5c37287270e9a03741a2862b014e08d412b8e469d3b1b4c36689b704ce1b444dd86c30b1e0d8c1b080f1005a01440df882b0e2213bc36c8e878ebe1a024d3c6cd134e256436789bd0da626dc730c1811c3717a44764a018b4e1b4c36885b5038617524d3c6d10d9e0a242d3864f0d9a1b3c4de86d113760b3417f86390512169c0bb86c3052a1c6c36a87590d0213ac27689a7131e386c0c985c70da21b344dd86cf137a18e450082ff0b4e1b4c4db858f06c60d842ea85d3035e07440e183b901e22bb43fb819b033a09a41ba8e87160e0e741e68b1093633a6410f49718fee25be01788ba92db2c8c57d86cd06c20d3c1288aed045a24b24b3c6d10d9a26ec36789bd06ba0d5c31a8639055225624b2c6ff0eca1bca4b1c92d015a268a4aac6d90e9d22ee097882a9097008c077482192f21a544d847e986ba0d5c154473386c20d5c3998189001a0892399c58f06c60d841ab800b0bba060402d807f01da01a411145dd86c20d5c1128065044114c636986d10baa01542e941538bba16542ed40998d020f1c3af87510e6500fe36986cf0d9a25c44b680990d9a1b4c4b686cf12e200fc75540878da61b440c581810bb900fe36686d112de00fc41082d302d614c44b184ed0da625b4043815301221fa41348eb11d4d054e04386cd0da225bc367897102a618e44aa803f10420b4c369896d0a62258c276846f0b1e16141b08357086208941b7817703020f1c45d873704ce06fc3c1c6dd0e29054e36686d112de00fc41082d30da625b4298896309da11bc36789710d86163c2c286810bce1d7c4b286d90e66021c1e3815306de10c2043c6cd007e20842988963005a00c473087e8807f)) (q (ReplayFast.packedGroup 6 0xdbc21889a682171b4c366858b06c60d74082810a82231b34369858f06c20d8c06c80f11012162c1ae8a030062042e097882c81af1b34369858f06c20d8c06c80f11012035436a87390dfe1b3c4fb83050a7205a42c2857d01ae0dbc1bd810f00e611b40a4841707c2148439e40d78b16161474c84c281ab1b3c36686d313ee05a406c86d113ea1b0c2c7858b0b0a0d8c1b086f30eb203544af80d7105a13bc1698127024a00b408280f113b620240178031118a26540858181120a044413284c282230dec2f6810e82171b0c1ae83570591035e06c86cd0da21b4c2c7836306c2035c40480f1009e01440a940d78d9a1b4436989f501ae279406a895f0222042c168815b1189042e36686d301aa257c06b89e50e4a05a436786cd0da627dc18286c30eb21b444fa84e702220d143a0858b06c60d741ab812f02b6042c00782c98552099631a868082173a6c1b1835d0b1604bc06886cd0da61e8402d800b0d9a1b4436989f509ce1b3c4fb853902d20364361858f0afa042c45a8555064e15d44a7846d08ce269c4e88ea1017e0fcc1e7845682171b4c366857d06c6042c01f831b064626244a780bb1d15056e1b1835d0b1604bc01686cd0da21b4c4fa84e70e821b8c36789f70a7205a43618055132a11c42ba80dd0aaa029c74088b48223036436986cd0f42162c1b1835d04ca098c12e88c5120a253c38e81e5025e012444540d78d9a1b4c39286cf13ee0c140b486d113ea1b0c0868113022222d401f82c9064a0d1436686d301aa257c368858b06c60d7409780d702b62024027815282b7036436986cd0f420994131825d118a24144a780490e3a079400540d78da61b3402880551012099446240d58e4a1c2437986cf0d9a1b4c4fb830502d2036436889f50d86163c1b18361059a0ac441687110ade139c4f2810d022622d401f8325068a056c05380ed1012035c36986cd068203540ad810d1169035e36686d30da227d438884ed132a139c4f2856f0de60ac441682cd0e4a1c2436789f7060a05a406c86c3021a044c45a803f064a0d140ad826501ae231402a8a028e231b3436986d113ea0b3436789f70c721d64361868085630b340b484ef0206049206cc6cd0da60d5c2c28363056203643d089eb00160534436806712d622d40378ea9057e00fa37bc6d10d9a16fc16241bb83761bdc3a8871092cb05ac4b247218da21b3433a47078da21b3c70b46df8eba1bd236bc58f06c60d8405c80ee85631b3436886d313ea1c1c4168013002a25e431a82d309de1b0c76186810eb61b5c39387570dbe1c842d1870112d622d44f581971d8a00fc19282b092f31b3c36686d313ee1b444fa858b0b0a0d741ab897892d73aec06c86cd0da61e84005801500261c1c41686cf13ee1b444fa858b0b0a0d741ab89791d823a6431a80d90d9a1b4436989f50e0e20b416984ef0d9e1b0c2c58585001a005476185a30d0219340c5875b09761b5c393896b1d8b27ac36686d10da627d4383882d05a605ac36789f70d8609fc0d08989129e0bec18e834504ba096c404808912093b0e00a800d0da61b442c7858b0f1e0f7c2d985a30ba93b0636886cf0b46193a730ce6116213afe25d86509d770d8c0318e8093d7036436986cd0f423aec4f5800a9d7b079c0874ebb8d9a1b4c383882d0d9e27dc36889f50b1e162c2c2836106ba0d5c009800d002a07543c783df0b6617542d1897989860aa44ed897912bd27ae36786cd0da627dc2c2857d06ae0d3c032806705ee14844c4869513d53aae2d285d29463114c30f47458da61b341b0834f014e08ac127894e81b3036401086d98b1e0d8c1b0801d01dd036600e80d88a6b1b4c366858f1cda187a06cc0d90d9a1b4c4048707105a00a429a89950062008436c86e78da61b44366836106ba16bc2e985970b4e28c430d46d9940a284436986cd0b1e15f422e8a15087e274229ac0210da60364014858b0b1e0f7c2e38005000215f41b0835d069e3aac29a84571cda107c0d1824f013e085c0ea453581b21b3436988090da227d4383882d09de05ac03786cf13ee1b0c4e88ead129e187c056825d14d2297406d843d086e1b9c53186d9083e1d1408785350ae93ab636986cd06c20d3c0d1824f04ae39be2f0861881b31b343698809000a0004383882d02d601bc462802f04ca00743c78ead0dae1b9406f80d908ce029c4e88e6f1d553ab601786cd0da21b4c4fa82d309de05ac756473d8a2a27aa36dc6db0e793ae62d385d29d571b34369858f06c20d8c07788090b1615f4233847108da27444ca810f08ae107c1ef47079d363a9c03786d30d9a1e842c2857d06c6002c032806300ce3a8c740886d116a3aa401f811313ca155475587069d6f08bc57547078d9e1b3436989f7060a14e40b48357069e052437e86df0e0e055c18f82f713113aa636786cd0da627dc182853902d216142be83251d6e052437e86df0e0e055c2a78ea89d6f1b3436985850afa3aaa758c7670e413aae09a8ea98a4227aa753c58b06c60d74006812e9d4716141b1835702993a8636986cd0b1e16141b1836106ae10a41fb806b07e627ac076814f1d022744404886d116a02ac09a8a449d3f1d843a486f89d3b2b94579822d161d398650d83bf160d391e36986cd0b76092c30d42c5858a19d20a5c3050295388616686809c3715d406d87450db2) (ReplayFast.packedGroup 6 0x12e02285a302b625bc31a86cf0d9a1b444fc80d50da61b0c2c7857d06c20d3c4cb81530ba611bc27685b30b5e012c04c882f00b20b4c070868108ba095c3ad89d512a61d742fe825f0e9a18aa04cc6cf0d9a1e8c06a858f0afa0d841a7888b009e019c0328ebb00c6202c22a824f117227544a980a90bfa29a2025c35702b61b4c368815303a2168c367864f008a1b343d183630b0a0544437804b105e222c027880b0e661b3c366858f0b0a241c0388ebd145210b4101806d1459012e0ad86d30da2054c0e886cf0d9a265c022802d0c6a27e43d180d50d860d8c2c7858506c2048c1698059013203b41b7800b00d201ac214810a808b056c01685a30c6a1b3c36686d113f21e8c06a86d30d860d8c2c28357001a1c040a8886f02d2012c4cb815308de13b40248045105e202c16982690d021d6c3ae86e501be01c4399890680971b3c36683570b0a0d8c006815110de05a4007802d0c6a1b444fc80d50d860d840258047105e202c16984ef04d211cc340875b0eba1b9406f8071044a241a0adc5a30c6a1b3c36686d113f21b0c1b1858f0b1616141b0835d025e20bc39e84ad02b60f7c0e0834103ce004c0ea82bf1cb219320f3c6cd0d9e20bc3d183630b1616141ab814d10de04144ee84bb09b6002c75d811a82b71b3c36686d113f20d8c1ae858b025e20bc27782d30c6a1b0c34087610e921be40b581270e7a1d6c3ae87430eb21d9439c858f0b0a0d841ab836f0daa079c1bd89bd082e0544078886f10160ac40178961118e056c75e441781aa11ac36786cd0d860d8c2c2857d06ae01bc0a6886f0a6e15d420b83e10a3a27c4285850d1571079e36786cd0f461cf43a286c30c6a0d8c1ae858b025e20bc36889f9095a168c2c2835713ba0e4c082886f02a202140f347458702398a3a0c6d10d9a19da39ec6d106ba168c369836102a6174c2da8e0103a91cee040800a8e4b105421889bc8e3b0b4416988c700aa20ba38dc6c30e2f1a043b087490df2049a04cc46f09da0262388c6cf0d9a0354386c5eb13791c26082814d10dd1c1e2d187038b62168237fc4db0235079e2d486d10d9e079c32646f386d200441e7838e8dbb161421846d58b521c1a256c16b05a613bc0928e9f0d010ede3a4870287230da42d983b686831b4c36885b30ba9079e1c2800a838307041b486d10d9e0d5c1a784ad05ee3a641c885950c9a002c1a0858f0b0a079c4d3838508610e4636a8ebd0b1e161421684310bc60e4236ac6dd03d61682238c47110d6216409e883688e311c444c8135130d12b636a85850b1e12b42f1842d021e079c25686d10d9e165c327835703820da41b082250312002a256c6d5038212b40fc46dd86c20d5c2d582248dab1b540e083690db91b8e02380f08dbb0d5c1b08e99043e16142be851f00163af42c7858508620e1c38346d586ae035436786cd06c23a6410f86d50dba262c2f488e08dbb0d5c1b08e99043e16141b1814f01aa1b3c36686dd13e217a448046dd8d9e1b3409c869510dd1b561ab8361043e1b3c3668a2515422a5c100890712021a5447042c986d2379a0e0c36106ae0b2403489b103810fe636e870c83830b2403581c085930d841a784ad038201b475e83f707e60fe416482550adf16141ab8363029e035436786cd0ade21bc2f488428adf0d8c740858f06c203b406a86cf0d9a15bc2f4880b12a6275403880ad143915be06a86cd11ea234c43c89010bfa04d455f41c18b1e16140e044ad86c20d5c74c822488e304e409988b0872316a42d0434186c20d5c112432785e2077a164c6d30d9a0a562dc861884cb1b3c366895312961a5448e40d981b21f0403b87dc81b301cc03a884281ab1b4c366858506c60d5c06c80d502a221b20adc36106ae3aca088cab1081e2892085c35706c2087c75e40d786ae0d3c2f182f681ab056c06b80d50daa036436986cd0f42163c2c2836106ba0d5c1a78225086210b44828265144e080c516806d1c8a042c08889db06f62652132c6cd0da603641ab836101ae089448285850b1e056c21687a106c601c4103820d10122b24078806d1c89056e06b80d906c20d5c4c7810e81af056c06b800f01aa1b5439d86cf0d9a1b4c4fb853901b21e8436889f50b1e16141b0835704ca10c4216836f06f616b44ed863709d612b4082882d00aa39144b1819084cb1b4c36686cf13ee1a8c06b815b021e003c36686d301b21e842c7836306c20d5c0f3822304ca01cc40480ed007a01a4005426581b23a6451e42638b5a0e42107c223038310b475e415b82ee035436a871b0d9e1b3436989f7060a1b444fa878f02b6257c31c82cd0529056e06b800f02ee035436a87170d9a1b4c06c87a103020704482820f0036079c4d3815b0015083e36786cd0da627dc18280d90b1e0d8c1b080ed101201c41318a2b041e28740eb874482b703642c7858500d610b20a5c06b0015035e36986cd01aa1b5408589db0dfe052c06b86cd0da60d8c1ae858b025e20b4081895f0b1e0d8406c80f1101226543c78111030201c4482414b8d9a1b4c2c7836106c6036407888090d9e27dc29c81690b0a052c03989a708620dec4ca86cd0da6163c1b0836301b203c4404858b06ba04bc50480311059042e36686d30b1e0d841b180d901e2202439d86ff0d9e27dc29c81690da227d42c2863709d6042c0a584ad00e6))) (q (q (ReplayFast.packedGroup 6 0x37c50d821f1411024e36686cf06c60d742c5812f105e05dc04180450b0a0d5c0a881c110de041408189dd12c2130c2d6809300e2241c0c0834081270dbc36786cd0da227e406a835d069e280c06f802f132e231c1bd8e5d1d79020e02586cf0d9a1e8c1b1858f0b1616141b0835d06ae036c077880b0106024c0978151105e21bc0e08105024e27740e38e7b1402002c0598ebd0b5e14d40f28e7c84bf16bc2ea41c7838e16b436686cf0b1e0d841b180db01de202c36986d11402097a0e3c0830d9a1b3c2c7836106c6036c077880b0da61b442c583df038e28042d3825f9c6a02ca0e3c58f0d9e1b342c28431105626f2049c0830d9a1b3c2c7836106c6036c077880b0b1616141ae8357025e0544417886f0126005c09381c1944228240698a4081071b3c36683630afa0d3c04181c0810b107c033809c81071b3c366808310de01bc2c7836106c6036c077880b0da227e406a858b06ba04bc417808501260dbc06f89970b4a097c01788c70b8e071c5208a83015638e212fc0db0d9a1b3c2c7836106c603bc405808310de024c2c580d50da227e4037835d025e20bc1b780df132e169404286d3140a284450480a90156097c0e3895313aa285430a85d481bf13bc239826902da00c406f83c7012b1bac397873681271b34367836306ba162c097882f008a163c2c283df0986265c4ee8031020a2822042c0450d9e1b342c7858b002a004c1ef81e71cc2265a041c04b0d9e1b343d18083001602540498711120d020e36686cf01aa020c042870d120d071e02286cf0d9a0d741ab886f020a040c4ee896106f60aa40c080a4837f0d8c2c28357029d049e02286cf0d9a0d8c2c2835d06ae0544154886f0206258206dc6cf0d9a1b444fc81270e3a049c15883db01b61b343678301101605b401681c70e921ba406e80df082e1d5439787150e9e1d443af86d113f21b0c0df88c700aa074441784ef03ce1a0220bc06f01aa1b3c36686c30b1e1614315825f0e4a2bfa0dfc06f0d9e1b342c7858506c20d5c0df8177086208944de8075120d071e36686cf0602202c09383db01b60ac401686d113f2035436187130ea618ac2fb80b3032e071c46382d103790c06093804b0d9e1b343d183630b1e0d8402380ed06021c443fb890686031b3c36687a30e75036e01680450d9e1b3436889f901aa0d8c2c7858b0b0a0d842b9857108e611ac40589bd01da014c0288091011e01bc463882f120e21bc168830112ca041406d42b181aa1b3c366826704d2231c029880a84bf1b3c366858f0afa17dc21f845d13a9087e02286cf0d9a162c2c2836f0952036a093c6cd0d9e049c41786d113f2265c27680d508de011436986c306ba0d5c0a981c703a2013c154880b12c209a416680b30bee16bc31585d30e9e16943a881e71d0d02ce2c7857d06c20d3c05941278d9e1b3436889f9132e13b406a846f005a1b4c361816b05a6049c37c86fb0e921cbc3b087370d020f1c1b7815303a2079e02286cf0d9a1b444fc858b0b0a0d741ab82a90986258431d89dc8383058c45c404b803a012a06dc4c313b902ce22e825701b5012e01486cd0d9e163c1b0836301de202c02586d30da215f41a781530166117406d81a304ad036e36786cd13aa03544a985fd038102ce36986d10dce054a025c6d30d9e1b342c7857d0166202c0258433074a115c06d801d0b5e39b405986d30da2163c2c5836106ba0d3c1ef85a50baa068c0ea824f03ce087c71c8a1101a628d210fc001000a085c20f809e83cf38e452e404b8d9a1b3c059880b0da60d841a789d50096009c0e082571d2216bc73741c18d9e1b344ea86d312a6187c0568a6882b71d4c3a486e881670d8c2c783611c29012e36786cd01aa0d841a785f70bfa254c0138256808b1b3c36686d113f203543618635008a3a6c417816b05a613bc340875b0eba1b943a6804b00de02cc36c880b04d211cc31580df0bee00c40178997118e171c06d89d51d5a056a06dc58f0afa0e9422e40b3809601bc36786cd0da227e431a80451d3620bc16986c309de1a043ad875d0e9a1b940b580d5014e026440580b3016a254c4ea825f08ca17f4315409984d211cc06d404b8d9e1b3436889f90c6a011474d882f05a61b0c27786810eb61d74372816b01aa0d8c2c5858506ba0d5c0a8886f0096202c13484730132070405380250046036c06e807100e600c40178907137a265c4638e891cf619420e0c0d50d9a1b3c022804b101609a436186d113f218d474d882f05a613bc340875b0eba1d34239862b0bee163c2be8361069e00a4013845d04ae217a0adc5fd12a5042e0b5812681330074022404b86c6163c1b080f1003603b2022c6350d9e1b3436889f90d860d8c2c2835702b600b404c815110de05a4022882f05a613bc38b40458d9e1b341ab858506c602640a8886f02d2056c02583db008a00b42d186d113f21e8c2c7836100a2015440588c70c9a0b44005810b00e201cc48389bd1cee01b4700821e8217035423982690b1e16141b0835701be1ba43a48713037e05dc11284311d7902660ad804b008a168c4b7802d0d9e1b3436889f90f4603543618361069e01bc04c882f00a2015440588c702da09a423982d101be1ba4005874900ca018c3898753049e06f43158e4912a5026636786cd0da227e427782d302b600b40b586350e35) (ReplayFast.packedGroup 6 0x14341a78a450b0a15f41ab86d48dbb1bd40318a450dba0f8421483a30b0a15f41ab834f0dab0bdc29086d505e214544bd46f588520d841ab82228dd31ba4375c5ff0bfa0352374c6d304ca17e434b89168dcf145455f46e585e22afa36ec42907c20d841ab850d00c6088a214c5af085115be28a8e3a885301b42c2857d0a420d8c0348e8106ae01940a783610b1e03b4366834f08b610a45588a63162e15bc0f682570db311c42df86b1163515be36986cd0ade1b6457382330fca1f7c2fc87e68db31b342e085bf16162c6c21f86b1100115be36986cd0ade02ac05688830bf2221a214c06d0b0a15f4290836300d23a0403283610b1e03b41a784290daa10ec21c8abf161e14542e082570db21f2c05787e28db302ac05688808dab1b341b0834f14d2291421b851514ba17042de825714de1ac4315c0d50bfa252a214c06d0afa01a42c7845b0b0a14841b18e8106ae01940a7836101da1b3c3668429157e28ec5348515139221844e587fb11421a4c03880a912f623bc0f18932885301b42c2857d0a4210a22b7c46b0152212409a893288d71b4c36688a9114617ec43f442980ca01b423585150a222ae421486d5158615bc2b9c6a3008915be36786970d2239344be81ed127110a628a8a250d9e163c2c28429154a103428ec10f0d222682235c6d30d9e1b344e389c9139617ec349893303da25ea20bc5150d62272a1d1c417145a1b4c367858f0b0a15f41b0835704460e8c57a842d081e2a84290851508cb26bc4d685e911c90e8e1d185b915e61194001859d0b361654035806108660fcc71b838e87470d8420b83570446119400183630b0a0d741a78af90ae601ac52b82551542053c1d1851d07ee15bc3588afd0b7e16f456f8af3087e11aa28eca5706c20d5c11186d31d7a16cc579843f0b8e23442fd851d1c990e8e03580030b3a16542c7857d07e611741d1838e8ae72be41b08357044628b42ce85950b1e16142be8af5085a103c1c785730b8e0e8c22a45c7821e1b4c3678571133915ce57c8437038e2bca2b8c5f911c617a44d0441786c20d741ab834f00ce018c28682550b6a16c420b451d8bda23c2286c59b0b1e15f403085b908ad142e48f89930bf6264220bcadf082e2bf2237caf90d622bf2235c3631d020d5c1a78e4910fe212417b81331221119657886cd0b1e15f41b0835d06ae0d3c2d785b30b6a16c41288af915e62b7c57e8417145a119457a806b14ae1174724843f06811196369858f0b0a15f41f08437081a1154214899d021e17ec492441795f21b342c7857d00ce018c57a845b14ae392421d83418d6224ea030c6d30d9a0d841a7861f0c3216ec127405f80c2000402f430184ea03b2158c56709c1087e4878e0f1285079e15d8287066204620f2c48704fa03ba0a8c4751ce5049e23e853d0b250426365862a820705c40a840b384ea088a049c0110b4a25c2047c5770af610b2043c4f30aca11dc2c9408380420312025c067080101161ab835d0b0a162c1b186cd0d9e1e8c022804b0206023c0348093010620bc2618087016627740a8886f02122584154800f1115020e04180b38096024c00d808f00d2040c02286cf0d9a1e8c548800b001e079a041c103008a1b3c36683630b1616141ab84c3010e020a049c103008a1b3c36686d113f20d8c2c7858b0b0a0d841ab808701e2202c0b68eaf105e0b4c27780930eba1bd409284c30107054404140938d9a1b3c2c7836106c6021c078880b020603540b6804b014e1b940498098811f012c01081e50562012c031821e810f0ac402580630d9e1b343d18df50d9e1b34022858b0206161426189dd0562012c03187a306c6163c1ae812f105e021c4378105001629fc504802507be2a0c1df8996810f011436686cf0b16040c2c284c313ba1b444fc83010c76258409382b10096018c03787a30b1e002c01283df132e021c05989071016023c38843018d9a1b3c1b1835d0b1604bc41780450206161426189dd06ae1c2454842b1820600340098126843f1b3c36687a3001507961b0835703ca088c75e41e58b1e1b74081c04b02060794031806900d6083e2c7858506c20d5c1074103808a1b3c36686d113f20d8c2c7858b0b0a0d841ae83570022005400b815101e20aa4097886f1016258441781031522282431d803113ba0e044cb41e580961b3c36687a31bf5020e4ee810510dd012e041804b038f1b4c36885b301bf0f34755404b8096037c02281e714d9037e025808301be0f4c1e68126838301940054127808a1b3c36683630b1616141ae8357055204bc0f384c312c220bc548810713b9037e06f80d50d9e1b344cb846f0da227e42768083072a0f1439a87490ec2012c02286d30d860d741ab85b30ba6169415481e71c42258206fc6cf0d9a265c1b1858f06c200b4077880b01a602ca049c06f0d9e1b342c78585037e10c443780731379012e04186cf0d9a1b4436983630b1e0d84025880b01de0f4c2d98eb88097020c04983d30126003c068804b03a2016a06dc5bd1c11024e041804b008a1b3c36687a30b1616142be809300de004c059899701b62a441e684c314fe277424f8a8900161264033852081b71b3c366806f0166265c1b1835d0b1604bc4178083008a1614751886f020a27741e684c281671b34367836306ba162c097882f008a1b444fc80d50062)) (q (ReplayFast.packedGroup 6 0x199a39ac59d09360fbc39a4745898a1cf415586668e7b0d5c1a7873b85ee0a1a39cc2c1050d1b8e030859d0b360d8c2c785850afa0d842258025080e100c064851f09b6002c1d8808b0dc51b661ab834f05ee1b6438dc2bf050d1b662d88361069e16bc128871b06ae0bdc0a785b30e6a1b6421986d10d9a1ce439d891d12321ac432c8b0f0b7e244a39dc21f0dc91ce636e8ac48db30d5c1a782f70b3a1b341b185850db21ce45758a9b0d620bc439983ef130e144c574849b050e04540a684708e7308b439bcdff157d1cd6030859d0b361b4c36883630b1e0d8420180210192002c045896701e11cce06a80450e3b179c087471b86ae0d3c17b85af0d9a0d845348255148a16d42d882f114a229bc72486b112391c560088e2a8e27003c715471185d20a1a37dc6cf0d9a24ec49c86e98d220fb210fc6b10c0900fe36886cd043e00fc32d8659121900fe36686d1043e00fc32e89448db32c941168aee8b7f13141cf44298d2e1a540224265802606420a7c5850afa0d841ab834f05ee14840a7842915ea2a8428a85af15f216fc2e085bd04a2099457e45bf95f22bd436786cd0b1e15f45798455086e14361d189cb0d262722214c5af0b0a15f429081e106ae0d3c17b83610dca0bc42da85b104a22b14132c6b104c907660068e2a829f089c0a78af5154214540ec8af90dd60fb20ecc6d30d9a187c21983ec829f0d5c1a782f70b5e053c2c2857d0a422ac458b82f1045a1bac57387150745053e2d785850afa14841ab834f05ee163c0ec814f08521bac1d185b308a910a636986cf0dce1bec46e43f78b3a165400a838e87471b3c366897b12fe1a444be41d98b5e07f40ef814f8dca0bc411685b5153502ee367810f12ee1a444b9407788162a92030c36100ee029c1a7842900c209541d186d30d9e0d8c2c7857d06ae0bdc28680bb00ce03b40a7845d07e60ff42e08ebd0b7e1b64117871b00ee10a41d180610afa163c053850d0176053c22e85c100ce0d841a7825507e60ff41ab82f706c603b475e86d90b7e08bc388414f86ae0d8c03380a706c20d3c17b8e8104aa1b4c367871307ee053c11786e904ca1b540ec8910829f16141ab8363029e2afc3728701107221c409a88dc8e270d5c1b180a706c2163c076834f05ee3a0412a86d30d9e3af42df822f0daa1c4c38bc9350bd224e2389c5f90fca02ac44146d5919e17e446645bf8b0a0d5c1b1814f0dca28ec38088d9107201cc3ea40bb86ae10a41a782f706c201dc053806104aa1b541d180bb0b7d143603b80a708520d841ab87130a1a02ea389c71706ae10a41a782f700ee029c1b0806104aa0e8c367871d04ca1c4c374872592721a4c48847138d9e1b9438946e984ca1b4c37485f9128d1c760fe842900c201dc1d1822f0dca077a2dfc5bf162d1c5e21485850afa0d841ab85210a1b019c111406180ee029c21483a30b361b4c367836106ae0d3c2dd850d00c2185403383f307fa088c17b8ebd0db21c3411587170e37245c2f4891a8e2f01dc21483a30b76029c28680670b3601841f9861507fa0d841ab8223069e0bdc75e86d90e1a08ac388c6970da61b3c4a385e912911c361038a2a8db31b6411588d111951b6636786d915351bd649d89390d2224ca0ecc1d90de91b5603b80a708520f8428686d507460d84053834f04aa0f842c2857d06ae0bdc290870d0e2224444bd822f0dcd1c461f085850afa14841b180a71d0210ec3738891015e2452386c6cf0d9a1b94117843b12761bd6349893880ef10a41d186cf0d9a0d8c2c2857d06ae0d3c03b86d50e22018c03580bd029e28dc55882f70a421bd438684708e2b163c2be85bb0b82115237ac71100c61bd2388c0770daa10a41d186cf06c20d5c1a78a6300ce0fcc1fe8a1d148a088c17b8ebd0e1b081c36cc2f10df21a4446f46d588520e8c1f080bb00c602fc37a820f87c216141ab820f0b1e10b436986cf0afa0d3c17b85210db21b54386811112ea17a44bb411187c21454088470d8da61b3c37d46d58db2163c1f08585085a1b3c0ec86d50d2624aa36cc3e10b0a15f429086cf0db2044428a86f88db30f842c2857d0a42163c21687088dab0f8417881108177163c2be850d08b501de03b86d500d61c340358b17156216141ab836300c6053c21483a30d9a15f41b0834f05ee14842df825101761b622dfcab105e216142be85210d9e1c443588b1b0b7e2b9c1168713922a1a4448d47118d9a035413285fd12fd1c36558842907461b4c366861f044e1b7617881e08dab01dc21483a30b360d841a7806104aa29a45318067143a1b541038a450d9a0d5c1a782f705e2232447085ff11b51b561ab806708520d8411140778dba01dc36a4701840e28ea28ec40f147501de386858506ae018c2c783e1085a10a41d1857d069e0bdc2908077021e1c44373851d0bfe1c0228ec6cf0b1e0f842c2842d0a391c4608786d3135a25cc4cd85f90dc901de1f085850afa14841ab8363029e1b4c366811105e214544bd898110a2261c46e85f900ee28ea386c0630da610a41d186cd0c3e089c380c3e10b0a0d5c107858f085a1b3c2be834f05ee148438087090e1a1a4434b89768e1b1b4c36789ad0bd226ba384c8d90d2e2392380c3e10b0a15f429086d30d9e077408882f10a2a1bee4c085e913091be646e869311fd1b5621483a307c2) (ReplayFast.packedGroup 6 0xd8412b810680c30d8c0a780a700c2166c2d7834f06c2095c0fd8e8103ee15f42c7845d0b3a1b4c36886cf0d9a0d5c08b874d0fce02b405786eb080608c411489ff161e390473284350fa21ecc3e687d30f9e0c141a0865b0f8e09fc39482cd0f89045e0a785af022e16c457782331649045e1b1814f014e01842cd85af069e0d8412b8e8103ee15f42c7845d0b3a1b443668585030614842018e4108d6124c25686590ff2045c0058e430eb512b645480a91001124e45280a90ff9060e2d780610b36053c053834f06c2095c0fd81f70e6a02242ce85950da21b3c2c5858506ba126c24c846b04fe045c327800b0306075400884c288d70d8c0a780a700c2166c2d7834f06c2095c74081f7011216741ae82831d12007471586e3023102262da85b30111041e2be858f029e029c22e86d1126e1cd4361846b10861cdc498827f02261bd46f58909103e124c2568107125d02260a780890b5e20b42be858f014e11741b0834f049e1b3c366835705ee0a1c15587250fc7053c416819f0fcd1cde36786cd0e4b1c9449d43ad85561c421d4c3630b1e0d84077800d01d902262da814f014e0d3c1b087e30b66053c04486d30da216c40a9834116260ee421f839a868316bc708408981120d0439a84db005201842cd81fb03ee0e4439a80610b3a165436886cf0b1616141d483ad092e00fc005827f1c8621ba1a0c089029e029c366858f0afa1cdc2d7845d15d61f9c1a0473781121b4c36885af02a60ee4701857d0b1e053c053845d0e6a166c030859d0b2a1b4436786cd007e1cdc235874d087e101c24986b10c9a01144a8893f0c6e2c42235c46b12151cde01f84c5073a2c3a235c6d10d9a24ec32d8936811316cc2be858f029e029c2d7845d00c2166c0fb859d0d9a0d8c1b08e810e6e2bac3f3846b0d6202a440080ef011238aa39bc14f0b5e08cc39b486f8c9e130a436c217086121ae1cf8ae490bf141438e408986c6163c1b0808901d921661558e2490871b44366893b0cb224da41cc0f5151d1cd62d98734906f147c203482f803e002a39ac5b50e691fe644f80a90ff11f963f28b248ff71fec57e480990122bba39ac5b10e691f9e572843f15d51bd62be858f029e029c22e80610b3a166c36786cd080e1d3437a47a186ae0d3c17b474d8fce1e845874735829e029c2c7857d06c20d3c39a8b1315de1d3412785af08ba2c9421f86cf029e2bf411589390d9a24ec3498e3e8e9b1cd4589814f014e01842c785850afa0d841a785af08ba095c28f8e530e991cd62c5857d09c2053c0538361069e1cd412785af105a00fc155882f0fca389440447178da61b3c38b482f807e0aac2be858f029e029c22e86d30d9a24c44a089450bf2067c575482d905a08ac1198af8905b3adc570482b8456067a404cae509922ba23fdcaf709922bca3fbc36106ae08823f3c43b087e2c2a39ac14f014e0d841a787350fc716bc12b47358b1615f4270814f014e01842cd858f0b0a07ec28f87e3055609fc2d7845d1ca61cd42be858f014e11745878b170fca10e433b47358afa161428f80610b1e053c053845d1ca61b3c2ca86d10c9e1cd45728b0b162208cc21d8dea8e6b15f42c2851f0b1613840a78e250e691f9658784c916391f8e2be85850a3e162c270814f007e1f8c2fb82330e6a2b923f1c5af1c611e8621c8b16829f16d40a74765811208923adc0970861053e2d9814e8e7b1cf47528ab88e7b144c2888ab08cbb1b4436686b10cba27ba0c4c6d30d9e03544f486931301053e0a781890e791d0626e87408e3b1a8c34e41898b62062233bc6cf0d9a270c4e28691138106262be85850e3a147c3b280610b3a166c0c48e53080a0304005875b0f41062638e8765049219dc0c481e30dce00843ad46e78b1e161421686e70a391cd6366873515d51d3636986cd164a2c6c59084370a221d3233bc67715891c762ce85850afa1c7424d87650a420084030859d00161b8c3ad859d00c2002c2cd87a10236030c20146e386c6162c1ae86e28ecb00843b247518d621a7a38ec0610b3a008400587510eb61f8c587871d16251f8e3a884c50fc6062238ec6b1008a03543d0871c8ecb1d6c3b247e380421d6c2ce80610016166c3b281e30f421e8c201851d0f821f7621b839e8f832c6c373c6b11d7914762c2857d0a421b4c3678b170dce147423247a388660e7a3d0c0610b3a1b4c368858f0b0a0d841ae8e4508620dfc00b81d502a51d962ce80610016166c0fb836106ae390c1128183001e38720c4c0210eb61674030800b0b360d841ab81f9050a0624112475b8b3a0184005836106ba388c006801303aa38723acc3b90ea706bc0a94751898a1b4c36682490c3e10cc228839f16162aa43a7c51507d91cf62d8873c8e9b37a449947498d621d16174869e8e7b29bc52e814f00c216742cd86cd0b1e15f41b0834f0b5e095c534845d03f61ac4174873d080e298c21b89cb0a2a291239ec5050d3d1cee14382271c0506fe75381be8e6b2ba454d86b10992144c4ef46e38dc60126024812e8dc71b4c36883630b160d7470281528db31b4c36889e10cb625a233bc0f7164119c621982270c3d053e1b0834f029e16bc36c8a570ce2170412886e28ce31b4436687350cee0d5c1a786710e751cd62da8af915fa1ac45798361069e09443a2873d05561ccc39a8af70992)))) (q (q (q (ReplayFast.packedGroup 6 0x231e27a868e918b16bc45ac367115316942d048a5836a066a451c0f518f5227e1d6819e91170ba4140488786f212341f548838456077243cc3e708660ecc437c3b90315210e21c83e6906f10cc1f347418b5a1d02404c48101dd10962128392900303d464d47fd877e0e723fdc1af02f51fe60d687f7844e07723f3c2bf03591f8e0bd81dd035e089c0d447cf86ce002a3e2c0f70f3f03d463e47678d4218942f7475d8b5a0e4a3adc5ad002e0e4a3a5c207081e17d23a1c0f5191d1d0600b81948e6f0f9c1dc8409071d1cbe20783e68e5b080c395c1df0e4f05fc174828905091c8e1428721851205fa38dc439073d083e0eb820e85ff1b1c17f46218d8e188238cc0611cd91c3e02087fa8db31b6406a468180823a7233fc0611d5905ae364868082d31b2433f414982d205220a3c169028d04a60b58128824b05ac09247058e5e1c12377c75d0ddd03e63b380f88aeb1d2c2ba46ed8e8615d21a2c72b068903e637680f88ddf1bbc07c46f586ce388a0aac16702a9055e0b3815682b3059c0ac40dd82da03720a8c55f02a10c060ba8300810b00540424263802e098a025c36b009502660b680988a63018429846e780523a3a29ac0610a691b8e1b38e748d970b7474446c18026394235fc3671cbd1af63758e4c81e305d407840eb82ea03aa077c17501dd05360b8814c871f0d9c1c740ed82ea03b2201c36b080518ce3698632871b0d9c1c6439386ce0e4a24bc36d092d12561b684948d5b1b2c6ee438b86ce0e2a1dac36907690ec61b483b087670da41d9449986da12621ffc36b07fd101e1b58406825f05cc097440186d61002202c36b08091a3e368868e82c705bc0b146ab8d9a1b0233bc6cd0d7d197636686bc8c571b3c356451d8d9e1aaa0f2c17503c9024e1b3809289270184390445f80da394a22cc04115e5090e2dd8242882f06f41a287270eba1c3a1d1c3450aea39a43964381840605ea1bfc72306890d8e1a2872f0e5909660128e8484a7018c070809e845314441f641f1846608bc6c0419988be15ec22c411784a60d2c12c4041822e1d04020418b88160dd20c1c49d06ed012650080610da61b442ea896f031501060208049022d010602085e300da045c1b680610b42169c2d285a3092608a41748e2b0bc601b41b6858b0b0a0d841ae8357001a130c154822509320a0c0fb85050556089c0cf871d15d901062c2857d0a4206641bf80610da21b4c2cb85d5035e163c0c1857d08aa1b3402082ab033a2bbc5758ae7153629443f38416808306641bf834f06c6060c08b836d0b1612641b0825700c21b4436985970baa174c2c2835d06ae0a1c14181f103d601040ea8e7b030e0534051851d0dce1b8c577437f8b0a15f4290806900c21b4436985970baa174c08b836d0b1e162c24c80210082002c1c083de837f1d9c38c4199822e0db4030858b0b0a15f42d085a50b4614842618498822f053c0c1858f0b0a15f408b819906d601b42f187c5037d066608b837f03062c3c58986b1161a1b342c785850afa1154585851b0f9e144452e89cb048218aa08bc1830b1e16142be811706d601b42f18199037f117441b4199822e178c0df411786fe2b940c18b0f16261ac42c5857d09c22c34366858f0b0a1154585851b0f9e14444ef8a5d0f3e272c32e80690dd6045c0d78198822f018436986d10baa045c2d2810f08162bfa1bfc14f0b1615f4270837f0bc6163c0c184550b2e1bd439b87e3086e1f4a1bfc14f0eb60dfc0c1857d0b1e11742c283a306d601b441b437f80c21c6c33b81bf86d601a42be80610da61b442c2851f080a008408b800b06fe06fc2e9437f8b1e162c020837e8cef018438d83a38dea16142be851b0b1e060c22a858b09c219dc1d187368fc72c6c2648b148fa7018471c43a38fa60e8c39e86eb086e067c32e8b1a8fa70ba439e869f0d62377c58d47cf961a1b342c2857d1616146c3a6851113951f361f685050b7e126a3e3c50509370db424d47c580c21c6e15f87c480931c6c1b6806106c6162c2be835d069e009c15f87c5035606b40b181ed009119de2c2857d0a36162c270880915ce10dc33b47c58482008c0d6475b8b1615f4270806106c6009c15f81ad0242090474047378b0a15f428d86cd0cee10dc58d873d0d62277a39ac39f0dd6067a392c19d05560a0a37ac1831c6114362f184ac87470e8c214850c829f018436886cd029d143636786cd0a190fa62f383e88dc716142be85210b1e11545628a6f16361d34119851512650dfe1bf83de8bb7127c1bb41bf8b4e06fa256c36b0b41124e1ae835708d7169c2d182a905090d0603086d10d9a380c33a41838b1e1b3403086d30bc218642be861b0492115c1b585a10b46090c2d3835d06ae0aa41b0834f03062a6c0798a768453018436986d10b1e162c1b0835d03aa0f7c2ed41bf86c20d7408b8e4503a9060e03086cd0da6178430d82271c060a0a0a7c2c10ce9045e03086d30da2163c2c585db0baa169472283de820f089c0cf40af9be62be2044c1bf0231012608c8049001501862da85b30b5e018404487a1050e0aac3f14089829e16bc030882d0afa163c053845d069e0d8412b80890e2e2332044c35700c20d3c17b8285011206043fb40618b5e0184057814f0fce381c04440af80c202240d780af0b62066c57740af80c2053c05385af069e) (ReplayFast.packedGroup 6 0x81c1018a3512b22b420d2c14f07e6165c36986cd00c2069430d818d11f61d642c5857d09c21f9436c88f90bce16942d18b051c5a2c8a36cc2030b4e2b620d2c1d70eb2165c54486f70fee069426482030db106963fb859703ae2a2437b8203034a1b662d38adc834b23ec3fb85e90da615f42c5818d0b2e075c54486f709c2080c03086cd0db2069449e87a30c3124f61f985990e02256456c49158d26076a47dc3f3031a165c03086d30d9a245447d893d0c3523ee0a786cf0b1615f427087e511f524f63fb89158b4e0fcc2cb80610da61b342d285a3122a186c6f949158b2e089c2c2858b031a12e43ac83f300c21b4c36786cd06c20d741ab834f04062b6456d8acb0c32127c4ec85eb134a0fbc48a89d691ef080c56e4759831a165c1f98b1d14fe1b3403086d300822bdc30d822703ba080c2d38ad687e7063449e83f30d4623da1f9c93d0eb206340228a250b4e2b5c1018af707e60102562c06d03f210141748a918a0a1a7249ec5a3127a1a8c07a8a90927b011435885850b46162c0c685a509721d6436986cf029e2c9c584849f13b217ac1bc43f380c21b3436886730eb207f40c685970b0a15f437b893d07e62534544851f08bd253602286d30d9e253449c43f38b2e1d640fe893d0b0a16942d385f70b321b4c368858f06c20d741a7844b07560e8412b81531c96075421883f3053124f611386bd0896287403681f691ef168c58f4759829e06342cb86cf06c20d5c1a787590812379c3588a2511ee1014033806d05ee2b1411185130df123de3ac8de7144a1ac42fb80610da61b3c2c5858506c20d5c2828de9164e1a8c2d285a7161212e424f88f713b208842fd804112d229b449e4de98da21b3c2c585850b5216ac56e817f05123afa6f3c0d50bce01123acc6d30da22c9435880450d4616942d185a7160e2b6c0bd875906e937761dc8152964b17d42d18b138d462c9a541c69111311fa603681f88e33168c2b9c46f0ae62bea235c06d03f506360c680610dce010423543fd80ce107c201418d87fa1c640c643fd8b32126c24b83fd0e32002c1c485a315051c662cb86d30b1e00a4010802700822a2438c418d8fd22c4c3f485a303191fa626d804106ae0d3c17b8284831b16642c585850fd20634261800b07fa1262235c35d06ae0d3c17b846a9643168c1544b1386ba0d5c2d685a905512c4622c8ad104060772564c5ed0d79290621c839a8ce32904338418383062c023f3c0230fcd099610b8264945b20b45344a29945a2b241038a28945b080c1068a2c961b163c2be82430482116a338c40b03ba0fb433886eb16091bf60a48b0d0df901de03b8ab0961b27ec0ab43f987f215d257fc4090bdd2bf601483b28cc31ac43304af383362bb2574ca410ce31b4c36681dd0ce20fb2570cb1501ea2a12561c2bf02312afe00b800a95730a4c0be4aa984023a32552c2ab05120a0a54dc01f053109560308361069e0954128802303552a2603086d30d9a0d841a78251049e114430c4a838b161614261849694ff018436986cd14ef112430c4a6d86c20d3c012802b04ad2976119819a94b712744a34969893e29644b4837694b3127c2484a45803e0ed251dc22d0335245621481e083131b3c0c485fb1476245217fc45b0dcd0b3616682fe947717ec51d494d8bf22532520c42903bd28ee349894889bf137c7424a258d622c8250ec36106ba0d5c1a78e4911a62b7a04bc0971d69286e062845a942b00ac0ea4a118e9a1f4a47ac43b086e2972340c7d30d01234e117822d14a11a0634086fa8dab1b4c36688f10daa234a478c6eb0da61b3447885fb11e92826100817a940b16042bc84fd09ee39fa501c53b0a4127fe00b838e93f30c5411149f784e218ca4fac33b02c5015602a82e3025d27c652c8a5b0b2527be06780c704de03c24f5c4c9073d279626487dc93c3166400549df89ee04ba4b3c96703b9251624e894493bb08ac4d349db840e077a4eac49d092d274624e86449393169c49249c781de027a4e2c30f04d60d924e1c5b90765270655c8ab506c926c624f8644934f381c0c881fd03b9266e24f8cac932f103c2058bec93270cd4143499184ee18ca4c7cc2d077e2cea4c5c48100b52626155819c930f13241ce497f81ea306a4bec433098a0ec24bcc2a305050a9615288ec92eb12041804971802637c24b7c4a91bdd25ae103807a92d30ee426283b48b7f16fc24b496787ce17ac30149638b2a0eca4b0c3ed0a0a126c4afc4c50fb9237624e8dee814b0f6c46e40a1814a000c050495381e632fa4a8c1a10ff1253e16d868e928f136c24b49458a0a126239bc4390e6d1f8e10187e28e6f1cdc1cd4943877a131c1ce494199da03cc649493f89ae126a44fc22b113e38fa49dc40b126b0fac2828934926f13141ce4935893224ce24e83789263131424b47c7898a1f1a497c2e50d1d24962d785a0923f13cc24b491d8b4a0f3400a838e923712cc24c4919896e125a246c48d06f1245e07a8c92922710dc1f3491188fe18ca487c0f719dd243623c86329217168c2d0490981ea2d52483c01100b5241600883cf1ce123be2d983cd0765238e0da817a91c308bc0ee48dd80221afa468c5b311a10e6621b839891b70abc15683a291a30f341da48cf893a0e4a466c40b07cd232e2d280150d7e0e3c27885430b2523262eb85d305ca)) (q (ReplayFast.packedGroup 6 0xa403b858f031a16142138387078a060e03289e080ef1b342cb80610da6022430c84330ae21d3c03b8a9704062ba203bc5ad0306165c36680610da6022430c84330ae2171c3678de70dd201dc4f485eb15d101de0c6851500ed171e0c685850afa14822b8c57109da2a8205dc6cf021e26bc34980ba8ae3063436986cf0b0a15f41b08357069e102c6f38af10b5a16a41108afb0d46148417b8aa10a2a27a42f586f889db14541f544658da61b3c23243c5878a060c1c185a909da103c51e44ed870616a4351840f069e0d5c1ae8361144e089436986cf0552288414988d50bd625721e2c5ad03060e0e1b0835d06ae0d3c207840b145d060e366859700c21b4c04488370c31022604485cb03050df60a680a084ab062c582409580ca027a044c183035e0634044809503fa06140bd8ad2812b06342c78585070606340448183035e025451b85a715a6094e106817a812b02540208183031a165c030858f0afa0d841ae806503ee29b41d9845b161a02e40d1809f0026075204ac5a7031a022404a8af4834700341294095831a0224569820304a902260c1818d0b1e16142be836106ae0d3c2d285a30b4e109c04a822106fa0224002800110960fcc04f845514521b540d1825086fb0d5c1b082210da21b3c5918ad9160a2be4205820311d61fdc47440898b4e0d5c1b080950442163c0c685850b4a109c2d18183035e01841e2840b09da0ecc0448adb06fa05ea044c40b0b4e0d5c1b082210b1e06342c285a5084e1e8c2c7818d0afa116c2c285a5084e043c2d3835706c208840c1834f1452018c31c85fb0bd2392c12880c3017206840508089013d13b608786d30d9e163c2be84550b8e15c41cc87e50eb10f162d3835706c20254110858f031a16142d2842706ba0d3c5658af104061e8c1ae835706c20d3c56582030ce102562d385a5031a060c0d7859700c2163c2be836106ba01041f983b308b6029c03485dd03ee089c12080b903aa00b431b809503362b8a04ac59703ee089c2d18af30b1e06342c285a5084e102c2cb81f7044e01041ca85a70d9e18e4313870f012a066c56340958fee23ac4c687f5041a13b404c8095078918de0c181af03362baa2eec5a7030601041f98061076606bc2cc836106ba07f42ee81d50c6e05ec56c45dd86ae0d84112800d0bb918de219818d0b4a168c0d78b0d0c6e233458346378b4e16941b0835d06ae0d3c31b817b159518de2c7818d0b0a1694213840b021e18e42fd86368c73163c0c685850b4a109c2d385a306ba0d5c15486388c6f102c36886cf125624a431b8dee8fef18dc1bc47a3821e1b4c47385f907cd1e3e0d7817c8e1f1b4436789b90bd223a236cc40d07cd18e636986d10d9e26d44d9863912ad18a603481f686fb080c57d42558ff6060e36986d102a61fdc1be85eb0db21e8c02282550b4e060c20585a507a62b34507840b11c61ac457186f71611060e1dc87f706fa17ac3d1870f04aa169c0c686d10d9e2b4c2d285a316022c640c1837702fe127c31d8b1513a60e8424b437d8db21e8c02287f70bf618a438782550b4e063403086d10d9e1b34361858f0afa1e3c1be89a1125622fc4dc845b0742030c16886731356227432c84e702ce0cac56e81690ec60d8c1058b2486fb06342c7858506fa109a3fbc7a30e1e095403086d30da21b3c36689cf0fee19cc1d081528fef1b3c36987a30e1e273c12a86d30d9e1fdc4da85a50d9e1b4436989f3008a063446081530cb20e844f147f7831a163c2c283828f471c3c12a86d9031a1b4c368858f0b0a169421387a30b46054c3fb80d511f223ec4d9899d074226a432c8b1291f7063435888c091f3018436986d10d9a162c2c2867301b60e8425c89cd133a26fc2058637160d1fde2c7818d0b0a109c03086d10d9a162c2f3810f11f219cc06d83a10972267c4cc86370fed23e62f3858f031a1614213810f031a1ac434888c107c91fde358814f164d1c3e2d2870e8fcb080c473470f8b1e06342c284270fca09542d386d90da61b442d1815307a60ee43fb818b0e1d230e73386ec907317b40bf47f788761bac21980610da61b3c2c7858b0b0a15f4022894d0bf229b446189b508162b344f88a0f036a2b8c12087e38fc62bc23f2c6d90dd610cc12a818d00c21b4c36787a3008a25342fc8a6d07660ee42d28b010b462c640c189d909522a120c1c18d03051e8e2d2818d0b4e2b4c58086d30da2168c58c815307720dd42f6817f0c7a0dda3acc04115ea10dc22c439995a610dc56842558b4e0d5c1b08041044206342c7857d08aa1b641a7839915a62bd410186d504aa0afc12847198da61b3c38c43998b4e1b641cc86eb086e2c4238cc0450bf2240a1ccc5a706ae0d840208221031a163c2be84550db216141cc88f10d7a17b42e38383884e0e1c1be83830d7d0e6602086d900c21b4c36886cd12ce1c6422c8673098a37741cc47118e221d42387c6a3160d1b660c68b170da61b442d2815310de2c121f9c36106ba007c50a418d8b2e063436c8040831b06341ab83610b4e08820d2c1fd0be906360d2859707e629fc22c86cd00c21b4c30c84330082063430d8a890dee1c3c1cf46d994fe0fce1f988390eb106963ac8597034a29fc1f98838834b0fcc2cb80610da61b340d28b0f0c36089c0ee85970da61b3403083f3161e186c0eb8e910b32) (ReplayFast.packedGroup 6 0x174c1dc857d041f146c06d81ed918206a61ba8b08822307f436986cf1bca119201fc6d10da6018403b85d506c2174c02083d306ba04440ea81c7007e06a45828acd04861f8a088c041038e01dc36980610da2174c1dc802b14023a6412a81ed03521b44369806100ee17540d785d30082071c36786cd160e2b8c35180450336089c0ce861f0cbe196c08841ed9d3228042c785850082071c21380770da6018436885d307a6175401586cf0b1615f40d48b09160e036c351851b09722c0c28889af13d227b44eb85eb0c7623fc365895a835300ac03b86d300c21b4443785d2831b005c0c841118742279a068c40b160502fe0ef80498bda1a72020c04900ee018436986d10baa06bc0208053844e066a020c0bf00a601042c780770da6018436885d30b1617540e883df0d9a0344219861f0bca22d2068c02b017e014c03b86d300c21b442e9858f0b1617540e883df007e0f9c1f686f5022102fe0248197008200ac03b86d30d9a163c2be8361069e115c127861f017e1a02029c05300ee018436986d10baa1f4c0d7845907022b42029c0410b0a15f43d0852100820d5c1b082210092065c015807700c21b4c36886cf0d86163c2c2835d0baa174c02981d50a620f6c21381a3070628a43eb881d11ca043c46c88e911d6239c0b6846704d213bc169854d0a560c8417d83a280a701dc03086d30da20d841ae85d50ba6014c0ea40bf805623d43a68a68809306a403b858f0afa034422b8041007e0d841ab80bf1402012411086f50b1e1614216802b0d9e15f41ab834f05ee148475e870902221be205fc0770da6018436885d30baa163c2be80d108ae010401f802b0b160d841ae8357069e2b7c0c681d107be0d9c37a80170016088c05f820e835301dc36980610da2174c2ea858f0afa034422b8041007e00ac2c5836106ba0d5c1a781a915be1c340c6801300c6074474141a9808201dc50080490dea28a2068c041007e00ac03b80610da61b442c7858b06c20d741ab834f0baa174c0688adf031a07441ef81a90e1a1bd4572804106c20d3c1278a510a6a10e4416871683530344572834f06c2010401581a9049e294429a8439105a1bea0d4c0d1005606a42078a2b0da21b4c03080770baa06340e8858f0ba6162c1ef803f0de906a60688ae50da600ac1a7835d06ae0d840208adf0d9a0774113861f12262baa0c6c0770da6018436885d3077217541b0835d03aa0f6c0c58ae281a301dc36980610da2174c1dc85d5008200ac3668a0101a2187c12581a1031a11645208a56831b06a4101802b031a1d3c54b41a9807e01843fc418d95a210e452440d180820d5c1b08a01044201dc36980610da2174c1dc85d5007e03440c681a90732080c4a886d4835301dc36980610da2174c1dc8a0101a217540d781a8831b01dc36980610da2174c1dc8a0101a217540d7818d03530e0456c418d805601dc36980610da2174c1dc80d107ce0fb421481e11592077a068c02b0082116457c8437073500fe0148021007e116402086d10da6018403b85d50b1e15f422b867f14ae14d4508403f804e00a401f409583ae234c516403f80ee01841b0802103ae0d3c1278535000e39aa015c02b00ee00fc5008ad30da6018436885d5035e01041c08af48057071c01f8a0115a6163c2c2842700ee1b4c03086d10baa06bc0158b1702f607f437b87c0805700fc015806104862bd404a81a9035e28041c08ad2812b00fc1218af5007e00ac03b80610da61b442ea8a0103422b4c10187f8807f00fc1138094807f2b9c03b80610da61b443668095007e01045858af5045a174c58b83b90c3e10cc1cd403f95ce01dc03086d30da217540d7898915ce00fc0c68095162e08b457a86d10da6018403b85d5035e174c1dc83d3142601a40128039006e048c06880c90742047a0c6c6d30d9a28c204acae700ee018436986d11c0e175201fcae714c6025457a822b06c20d3c127807700c21b4c366858f0afa0d5c01f861b162e116c4a686a316323a6456982210b42080c3bd403f94c6025457a8ae704560d841a7824f0da61b342f285350c3e01dc03086d30da2067c1558493163600fc1d085d2812b01041b4807700c2163c2be8ae10b42178417f4089930a04cc4344077831a01dc04486cd0b2e0184369809504862bd430d822703c20bc45584095831a01dc57380890d9a165c03086d30c361cec2d2818d00ee165c36986cd00c2022430d82270c3210cc368809514c6114c7238b0b15ce066c0d781839bba0e6a04ac077031a2c042c78585084e165c36986cd00c2022430d80a7012a105451b818306fa165c36986cd00c2022430d81ed0b1e18640c6857d08ae16641d485708307063403b82e90b2e1b4c36680610112186c1138182812b01dc0c682e90b2e1b4c36680610112186c11380950307078457a4095831a02242cb86d30d9a018430d81e30b1e18642be80a708ae1614213852108ca0b2439e4077878a01dc032818d0b2e163c2c281831cb6004c10b809503f1060e2cb86d30d9a01840448077008218643688183074a0fcc0a941838b2e1b4c36680610112186c03b824903060ea41e2838706fa171c142437d8b0a0d5c0f1837c8b8f0d741ab8b2083070f140c18076812b0f1403b80650082165c36986cd00c2022430d86190b32078c04a8571905e1b5a1c3c0770082))) (q (q (ReplayFast.packedGroup 6 0x58c338c56309350fde20f83f68cdb166c31dc1ad03560a0c143832f04da0b741508094843b13e427883b48437086c10e80948c7301ac22584028c6f177c22884028c53101423d86278abe11722eec5b50355172e2d681928b8f019410b81f88b7b14fc3154493842e07dc0fc8167092515f62a4857c817309bc05c80ec8b2715dc218458f8ac219da2c5c5e3066a0cb42354585802e16b403685e308ca06540c881f9060e137a2bec1c70c560c340fc4573867219da2b8c3330ced15ae03685e30a620fca2a6c55d015e13cc27882628a6b021c2b2826309e202ba298c0170b5a1d7420289ff09f2157c29d8477015d146e2f183f308be0ecc74283838aba0e0a249c013042e099421784930329141e11381f68973001400081f903ee06440ca8465060e12e2249c3070925139e2f081f689bf178c1b981f709730cbc249c26d0129040e2a5810288df151c0814465832a0b740c8445b801e07340c84459801e07340c9442f842e004c13282dd032910ae2b481628853150c05743f983220c3c0c943f380da100a1f8c42f0b0610aa1e5c56b0d550f161df83748753157c2b2849a873307ec18481f6870f145c057438389e6035a185c30b02990df6196837b85ae0d921b9c5e30fd10d96139830901290d86254837686bb05bc0b98ac2835316f40d4435788120de21a7c4f106831594057431580020e7401c819d098a048c155811e85ff09d43b242fb85460a020d1c06301c200340d182c9813a0b1618a814c84ab03c4075826f0c51092e336894e848716bc485420f89ba125a0f6c567067219bc33b41db8bc607ec0fb830904ea08920e3c3170c5501362e5804c835300a426f41898b4e063a0b3c06503ee0cbc0fc41598a7a150c24c414f8146027413a80ee824f177c0338421080500ae01589c481b700ac46540d78056049a043c02b010d035601583ca815f00ac2c9409580560d92044c4090866100a03bc5f10bde07f42048ac480c302244574045826a215a015c02b06d601dc03080450bc61682022c02b06d601dc03086d10d9e01142d085df012a1a8c591864f1d320a24057817f15b1025604a8045005601dc1b580610b420d841ab80d5044202bc01586cf01ae237a06ac095008a00ac03b836b00c216842ef8af901aa036c0fe81de81b700ac2ef8e99164601dc06d84090bea1c04009841f032a2c141448a8f022312a432240db81b61c040ef410f893a0a2432240db80560dac03b858f06c2019c009809f0096064400580b5007603ba06aca91012b0114015807706d601842d085df0dca2be2022c02b06d601dc03085a101b610a402286a30d2203542f4802b0e660fc46f38095021e0d841ab8a01044223c40ed410f8bee01dc03086d30da20d841ab834f04a21b541108e9915da17541168e06812b01dc03086d30da21b3c57d864d0ba612741dc837b06e62bc2022c5f70056018436886cd06c20d741ab834f008a025423786730cea1314155810f0d7a1bdc56f8a1d08961cd422c410f8bee011404a846f021e1b4403086cd0bee011404a82c508dd043e1b0835d06ae0d3c1a08ade812b036c21485f700560d841a78095021e09440b383f11c9607f40ed410f812a036c21480610da21b3416280450d62280447b81da812b011435885f700c2089c116822f0dd61af404a86f70fce29ba04ac02b00c21b443668aef012a19cc22584c510d5036e2fb802b06d601dc03086d30d9e0d841a785a1021e053c08886f704a2036c74c815902ce0fec4a485fb13d1059e35e894c82b31a8c3498de315d9036e2fb8361069e044437b82510da201843668675055601dc015836b0b42043c1ab822101b61b541018de1158d044603b802b06d601842d0814f0d62043c1b083570222088447b80db11e22454367871911e504460a786b10bee00ac36986cf06c20d3c74c8b270d4605644f483fb0d7a04444a641598bee00ac3678361069e17ec2fc8a0104a224e41fd8948829f17dc01586cd06c20d5c1a780d5008a1ccc2f483f107ea272c48086eb0442252c088ca0104a1043e03b802b06d601842d085f70d9a0d841ab814f0ae611bc74c80d5008a1ccc11085e907ea2402057c02b0bc6177c05740db80560fc41fd811081a3107c04940bb8896101a020c0ab07cd00fe28883ea805700fc2fb858f0b0a01040e3842700ee1b4c03086d10ba60f4c1b0835d0baa00ac2be834f0e661ac408781d5017623041c180db0a3603442888111042e09443d081888177043c01f858f0b0a01040e384270e661ac403b86d300c21b442e983b90afa056405d851b01b606a20acc10f007e163c2c28041038e109c39986b90d6e17dc03b86d300c21b442e9802b0d9e1b0c1b0834f0a0e145434889b5137217ec31385f91256268412b80c30742029c44e89ab02ce056427383f881771ccc2fb86d306c20d3c4d680bb0bf60944493410f807e163c2c28041038e109c39986b11402163c2c28041038e109c03b86d300c21b442e983b90afa0d841ab81ed021e088410781118da61b3c08888e511fe179c47e410f83da00fc2c785850082071c213824301761bdc46040bb8da6043c23280bb135a078c2fd892683db01040e380770da6018436885d3077200ac28881ed01b6062c58141ed8082071c03b86d300c21b442e983b903d9090e2c28041038e01dc36980610da2) (ReplayFast.packedGroup 6 0xd542c386950c561fd2017c04501822a540178241009a0b4c556857f06b60d542c3835f069a18ac0c283b70d56178418d836d0f1a14444e043b7876e26bc34b89bc8637011402682d301822a542fa8241008a0134169857f069a1a8c1db8ac10d5619dc2d58e54830b15fc1a6897711b21e1445e83b7030a1aac72b8676805f0114026824105a605cc2338471005e208c1f38826805f0c6c017800f141511c60ba817102e61eec07d87aa88cf011453843e786aa161c0b986950c5620a218dc1af02ea05cc0178a0b00ae001400386d68183011402682d301820114120804d05a60c6c2fa83b790421a4434989728637011402682d30be618942bf834d0d560c6c33b431d8b461a0c2e9431b8b6e05ec0d782eb8b461a0c2ea42418b0e01342c8842702e210b400a817500ca026c0fe80450d821c8c54a404d808a117c03685e306e610140fe840905d60134060c6e5158101362f1846b06d615fc2c8804d1532090422e85c1121501362c8835f0812178c235837300da0dac2c3834d032e095c37d80c1009a2afc436404d86d605d40b8835506be0894042804d15461bb41ba42eb8bc601b4202840906e607f4235845f06d6011430a85a10dca168c56042d3955a05d40b88409105e102c05086c1106e2a8a0a4c43b07cd04e60b7857f069a052409c86ab05a61a5434988b085a72a0c448413982de01140a486a3158204e42f485e706aa16442c3835f05a60c6c4488773111a21c443d869105d6226218dc16f06aa16442c3835f0d2a1a4c3bb889b10ee220445882eb8c26183c30b85a10b5216ac213845f04410b4e0b7804502921a8c56081390bd2179c0ba83550b22161c1af822706361a5434987770f96226c43b88b105d60b4c450431b844e05bc02281490d462b0409c85e90bce05d41aa85910b0e0d7c44887730f922234438869105d6226444782d38c2218342d085a90b56109c2358220829305bc022858706aa18ac09c846713fa15fc1ad835f069a22bc44b852d0d2e0be445c86ab0cee0b4c0a4831d06360bb44428889153e185c337849b08be27042888aac829305bc0ba87d104d205941a283b7029201c403985f485a705cc0b7881b058e0b4c444813d116d0bae113817502de10cc2384139808a05bc0ba83550b22161c1af862b0a1218cc29c88af112e1f4434b88b9027218241758471110914e61af859102de161c1aa862b008a1424319857f069a1a8c560855511221dcc3488539113115562bf816f069a1a543498777116214e633b86070e0d142644988ab0d2a22ca175c16f0c120bac4534471819611c2233c17102de0d542c384670c5620d2238c0ad1485119e0b7817110661a5441842eb86aa161c31542b38afe0d343348676827b15fc1a6866b0ced04e62c8835f0c1618ca030c2870cde126a022c57f02de0d340b980450cee0184335866902390186022858706aa18ac0b7817100c20acc09e81390d2a20d2159c57f069a19dc32b86ab02ea05c429c82b305d604d43dc847308ce214c304884e85670acc287850902ca11c229cc16f02e2225409a885485d705d40b787c908e6119c4498609111d0ace0b7817102e6203c09a881680c315fc1a680450cee195c355858706aa18ac0b7817100c20bac17785390566219c09988ac85671b1c32b817502ca05c436482d309de05a43ab875f0ec63ac44aa8363102211c440c81330ab215543de886110c60acc12e86170cde211240cc5f702ea05bc3e5810904ba22ac3058880902317dc0ba816f102204cc3e5810908ce22ac30488a0902317dc0ba81710f7a042423388650c12218229cc58706aa18ac0b781710a721a944344539826614e445746c782de05c40b9881902662042238c6c905a613bc461816880c317dc0ba816f02ca05c40b988910fda2614428882513061b1c29c82d309de05a43af876112aa04244c0860912f615642338746808b05bc0b884710b0e0d543158061008a05bc448817102622142030c16f02e21a5c3498060808b05bc0b88691008a225a41bc17502e20d541af8221044a019400a809c905f2ab42078a22905b107c00a83fd080a18e406a838e903b03cc07b8c988ff715040a647f98ff232742508d64858b150416247f9893e128c64947f785e60a123f4c2df09fa04ba3f3c5e10c390fce2f183f28fcb09d407847e38bc209240fd47d79d2a0e0c4e147d3876a11dc74247c1880a11d420347a3853e0a123d0c3cf14891dee15186548ecb003c4b6475d848a08e404a4425802a10923acc28505aa0a1a3a6c41f08010dee196819506f623b21a7c47502b2126c1a784988e7b12bc35f473b8bbe101a131c36704c50af615e82868e6b00346fb47338b6222d238cc5b3079a16942eb471781420884387c17502e2004c04e470d854623b2384c63302a51c061dc86ff835e176237dc17502de1be6012844b018d1bde14986448ddb2a9c1df8a0a8dd705bc0b986fe809b05d40b9800d00ae013402c46e9800e3952372c6a30be91b5e005801d14151b560798a0a8da707f40bf46d185560462367c1af033902e623d80b8819b0b7416a81aa8197032c00280cc8d9b0f4c00f83b28d870a0c1838286821309a423981088d7b0db41b4836b0aca115c2c484e08d7313cc270446d88da14bc3764681803a048233fc67f050e0cc40b1867189ae19c233fc337022a)) (q (ReplayFast.packedGroup 6 0x100c28b851908ba11ec3078c6d077e1c5c5a4473d85e2378a38bc00d05930b2404f460f8b2e0de420480710c13141438e82e90509123e24786090c1e1c5a335cdef18e1123e304866b091e1c5e63b8c1f0df70a4c30a448f891e03d461146e180520f4426983b4891f1654370848f005225a2335c6fb00ce19ac363c377077e1bac5a2466b8dc2132409c86c68c13310c07a8c12870f14ec2a18404824f049c1c3866b14b6163e304858f18ed049e0938387062e0ebc2acc4db0ab11a5e28283e48ab3165401484c107690ebe3078def18dd0c5e6f78c66824f0e1c2cb859500ce1bf418b849d0cd61124093840708061c8c34b83af0aba1c5c2ac46978b2e165434b472394d612a451f4717815e132c24b45598c1229ac2ac4609893e1822335cc6d0952306a18bc3870cd60c5a37dc97f18d11a5e1e885c9015e158430c466b8d2e019c2cb866b18da11241ab84028cd7165c03383790812100c22486eb168206d433546e18b2e0de420484910a0a01c234bc59700ce293434b8c4a870f0c5c370858f070e1bec63b870f927631ca37dc49d09521bec2548c1f095212741ce8371093214141f58c1c870f163c24e838718ee24c403386f98df20e721c3c49d0b1e12a451f85970dfa307c24b84990aba133c1c346fd80ce110c20d84028df7131424b8c1e846f133c24b41bf837e08da370c6e11bde31cc03383770df30efc378c6eb16911b863708def0c2a0a4c60e46eb8b320762370c377077e1854033859905261b5e0ec8b388c1f37bc3074507836a238c0cd81fd0a0d1b1e07b8c38862f04e46228317187e1b1c24f8a5b18851b1e36386108d9b10cc1db46c7987e291c2cb80670d2f112420184070ab300a43eb4317988e0c5c62185590cb312a460945598c22019c32c8558869f0d3c2034659898a126c28286a30c7e196434c45598b2e156218bc597093e184403383168d2713ec24b466f8a7602ba335cab9183519a66f78c728caf007c1e983b48c2f00a41da44c187720dda25fc4c10b0212fa30ac37910721912309c40b110d18466f78c408c1f03d460e41a9889206a2306c3bf06ed108621080ae8c170e0c20346098952307a2f3cc5d18b2217c24c410580ce16642cb80710806041405045c18af2147a2c7c49f0942308a2acc39f01120de22aac2b90505153e109823b03ed061601381848a9b019c416446d82da11b21bdc5ab06f5137e03684de8a730d9c2a6453586ce14d20edc06d03b514c6298840284ab1f9412a431d8b620c72175c5b105d514b62d5877a8a4b0f5c39e452380d61be2284c0670e9913fe10381dc85a7178c169447186660302235c0690fc5119e01486ea87cf01ac37d43b78b661b32125c4f504950c7e199858e838f15240e3431b8bc611aa02ac4ff00a90c5e264839f14b2022424642fb8d620a1414182e905561d443e3866685f311ec07642d380da101215ac3170567151431542418b560a9c0c74185857e06140668282830b0afc141828702ab0c1c154415185e61d7209ec5250aee148a09cc2c10505042e135824e820b11ec07780ed001a002c051801f02a1036608582b51d621bc2065c59b0b2a10641c78477080503062b086aa813301ac22e83fe80e705bc0b98001023501c6033840480c308040bf404d88a21cea022c6b10ccd010625b8498805f05c40ba83550b0e01140178a9f0082013403881fd040602840308a9480e300bc1aa835f00e6088404c8071081200bc1aa835f00e60884022804d0e1e019c556840b15461d6c2d68009008215fc1ad81750b0e0d341f185110c56270406084b70d5619dc56085b70d46168430687fe80e301040b8817501961fac3f980710f75032e017835506be01cc110804102ea161c030c62b01320184060c0c10d2a1a443f840c18fde1a5c4054061818202642c383550c5615fc1a686ab00c219da060c5910b0e0dac1b3842680c316dc020804502e216340ba858702e6030456086a30f7e1ebc0308a71097a041440140c186b60d542c8858706be0d342d585a10bbe2ab42138511138212dc32682b309290266022858706aa18ac02081750fda201434986a3100e2b042d582a305f604f4327407182720c7c2a7804d00de01140384073809a01bc020804502e204e40ba87d50fb21edc18f854f00e314b417c86fc809b0114020802f06be0d541118a9f1446081c0ba87d50fb205d41aa85870c561a543ed4041808a00bc54f813900820134556807100ce01ac5118a43040e0302038c40902ea05c41aa858706be0d3420284010bbe18ac1e58717153e05d40b8835506be288c1118073040e036441f8691108101362048a9f02ea05c41f0840b105e2a8c050801503fa02740318184808305c4022802f153e04e40ba804103fa080c1038a951446004c026809a8083011409c85910b0e01c40658aad085a01bc1f580410a9e17cc04c86e113f605520c2c0c11485032e022802f153e061452181dd00d605d40b78227019603142288023157a08b454c4185808a00bc54f8139018302a40ee4071808a00bc09c835506be01c411188e511b20d542c3862b0d2a23aa038c17502e20d541af80a104421c3c026c06300ce290c0208aac805f00bc1208171008a0134169817506aa161c0fe80a114460304038885b109a1a54315885c818301141208175009a0b4c3f587f302ea) (ReplayFast.packedGroup 6 0x18ee2ce80070c75130e2cb806509861fda419c5b30b410df6141828503260df40ca42478a761584057423b848e08ea418c8310a2614546e848319a3a144468d482f85de12622e5c0170b9520b64168d030a2a367a416c5130a2234023f8c3870fe120a629e83ef0a41209e00181f6904b01b42f181f6904714f4290418f854616ac0c748218d46190240dc20f09ba0b0409c88198d02205e3f4811c8fcf16dc3f34809901204f2408c6a319ed203e67c86b119e9170629d85c10979202e4058d911b2a128c651480b9016266c654480b895212846d248098a3e14f41f94807866e0a1a0a6c5470299201613e80ec90070bd433b47ff80020a8c141837b86f60a123fac497000216a41c147f3813a11ec05a814e869f166c1a784048fe313c41a04383870639c2327c2d505b6193a1c1c393070612623f7c56109351fb63f68d88885339c41c784f108511fb62548ca08fd7107c1c747e39b5e08cc6bf47db845608bc6d14723893e1c8a1d7c1b5075d1f660338bca87a316cc1e847ab8b461eaa2a7c0650a9d1b862d986e08dfb177c37e46578b66195a1aec02706b91f5e00680e10036016a3eac36b004a052a3e8c36b13751f261b48e0c847708ec04a47c7886210021ffc40907fd1efe2248e948f77120c4c8449380ca124a03fc07f00b51ee60e8800f03250f9e035844b004a0f9a12cc44b04b1146e012851a8bbb19f42ec41c38386177213dc47f04f51ede2ec827b84f618ca3d7c5df1ca91eae341864c8f1b16c428647858d621a623c1c27901dd1dee2b3865c8ee708ac63a473f893a1cfa3b1c22f03c119ce2b386aa8a8b1a0c305864f0a8a12ea1e8c3d10d12174a1f3c3b307ce3a121e5c3cb0ce51d7e2a3814e8c171a0c32943e787ce112c30586388eb7089c174831a8eaf08b44d34755842e06523a6c6830ce50ad632982b50c9d1cfe14486548de3169c37840b1846602c2391c4a9196d1c5e20588788e1f038409347058e0a1cfa384c41506f11bee2d18cd08a37112c1f3851a8de3168c6b743cb8cf20ce41e546d784fa09ec02d46b78b46356a356c5a319b119ae106817e8cd3168c69c4659882a083403e4615840e37e2308c20d1d19111e2508446837b1ab40de87830ea9152e1068bea888f127c65d442789521bea20bc43f073d0ed61018e8c8137038404d43af851205f21b0c3bf06c10e862bb858308a908861df839a830b127c2508cd0824f026c04f854b029901de0c28076820b157c5014077824e01dc0828a5b04410d5e0338421015e110420142218512088414480670dae109c1ab817d036a18545a443578c2a3142082c58f020a0a24110c6690c2a1842082c58f020a111c03385970b2a0d5c1bc840908060ddc1dc83b500020ebc1108359082d0d5e033859709860aa41ac82dd05c20d5a082c0670b2e04141bc82a908120d6416e82e10742100a223c067084f166454d4317982603cc613422184420c5c35b43578b2e0d5a20bc59506de195c154834706a60d54188830f075e0ed474287d307a203bc09780a1088e109c2bb816302350ebe000801f075d0d5e1bc83570812112420143578b2e0de41bb84090772105c201410586a60c4418783570209179e2cb82f5050e0cd40fd44c385e60c3c0fc43a188820e842248708880f101c201855d0a7a147a223c4470841129604d88090145105e486815280ef061403b43af86220c3c335835306220c3c077809a85df13c4261428b8806157c28f42618b06117203bc127075e01dc130870f04c20a2c254849d09321414144859702fe07f41778203182d0bee240842685df019437c81f88517127424c85050cb1098624e84990a0a0a24145826118da1a8c0bf82fb0d390986145806705120984628817d036a1bc2130c49d094a129c14484970932141420b84c5091205fc0be839f073a07f413081b307761c5c105820314aa294c2f38c2b05de1a8c1d185570d311c5e1b986f985d21c7220bc4c51496293c61486a302fe05f4320869d073a082c10482d105de0efc20b4077824e01dc37c82890c2a19a237cc12705121b5a03bc12705121b5c2cb86f906f205fc10185eb0bda01dc62e46f9824e0a2430a46d7988a1b1e3518644875f163c1d780670b321b5c3638c688daf03d460d860d0dad1ade11089c68d2f0cf433a466b8146120404d442188361082265c5950996087424b46599c16310230bc3bf0315183e20589128683101c3e083408c1315dc2bc84c28ab3160c2c484c2892b125c24d853b0985123e0f28152882707f41748372824f049c0c2c59503090bee0fe820305d20dcc62a4169857e0a0a093c12702d2127417d858f082631e4639848f128e31b2247c49d086e1f741cd84c506e21a5c24a441394b612a424e8413092e131460d87dd1839104e24e8c7118d6125c24c84c50a0a0e741b883ea85f7163c52d82fa862f11ec04f42fb893a0bec24b8c6d00ce131437c42fb893a125c24e872300ce165c24c85170a32133c057841b0806019c2cb856508ba18243e0428b8cb231120b4c48f0ab2049c247860f0c2219ac18b866906ee0ef41bc837708d237bc30a84130d46298452f828b0c7e0a1417d82e902d21a6c3b086b70e8d183e24781270e2e019c2cb859506f210241bb807108060ee428b85190882183c53580af0996185a38bc0670b2e0de4204837700e2))))) (q (q (q (q (ReplayFast.packedGroup 6 0x19da0adc5a510f638a438c800105ca231c468410989e602ba06ec10902b603721bdc37b12f115fe2ab84630e8d15ae1eb86be8a03158c0b1447384d22f2c1038cea828312040a042e78a020b9c34740dd88e603720d6c1ad040608345fb41ad97c6081c6a941ab989e1f6c6c240cd835a06ac066828707070c1c197809485b316d401382bf0b460b641c185a08ad312bc057454d8b2e166c46445398d2a077a29ac001000a100c06a840482e3177c20f817086b712dc1ad40f188f603c2298c0f716b5137e2b484e089b313e448f44cb88ea027a25cc84f02c5124e1038bb688cf1a8c64e44478ff2358c6bc84a9193110a607b8c7e88471c8c6d684a319610b462238db084d308341018bce82d70b440b540dd84d203721c8c55f072104fe08d812109fa04fa13fc27f103110862d986e709b604121f2c5e10d550f0e23a83d5071d0d7e2b2838f08ea0d7a082c497020a126a1bec4b70699036e2d2838f0846036a1b2c4f109c10d361b2849682df0d346a985970b2a22d46a8816f08163554204841517c2019c20184330dd608845bc434d8b2e165445a8d5102de102c6aa8409082a2f8403384030abe21846ab85170dc20d32017c02f06f90dee017837a878300bc3ff4383805e18ea1b2c02f070508ee017823a86bf00bc214435d805e1fc21a0c02f06810d6e01787f4869f00bc1a74247805e091a1abc02f09250d560178420869b00bc1ab432b805e15320a8c02f02a1086e017821a860300bc3ae42d9805e19b20f7c02f09bd07560178364837300bc29c418d805e12e20c0c02f0a6905d6017858482e700bc2b54171805e14c2015c02f0055036e01780da81af00bc06b4087805e021a06ac02f01a902be01780ae812b00bc04a416f8a0a05bc6aa817107c905be35b86a30a0a05cc6ab81751aa605bc6ae85970b2a17bc34c86250d5e1ac453b8d5882eb05cc6ab85970b2a22d46a8817106f212742df41738b2e165445a8d511c5a1ada0b8c4330d6e165c2ca86a30bde1a6431286af0bf218646ac416f89b2126c26c8029005e1654742855f0fa6125c265866e828710640a181658006100a0a1c3c90832100c1c7800512c50136035804c828302443f240ed81da0c04422413f85b204ba09dc5ad031904d6008814a8267192c1414107886e1d3a039c00f10a100c60358636805f00bc018801d10c900d6119821e806305bc0b98119055600c403983b902ea00d408386cf00bd041e01786d4806b0aac018802f00e60ee40ba8173033a06bc02f8a0680630d74438402f86ba21c40178035005a01cc1ae88630afe05d42c8835f069a05cc2338aa70dda041c5518a4311122af422e8257087e08cc40f80310fbd00d6433802f805a01cc0998467006a0d540b7817300520464233836900e60ee41ae88630afe0d6c0ba85910b0e0d7c0ea85b30b4e0ecc28f802f04fe386428685a1000607bc2f08a1a806b01cc2bf817502de05c42c38173006600d43d287a7026a147c3d6413380e6218c2bf817502de05c42c381730b1a04ec01981b9006a06dc3d287a7026a04cc3d687a90a3e206c40187b10ab60cac0a08acf0d8204fa0a0c6c500e605941df83c3078205040b7881b14fa22343588a928283050c0a083a2827704ec1af835d06b600b436881d510c605d40b886c1020e03cc50f80d3147d04ee1af835d06b600b436881d5030205d40b781710e1a1ecc09d87bc8e1b0d7c1ae835b005a1b440ea817502de060409881370f950606431857f02de161c0b98181033a066c1558227023200140fb85e30a411b461aa80728b1b01cc0da835f06ba0d6c016817703aa0d560b7817102e60d54018880d026220521aac17502de05c43da81310f8501ce1aa807310dd0d56233835480e705bc0b98073055624dc08e407386ba01cc4428a7480e71b440b78173073a131408d802110d60e7426288870da22204039858d01e6067471281af036a2a1c4468a730e1a1252446c863151a22262f088c4910f05bc0b9839d098a046c00e8a07110b03cc368c16f02e61b44505801d126e046a368c881156a0db40b78173073a131408e811b05560084521835d10c62a640ce8e25036a2af454a85e11391041e431816f02e6008403486d1020d21b60da817c90d300443e8435586b60d541af834d110227040798a86827f2a0409f8a3290cb1b54503486382ea05bc1af834d06ba21a4431802100d6020c43280c690c70d744388863069a0d5417b8287055620ac436488181ea03dc538410782ea05bc083808290e321c453a4385870a126243dc3cd0d7d1bfe2d286fe90ef103c10386e48e4b08bc10f4181835e0604392487181e62a62437ca8101e62a9a436ca4310d703cc51f48698afe0d542c3834d05ee1484017486390c629ea433ca7101ea2ad20a5c36b02952196228825090c703cc54f486181ee33aa3dcc5a70f71052e00d814a90bf0ccc17b485d8a8612f242dc5a50bb1215e2a3830a90ab0a8c2d5865284eb16b400b81c904ea017a403c331100d1fde03580ce835706ac13681ac8a3b14742de87f70c55214e27b84fd092d03c613c80f090a3169c46b484f866e047a426c021023d212e00e8118908b09bc0fb4805890e2012420c36d1c5520fe032821703e520e610881c903210dee151837a906f09cc4fc427584ea064241aca7901e62a723fbc4b50931) (ReplayFast.packedGroup 6 0x6bc2ee86648607141445c8d2515562abc15582ad055e0a0c143828905d214841ce869f0a4e0f441dd83bd0d6615d40d8836302fe0c0c34e48bd89b60876014821c8c6318c40a948b9884234ba304c609140522de15f89788cdf168c33748b38876233227fc22b09fd1f1e3e3849a91632f4439a8b68821315740844723886e1b62100c2011c4d13e626780ae899b11dc27c44b38d5e342a1e4c6711405050e1e48441028622ac4584493899a146424c4341865e124c17b42b3861a0aca043c067010e0c4c04f848508f61c8c1c74087895e12cc24d83410a12021c458c597071d16161c6839308ee1612187c30f05520d6411248af87aa0e2a40ac445102922b64568233045e360a456cc4d045a315a455c0010006100c2cd83b2897b15dc2bc84bc914f145c48d48a187e60354169489d8bbe100c20284430cf1226e2d682648ad3150c2b44899804203221d8c0250761225e00f83b0862712bc33c41c7838e18ac18987408f9f1a8c63b47c38d4633423d3c0110f9d13c600e805c875708345e042c589e20b121d3c067002a002c1d583a707fa165c3f54561840e15845f341d583aa0b520f7c0af070e13320eac2d705e60bd40ea81ee8e0b14fc3264425815e169425984248c730b8446345c9879a0e1220ec41d0f8516e603587a682cb0e2c1c9847702c9051e3828146895b18e429e80ba8893102401f4295893a0d320d4c5df0b72112457e81a9052a1724256489581ee3202449c0f501ee322a448c6d11a21223e2ef888d86d6242a2b0c20d04062fea14ac4490b72177c30e82950ac20b9233cc5190cf1221e661888581e63472440cb6f01e62d6a43dc0f718f521c607b886f81ea32023e5cdad01ea32c23dfc0f508511cee07a8c8c8c6718cc5d6820d1879158622485df0f9615843df80050e7521ae2ef88c481bb03742f94867881617d242ece7110ba0e3a432c1390e720a6c431c2f50129209e0358031009a114429e884502be147a2c2c5970752115427c8585093113e61c384f9015d011e02382548daf09dc41386d690c315cc40182868c0f145438e424780da0d7211ec0f31779071624b849b0b620db42d18707047a030434184b10c0e091c1ee85d280470714011472b84021caa428c2e905a9213e0068838908b0084067404f809e212a3f3c09112e911c616f812e863f11c418f87e710bd0b5e16b82dd050520e61b5892c8c2b103c30a4833870e13e440ac44f015d1fce17887628fc7107c01847b78406238213dc5d904f6174a3aec7b70ba51c963ae872518911d763f1822b045e364a33cc517015d06e62058def06ea12741dc81b885d719f40a940c18d0608f433c8339018109be317825e84d709ac1378126858f1a0c2d185b105d6176424183de81b30b1c06c45458b461512362c815050505062f081408aff1b142bf46b7800a1fca0c0c011030113a62d386b6816f15b405b41a7803a1d72092c4e90249008e01181a68f5f0dac3d747eb802a1faa414c55f10511e8e007883889f70bcc3d1445388a613ea2dec30d0b79153e2f0854e8c171a0c2d1864d0626182a40fc6790ace19d240bc0950436072c09d4815803a008424b867f102d20362f183fc8fff1a2c04a47f9841a238a3fac11704de059c12b47f186760cd408c4633840618ca3efc5650ace188a3edcbb901e62f323e9c0d3082a25aa3e5c5650ace1862268c565015e134422a47258e4a31923d5c4f702311d9e662822d19611c961168c5289270d4c12843d9836a28ea18ec2030925098e21f872483731eac3b3831c83030f6413184fd00b105ce0b98419083a06e40c0845e8f8f0b0439c84dd08e216c433d4685853a0a8404a4633840e2eaa2aac1fd00e5154e14e85548283092403481f70282032227dc02513850f460ce8aa502f906861368335034209420adc5b3079a16942e983d10d0a13ec0ad44b980060df62d4837c816f0da41b580b708ad108e25c811a86531b14194855307450b4621182d11b8d121e5fc820317c909f6243827d0b5e18ca066c027057e033206dc01501b51f0e20c80ae8f5b1a843d647bd8a3224fa066c0cd05051ed628c857b0aee126c2b287c6828711040a146738cf219d419986728f6704fc24b42c5896602ba04fc09d058a027a3d8cb5301e62d9a3d6c7210ca91ea60798b528c93165433c864905051e9e22284028f4b047c3f48282870b16a425b838b070a39c23aec4cf025a047a3a6ce2f083e019c391c597080505c603381708e1b008437a46ed887208a2375c5b312151b9e1fc82228dc3145470546d5812a086c0e581908da303cc65b46c198361afe0798c2e8d5f03cc65846ab8ac61aac28f813d00d6030c29e84028d57158c4fa40bb80d602ea10ec49b092e3a143e9855f0a7608740574125858e04921e1c5a50022195c05286f3076e13c42a18565078602ba337c369106519b6196819503260b5c0ea423d8b621d320d3c23d034d093e1a38353049d18ee20a82070be90b5614282d5050d133624c84970a2e13340574637882a0f1216ac2d506360dcc2c5802a8b7f0ee401c40f1810603c4067459188721f322c6c43b043d161e1ce84c513aa0dda044c39b01120dd217dc15905f502b60cd80ad006d161624b8517010d0d7624d835d09310cf633f881a81df103c372403d890a00f407740a3800a000405142e5867a)) (q (ReplayFast.packedGroup 6 0x2ae40be8323055a096c17e80f906fd09ee2d28367026614a414a801107b602940498737093a102420b888912da09ec6088c370cfa0a4c3214417882e345463f85398d461bda14acb73169a184414986a31656191400a82948a53320c5b58d2b0d460a4c4e880a482b7037c02e85a506ce056c693813316de004404984090e6e30cc20b896d1a21105e20b83ea82b7169425b8041123202942ae84c50a4205641c583b902660e745b540df82b6037c31283c302662dcc5a686a30c2217bc59584091239056e1e1815b079f04cc5b7415b879a16941ad84b70b9223bc414838a821f228c08740df8e32037c0ad892e876710dc114410f99e60ebc02e88b5076633dc40883cf19d6178467a880f0f0a1a6c28282e90932043c14243cf8e96227c5e5870d184d0ece2d284b712320104262855d0a4205641c583b9079a0e74677435f8022007c3d083cf06be0eca1f4c1b514110f8e24c85051bbd0ebe1d7886f075e017468e88bd1a3233f468e8ced06da348c1f48505093613143ee839f0e36347c21983e3185a105c68585e10492188c3ef8860882f080c20b43e99c7630b41f48d1f0a52342c2f0846b12160ba438e8d208a53080c1f588e3081e22c21f4c6b1086e1e141f48600879308b41e4452781ea320a27ec0f51906124628884c9130e12441b8803e875f0ebc269c61300b90ebe02e83af1a7622f4696840b1a760f144218b7518720db4199873517b90f7621b822d12cd0ebe1d78d0300ba102c2108cff078a210c5b28c2906da1cd41998bcc875f01741d782ab09a633cc0b58b6f07ba349c0ce81af0816210c1ba8c3307721f5c5eb86d907d608341cb85f50d22199a26ac40b10850ebe02e83af09a60f74693840b06ea0f1442183b916de30cc14183d1051206bc0bf87d7041a2f5a269c93b00b9076603281d8875f0ebc02e44c7898a13061dc839c88e30a0c143830705ee0d2415444699c16105e29c85f487bb00a438b43c9886e087a1d7c93b19e50cce2068934866330bc5b5873517a50c0e2138c8685f31a8439f42758f3e340a0b5c1b5033901760b5805c83031b943518409119e191208dc01109e204b442e40bd8e6616c405e8683060502f640f8332810300742d68011079e2414379885d09a6060427e8897010209d408d80bd05f10ca600b837a86071a1c15442c5801e0dea0b5c0f5190904fe1df85da826706d40ce8aa510d902be2d3870280bb02bc697813f02d60744039800f06f6125c1b6801d00ba024c1ed8097011e262c2b4405d893604cc02e413f9a5e02bc45c8d2516da169c642813f1a660d8468d801702d6125c0e9c49d005e0a24363413f9a5e02bc1e0816b0936125c5018563027d02be697816b015e070e24d84970792206a057c36319e234d468080af1a66070c0e98d1b0022024c1ed8c8505261e3c69a80af1a66321414981c31a5e0db400e8e2b09e2016c173808102a62f54402896d00c2343a0e9cd011a6a02bc181413389b2125202ec01d06da01745028494815f02bc0d783d0815f070c0578d2f02d6125c24d853b003a04cc0e985af1a620b1400181050a4238942b18c310236010c06342c5815e34bc1b68de11a1e25b47128c3083a722e469284c7038602bc2d18d2f02d6246468d849b0a0a125c24e8aab03a61764325828505d20f441bc869f06ee06cc0d88469033e1a7413fc6a50d4e0ca20e9cd2f02d6246468d8497093a1302099c1c3015e04cc2d782c4826734bc0b588b91a4a04cc24b40af9a5e05ac24b84b1093614ec1558283050e192c13f83310ce21a1405781d307ba18c20e1cb6d036a06740b58d2f05561b143d28496804f009c0e1416b82d60d8e2da80cc82d734041b18d1b075e1314238816a858b0114698416b9a5e137469785a5117234940b583af058a33c400b802f098a18e421e42c58b4a3214699829310da05f45b681af014a024c1ed85d710b611fc12582c50506135431c43af855634bc14182890d8616940b58d33075e005c1f2c34d093a1b1a1d7c28319e20aa416b82df075e2db41ed801109e10ebe1d7828286c734041b184c5082e0f94238c5af0b6234c40228d3487cb105c2d3816b098a22e469283e5049610f61ce87010339105e69788b91a4a13141b682ab07ca16bc698839d077e2db420b800f00e630c44b681fd1c4e343a1f2c16b1a5e0a0c45c8d2509ba169c2628639073a0ee41df85d903a22db21b1ccf11a0205ac181cd33084e32120b5cd2f0b460c0c2d785b11a6234d40b58d1b096e02941b18cf1002e0d321b1cb6d036a34bc0ce84b709321414155871082d70c0c2d785b102d633c469883c105460dec4bc87b90006004c15581151c4a30c40ce819f035e089c0c780c5019e11ec3f2416b9a6a131469880451172349469a84c506c612741ce83bd077634c431a8aab155e0aac14382e90ea219841e883790a5205ac1cf8761087a1d1a1b1cd311a5e0d8c155804486c7126428287111a610c0e1818cf1098a22e469282a306f61ee400b8b6d0ffa346a181cd2f0606137469a43338cea0ccc1f2885e86070c0c68d8d2f096e02945b681b5099e262425b84990a0a02941ad82830d860a1c23882e903ce0bdc44487511a610c0e45c8d25098a0c0c099c39d0772168c1e88363035e0aac09985d8860734bc26b88b91a4a13142d1849906060e741dc836387a2) (ReplayFast.packedGroup 6 0x8de02680310a32106420e8313046d0ff61fe8cea8fcb03dc02e47c781ea325a3a6c06d1c55161620486e4810f107c00a80870b0a1d323d3c36b1c551e9640e8cf28f4303cc5a74035887e00d23a1c7431a951e7e26e87c68f1f1d2c674477b81ee033a3b0c40d007d1d560798cac8ea7145470f44b58b4612d415086548e9703cc647474781e6033a39fc0f319411cee103820d1a851cde00987548e43081c71341c9839238f238dc4a90e111c66079805c8ce319c461c470585aa1c14123471785060a246f6471585e238fa32ec77b0fde1972388c2f119f91c1617485050ea11c0606780f3192d1bfe2108cf48def1454379c2f10e39182624d8609092d1b5e219874e8d6f169c1324691832620dc0ca40b1887602c2332c89f1ab512e633284b9033919d635188668ce303cc612466781e6328a325c40d10f11586009837a8a93103427640c18b62030207cc5a901f10e3e450838e810f0054043427183ae1582135c2710dad099e1a9826a837b099c0de416588320592023c485008d071e2a481c6872315741c8464380021ada183c015060d0e9e1b483a68c7f0db400542478bc6091a2a0c36d1c9d050e20c8142816f11ec05b430b8a820c2a26dc54d0c3a0b9430c421d89b616cc10e46318d0a0a0a2eec73516ad176e5fa8735171115d62ba83671b9917260798cb88b1b03d46604575973e1cd4604456989422e3229dc62f044914a61b38e3289fb2ce41e18c1a89cf244c65c44d386ce1c52263c0f5196912e633e875289430efc2c3449188f2115a224c0f319a910f6250849f19b107ee07b81fa884303cc64d441781e632521fec0f319210fde014883887db34340d48d12828300840a043e781ea2ed20a0c451028200c21eec3bf01110f662d983e6879b09ec5be41e1845a07846f043ad81e632620f0c3ad03c10f26671870719c90ece0798bba815b06d411083bf01590e2e390813886631fd40fb40d5881200c2038c015083e0ff403885a501aa0e3a183c3070b2a0fdc00a841f07fa0354038430780ce16541fb8e2f07fa032c41942fd8af610c2175c01f109d09ee00e884e83f703cc666415f81e632ca0adc0690492139a087c989050d04262068378819f0dfc2da85af0b66033c0848d0519fe0f3402e410986fe16c4067815b00ba09ec2d785b3087a0424175815f03f634dc099810f16e107ee2d785b3087a0424175815f13ca166c21e859d03f630cc03485071c662dba0fdc437006900ae01581fa85d704242d785b305d613f469b42eb8b3a10dc4f286d904422f5c0ec8b6e82bf34741d98d1e821316cc2d88d2d1a4e13f41ec8d18819f056c1bf85b30b5e16c42da859b0b2a0174067815f1a12341467f8437043e089c1758cfd021231f46838e8d03fa07dc00180690e6e30a2175c59d0db208845e681d916c9057e067837f02b601742d885af0b66057c175859d0b2a04cc17e8b71002225b439b8c3485fb0c8c02e42eb8b3a34b4694813316d600444b68c2f04660e2a0afc05d0b5e16740af8d1f02660ccc5b881d917b1057e02e832302bd098e31282ea82bf16bc2d985b10b3a34b46948d19066604cc198843b0069041614e82b70505033e0ad837f0b6616bc2d885b500ba33a467c8cef19ea10dc10f822704661f7461384c500d2008408284970936033c0af8a0282b70dfc2d985af0b6a017417e8263087a056c68283cd19fd056e2d785b30b620c1c2d785b307ba0fb41e48d3701ea056a1f6cd13076634421eec5b31a4e0f66087813316d5098e1bf85b30b5e16c42da805d04c63424183cd171a7e0f74696426380ba0dfc2da85b10b5e16cc17e83ed07b2341467f8cfb18fa0424683829304c601841838c2887b301741bf85b50b6216bc2d982fd07da01742d785b307b2105c1e48c89021234f444f8aa9186a1c345ec41098b2a12dc07c804112320f542e187050211105e1ec83231a250f666948d0d07b204cc29443d9896e02941ec8b6a87db33a46758cf919de0f2467a42fd80ba0dfc2d785b30b6216d4210841708920fb417e84910e75112669684fd1a4d10f66798cef076633d2210c5b50b6216bc2d9893b19fa348c68f8d190792342a20bcd1f1a320ecc68e43ed9a0a0f361d98d02875f37bc24e83e2871734a42c68c2e82b7056c64143858d1e253c17082828533019414c437f819a02f2191c43712c10c1e3868bcc83730d6c25c87a681bf01a46fd40bd81be02f40dc43038ce60a1a05ec1390e720b0418380bc837306e443784d3037109d628885db07da0e5c52c41b98372037c0e18d1c8373017406f827519e606e41818d38862b1ce4160867285fb344469b83dd1a4d0a56144813884eb037c0e1c4dd038509a60a6849884b70aac21e40df81be09d406f83af19d201742d28c7d084233fc12d8d071d1a1f3421c843718523414386888904d1096e07c84c71231037e06f8cf9075e096c6a08c8d052604cc5ba83db014a1274321867d0dfe05f212dc25b04f71cec69d425b8b5212dc1be80f9014a0ee41e68b751a5a06d418a410f8892024a06fc3af01be043c02e813301ea00fc5a684090125056e1d98c8881bf043c06f83ae82370f6c08d40f9896e0e1448c838b0aba208a06fc5a500ba037c0ad827b1a721a8c07c8b6f07b60294049849d081218fc2f7867d0c4a174a07ccab7156606d4452816b11c6))) (q (q (ReplayFast.packedGroup 6 0xa241f2409780e6024c00e809688030aec14340b3801e0744373807280b7003c0e8807307b60fe4059805a8797052c61a42c799ae052c6104187898e36fa060c6830b62061c2c08589096a13cc21880c1079610020c3c545030e0b1a1bec01706f9229e26e888e91471d8465a48a1996606a465c489789520de2447c0c1093522363b08cd8911732dc5c783611b8d20ae2ef882a91071644629487b921a24441f9484583220fe4059805690570db472a46e98bbe1ba2411c4390876373a40dc3dd1a4d20465a283dd18d109562d3873681070c0404a815d00d22114041847b04a917e62fc8db68a2707f428947d99b5610dc6d747c78f8e12845c8832317191f1e6d583231b5d1eee6df89dd18dd1e9610d81908ee709340ae80c48e8b1d146da474b85121ee23a2cc551b7222cc6d447438baa1eec2ec46f1845a1dca354c1b514b9046e2d681d1023519964c482808a27067428981de8bfb08ec30f45f983523712289c2ab111506062d68a5d035e064c0c8828903fa060226dc5ad13b90e4610e8390896b16242fc448d86de265a153c5ab054d021e10e808688cf1aa425a4435803617f21ffc36b0ff90cc61b18d4a862f16bc26d416d82da386a157c065066105be12382d50a0a1be205ec317055e05bc05e8d6b079b20040d4881a855f02f448787f303521dea05ec16f017a1e920ffc5df048502f637681ff06c602f41e6868904e316bc44740bd8d1216bc05e86890b5e1784446422b803a1f420ffc16f06c607fc11582af04e20ffc21a889f052a351221acd51052b1a8c14a89b087ff19946a642af84561a240ff85b706c60d9c15783ff0bbe22a21ffc6ed079b352444f8d54855f08ac0b7836304e31d2c6a5422b83fe05bc1b187450f4a08ac37882d505d209c424f8377077e03dc5b1870904f62f2a138c5130e3908ae3d286890b6e02f607b80bc83ff05bc1b187430f8e20440ff82711a9e359c6be8d5d08ce127c384822b0dba1f62138c6890bbe13244f58433122e1bc4102ca590a0a0ffc24641ff8d12177c2fb8d4b1ac62b546bc8d7b1aae09c4351882b1106019c1e682ad055e07fc1028433086a1ca457f840290231f1c3a1816f00da204441184678d12177c6b38d7d093e1c24233827b17d1208e26489170de20e7c219845f0a0a2962408cd631af220445f383cd0866117c1f9850508120d3a1e6c221079920466b184470e111f1e3a1816f0f8e358c26a8d728e870d8c0b787430e8a1a240b788110bbe01c413880f5176e13fc64842719aae09c444148118e8a05bc3a587c78dda1f1a3a5c89f1aad1bc607a8c9c82df08740b78416889b113422f416f8d121bc42ef88c502dd1bc60b786f10e8b222434446f186c61bc42c88d548de3227c2c88d4882df08740b788110e8a354c3a5821d0bc6091c16a850505d21bc43a88d6c8de308741b685af0de21682408c21d02de35a46af840b09da33ba233c3dd170105be34487450b2216bc0b786890b5e178441b8701048e0b5428282e90d3a2044079846682df1a242c8836d1aa2355425085df16f216840b7849904f612743848be08e8b0d8c10e874503ae21ec411889f1a8a33a4250832716ee1cec13d8bde90f710e444f88cd1a89144e2898cec8b771a242dd45c98b92344a43cc0f71911149e07b852690df10543724869881e210a208c4110e51182e341864d0c161472433c1fd09490c1e2cd830690c32e8c1df8dd283830d9c0e0485f8e0e334a03dc20d082a01ea42dc01506f9164e2c98c9a8b6b16d441b484f926e126a41bc36d12150fd61fa88af0cf120ce144866a8b77164c6b640cd8b760332414c0f31a7120062c98d768fef080c0ef47f59b7a1d446dc47f38b2620023aec0f706fd17f6070800d00ad07ee0fd8d268bf3168c3ae450b8bfa248449185f90a1517f6113850b0bfe17f44ca42a7854e19523c7c51f00d615ec22789ee8e970cf46b84745913e351a378c71d0de1164e3f7821d0bee164c20b46ff803e21a2195c5a906550e4601285e3089602ec1c888088d13164c37f438f848e146420e838e8b27164c38080230fde1e7c12382d50a0a0ba43a887f48b270c8c3f745038a0a1d1227cc41b0b7110861b687fc838300540e041658b5212dc0208919114e059428c84f88833127c384441385a6117c3e0859308b90d4e404845e868f178c036834706a6095c1cc42618abe098428f434f8e3a104c37240238dfe008c1fe4043808603120d3c4d9096204b426786890a05008e01183e102d310dc3a780ce80471c040118419062e0afc4148286804710843f7802303c21e3a011c06b003a033415f8169069e0a1c0d3802308e20a743428517102a0e0c40387f6884310843a587ee8833106467487f318751d2e1b1874b09422d8a40fc02106da01ac00c800a884310844a04673886e0882210c81f0ce61084067481f903e0c8c339870090530ba43b14823913e352240fc6731037207406743d78b5216241eb875d8d121d72407c4c900891ce6141880f060519ce40d87ee862b1a0c33941558b620c5409c87390d0e1a0c0aa481b86c61bfc1fe881b0e971cf43a5481b872a021c67484731c4d1fbe3f787a4810f019c043480f851219f4320464989ba0b043244417882e33ba402c7c71ae51ff60358dfa8feb327c0798cf88fdf03d443d431d863a0c9a20cc89f062d) (ReplayFast.packedGroup 6 0x17407b8448821304240a68877112505363a9814c8213042407b83e6854f005c2d687ba829b21dc69c4109981a1bdc5eb4103802e16b434883110205023e25e808f0725040e23781030725032e116860281470e144638692807b00f405180170b5a00bc144837b043a0f940a68d2a807b0a9c05185ad002e00f4065805d005e0a241bd836d07ca164406f8c368197032c1a6403d854e028c00b85ad005e0a241a6849d06f600f43638d15113e108461b403d854e00f40518109002e0dec5ed8d1500ba0b9e103840f0bea276c34a83ea854f028c2d68017069a0a9c17380cb80da091c28680cb06250b9e08480a3002e0dec01e80f3197602745e342b5802e12d2024c049064d0a9e01e80a3002e0dec08480f3178e1d4c66c405b8b5a007402d41098146036e00b84c68147042406d80a3054e0174123850505aa0ba410e836d0b4e01fc3c68d290ea234b2153c109043a036c68c803d17a6103464180a30b4e225c695897905460a1427d82f5047a025428e864e847b08440e5818e8213028c11e810884df0a6c04a425f8df20b52084c0db01460db42d3815f054e042402e82d5048e07543c684fb05d20bd412f85051a7a1d446a04109854e0db405185a702be042401e80db04de34f43918bda854f0db405185a702be042406d82a70c6a0f8430484c509421f745b8410981b6028c084826f1a41042608482a782de0172084c36d0b4e057c1918d1e81b70424051803d043a0db42d3815f01b603cc5df8ccf0f3e334c358854919960b5428182468213028c11e80a30b4e042407982a7056a0b9c16a81d509f60bd412f82fb8c6e2d7a173c36d0b4e057c1378ce30e46336215ac03d04de2f1a153c26f198d097e151825e84df169c4bc82a305560a1427d819d05ea06bc12fc18f04221ffc15a41098146042411ec5a70f721e8c14f829b0447025417a8400821300f4051836d0b4e057c084822301e608f42508b5905aa091c3c682e90a0a1d445b0423d86da169c0af8b5d19ae01b42f183dc844703cc2a48b290ce62f12084c0a3021203cc0b78cc082bf178449241098ea608f2051c25f0146057c685821d1a1a00f4007836d0b4e042402e814b00fe30ac689843f0466087c05f8d1682130b1468a8c7f095204245e7415f84be08740af822304be028c007836d0b4e03cc65a814b00fe305c65c843f0466087c05f8cbc844709bc1f0825f01460b1430484c5007a088c153840d01e6139a153c7dd17f9088e01e801d044509be357825f8146003c10e825f04de0a9c02e814b113e30ba153c21d1a320b146958c83095200f40848bd284df028c162825f054e003c137805d0296227c61b426f81460b1401e825f054e2f6c690889f081a30dc00d89131a7a088e162800f0b4e1ee40e88073053e088c422826f017e0b9a153c0a304be0a9c01e82fb00ba003c1b685a700e601fc0fe889f1c4e0f2a17dc87705f50d2e206889685f725bc5da42a7801e0a9c02e814b113e30b2153c03d10ee2f4211ec03d0479097e051807303fa0c9a0a7c721199d028e10e80a3029e343468584a116cd053e051821d02be053c051c03d043a028c12f8bd31a320bec695897905460a1419682f7061a0a9c24e870885f7087464184a9007a1c245e9425f814600f410e82f101e6276c5df424181e62d5a06dc21d12a5028e05180db048212840ef8b728483078401e84a1169a2cac5b888970b0e227c204840d131e00c402e40db8146036c0ef8d2081b7028c06d81e11a3d036e01e8bd110ee081c44f805d0dca035461640a381b6028a0efc97905460aac15d828505ee0c243678240829f1abc07984a116a505360798cd082231a8c08840db807a03cc17884a103be081c59440bf8386108419e40a3807a03cc5de809d85e2276a03fc5df124900f601e80130b5a00bc14d829f069a036c40b403d807a09ec01e8197084a004c210806710720dec2d3802f053e09a4360834b0576129436286cb09ae133c31c8355029e0274242848e807b0db405181d906da028c0098e2b043a00f400e8735029a01fc6da86e11a1901fe2c383b90026074403f80728147004c05f8255042e019414f863f024e09a417d80a2829b08746d488831b5502fe01e801306f608740e18609099e0e141b68dfd0cfe065c2d3802f029a0a7c14d834b057609a40978119000a129436580bf0f8e1d1205fc5af04be176431683de807b02fc13d803c83cb0cbc322403d8026169c017829f0d82100400985a7005e0a7c360834b04d202fc212806710720dec19686d50d8a135c26783550c86027420181e5007a153236ac01307fe02fa212c0131072169c374879e817f02fc3dc8073053607f4212821a8d83004c2d3802f05361b52134c7fb04d102fe00980bf06f60bbc3e1821d113e1b023e1c609098a227c1ce898f01e630642508b3885df018c00982ee8dcf20bc24d42ef86da37ea0accc2101e630d20a6c013005e0a6c14f837b012a086c0c88279029a126424b855d0a421fec0ac414d8c120534177815982b2028205fc0130dce0db439a837b0b5a131c4ee8c3718e6145417880bf07d5109615d8235050d036e40384af0576206426b842507aa036a373c5ad00260d34017829f0536205c3f4834b0e1a0aec0f38287000a0ba442b886703bd191604a821b0391151666887c30c89131e2d684b5805e)) (q (ReplayFast.packedGroup 6 0xa2403a40b587ca0efc1bb8dfd0b1d0216025803f002600cc07a80850169030601f804b0066021407a80c10026227c0658185183603541bc40cb8bbe019c1b583dd07c9030600980b586d6227c6fe8c18810b00f42d68307010a0d7c081404b807e032c151804b016a25e414282ab05d2276c0d48de11789012e05a80eb01960a8c2d58033007e00f41bd828505d2012c06080fd1bc6333a07ec97905460a1417482ab13b62f144078bc88183003c00180c081d70ca4065c0cb007e02d407580fd001e0f8444f82c70e422e9a088c5a7009503f6007814a819700cc01f80fd016a044408d813f029e061c0a6849f0286389c1bc84330bd6032a0c3c7211779053e0d48cc518422d743e98bc4827f112c09f80f71902050c0a6c721178d050e24f837706f20ee420488aa827f06a443c411b8faa03dc44f8c10822300fc01980fd016a005c3ea80f71916005c0888181182104460d48c8881fb02d407e80170066046c088814f027e1d9c36e8c80823700cc05a80fd007e00f400b8111023632fc20c8cd08237005c08880010212046c09fc41905f5046e27f8c188213177c0268031104e14f4355878e81fb169c0178033051203ac07e85ad01ea07840844111978e2ef45df813f165104266718cc5093e1b1c67140fd806603ac07e80f513ba1d5c61040fd87fe00fa075c5a7009600fa05ac0f50067077c019404b86d601fa019c0b5007e012c0194075835e22ea025c013007a012c210804b002600f407985a713ba1f24619404b802600f403a8cdf199a012c01e811a80971a8c0338b5b04420f741e284330b36177c204804b19ba14146f0878505561ce46704075802601d403387a680eb00f4009806706d6169c03a840901d6004c4ee803d0eae37f463a40eb8bbe00c4084407586de225c1ba88611bb100ce01e803f01fa06a40198cdd0e7a321a019c03f022200f401f80fd035200cc5e1872119b900ce01e803f01fa06a405a836f097e01d4019882880eb03cc69b85a70ead00ce0d481970952225c1bb8409077222ac2258441022e1bc4075819b0fc200cc599807503b903f601f80fd007a003c088811b8296227c60f4111801e00f4079814b113e30ca084c9dd102103f601e80b5022200f408480fd0e3618dc5d1411197862d6c31b8ccc8213376438d8c0881fb30341b08b32816b00fc07e80b505d600f4443810380ce004c2d68e2f02860e9c183841f0fd639e412c875e816b03f401f8085007a004c1b585a713ba37f4631408580260dac01e85ad1c5e05c43f584bd1cf2160c37185470a12021422e80b512e103f607e800f007e00f40848cdf19862f0c2d68102821300f407e8885007a046a07ec03f007a03f466f8cc3178616b400b810393ba081c60f86e51c4e10240188cdc81fb042401e8885007a20a42d3849d002e040c1c9856b039e071c09780ff01fa1a8c4094109807a00fc088803d0b4e05344148885002e0422088c0f316dd042601e89dd0eae04241ff8c62821300f41ff8a650f9e081c36383cb13b617d42f8828d052206dc1768410807f00f401f8187021200fc088818f06f6004c0d288a31775069607a818f8222158401f803d02220a8c0848bfb081a09d424e852d10aa1a844bc828505b60cb41868095039606940c742758e120422088c03f022210a407a8110846b10f413a4111807e00f40848cb712de371a084c03d007e04243e540498ea6321a01fc03f12f20aac02481fd0d9e063a024c2a3046a0a1201fc34b07d6004c3e4803f084a227c60e403f8222184c088810901ea144401f8c8105e201221f5c11107d611a41f5846f02210fae1a5811107d603d421e888d178d10f624f837707721444114802912fa29621f5c111021203d42888e1f17790d2e08881090696004c1f58485087a1094665837707720efc5ac85a703a227743eb8c1c890b042408883eb0b1911be084858c87d7184c438434b822204241a583eb08d310f421287091781109607a811087d70424088858d06970d2c07a82750ec22f1a13ac5111d2609d45df434b81ea331c43b8bbc822304441a58013007a0fac210cc870e2a1f2460f43eb821204441a583eb0b4e004c01e87c90f750fae1f5896f007a20a21f5c03d110d0d2e01e834b1bb600f4212434b821200f41a58dd119aa12a401e870918150d2e084803d07d625bc1a543eb807a0faa088c03d0212044400984211ba237546ed8cd509520d841bb8ba10772169c0e887d70f75108601e8421199a330c66f86170cea15545ad444985361162210c03d0892374c6ec842100e607f42058468884300f42108dd2889325bc01e8884822300f408481111ba2376c605871b19a9044601e811106972f0c43b8cde822300f4084834b022210961738c0c82231ee4144811108490d2e084803d0696374c6ec84218c2e2e8a1a5c03d0696109444b83610841109601e88771805073e2d3829b039e064a210c40d18110fae1738c0286972e641a58b32821304243df810907cf00f444842a781ee2d32084c2a70212005c1b384db01ea37f407b8c1087cb37f459c42a7802e0dec084803d07ca0a9c1b380171bf90f9601e83e519be1bdc64343e5802e136c01e80f30e1a30ca1e5c0170b5a0f2c36382890a261d021e5c49d01fa16fc7384109802e0dec01e810906271efc448414d81e62f5a084c03d0212) (ReplayFast.packedGroup 6 0x2f439a837916fe12a45a740eb8d120dbc05e80310812013429e84510bbe10c41bc857b088e04ec23885890c5a12540f68e96806700cc5ac40cb8e5a001402080eb100a001430980ca81d7001449d870080830104002872d01790106396804081a7008436182870242057417b40498b620c52020c005009201046b18005122d012602080eb0e1a012407e8135021203d4069820107d22d72084c13501ea042207ec1350e5603f4599404981aa0122084c0fd165101260818cd500922f0a081c0050e8d03ae1b380410206026a06ac0050ef5032e06580ce81a7008408440cb800a0eb204dc005019e001440e406185ba054a020c09b01aa010403040b586da07fa030c72d06da075c00280b503fe00143a38c928083010425b85a9019601840b2859b0bbe0f5c1fa406183ae018448c80410aba16a425b836d0a4203e429f864d0b86179448540618372216c48c80410aba13142d4835b096e148407c858108ce14fc082864d0caa04bc2e6828903ce19dc04a823f0c3e21b4219839f00c22cc2065c0050372216c48c80410aba13142d4835b096e0db407585bb019e148407c858108ce14fc082864d025e17340f38677012a08fc30f8433073e2f8c3a98d68813703541b6809b00d6043c069811b0e6a1ed409d80cb045a080436e8bd08277013422880310a2e10c423e85890c5a0c5c24a411b8236034e00281d71aca02d4026850501a5043e04d836d0206001409a81d708e20aac09d82370266043a09dc7e3010d040e00285bb0b4a01fa04dc1030e5a026a08dc13317360ed45aa409b800a026c067410386da040c39a8005019e0014079831c820700140eb84710556040c386816b000a033c00280f3193a325c43b8bb682070014067872d0205043e3958de11669040e00287a081fb06d41c040d581aa070c3cf8649105503ae00281ff0b75035600281d7058211c2069c6f319d9032e3958c04816b008c6af409b800a358437b8d64812f0cd434b408f843607241284083839a0a92040c00f045501e628c844c80eb0db406f405584f62d4a029c0630135012e1b68096807b1414427403b80261e92019c735183900160028033047a0a8c2d58979050a0bd417980950c9e1a2c1598854805321c44434005806600f400280290b320214025806d00761c4c03c403b80da16642cb85950eca146c02a8052805300cc03a800f007608ac014403b806601d4007821700ca0d5c13284fb0b3e049c01d829880eb0014019803d010a012c03a807980f203dc07a8c8b08322ed203cc08101e6337c5e18b5b183e034c20a8079026e0d3a040cbd7190e1c6c69c40758066012c2f1806d000a00f41c880530722178c02ac06d01ea03dc5a683dd1905014e02980f316b60f74666405390362dba025c033010a00a6002803d005203d407b8c8b046a0172014c02901e600fe66a8549178500a602e8c8712de34e2002c029001e00142cc8033007a16b4025874d007d012e2cb800f042e019426185c704aa049c0fb829b01ce0e0a01fc831007d0016014800f006608ac01484490066001413284fb035e191417a8053107d0016014803d000a20c401e803f90e2300c70f8dd0800b00f4019800f011e020c02584490f4602d4002808100ea108c096885d00aa04ec1fc81e9007d02d600783671c55020e22487a3001e00bc14f809505ea0af2025c00f00660d9c4b64029809600a42d68870805300a400b8871009500a6041804b10e200cc0ba802903c60b52014c03302ea084427d803d06360bd404a829b032619b41718175042213ec04a829b02e60ffc014811d0a0215b422f40858026085c03284fb010a165c2f381f704aa099c137408580ca13ec10b8013085e09940938279012a0bd44c9883e8107012c4388033007a16b400b80b5042e019444d842f09f6020c04240b5802e16b401980b502761d0423281af053e072c04a82f5021d00a61088215002e16b41b38865050207a470c8dfb0052058c03a811c818303d45ac40b583fa03d407b8bb5191603bc02e40758d720d94738404b809600f4443803309f6005c0ba8211039e025417a858b00ea0a02025c033007a012c6e980b50182089c0cd81af0d6d030641f82e910621c7205acdd1180620c470f404b802e16b4019803d039e020c025873704ca085c032829f010b205c17a8127107e09143c1404b802e073c019804b0b961d040e58215012a0bd40d78664810716241ea885c80970a7c01e85ad002e023c0e78033009601d409d818d0396025404182f5057607d44fa87f113be048203ac29f002e073c108822280970a7c00b81cf0066012c09d81cb0445012e10881eb007f100404a403383be00cc01e80b505a20304009804b007e021465d8cb9182e1b1c03a8a5c807f0304009803f06d637f2060c03d006602d4168808517761c24658408581ea021205ac08501ea005c0258033007e0dac65d8cb903021ff460b408580660f9a025c033007e0dac2fb85df0096004c0338171010a228465883dd1c562d4a042c0f5006600fc0258171007a0b442fb85f91b8e36b4363874b1115012e019804b085203d4025c03d00662fec02582d10e1236b2025c86b007d00ce025801306f600fc019804b00260fda019c03f0096019c009836b1c5600fc019804b018203d41b58085002600f444f80b5199e06142a28a3b00eb)))) (q (q (q (ReplayFast.packedGroup 6 0x23e00480530d7a0aec3404059805600141b683630012014c0ef83690b3e0dac2ce80590d020cd419c808f0332186c23c84570abe20b43bf877701521daa047c3690b3e0dac2ce8623012d01660048007001a023c09684f300b1023e35e802b000a0db41b181df06d20dac270855d105a023a04bc14f0efa1da40548774811f1e543bb80ab0ed5014e070815d01a21a0407384f7109500260038009012e0384047877300561664006821b0c8a014c0ca408f812e0424062836b06d2025c08483a101c216642cf802b06ae0d8c00680b7011e034434081a309a1023e2cc859f00560d5c1b1808e821316642cf802b06ae06aa04bc5990b3e00ac1ab800506c60da41b581df012e066408b814f00fe1df40ac86ed02f1025e0158599012e042401dc1d1007504261b4859f06d6167416186bb0cf6188c30d87df0921025e015800506da0d8c2cc859f06ae0dac2ce824f0c8a025c09e882d0d06042209ec36d06d604f20dfc5990b3e00ac1ab8363049e07920ddc33903761a0409682b083770cfc19c884a82170da4004836b001a115c2c1847b08ea0b2205bc36900120dac19d80b7018615b408584cb08ad03161b4836b033203841d08007001203142b68455034711d40d141ab86c6001c004800d01c2384c063833b04ce09420bcc1f11b3505664568da0829f053c6cc843b1b35053e21f84391b4104a608b836906d606640ef83671b1e1c94411877c82130db41b3880b097e1e6a073c36d000e0da400480c70d021594270402b8056047c15b814f050500ae004859f01ce0a1c14282bb021200ac0fc410986d616741bf80f702520dac2ce815906fd039e094836b0b3a0dfc073810902b300941b686d081cf002400682f505e6025407381278426049a0a7c2df05ba10d2094c36b0b3a04a41bf40538622014a094c36d06c6053a084c36b0b3a1d72068c00700120cd419b80c480ff0db41b4836b033206ac3be407b859e25940948343037501de251853880cf0cf403383e103ce0d8c0ef8005019e05640f084ed0a2a102438e809305d206fc142406782b207841b181df004a042403b806702de314c4358c5a80cf01dc033815903c20d8c0ef8005004a05bc5d6863310dd01de033810903ce0d8c0ef8005017a00940168c5718e22ec44448c61041a01ea033c10906c6077c012800502b20db40338c5718e2057c444807718c1019e084815903c20d8c0ef802500ce05bc62d406783ce0344033836303be0094002815903c20db42ef807f06ba01dc282825f18a504260f3836303be0094084827b06da076462b410986c6077c00281ed03ce04240498409014a12bc00885a506c605640f081df000a0e3c31986e482130d8c0ef815903c2065c00281bf017a0a0c155819d033e05640f081bf050a0ba408486a302f21a6c2fd85f082b3079c162815903d207b63a38c1c83d3079c0dc836d0b4607a40af81ed127631920f6c1e7037208740f6832318bd07b60f381b906da168c0f4815f043a05640f683f1033219741998baf176610dc358840b134507b60f3836d03b207a20f5c0950c9e18c20acc1e9048e141416a82e90ce21d440f4836d0b46057c0ac41e786c6077c10e8005004a02f40f681eb03cd07b600280bd02662d020f5c1eb03c2001405e813302de2d0c0f68b47111224ec59f41ed86462d0a0f5c005017a0db40f485a302be04cc5a58b470e0a0db40af8b47043a2d040b48b4283d30d8c0ef8025182e03cc61541e782662cf20f0cc2301e630da0dfc289021308740ef8109000a02f435186c70266127424c84970c82141426284eb0e3a1a641748321050e0aac0f08c5f073a06740cf839f08c60f1c0d885ff037e1cc20f0c6c7093a125c24c85050e3a0ba414382ab0d461a64190864109d61b24262821d0212001405e84270cd6129c0bf817d03fa082c10481b303c2306c1ce819f073e118c11385ff0aae07cc0fa83a300ca178451c41e1906a31541a2839d0afe0e7a0efcc2901e630520eec32f04da095a0a7c0f7029d02ee05d8caa83270b7c1718192823f0d2400e82b70256047c2158118839f03dc076c5af06fd035e0c68b6480f301b403c82d506ba075417980ed0b12110c44e80d7090211fc02f833d0256200c2fe40ed80da0d7407686790393075426c885300bd071e1208b6a836f133c15b811c834b0044292841d0125066e0798d28817703cc682404780d212b422580bb080e147c1d88563008e148a0c7c01b00d2092422881db01910546412815106e506360798b5083170db4381418781e60fb202ec05d01e6329a0c2c1751b09060639f8cfa82eb03d46504041800a01046484173994a03cc67f417181ee31f20b1cd03029f03cc654414d8492209a0a3cb9d03b236d20a1cb83094235fa09fc4050c4e100a09dc28b080904be2f1836b002a037c038411b8a9e046a090c493096207ba08dc15b08d6086443140dd8a761872012c72d0212009408d81a901b9046e00281a9043a200206ec0050fe5009606a8005021208744008109043a00146b980bd08a60ee4012818b1ac500960848005017a087401286f51ae60b9c5f3407b882a037403d410f8bba306a084c72d000a010420b40fd828e12aa020c72d008103ae07a8880819700140aa4041800a032c1b5804103ae1a242ef8243017a1a2401884090bbe01ac1b580eb07ba) (ReplayFast.packedGroup 6 0x257c447403381ba0204042806500b20874002859301d200cc0968cbe806708740198b5719960ccc0038bbe80670db402c8035075e1ab466c803317820eac20a870902fe0be42fa40e9843a333c662812916b9037608785e3010208741b680dd10be334206ec36d0102178c1e48059000a164c12380dd010a03a40aa8ce681d3178c1b6870716c2041416a830b05e60bd42f1836d0e0e323428b8059012a001c0d38bc90cf203a409780670cfe08cc21f814103c6052423a820d082a21cc098883a8293083443a81311079050620a814107de2124098887e828321f40988846825f01b411c88151131043e12380dd01021224282812f01f6043c671412f843a333c4288750821f168c2828059000a164c06e806d0bc61224044894307720eec07d8a8b05aa0f4417482f505e606c40d9869d0d3e1a840f5810f033e089c412827704fe12e2087c08516ba0164002859305560a0c144800702fe08345e240fb80da178c02c808901f61e14219839707e601143308409055a18841bc40dd80da178c040806506da3314663835d0e0e0b542828749199102060428065043a03746678cbf010205bc6654081843a01641b68333177e043c0408e2481bb019406e8cc502de04b61918cc0825304a466b40dd810a03745ae812902de335a094c591066630840058bc481bb01640028593010a05bc05883af16b202ee0038bc08163083420a870902fe18f42fa408580b20014099859280cb0164002859300ca02140998b5c810b019410e8ccf06da0044049896d0812308442180a919ad019602c80050b2602440328011010a01d45af408580b200142c9821d00ca004403a8b57169a041c0b78b5880eb04cc02c406580ca016410e836d0b4a01d4016896d07b6024c05284090a8602a404285b1085a11fc2eb81af14ba019a054c1290349021604284fd12263072042c14919b600d4665407580b200142c980590b4a087403a8085031604cc5b08b57006a2ce2042c0590bc604cc0428b3880cb001c02c8065046600142c9812f114a021610e8b570b222d62032c067002a01d2004c06500110206119843b016218143a782290ab60c940ab86ef0e1501661b1808100b205c4654408181ea058c02cc21d02e6020402e8057017600ec04280590152020402e846b05d2181c67e40bb8b4602a41b6815e810b22240544059815202140ef846b02b60c2412485e106da020402e85af106e00ec02c80bb16a21d9400580dd177210cc36c40bb895202ec1bc405981020162084c2ff019102ee0408108810b020402e843904420db4421840d0fb602140ec818d019d02a6040805d015205a405d40b780ae0172054c36d025a02dc6c980170102017406f81df010a02a205bc081016d04b6040805d075e0db4040805d0b22077c25087651709042e0a0800b031d02061b1810b0102091c16a850505d204b20a7c00b17e504b63cf812d01e634143a88d088103042c040814f04f605762f1818f00f10206040814e82b312845a8414f86c6053c01d816f0215053e0a7836300da042c10e85e3012204f609e8cfc829f0d8c036810b043a178c12382d50a0a0ba438e803b0122199c0798ca507ba2d4209eccff07ba2d92085c10b06c6058a096ccaf0ea232aa094c5190752117a085c3630f8901061ca8040816707442d385af0bae18bc059403d877e00f470541098816017207dc21f0eb61d42061c5e301861aac22f40f996b6225c5d140b98172076a073cd970d62039c1038bed0ac200ec35187110d35039e1938cfc81c310c409d40d980da178c209826101a30fcc404853d05f9031665280c501a2014405a8d81076a00ea068cd9b0f3e367439687051b01031602e870d1276363205fc331043a351a055c0ab00ba16440ef870d17721d4c63e40b786460172055c07f195e1a8c0b78ca110d632ac358869b05e231f2054c86917e1024625b80ab0542125c2d480910b0213d4315864c812f01740128db4812312dc24c8091012e0df43a34097812e02a2055c4b7093216a432a85bd050902a625b84990372125c10e8b5705b22d4401284cf16a602444448b5907c62d7204bc363096e125c26280a9099e130404b40a986fa216c10e8c95177e1fe46524097896e126407c80918b5212dc1fa8164811f1b1c01d408d965a0f145f6408382662e2203fc20f0f3e02fc0e183890f5d01ee04a821302a1016630b805c80af16440ef40538016077a003c00703b1014616a82f305ea178c036835d06d6076437e854f028219e404a867f10a606da027c00d00da178c412837302ce099c179870f04ad00ee3aa8d068057080c2a5400b800e1cd2004c00d0016001e006806f005a16641b3800706da0d8c0158177000a00240e6819308b6020c22c8057011a024425f880b05c21dc43b7878b0ef21e7429b84ef01f601ea004c599005600ec00485990b3e00ac1ab800506c60da41b5859d005a0c6402981df009e058419d8337067e01440858623029e01fc3be87990f021e4c0ba865f045e369a028c1df06da0da42cf836b0b3a1af408684df0c46138c27a814f0f2e1e643c0876d0cb60362027c00906da0da40dd808f00b200ac002836d06c6002402981df0b32167c1ab800706ce0da41b5859d001a0aec340804f10961eac0c8805109c202442bb84bb050e06fc3118129029e1e1c3c483710f21)) (q (ReplayFast.packedGroup 6 0x11c05e810b0d11011e038807b0bc6231402c801f00e2178c036835d0a0a0b54174807b00a20014085833d02ba011c03c816f14322e6c5d28a17166e094c34f869d01120ef41dd86b30d6a06c40d986a70d4a0e8a03dc00100e101e6038807784e20002038c01f00b200141b68071017a1a242f0824302b622246ba81fd1ac21b94250841516f6002c5f2407180ee01c402c8005019e03cc4448cc080e301c402c80050e8e020203bc077084e01c203bc07500e22d6405880ba80e301c40308cd880e30db42d1815f001201860818058809f002c033401f843a0164002801f1ad2075c1b6804f0266051a027c21d003e301c10e8059000a007c6b4820d19963a346eb80911b9610546fc80ce803f178c02c80050002042c00f805100f1007e00f85e300da087402381c6803f0164002821d017a007c00040478a0e016200fc059000a042c6b4401985060e14030400180b200140008391017a0064000821d001203cc07a8d368033000402782eb00b2178c10e801f0fa2011c004836b00e20dcc33782f500b2065c000804f05d6178c10e801f0fa2011c004836b00be0d1c0388825003202e42c189f706e60774054865707a6054c125828280e307f4746817f051203a437581e0809f0024000805900be087403685e30a0e03d45b740198bc6006437f866f00da178c02c850701f62caa00cc21d0bc60cac20f880d0382005416983a50b820e32000c00901e6006402c80050b76000403685e30012013c6948d2b05aa0ba417a82f301ea349c12385050a321d4469685530242032c04a404f80b201dc2138ab9036a05bc308857480330024000819b00b2002400285bb000201b42f185070d7e389415580f3050620cc02c80050b7600040cb828317a62dac14486d3009d000600c8071001201640028689072a01b42f1819700f60d1c04282d505ea000406180d9027e15dc2bc857d097601d4075804f042618c4342809505b61942000c085072a006403d80e10002091c28c806d001a07241aa809e800301640cb83470cfe0e5407082470a3209a416a82f500da0414000809506aa084c0504085872a006403d80e100b2065c1a3808500e201b407181d5048e0b5433f851905ea09ec00083550cf20e141f9847708f2054a000c853099e04743d982b70002049c04a40e3801201640028689072a01b42f180c3027e1024283827b01ca03d407c407b803201c402c80050d1201b42f180090016038c03d850701ca03d42138ba281cb24245cc407b80320b5417a82f300f60d6414e863105b6168c0f582b30ca5038e2f184f903aa091c16a867900f613641ac887b0d1a054a070c06d0bc601640cb82af0fce18a41f9407b85e60bd403d40d988ba0d4a061c583083604ea00cc0190f3e030a065c589048e145c072812e81870064123850505aa0164038806d05d2178c02f80c30196016416a82e90032091c282805f00e2001434480c30012348c068c20d0e1204040bf40cb800a1a243a88abb1a3e02241e8869f082a08341dd81b103661ad42fa85f30d4e1ca2061cbd90ea22f7202fc0f30011006600c80710012017c07a80590bc602e4036838705aa0ba431a80050d1203cc5eb8d3b0cd234dc358820d0f5a1a6a02fc05900e200641ca80d9000a1a242a9815103fa0e2a00cc07100b200141ca805f01b2029c05c85810b06006441281db061e08944c8835904e604e4036868f0042032421981828033029c02c836b044e0c040618e03003102e603685e30276038423a80d10f81006602c800501be008408c812b0031029e17982d480bf01c402c80050d120024079805f00ce029c69e84271a3d017e02c8009017203cc03880050d12017c08340b980b201c400280090d12032c0538067103e017e2f181d500da006c05c85890b72038c222849508fa031c086805e8173091c28b8059000a10c433c83f301720722053c2d505e60bd402c80a7015203a642c82828197303c2138c0481530164002819705520c3c1ac8257104901c600480f301d20164002868900e204d402c85a5019604cc595407180b2001434480e901ba178c03880a917b22ea43548b2a8153178c03880a917ad03a603684d301d201640028689001203cc083c07501f718445b940e9801203740488059000a1a2403680f309a60f3a06ec0f50011032e03685e30fd6107c4068e2f038214d422784cc8013016406580d50011032e02c80050b260024042806d0bc600cc065850701d203dc6468b4d18221ac406e83b7046610cc30240e980b2178c036850707b20a9c07b80dd80da178c6468c830992203c1cf82ab0866117c20388090ac61a02065c87900110216065805880cb16c415c86870605002602c800502aa00cc670803300b200142c98cdd00ca335403a8b5b0012307c1198035043e1b34666400980ea2d6c03685e307b2333464380210a5200246618bc301f604dc32c406580660164002859301ba33740328085199901962d980e9198601d45ad801f00120192074c059078604cc5ad40dd80b200141f0877a810b041c64340658c962f0a019c0330102021402c821d00ca333c5ae8ce319ca16c40e285a30d06131412d830280cb00cc06e8081043a01940748cd10df6334c66588dd0c1503a601980dd010203a466c88a719b503a61d78065806603740408065043a32fc6638cc11992) (ReplayFast.packedGroup 6 0x360068087012d003600f8085017e2fac04885a500760ad439d8ca11d1a1a22001c79f0006005400f808d004a0214344800d06c60aac0cf8133033a06bc04e806f016e161c13d804587722e540228b90816f007c1b685db0e49027600a801f011a0094259808d004a007c04282ab033a06bc2c380b7077202742e48bff008b011435883970cc6098c30040b7810a007c0118bce811b003400a808506c6023405f809784f6025a046c08500060392006c015010a000c3448363001a023402e872d012b021400f8d7f0c2e2e0a046c00d002a0214001868906c6007c0128071010601ee0128085003e12841d78b9080e3007c01280711b55013e0278bfc801b0d8c006805d010a005403d81df0016023203dc08506c60054001800d00ba014c344807b0f6e364a029c01f1afe02fc26a8052801b005400f8025010a00341dc80c2801b021400182ab002a06740d7809509e2003400f8025016e36ac0118bf8816f009400f80cf0ea60eca04ac003002a007c0128113092e127406780f3196237bc65a407f877213641ce84c50929005604280030d120aac00f8091002a009403f82b7014604cc0ce81af012a179445a80ab07b60074483827d02a502ae048801f171a2e4c5a985910c22019c3868b2e812b02140018689003e005401281330f7a06943d8401581220d8c01d808500061a2400f836d01563a340158015010e37f405b40138b22019a001c363000a169c0018091002e0d340e9803a8007169c0018013005e0a7c15d86c080070d8c001800500ba0214046c099132e244a039c48d00460232001c00506c6021400f879f00e615841e0837b05460b1400182850cba0ba419680950312068417b830d136e17142e885cf0a82026405d849b07f6142c05f80e7077e035a05fc01f1afe008c5f540bb803e045407880670ec6031467d4099810a364c0118bf0812f0364042409585460a14196801f06120bda039c363000a007c03981d1012a02640c0409580e6003c420407386c6001401d821d0f3e021400f8095056e028c039859b012e14140a180990e3a0bc409e40998b4e0014001806b0322019c0fe832711c2341204bc0950f3e0adc05180730b36087424c893f0dce0d742ac8543013102560e582d706c600142d38085003e0aec04a829f050a00bc0a182e90026025c2508b65013a2cb2039c5a7043a17642ea874309b2120c03983de810b0d8c00f821d017e36e46c080051aa61e7c6de81331716021415580451c4a131462a849b001614140d68727017502163cf80bf043a007c6c080051aa636f46dc86b1050e0a0c174828901761a6c28286a3093236ec24e8091010a05fc2f68378817f087405f80251b3502fe074821d0f3e00946ce86b1017e00ec351869b05e233fa05fc4890ac202fa074c025043a2fbc103832719fd02fe39680be81cb1cb434440b38c1e0172011c07d040e21bc011407d8046027400f8709095231fa011c415126610541ba807d082a007c1df80b30d42008c5c985f503fa08340398d5a804702cc35083bf077201f420a801f0bea083427484150d4217bc31285f5041a07f424c801f06da03942d085b50b5e008c0028073170503962de859b0ba6191c14240b380fa027400f8d15077e0ee404e806f003e02cc2d186550512007c2fb866b0a5a008a059cb671a2602cc13880ec80fb1054103807d0e120274244863b060a10541ba83bd01fe14cc07e409d81ca105404e801f01d212841ba8709077a127424b84c501f203ec106817b02fe17cc2fa8df905960b3433081bc81f71a240668d4281f303e41b1801f0fd903e600f82c5116e2e0a074c0e3003e0d8c6c540e5800a105404e801f06ea03cc1de8c910e12122410683d1016219640bf81b30a66051414b84ab0db61c7a071c01f067a0b0426e80d281c3053c5c340df86920d4417b875881b3007c0a140cb81e63452062c0f3057e3282061c5870fb20e6a05dc01f043a1fd2054c01f043a2e2c6598dbb036a2ae2020c041191d028610e81591949010e00180428103020416288b7000a0174050856101ae1f6c246801f043a0f146c08ca50c2a33fa050c2a3050a0ba40028091116e158400f8d7f012f276c5f64081819a020404b8091003e35fc3968078812f0244040801f004a1d1c6584085803e08746d480251b19020600f80cd043a020449d80968103007c0408085013f1d1c65a4085810a135403340858942020400f80cf0a920ecc00587a881030334012807b9276017203ccd45004a3542038c01f043a017404b80250ad101461068486808f087424480bf018a3634019c33317dd007e00f80470b22019c02c800507c2033c1b680df01e61d3c2198033004201a402c80050bc2056c12483990211011e02c801f07c2001402880471112033c0798032808f0164002801f07c2033c023816b003e08742768071081e01e2028c01f00b200141f082ab019e0a0c1448047043a04cc02880f30012222403880799802001c5cb40719276007a028c66b008f0164002821d0b76011c2f08059000a02f40348249073211ac02880790c3e01c418f849a80f3178403482490732056c02c800504ee0892038c61f0c3a159c2db857080a3016400f800507c21b5c067404780b2001405e811b020a0164002801f017a11ac17483e1019e03cc3038c9c803f0164002801f00e2))) (q (q (ReplayFast.packedGroup 6 0x73c06e400f802a003c02c80d5002d003e0078011003706a40004019800600fa00bc0750006003c0088059000a0f32007c00300b200143f7822108660efc02c80170c1a0dd420483f30a5e11840da839d015a00e401b88a5033a1314272855102460974155801902da11b4037840d0dbe003c0924019800621345334017877e0ddc1df848b0739005600183128027000c02c872d03090046293800303f5003e00180d118150036001800b829a0002001c01f000617dc007800d0026004441a800b002e164400c817f07a2161c14481b103660eec14182ab033e08c400a801b1b860a3c35187290be1006e00d80130032004403e8020803700540114019802a000c00c886b0036008e00b8011001e007c74680ca8033002c009800f0b22005c008801f00323a346e14017801e00440bb801f002e027c0118011001a003c0bb801f026603cc239827b16cd008e007820d0022008600f8bbb001a003c0998011003e015200dc011003e32c200cc011003e32d200bc00b0b22004a005c00b00cd004e0078011003e08740098da9001a04cc5c580151b7602c45fb893b04f636d200ac00304e20202009c21d003e0044006800f012236ec65982930d8e02a424e80a4801b003400f818100231cb4007c00b001a000c05e8005001e044402e400f801e003400580bd000a015a007c00b017a003410e800502e5002e0058013001e001400f83fc8017004c00780050006007c00a801701be04cc07180a3001611c415585af0b4a21ac0ce80ab035e0f6c2ec400b803e003c06f801701c6028c00a8013000a000c238807f00220aac2b985af033e067411381af0bb2165c311843308a21f346d580150026002c00f802312762fe200bc091001e002c0018081009a00c403584510a2e10c42408899044e093411f8e030c61005600980030bee007c10e80150102061c6594015843a004c005801f001e00140d68dbb1d1a32ca009c025001f003c005800d0006007c00980910076005c6a1802b002a007c006800f002e350c0058beb0056004c04880ef0075005e009800f00161cb400b800d17be024443b803a802f002c007800d0e5a2f7c1038013012200ec001801580ba16140184013801a007c005800f002601e439680148027002c00a8017040e003410e84150046004c6fc8ca4802f002c00a800d001e000c5f68bdf12760174026803100d6114428b84090862120438b8379093a125c0108115018d0056006801f043a02fc6c04013801a08745e68cfd004633fa007c00d0006004c007814b010200ec06d800d0026003c0a5805d0016265c00a8bed0ea633f200ac00d066613b45e640138026005c2d6802f002616b400b834d0026024424e800d0512023a009c00b001a000c009805d009a177c018806b08a2146428b843108fe1204071800311320b942d786188027003400183e1010200ec005801f002635fc43b8bec8027003410e8033001a01ca005c0150016000c00f808105de1c3400d80250032004c6d884a11725004e0018081003e009400c800d007a00b40098040807b007c012800d010601e2016c01f0942109c5bc401b8e1a0054177800b001a0174023801b001a01740168b77007a3512016c0030102003401d801f084e1cb46bf401b801a02846514019803e08740548d52802b0084001804d0dfa19e403180b50062102428287e308a2002c006801f1072022c0648227099e125c069849d0556067c01d8015001a0de4388871c802b003400f821d02863602009c01f02662d4a008c57909ae1252006c0cd00070d8c008801f001a004c0488003004a0114038807b1711000e04280030506004c151868901220044006805d0e2e0252009c00d010e0214012808d06460052008c01f001a179400186c30506004c048873301260f6c008852500320aa4025805a80330d6448880188027007c00685e500060a1c361828306da004c0328049015e0aa200ac01f002a370a009c00d010a006c02e802d0132002c009402d803600b4001828705d2021402180e70fee1a22021c085001a02ca016c00d0036017402980848037087400186c30a3a0034042801f000a1a2400d802d00ce045c0cc8233087e24e4042843f00060a0c144817f0bd2180a016c01b004a007c0028085005a0db400580430bb61f643978daa80870214344800305060a2400f817f075e014200dc025003e02146e08daf06661644027400d803e003401285c9001a025c022809100060a1c024801b00ce010c042843f0466009400f821f1b66008c13d8bfe8037003404b80450122000c14380490036010a022c005010a04cc3444043800a009400f8835010a1a24001828305120a1c1748a0d17122e540be858702fe1ac43a881af03620eec1de804504161a6c2958b670a1e236a00dc003050e1b0c00f801b02960d0417b88070086046204bc00d000a007c0018470811b007c00a8dc8801b0034043c03b002b000c1418289050e0ba436389450e39003600f800d1b0e000c1418289012e0212006c00d00060a1c1748763001a021400182830512025c042800d00060a0c144803b011a021c006800305060a2414380db002a039a043c1df001a0214001828305120a1c17484a1010e1ac434d86a30076025e151808d9bda1a22043c00305060a2414380850046038400ac5b10606012433e88210075) (ReplayFast.packedGroup 3 0x3404d4007800e000c00a800d00d214a400080590016040c661400b81ea0054034852900022252003c015001a016400280cf000603dc4404001802a003c000800b00b200143bd8059000a033c07980070031000603b800b00da178c00d8011014e0dbc04483b9000600342f18059000a001c00e811f000208ec15485af0172209418d81390aee0894401826b0c35002e00188810016006c30980c08017005c07b800b16ea004402c8005099227ac01a8433019e2dc41b585e3040a16bc4858b728017002c07b8b3a802f016400280170bc61dea00bc059000a16c407b837f06d61c1c14a8b728017000c0058059000a)) (q (ReplayFast.packedGroup 2 0x3cc0008d1c8013001c0018001112a330a003c003002a002c0038009001a01b400784d30a61003e2698b4c801b000c3f28cd480131c6403684d3000603aa003c3e1002a016400280070022003400485af06fe15bc00180f7183d00361f08060801700540038059000a01d405e4007802a001c03a800300b2) (q (ReplayFast.packedGroup 1 0xc00281628013001c00287c4800f000c3f74001804a000400a800700b2006c00280cf002a222402f40018002000c0144007801203d400180070012) (ReplayFast.packedGroup 0 0x106c6004c00182bf000e009c001c0070012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29862 : (runProg 6 (evenMask 217) (s29862,get4 s29862 0) p29862).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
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
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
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
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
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
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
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
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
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
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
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
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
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
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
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
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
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
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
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
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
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
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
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
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3224 := (m.upC 62 0 [60, 58, 30] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 62] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [15, 63] 0 1 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5938 := (m.poolC false [54] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 20] [63] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6017 := (m.poolC false [3, 57] [15] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 57] [63] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6085 := (m.poolC false [5, 54] [15] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6117 := (m.poolC false [6, 18] [15] 0 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6119 := (m.poolC false [6, 18] [63] 0 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6121 := (m.poolC false [6, 20] [15] 0 0 (by decide))
  have Z6123 := (m.poolC false [6, 20] [63] 0 0 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6137 := (m.poolC false [6, 36] [15] 0 0 (by decide))
  have Z6139 := (m.poolC false [6, 36] [63] 0 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6141 := (m.poolC false [6, 40] [15] 0 0 (by decide))
  have Z6143 := (m.poolC false [6, 40] [63] 0 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6185 := (m.poolC false [9, 20] [15] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 36] [63] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6217 := (m.poolC false [9, 54] [15] 0 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [15] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [63] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6301 := (m.poolC false [12, 20] [15] 0 0 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6317 := (m.poolC false [12, 36] [15] 0 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6319 := (m.poolC false [12, 36] [63] 0 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6321 := (m.poolC false [12, 40] [15] 0 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6323 := (m.poolC false [12, 40] [63] 0 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6333 := (m.poolC false [12, 54] [15] 0 0 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6373 := (m.poolC false [17, 40] [15] 0 0 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  intro h9 h50 h51 h54 h57 h61 h74 h75 h77 h89 h116 h118 h121 h125
  have u9 := posOk (f:=f) (i:=9) ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mpr h9)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u121 := negOk (f:=f) (i:=121) (fun eq => h121 ((cell (p:=z) (x:=56) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u9 (R u1 Z5 1) 9)
  have u3 := (R u9 (R u1 Z9 1) 9)
  have u5 := (R u9 (R u1 Z12 1) 9)
  have u17 := (R u9 (R u1 Z15 1) 9)
  have u33 := (R u9 (R u1 Z16 1) 9)
  have u73 := (R u9 Z406 9)
  have u11 := (R u75 Z512 75)
  have u25 := (R u89 Z1254 89)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u52 := (R u116 Z2628 116)
  have u53 := (R u61 (R u54 (R u49 Z2686 49) 54) 61)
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
  have u132 := (R Z3351 u194 194)
  have u134 := (R Z3372 u194 194)
  have u135 := (R Z3384 u196 196)
  have u146 := (R Z3488 u194 194)
  have u147 := (R Z3500 u196 196)
  have u149 := (R Z3521 u198 198)
  have u162 := (R Z3632 u194 194)
  have u163 := (R Z3644 u196 196)
  have u165 := (R Z3665 u198 198)
  have u169 := (R Z3703 u200 200)
  have u182 := (R Z3810 u194 194)
  have u183 := (R Z3820 u196 196)
  have good : Claims4 f s29862 := ⟨⟨⟨⟨⟨⟨(R u65 Z19 65),Z4882,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1101,Z5942,Z1101,Z1101⟩,⟨Z1919,Z6992,Z1919,Z1919⟩,(R (R (R Z2808 u51 51) u53 53) u183 183)⟩,⟨⟨Z277,Z5230,Z277,Z277⟩,⟨(R u89 (R (R Z1301 u73 73) u81 81) 89),(R Z6198 u74 74),(R u89 (R (R Z1301 u73 73) u81 81) 89),(R u89 (R (R Z1301 u73 73) u81 81) 89)⟩,⟨(R u112 Z2071 112),(R (R Z7192 u74 74) u77 77),(R u112 Z2071 112),(R u112 Z2071 112)⟩,(R Z3078 u52 52)⟩,⟨⟨(R u9 Z469 9),Z5502,(R u9 Z469 9),(R u9 Z469 9)⟩,⟨(R u32 Z1533 32),Z6540,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u112 Z2287 112),(R Z7415 u77 77),(R u112 Z2287 112),(R u112 Z2287 112)⟩,Z3454⟩,⟨⟨Z920,Z5743,Z920,Z920⟩,⟨Z1753,Z6804,Z1753,Z1753⟩,⟨(R u112 Z2477 112),Z7569,(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z4484⟩⟩,⟨⟨⟨(R u75 (R u65 Z125 65) 75),Z5001,(R u75 (R u65 Z125 65) 75),(R u75 (R u65 Z125 65) 75)⟩,⟨(R Z1143 u118 118),(R Z6036 u74 74),(R Z1143 u118 118),(R Z1143 u118 118)⟩,⟨Z1959,(R Z7049 u74 74),Z1959,Z1959⟩,Z2838⟩,⟨⟨Z297,Z5287,Z297,Z297⟩,⟨(R u89 Z1340 89),(R Z6304 u77 77),(R u89 Z1340 89),(R u89 Z1340 89)⟩,⟨Z2145,(R Z7215 u74 74),Z2145,Z2145⟩,Z3158⟩,⟨⟨(R u75 (R Z564 u73 73) 75),Z5547,(R u75 (R Z564 u73 73) 75),(R u75 (R Z564 u73 73) 75)⟩,⟨(R u32 Z1576 32),Z6648,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R (R Z2345 u77 77) u125 125),(R Z7450 u77 77),(R (R Z2345 u77 77) u125 125),(R (R Z2345 u77 77) u125 125)⟩,Z3572⟩,⟨⟨Z967,Z5794,Z967,Z967⟩,⟨Z1796,Z6856,Z1796,Z1796⟩,⟨(R (R u113 (R Z2521 u81 81) 113) u121 121),Z7608,(R (R u113 (R Z2521 u81 81) 113) u121 121),(R (R u113 (R Z2521 u81 81) 113) u121 121)⟩,Z4720⟩⟩,⟨⟨⟨Z177,Z5100,Z177,Z177⟩,⟨Z1186,(R Z6104 u74 74),Z1186,Z1186⟩,⟨Z2004,Z7087,Z2004,Z2004⟩,(R (R (R Z2968 u50 50) u57 57) u186 186)⟩,⟨⟨Z345,Z5389,Z345,Z345⟩,⟨(R u89 (R u75 Z1402 75) 89),(R Z6338 u77 77),(R u89 (R u75 Z1402 75) 89),(R u89 (R u75 Z1402 75) 89)⟩,⟨(R Z2187 u74 74),(R Z7249 u74 74),(R Z2187 u74 74),(R Z2187 u74 74)⟩,(R Z3261 u125 125)⟩,⟨⟨Z677,Z5573,Z677,Z677⟩,⟨(R u32 Z1629 32),Z6739,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u112 Z2378 112),(R Z7486 u77 77),(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3759⟩,⟨⟨Z1018,Z5823,Z1018,Z1018⟩,⟨Z1825,(R Z6909 u74 74),Z1825,Z1825⟩,⟨(R u113 Z2617 113),Z7663,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z4767⟩⟩,⟨⟨⟨Z193,Z5167,Z193,Z193⟩,⟨(R u32 Z1212 32),Z6139,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R u48 Z2032 48),Z7129,(R u48 Z2032 48),(R u48 Z2032 48)⟩,(R (R (R Z3020 u51 51) u57 57) u187 187)⟩,⟨⟨Z380,Z5463,Z380,Z380⟩,⟨(R u96 Z1452 96),Z6404,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2236,(R Z7276 u74 74),Z2236,Z2236⟩,Z3392⟩,⟨⟨(R u75 Z769 75),Z5652,(R u75 Z769 75),(R u75 Z769 75)⟩,⟨(R u96 Z1656 96),(R Z6762 u74 74),(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2430 112),Z7523,(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3863⟩,⟨⟨(R (R (R (R Z1068 u5 5) u17 17) u53 53) u149 149),Z5857,(R (R (R (R Z1068 u5 5) u17 17) u53 53) u149 149),(R (R (R (R Z1068 u5 5) u17 17) u53 53) u149 149)⟩,⟨Z1871,Z6947,Z1871,Z1871⟩,(R u113 Z2720 113),Z4819⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4900,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u54 Z1108 54),(R Z5964 u74 74),(R u54 Z1108 54),(R u54 Z1108 54)⟩,⟨Z1924,Z7002,Z1924,Z1924⟩,Z2821⟩,⟨⟨Z285,Z5256,Z285,Z285⟩,⟨Z1307,(R Z6208 u74 74),Z1307,Z1307⟩,⟨Z2083,(R (R Z7198 u74 74) u77 77),Z2083,Z2083⟩,(R u116 Z3092 116)⟩,⟨⟨Z478,Z5513,Z478,Z478⟩,⟨(R u96 Z1547 96),Z6564,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u61 Z2305 61),(R Z7421 u77 77),(R u61 Z2305 61),(R u61 Z2305 61)⟩,Z3462⟩,⟨⟨Z926,Z5749,Z926,Z926⟩,⟨Z1758,Z6819,Z1758,Z1758⟩,⟨(R u112 Z2481 112),Z7575,(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z4592⟩⟩,⟨⟨⟨(R u75 (R u65 Z129 65) 75),Z5027,(R u75 (R u65 Z129 65) 75),(R u75 (R u65 Z129 65) 75)⟩,⟨Z1154,Z6048,Z1154,Z1154⟩,⟨Z1972,(R Z7069 u77 77),Z1972,Z1972⟩,(R u54 Z2844 54)⟩,⟨⟨Z308,Z5291,Z308,Z308⟩,⟨(R Z1359 u74 74),(R Z6316 u77 77),(R Z1359 u74 74),(R Z1359 u74 74)⟩,⟨Z2156,(R Z7220 u74 74),Z2156,Z2156⟩,Z3203⟩,⟨⟨Z591,Z5556,Z591,Z591⟩,⟨(R u32 Z1581 32),(R Z6714 u74 74),(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u48 Z2350 48),(R Z7457 u77 77),(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3617⟩,⟨⟨(R Z985 u81 81),Z5803,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨Z1808,(R Z6886 u77 77),Z1808,Z1808⟩,⟨(R u113 Z2556 113),Z7643,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z4740⟩⟩,⟨⟨⟨Z181,Z5107,Z181,Z181⟩,⟨Z1190,Z6116,Z1190,Z1190⟩,⟨Z2015,Z7097,Z2015,Z2015⟩,Z2987⟩,⟨⟨Z349,Z5420,Z349,Z349⟩,⟨(R u32 Z1420 32),Z6356,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2203,(R Z7255 u74 74),Z2203,Z2203⟩,(R u48 (R u32 Z3283 32) 48)⟩,⟨⟨Z695,Z5579,Z695,Z695⟩,⟨(R u96 Z1644 96),Z6745,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2388 112),Z7493,(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3763⟩,⟨⟨Z1027,Z5830,Z1027,Z1027⟩,⟨Z1845,(R Z6915 u74 74),Z1845,Z1845⟩,⟨(R u116 Z2666 116),Z7682,(R u116 Z2666 116),(R u116 Z2666 116)⟩,Z4773⟩⟩,⟨⟨⟨(R u65 Z232 65),Z5185,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u32 Z1221 32),Z6156,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u48 Z2041 48),Z7138,(R u48 Z2041 48),(R u48 Z2041 48)⟩,Z3031⟩,⟨⟨Z398,Z5478,Z398,Z398⟩,⟨Z1466,Z6424,Z1466,Z1466⟩,⟨(R u48 Z2249 48),(R Z7398 u77 77),(R u48 Z2249 48),(R u48 Z2249 48)⟩,Z3397⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5694,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6783 u77 77),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u112 Z2434 112),Z7531,(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z4020⟩,⟨⟨Z1076,Z5864,Z1076,Z1076⟩,⟨(R (R (R Z1895 u5 5) u53 53) u165 165),Z6957,(R (R (R Z1895 u5 5) u53 53) u165 165),(R (R (R Z1895 u5 5) u53 53) u165 165)⟩,(R u54 Z2749 54),Z4848⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z4916,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1122,Z5996,Z1122,Z1122⟩,⟨(R u54 Z1940 54),(R (R Z7038 u74 74) u77 77),(R u54 Z1940 54),(R u54 Z1940 54)⟩,Z2830⟩,⟨⟨Z289,Z5263,Z289,Z289⟩,⟨Z1326,(R Z6224 u74 74),Z1326,Z1326⟩,⟨(R (R (R Z2104 u33 33) u57 57) u169 169),(R Z7203 u74 74),(R (R (R Z2104 u33 33) u57 57) u169 169),(R (R (R Z2104 u33 33) u57 57) u169 169)⟩,(R u61 Z3108 61)⟩,⟨⟨(R u75 Z547 75),Z5534,(R u75 Z547 75),(R u75 Z547 75)⟩,⟨(R u96 Z1557 96),Z6592,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u61 Z2312 61),(R Z7427 u77 77),(R u61 Z2312 61),(R u61 Z2312 61)⟩,Z3512⟩,⟨⟨(R Z932 u81 81),Z5764,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨Z1762,Z6825,Z1762,Z1762⟩,⟨(R u112 Z2485 112),Z7590,(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z4624⟩⟩,⟨⟨⟨Z159,Z5062,Z159,Z159⟩,⟨Z1165,Z6064,Z1165,Z1165⟩,⟨(R Z1976 u118 118),(R Z7074 u77 77),(R Z1976 u118 118),(R Z1976 u118 118)⟩,(R u116 Z2885 116)⟩,⟨⟨(R (R (R Z326 u3 3) u5 5) u135 135),Z5306,(R (R (R Z326 u3 3) u5 5) u135 135),(R (R (R Z326 u3 3) u5 5) u135 135)⟩,⟨(R (R Z1381 u11 11) u25 25),(R Z6320 u77 77),(R (R Z1381 u11 11) u25 25),(R (R Z1381 u11 11) u25 25)⟩,⟨Z2165,(R Z7228 u74 74),Z2165,Z2165⟩,(R u61 Z3222 61)⟩,⟨⟨(R u9 Z619 9),Z5560,(R u9 Z619 9),(R u9 Z619 9)⟩,⟨(R u96 Z1601 96),Z6722,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2360 48),(R Z7464 u77 77),(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3652⟩,⟨⟨Z990,Z5810,Z990,Z990⟩,⟨Z1813,Z6893,Z1813,Z1813⟩,⟨(R u116 (R u113 Z2603 113) 116),Z7649,(R u116 (R u113 Z2603 113) 116),(R u116 (R u113 Z2603 113) 116)⟩,Z4750⟩⟩,⟨⟨⟨Z185,Z5143,Z185,Z185⟩,⟨Z1196,Z6120,Z1196,Z1196⟩,⟨Z2019,Z7104,Z2019,Z2019⟩,(R Z2995 u121 121)⟩,⟨⟨Z353,Z5429,Z353,Z353⟩,⟨(R u32 Z1431 32),Z6368,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2223,(R Z7262 u74 74),Z2223,Z2223⟩,(R u112 (R u96 Z3309 96) 112)⟩,⟨⟨(R Z723 u74 74),Z5585,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R u96 Z1648 96),(R Z6751 u74 74),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2406 48),Z7502,(R u48 Z2406 48),(R u48 Z2406 48)⟩,Z3830⟩,⟨⟨(R u116 Z1031 116),Z5834,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨(R u116 Z1852 116),(R Z6936 u77 77),(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨(R u116 Z2674 116),Z7741,(R u116 Z2674 116),(R u116 Z2674 116)⟩,Z4782⟩⟩,⟨⟨⟨Z261,Z5211,Z261,Z261⟩,⟨(R u96 Z1236 96),(R (R Z6174 u74 74) u77 77),(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u48 Z2048 48),Z7148,(R u48 Z2048 48),(R u48 Z2048 48)⟩,Z3045⟩,⟨⟨Z405,Z5484,Z405,Z405⟩,⟨(R u61 Z1486 61),Z6456,(R u61 Z1486 61),(R u61 Z1486 61)⟩,⟨(R u112 Z2269 112),(R Z7403 u77 77),(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3432⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5707,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1723,(R Z6789 u77 77),Z1723,Z1723⟩,⟨(R u48 Z2462 48),Z7537,(R u48 Z2462 48),(R u48 Z2462 48)⟩,Z4164⟩,⟨⟨Z1088,Z5868,Z1088,Z1088⟩,⟨Z1900,Z6967,Z1900,Z1900⟩,(R (R u54 (R (R Z2756 u50 50) u53 53) 54) u182 182),Z4858⟩⟩⟩,⟨⟨⟨⟨(R Z87 u74 74),Z4932,(R Z87 u74 74),(R Z87 u74 74)⟩,⟨Z1129,Z6019,Z1129,Z1129⟩,⟨Z1951,(R Z7043 u74 74),Z1951,Z1951⟩,Z2834⟩,⟨⟨Z293,Z5267,Z293,Z293⟩,⟨Z1333,(R Z6298 u77 77),Z1333,Z1333⟩,⟨(R (R Z2134 u73 73) u121 121),(R Z7208 u74 74),(R (R Z2134 u73 73) u121 121),(R (R Z2134 u73 73) u121 121)⟩,(R (R u61 (R (R Z3126 u53 53) u57 57) 61) u189 189)⟩,⟨⟨(R u75 (R Z559 u73 73) 75),Z5539,(R u75 (R Z559 u73 73) 75),(R u75 (R Z559 u73 73) 75)⟩,⟨Z1572,Z6620,Z1572,Z1572⟩,⟨Z2332,(R Z7444 u77 77),Z2332,Z2332⟩,Z3536⟩,⟨⟨(R (R (R Z958 u17 17) u51 51) u147 147),Z5789,(R (R (R Z958 u17 17) u51 51) u147 147),(R (R (R Z958 u17 17) u51 51) u147 147)⟩,⟨(R (R (R Z1786 u33 33) u51 51) u163 163),Z6841,(R (R (R Z1786 u33 33) u51 51) u163 163),(R (R (R Z1786 u33 33) u51 51) u163 163)⟩,⟨(R u113 Z2509 113),Z7597,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z4648⟩⟩,⟨⟨⟨(R (R (R Z165 u2 2) u3 3) u132 132),Z5091,(R (R (R Z165 u2 2) u3 3) u132 132),(R (R (R Z165 u2 2) u3 3) u132 132)⟩,⟨Z1177,Z6085,Z1177,Z1177⟩,⟨Z1990,(R Z7080 u77 77),Z1990,Z1990⟩,Z2959⟩,⟨⟨Z336,Z5312,Z336,Z336⟩,⟨(R u89 Z1390 89),(R Z6324 u77 77),(R u89 Z1390 89),(R u89 Z1390 89)⟩,⟨Z2183,(R Z7234 u74 74),Z2183,Z2183⟩,(R u61 Z3226 61)⟩,⟨⟨Z628,Z5564,Z628,Z628⟩,⟨(R u96 Z1605 96),(R Z6731 u74 74),(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u48 Z2364 48),(R Z7471 u77 77),(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3672⟩,⟨⟨Z997,Z5814,Z997,Z997⟩,⟨Z1818,(R Z6904 u74 74),Z1818,Z1818⟩,⟨(R u113 Z2613 113),Z7656,(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z4757⟩⟩,⟨⟨⟨Z189,Z5147,Z189,Z189⟩,⟨Z1200,Z6130,Z1200,Z1200⟩,⟨Z2026,Z7111,Z2026,Z2026⟩,Z3005⟩,⟨⟨Z374,Z5455,Z374,Z374⟩,⟨(R u96 Z1445 96),Z6388,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2229,(R Z7269 u74 74),Z2229,Z2229⟩,Z3335⟩,⟨⟨Z748,Z5624,Z748,Z748⟩,⟨(R u96 Z1652 96),(R Z6756 u74 74),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u48 Z2410 48),Z7508,(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3859⟩,⟨⟨Z1044,Z5848,Z1044,Z1044⟩,⟨Z1859,(R Z6942 u77 77),Z1859,Z1859⟩,⟨(R u116 Z2678 116),Z7779,(R u116 Z2678 116),(R u116 Z2678 116)⟩,Z4808⟩⟩,⟨⟨⟨(R (R (R Z269 u2 2) u5 5) u134 134),Z5221,(R (R (R Z269 u2 2) u5 5) u134 134),(R (R (R Z269 u2 2) u5 5) u134 134)⟩,⟨(R u96 Z1244 96),(R Z6185 u74 74),(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u112 Z2064 112),Z7167,(R u112 Z2064 112),(R u112 Z2064 112)⟩,(R Z3049 u121 121)⟩,⟨⟨(R (R (R u9 Z429 9) u11 11) u25 25),Z5495,(R (R (R u9 Z429 9) u11 11) u25 25),(R (R (R u9 Z429 9) u11 11) u25 25)⟩,⟨(R u32 Z1522 32),Z6480,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u112 Z2279 112),(R Z7409 u77 77),(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3437⟩,⟨⟨Z894,Z5724,Z894,Z894⟩,⟨(R (R (R (R Z1737 u2 2) u33 33) u50 50) u162 162),Z6794,(R (R (R (R Z1737 u2 2) u33 33) u50 50) u162 162),(R (R (R (R Z1737 u2 2) u33 33) u50 50) u162 162)⟩,⟨(R u112 Z2473 112),Z7549,(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z4288⟩,⟨⟨(R Z1093 u81 81),Z5872,(R Z1093 u81 81),(R Z1093 u81 81)⟩,⟨Z1907,Z6974,Z1907,Z1907⟩,Z2795,Z4877⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z4887,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u54 Z1102 54),Z5956,(R u54 Z1102 54),(R u54 Z1102 54)⟩,⟨Z1920,Z6994,Z1920,Z1920⟩,(R (R (R Z2810 u51 51) u53 53) u183 183)⟩,⟨⟨Z281,Z5231,Z281,Z281⟩,⟨(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),(R Z6200 u74 74),(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121)⟩,⟨(R u112 Z2073 112),(R (R Z7193 u74 74) u77 77),(R u112 Z2073 112),(R u112 Z2073 112)⟩,(R u116 Z3080 116)⟩,⟨⟨Z471,Z5504,Z471,Z471⟩,⟨(R u32 Z1534 32),Z6544,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2292,(R Z7416 u77 77),Z2292,Z2292⟩,Z3456⟩,⟨⟨Z921,Z5744,Z921,Z921⟩,⟨Z1755,Z6806,Z1755,Z1755⟩,⟨(R u112 Z2478 112),Z7570,(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z4512⟩⟩,⟨⟨⟨(R u65 Z126 65),Z5003,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1145 u118 118),(R Z6042 u77 77),(R Z1145 u118 118),(R Z1145 u118 118)⟩,⟨Z1963,(R Z7050 u74 74),Z1963,Z1963⟩,Z2839⟩,⟨⟨Z298,Z5288,Z298,Z298⟩,⟨(R u89 Z1342 89),(R Z6310 u77 77),(R u89 Z1342 89),(R u89 Z1342 89)⟩,⟨Z2146,(R Z7217 u74 74),Z2146,Z2146⟩,(R u61 (R u54 Z3163 54) 61)⟩,⟨⟨Z565,Z5550,Z565,Z565⟩,⟨(R u32 Z1577 32),Z6692,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R (R Z2346 u77 77) u125 125),(R Z7451 u77 77),(R (R Z2346 u77 77) u125 125),(R (R Z2346 u77 77) u125 125)⟩,Z3614⟩,⟨⟨Z968,Z5795,Z968,Z968⟩,⟨Z1797,Z6866,Z1797,Z1797⟩,⟨(R u116 (R u113 Z2550 113) 116),Z7614,(R u116 (R u113 Z2550 113) 116),(R u116 (R u113 Z2550 113) 116)⟩,Z4732⟩⟩,⟨⟨⟨Z178,Z5101,Z178,Z178⟩,⟨Z1187,(R Z6110 u77 77),Z1187,Z1187⟩,⟨Z2006,Z7088,Z2006,Z2006⟩,(R (R (R Z2970 u50 50) u57 57) u186 186)⟩,⟨⟨Z346,Z5413,Z346,Z346⟩,⟨(R u75 Z1405 75),(R Z6340 u77 77),(R u75 Z1405 75),(R u75 Z1405 75)⟩,⟨(R Z2188 u74 74),(R Z7250 u74 74),(R Z2188 u74 74),(R Z2188 u74 74)⟩,Z3264⟩,⟨⟨Z678,Z5574,Z678,Z678⟩,⟨(R u32 Z1633 32),Z6740,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u112 Z2385 112),Z7489,(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3760⟩,⟨⟨(R u116 Z1019 116),Z5826,(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨Z1827,(R Z6910 u74 74),Z1827,Z1827⟩,⟨(R u116 Z2662 116),Z7664,(R u116 Z2662 116),(R u116 Z2662 116)⟩,Z4768⟩⟩,⟨⟨⟨(R u65 Z221 65),Z5178,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u32 Z1215 32),Z6140,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u48 Z2035 48),Z7130,(R u48 Z2035 48),(R u48 Z2035 48)⟩,(R (R (R Z3021 u51 51) u57 57) u187 187)⟩,⟨⟨Z386,Z5473,Z386,Z386⟩,⟨(R u96 Z1456 96),Z6412,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2242,(R Z7287 u74 74),Z2242,Z2242⟩,Z3393⟩,⟨⟨(R Z774 u77 77),Z5671,(R Z774 u77 77),(R Z774 u77 77)⟩,⟨(R u96 Z1657 96),(R Z6779 u77 77),(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2431 112),Z7524,(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3864⟩,⟨⟨Z1070,Z5858,Z1070,Z1070⟩,⟨Z1873,Z6950,Z1873,Z1873⟩,(R u113 Z2726 113),Z4821⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u73 73) u81 81),Z4903,(R (R (R u65 Z34 65) u73 73) u81 81),(R (R (R u65 Z34 65) u73 73) u81 81)⟩,⟨(R u54 Z1113 54),(R Z5970 u77 77),(R u54 Z1113 54),(R u54 Z1113 54)⟩,⟨(R u54 Z1930 54),Z7009,(R u54 Z1930 54),(R u54 Z1930 54)⟩,Z2822⟩,⟨⟨Z286,Z5257,Z286,Z286⟩,⟨Z1322,(R Z6217 u74 74),Z1322,Z1322⟩,⟨(R u9 Z2087 9),(R (R Z7199 u74 74) u77 77),(R u9 Z2087 9),(R u9 Z2087 9)⟩,(R u116 Z3093 116)⟩,⟨⟨(R u75 Z544 75),Z5524,(R u75 Z544 75),(R u75 Z544 75)⟩,⟨(R u96 Z1548 96),Z6572,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2306,(R Z7424 u77 77),Z2306,Z2306⟩,Z3463⟩,⟨⟨Z927,Z5752,Z927,Z927⟩,⟨Z1759,Z6820,Z1759,Z1759⟩,⟨(R u112 Z2482 112),Z7576,(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z4596⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5028,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1160,Z6052,Z1160,Z1160⟩,⟨(R Z1973 u118 118),(R Z7070 u77 77),(R Z1973 u118 118),(R Z1973 u118 118)⟩,(R Z2865 u52 52)⟩,⟨⟨Z309,Z5303,Z309,Z309⟩,⟨Z1360,(R Z6317 u77 77),Z1360,Z1360⟩,⟨Z2159,(R Z7223 u74 74),Z2159,Z2159⟩,(R (R Z3206 u118 118) u125 125)⟩,⟨⟨(R u75 Z599 75),Z5557,(R u75 Z599 75),(R u75 Z599 75)⟩,⟨(R u32 Z1582 32),(R Z6716 u77 77),(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2351 48),(R Z7458 u77 77),(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3618⟩,⟨⟨(R Z986 u81 81),Z5805,(R Z986 u81 81),(R Z986 u81 81)⟩,⟨Z1809,Z6887,Z1809,Z1809⟩,⟨(R u113 Z2557 113),Z7644,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z4742⟩⟩,⟨⟨⟨Z182,Z5137,Z182,Z182⟩,⟨Z1193,Z6117,Z1193,Z1193⟩,⟨Z2016,Z7098,Z2016,Z2016⟩,Z2988⟩,⟨⟨Z350,Z5422,Z350,Z350⟩,⟨(R u32 Z1424 32),Z6362,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2217,(R Z7257 u74 74),Z2217,Z2217⟩,(R u48 (R u32 Z3284 32) 48)⟩,⟨⟨Z697,Z5580,Z697,Z697⟩,⟨(R u96 Z1645 96),Z6746,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2389 112),Z7494,(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3764⟩,⟨⟨(R u116 Z1028 116),Z5831,(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨Z1846,(R Z6932 u77 77),Z1846,Z1846⟩,⟨(R u116 Z2670 116),Z7733,(R u116 Z2670 116),(R u116 Z2670 116)⟩,Z4779⟩⟩,⟨⟨⟨(R u65 Z233 65),Z5186,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u96 Z1229 96),Z6158,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u48 Z2044 48),Z7141,(R u48 Z2044 48),(R u48 Z2044 48)⟩,Z3032⟩,⟨⟨Z401,Z5479,Z401,Z401⟩,⟨(R u61 Z1476 61),Z6436,(R u61 Z1476 61),(R u61 Z1476 61)⟩,⟨(R u48 Z2254 48),(R Z7399 u77 77),(R u48 Z2254 48),(R u48 Z2254 48)⟩,Z3399⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5697,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6784 u77 77),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u112 Z2435 112),Z7532,(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z4032⟩,⟨⟨Z1077,Z5865,Z1077,Z1077⟩,⟨(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165),Z6959,(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165)⟩,(R u54 Z2750 54),Z4850⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z4919,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1124,Z6000,Z1124,Z1124⟩,⟨(R u54 Z1941 54),(R Z7039 u74 74),(R u54 Z1941 54),(R u54 Z1941 54)⟩,Z2831⟩,⟨⟨Z290,Z5264,Z290,Z290⟩,⟨Z1327,(R Z6226 u74 74),Z1327,Z1327⟩,⟨Z2110,(R Z7205 u74 74),Z2110,Z2110⟩,(R u61 Z3109 61)⟩,⟨⟨(R u75 Z548 75),Z5536,(R u75 Z548 75),(R u75 Z548 75)⟩,⟨(R u96 Z1558 96),Z6596,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u61 Z2314 61),(R Z7430 u77 77),(R u61 Z2314 61),(R u61 Z2314 61)⟩,Z3514⟩,⟨⟨(R Z933 u81 81),Z5767,(R Z933 u81 81),(R Z933 u81 81)⟩,⟨Z1763,Z6826,Z1763,Z1763⟩,⟨(R u112 Z2487 112),Z7593,(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z4628⟩⟩,⟨⟨⟨Z160,Z5068,Z160,Z160⟩,⟨Z1167,Z6066,Z1167,Z1167⟩,⟨Z1977,(R Z7075 u77 77),Z1977,Z1977⟩,(R Z2890 u118 118)⟩,⟨⟨Z332,Z5308,Z332,Z332⟩,⟨(R (R Z1383 u11 11) u25 25),(R Z6321 u77 77),(R (R Z1383 u11 11) u25 25),(R (R Z1383 u11 11) u25 25)⟩,⟨Z2167,(R Z7229 u74 74),Z2167,Z2167⟩,(R u61 Z3223 61)⟩,⟨⟨Z621,Z5561,Z621,Z621⟩,⟨(R u96 Z1602 96),Z6724,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u48 Z2361 48),(R Z7465 u77 77),(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3656⟩,⟨⟨Z991,Z5811,Z991,Z991⟩,⟨Z1814,Z6899,Z1814,Z1814⟩,⟨(R u116 (R u113 Z2604 113) 116),Z7650,(R u116 (R u113 Z2604 113) 116),(R u116 (R u113 Z2604 113) 116)⟩,Z4751⟩⟩,⟨⟨⟨Z186,Z5144,Z186,Z186⟩,⟨Z1197,Z6121,Z1197,Z1197⟩,⟨Z2022,Z7108,Z2022,Z2022⟩,(R Z2996 u121 121)⟩,⟨⟨Z354,Z5430,Z354,Z354⟩,⟨(R u32 Z1432 32),Z6372,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u75 Z2224 75),(R Z7263 u74 74),(R u75 Z2224 75),(R u75 Z2224 75)⟩,(R u112 (R u96 Z3310 96) 112)⟩,⟨⟨Z739,Z5586,Z739,Z739⟩,⟨(R u96 Z1649 96),(R Z6752 u74 74),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2407 48),Z7503,(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3831⟩,⟨⟨(R u116 Z1034 116),Z5835,(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨(R u116 Z1854 116),(R Z6937 u77 77),(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u116 Z2675 116),Z7751,(R u116 Z2675 116),(R u116 Z2675 116)⟩,Z4783⟩⟩,⟨⟨⟨Z262,Z5213,Z262,Z262⟩,⟨(R u96 Z1238 96),(R Z6178 u74 74),(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u48 Z2050 48),Z7149,(R u48 Z2050 48),(R u48 Z2050 48)⟩,(R Z3046 u121 121)⟩,⟨⟨(R u9 (R u1 Z411 1) 9),Z5486,(R u9 (R u1 Z411 1) 9),(R u9 (R u1 Z411 1) 9)⟩,⟨(R u89 Z1497 89),Z6460,(R u89 Z1497 89),(R u89 Z1497 89)⟩,⟨(R u112 Z2273 112),(R Z7404 u77 77),(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3433⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5720,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R (R (R Z1733 u33 33) u50 50) u162 162),(R Z6790 u77 77),(R (R (R Z1733 u33 33) u50 50) u162 162),(R (R (R Z1733 u33 33) u50 50) u162 162)⟩,⟨(R u48 Z2465 48),Z7539,(R u48 Z2465 48),(R u48 Z2465 48)⟩,Z4212⟩,⟨⟨(R Z1089 u81 81),Z5869,(R Z1089 u81 81),(R Z1089 u81 81)⟩,⟨Z1901,Z6969,Z1901,Z1901⟩,(R (R u54 (R (R Z2757 u50 50) u53 53) 54) u182 182),Z4871⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z4935,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1133,Z6020,Z1133,Z1133⟩,⟨Z1954,(R Z7044 u74 74),Z1954,Z1954⟩,Z2835⟩,⟨⟨Z294,Z5280,Z294,Z294⟩,⟨(R u89 Z1335 89),(R Z6300 u77 77),(R u89 Z1335 89),(R u89 Z1335 89)⟩,⟨(R (R Z2135 u73 73) u121 121),(R Z7211 u74 74),(R (R Z2135 u73 73) u121 121),(R (R Z2135 u73 73) u121 121)⟩,(R (R u61 (R (R Z3127 u53 53) u57 57) 61) u189 189)⟩,⟨⟨(R u75 (R Z560 u73 73) 75),Z5540,(R u75 (R Z560 u73 73) 75),(R u75 (R Z560 u73 73) 75)⟩,⟨(R u32 Z1573 32),Z6624,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R Z2342 u125 125),(R Z7445 u77 77),(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3564⟩,⟨⟨(R (R (R (R Z959 u3 3) u17 17) u51 51) u147 147),Z5791,(R (R (R (R Z959 u3 3) u17 17) u51 51) u147 147),(R (R (R (R Z959 u3 3) u17 17) u51 51) u147 147)⟩,⟨(R (R (R (R Z1788 u3 3) u33 33) u51 51) u163 163),Z6845,(R (R (R (R Z1788 u3 3) u33 33) u51 51) u163 163),(R (R (R (R Z1788 u3 3) u33 33) u51 51) u163 163)⟩,⟨(R u113 Z2511 113),Z7601,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z4656⟩⟩,⟨⟨⟨Z173,Z5093,Z173,Z173⟩,⟨Z1178,Z6088,Z1178,Z1178⟩,⟨Z1993,Z7082,Z1993,Z1993⟩,Z2962⟩,⟨⟨Z340,Z5362,Z340,Z340⟩,⟨(R u89 (R u75 Z1398 75) 89),(R Z6333 u77 77),(R u89 (R u75 Z1398 75) 89),(R u89 (R u75 Z1398 75) 89)⟩,⟨(R Z2184 u74 74),(R Z7235 u74 74),(R Z2184 u74 74),(R Z2184 u74 74)⟩,Z3255⟩,⟨⟨(R u9 Z631 9),Z5565,(R u9 Z631 9),(R u9 Z631 9)⟩,⟨(R u96 Z1606 96),(R Z6733 u77 77),(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2375 112),(R Z7472 u77 77),(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3708⟩,⟨⟨Z1010,Z5815,Z1010,Z1010⟩,⟨Z1819,(R Z6905 u74 74),Z1819,Z1819⟩,⟨(R u113 Z2614 113),Z7657,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z4759⟩⟩,⟨⟨⟨Z190,Z5160,Z190,Z190⟩,⟨(R u32 Z1203 32),Z6132,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z2027,Z7114,Z2027,Z2027⟩,Z3006⟩,⟨⟨Z377,Z5456,Z377,Z377⟩,⟨(R u96 Z1446 96),Z6392,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u75 Z2230 75),(R Z7270 u74 74),(R u75 Z2230 75),(R u75 Z2230 75)⟩,Z3337⟩,⟨⟨(R Z749 u11 11),Z5645,(R Z749 u11 11),(R Z749 u11 11)⟩,⟨(R u96 Z1653 96),(R Z6757 u74 74),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u48 Z2411 48),Z7509,(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3860⟩,⟨⟨(R (R (R Z1064 u17 17) u53 53) u149 149),Z5849,(R (R (R Z1064 u17 17) u53 53) u149 149),(R (R (R Z1064 u17 17) u53 53) u149 149)⟩,⟨(R u116 Z1860 116),(R Z6943 u77 77),(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u116 Z2679 116),Z7800,(R u116 Z2679 116),(R u116 Z2679 116)⟩,Z4811⟩⟩,⟨⟨⟨(R (R (R Z270 u2 2) u5 5) u134 134),Z5224,(R (R (R Z270 u2 2) u5 5) u134 134),(R (R (R Z270 u2 2) u5 5) u134 134)⟩,⟨(R u96 Z1245 96),(R Z6186 u74 74),(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u112 Z2065 112),(R (R Z7188 u74 74) u77 77),(R u112 Z2065 112),(R u112 Z2065 112)⟩,(R Z3051 u121 121)⟩,⟨⟨(R u9 Z460 9),Z5497,(R u9 Z460 9),(R u9 Z460 9)⟩,⟨(R u32 Z1523 32),Z6484,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u112 Z2280 112),(R Z7411 u77 77),(R u112 Z2280 112),(R u112 Z2280 112)⟩,Z3439⟩,⟨⟨(R (R (R (R Z906 u2 2) u17 17) u50 50) u146 146),Z5727,(R (R (R (R Z906 u2 2) u17 17) u50 50) u146 146),(R (R (R (R Z906 u2 2) u17 17) u50 50) u146 146)⟩,⟨Z1749,Z6798,Z1749,Z1749⟩,⟨(R u112 Z2474 112),Z7550,(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z4316⟩,⟨⟨(R Z1094 u81 81),Z5874,(R Z1094 u81 81),(R Z1094 u81 81)⟩,⟨Z1911,Z6975,Z1911,Z1911⟩,Z2796,Z4878⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4896,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u54 Z1104 54),Z5960,(R u54 Z1104 54),(R u54 Z1104 54)⟩,⟨Z1922,Z6997,Z1922,Z1922⟩,(R (R (R Z2813 u51 51) u53 53) u183 183)⟩,⟨⟨Z282,Z5233,Z282,Z282⟩,⟨(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),(R Z6204 u74 74),(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121)⟩,⟨(R u112 Z2074 112),(R (R Z7194 u74 74) u77 77),(R u112 Z2074 112),(R u112 Z2074 112)⟩,(R u116 Z3086 116)⟩,⟨⟨Z472,Z5505,Z472,Z472⟩,⟨(R u32 Z1535 32),Z6556,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2295,(R Z7419 u77 77),Z2295,Z2295⟩,Z3458⟩,⟨⟨Z922,Z5745,Z922,Z922⟩,⟨Z1756,Z6814,Z1756,Z1756⟩,⟨(R u112 Z2479 112),Z7571,(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z4520⟩⟩,⟨⟨⟨(R u65 Z127 65),Z5007,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1147 u118 118),(R Z6044 u77 77),(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨Z1968,(R Z7051 u74 74),Z1968,Z1968⟩,Z2840⟩,⟨⟨Z299,Z5289,Z299,Z299⟩,⟨Z1348,(R Z6312 u77 77),Z1348,Z1348⟩,⟨Z2150,(R Z7218 u74 74),Z2150,Z2150⟩,(R u61 (R u54 Z3166 54) 61)⟩,⟨⟨(R Z588 u11 11),Z5551,(R Z588 u11 11),(R Z588 u11 11)⟩,⟨(R u32 Z1578 32),Z6696,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R (R Z2347 u77 77) u125 125),(R Z7453 u77 77),(R (R Z2347 u77 77) u125 125),(R (R Z2347 u77 77) u125 125)⟩,Z3615⟩,⟨⟨Z979,Z5800,Z979,Z979⟩,⟨Z1798,Z6881,Z1798,Z1798⟩,⟨(R u116 (R u113 Z2551 113) 116),Z7615,(R u116 (R u113 Z2551 113) 116),(R u116 (R u113 Z2551 113) 116)⟩,Z4733⟩⟩,⟨⟨⟨Z179,Z5103,Z179,Z179⟩,⟨Z1188,(R Z6112 u77 77),Z1188,Z1188⟩,⟨Z2007,Z7092,Z2007,Z2007⟩,(R (R (R Z2971 u50 50) u57 57) u186 186)⟩,⟨⟨Z347,Z5414,Z347,Z347⟩,⟨(R u75 Z1406 75),(R Z6344 u77 77),(R u75 Z1406 75),(R u75 Z1406 75)⟩,⟨Z2189,(R Z7253 u74 74),Z2189,Z2189⟩,(R u48 (R u32 Z3274 32) 48)⟩,⟨⟨Z679,Z5576,Z679,Z679⟩,⟨(R u32 Z1642 32),Z6741,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2386 112),Z7491,(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3761⟩,⟨⟨Z1021,Z5827,Z1021,Z1021⟩,⟨(R Z1843 u52 52),(R Z6913 u74 74),(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨(R u116 Z2663 116),Z7669,(R u116 Z2663 116),(R u116 Z2663 116)⟩,Z4771⟩⟩,⟨⟨⟨(R u65 Z226 65),Z5183,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u32 Z1218 32),Z6141,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u48 Z2038 48),Z7133,(R u48 Z2038 48),(R u48 Z2038 48)⟩,(R (R (R Z3023 u51 51) u57 57) u187 187)⟩,⟨⟨Z389,Z5476,Z389,Z389⟩,⟨(R u96 Z1457 96),Z6416,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u48 Z2243 48),(R Z7288 u74 74),(R u48 Z2243 48),(R u48 Z2243 48)⟩,Z3394⟩,⟨⟨Z777,Z5679,Z777,Z777⟩,⟨(R u96 Z1658 96),(R Z6780 u77 77),(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2432 112),Z7528,(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3875⟩,⟨⟨Z1071,Z5859,Z1071,Z1071⟩,⟨(R (R (R Z1892 u33 33) u53 53) u165 165),Z6951,(R (R (R Z1892 u33 33) u53 53) u165 165),(R (R (R Z1892 u33 33) u53 53) u165 165)⟩,(R (R Z2731 u118 118) u125 125),Z4822⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z4905,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u54 Z1114 54),Z5983,(R u54 Z1114 54),(R u54 Z1114 54)⟩,⟨Z1931,Z7019,Z1931,Z1931⟩,Z2827⟩,⟨⟨Z287,Z5259,Z287,Z287⟩,⟨Z1323,(R Z6218 u74 74),Z1323,Z1323⟩,⟨(R u9 Z2090 9),(R (R Z7200 u74 74) u77 77),(R u9 Z2090 9),(R u9 Z2090 9)⟩,(R u116 Z3098 116)⟩,⟨⟨(R u75 Z545 75),Z5526,(R u75 Z545 75),(R u75 Z545 75)⟩,⟨(R u96 Z1549 96),Z6576,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2310,(R Z7425 u77 77),Z2310,Z2310⟩,Z3467⟩,⟨⟨Z929,Z5759,Z929,Z929⟩,⟨Z1760,Z6821,Z1760,Z1760⟩,⟨(R u112 Z2483 112),Z7588,(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z4604⟩⟩,⟨⟨⟨Z141,Z5053,Z141,Z141⟩,⟨Z1161,Z6056,Z1161,Z1161⟩,⟨(R Z1974 u118 118),(R Z7072 u77 77),(R Z1974 u118 118),(R Z1974 u118 118)⟩,(R u116 Z2872 116)⟩,⟨⟨Z310,Z5304,Z310,Z310⟩,⟨Z1369,(R Z6318 u77 77),Z1369,Z1369⟩,⟨Z2162,(R Z7224 u74 74),Z2162,Z2162⟩,(R (R Z3208 u118 118) u125 125)⟩,⟨⟨(R u75 Z600 75),Z5558,(R u75 Z600 75),(R u75 Z600 75)⟩,⟨(R u96 Z1599 96),Z6718,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2352 48),(R Z7459 u77 77),(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3619⟩,⟨⟨(R Z988 u81 81),Z5807,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1810,Z6889,Z1810,Z1810⟩,⟨(R u113 Z2558 113),Z7645,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z4746⟩⟩,⟨⟨⟨Z183,Z5139,Z183,Z183⟩,⟨Z1194,Z6118,Z1194,Z1194⟩,⟨Z2017,Z7099,Z2017,Z2017⟩,(R Z2993 u121 121)⟩,⟨⟨Z351,Z5423,Z351,Z351⟩,⟨(R u32 Z1426 32),Z6364,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2218,(R Z7258 u74 74),Z2218,Z2218⟩,(R u112 (R u96 Z3300 96) 112)⟩,⟨⟨(R (R Z720 u74 74) u77 77),Z5582,(R (R Z720 u74 74) u77 77),(R (R Z720 u74 74) u77 77)⟩,⟨(R u96 Z1646 96),(R (R Z6749 u74 74) u77 77),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2403 48),Z7498,(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3828⟩,⟨⟨Z1029,Z5832,Z1029,Z1029⟩,⟨(R u116 Z1847 116),(R Z6933 u77 77),(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u116 Z2671 116),Z7734,(R u116 Z2671 116),(R u116 Z2671 116)⟩,Z4780⟩⟩,⟨⟨⟨(R u65 Z239 65),Z5189,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u96 Z1232 96),Z6160,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u48 Z2045 48),Z7142,(R u48 Z2045 48),(R u48 Z2045 48)⟩,Z3035⟩,⟨⟨Z403,Z5480,Z403,Z403⟩,⟨(R u61 Z1481 61),Z6440,(R u61 Z1481 61),(R u61 Z1481 61)⟩,⟨(R u48 Z2259 48),(R Z7401 u77 77),(R u48 Z2259 48),(R u48 Z2259 48)⟩,Z3401⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5704,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6785 u77 77),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u112 Z2436 112),Z7535,(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z4092⟩,⟨⟨Z1082,Z5866,Z1082,Z1082⟩,⟨(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165),Z6961,(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165)⟩,(R u54 Z2754 54),Z4854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z4921,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1126,Z6016,Z1126,Z1126⟩,⟨(R u54 Z1943 54),(R Z7040 u74 74),(R u54 Z1943 54),(R u54 Z1943 54)⟩,Z2832⟩,⟨⟨Z291,Z5265,Z291,Z291⟩,⟨(R Z1329 u25 25),(R Z6294 u77 77),(R Z1329 u25 25),(R Z1329 u25 25)⟩,⟨(R Z2130 u121 121),(R Z7206 u74 74),(R Z2130 u121 121),(R Z2130 u121 121)⟩,(R u61 Z3115 61)⟩,⟨⟨(R u75 Z557 75),Z5537,(R u75 Z557 75),(R u75 Z557 75)⟩,⟨(R u96 Z1559 96),Z6604,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u61 Z2315 61),(R Z7431 u77 77),(R u61 Z2315 61),(R u61 Z2315 61)⟩,Z3515⟩,⟨⟨(R Z934 u81 81),Z5785,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨Z1765,Z6827,Z1765,Z1765⟩,⟨(R u113 Z2506 113),Z7594,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z4632⟩⟩,⟨⟨⟨Z161,Z5071,Z161,Z161⟩,⟨Z1168,Z6068,Z1168,Z1168⟩,⟨Z1984,(R Z7078 u77 77),Z1984,Z1984⟩,Z2946⟩,⟨⟨Z333,Z5309,Z333,Z333⟩,⟨(R Z1385 u11 11),(R Z6322 u77 77),(R Z1385 u11 11),(R Z1385 u11 11)⟩,⟨Z2168,(R Z7230 u74 74),Z2168,Z2168⟩,(R u61 Z3224 61)⟩,⟨⟨Z622,Z5562,Z622,Z622⟩,⟨(R u96 Z1603 96),Z6727,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2362 48),(R Z7466 u77 77),(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3658⟩,⟨⟨Z992,Z5812,Z992,Z992⟩,⟨Z1815,(R (R Z6902 u74 74) u77 77),Z1815,Z1815⟩,⟨(R u116 (R u113 Z2605 113) 116),Z7652,(R u116 (R u113 Z2605 113) 116),(R u116 (R u113 Z2605 113) 116)⟩,Z4752⟩⟩,⟨⟨⟨Z187,Z5145,Z187,Z187⟩,⟨Z1198,Z6123,Z1198,Z1198⟩,⟨Z2024,Z7109,Z2024,Z2024⟩,(R Z2997 u121 121)⟩,⟨⟨Z356,Z5441,Z356,Z356⟩,⟨(R u96 Z1440 96),Z6373,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2227,(R Z7265 u74 74),Z2227,Z2227⟩,Z3331⟩,⟨⟨(R Z746 u11 11),Z5597,(R Z746 u11 11),(R Z746 u11 11)⟩,⟨(R u96 Z1650 96),(R Z6754 u74 74),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u48 Z2408 48),Z7504,(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3832⟩,⟨⟨Z1036,Z5837,Z1036,Z1036⟩,⟨(R u116 Z1856 116),(R Z6938 u77 77),(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨(R u116 Z2676 116),Z7769,(R u116 Z2676 116),(R u116 Z2676 116)⟩,Z4802⟩⟩,⟨⟨⟨Z263,Z5214,Z263,Z263⟩,⟨(R u96 Z1241 96),(R Z6182 u74 74),(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u112 Z2058 112),Z7154,(R u112 Z2058 112),(R u112 Z2058 112)⟩,(R Z3047 u121 121)⟩,⟨⟨(R u9 (R u1 Z415 1) 9),Z5487,(R u9 (R u1 Z415 1) 9),(R u9 (R u1 Z415 1) 9)⟩,⟨(R u89 Z1503 89),Z6464,(R u89 Z1503 89),(R u89 Z1503 89)⟩,⟨(R u112 Z2274 112),(R Z7407 u77 77),(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3434⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5721,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R (R (R (R Z1735 u2 2) u33 33) u50 50) u162 162),(R Z6791 u77 77),(R (R (R (R Z1735 u2 2) u33 33) u50 50) u162 162),(R (R (R (R Z1735 u2 2) u33 33) u50 50) u162 162)⟩,⟨(R u48 Z2471 48),Z7543,(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z4224⟩,⟨⟨(R Z1090 u81 81),Z5870,(R Z1090 u81 81),(R Z1090 u81 81)⟩,⟨Z1905,Z6972,Z1905,Z1905⟩,(R (R u54 (R (R Z2759 u50 50) u53 53) 54) u182 182),Z4874⟩⟩⟩,⟨⟨⟨⟨(R u75 (R u65 Z116 65) 75),Z4957,(R u75 (R u65 Z116 65) 75),(R u75 (R u65 Z116 65) 75)⟩,⟨Z1138,Z6032,Z1138,Z1138⟩,⟨Z1955,(R Z7045 u74 74),Z1955,Z1955⟩,Z2836⟩,⟨⟨Z295,Z5283,Z295,Z295⟩,⟨(R u89 Z1337 89),(R Z6301 u77 77),(R u89 Z1337 89),(R u89 Z1337 89)⟩,⟨Z2136,(R Z7212 u74 74),Z2136,Z2136⟩,(R (R u61 (R (R Z3130 u53 53) u57 57) 61) u189 189)⟩,⟨⟨(R u75 (R Z561 u73 73) 75),Z5541,(R u75 (R Z561 u73 73) 75),(R u75 (R Z561 u73 73) 75)⟩,⟨(R u32 Z1574 32),Z6640,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R Z2343 u77 77),(R Z7446 u77 77),(R Z2343 u77 77),(R Z2343 u77 77)⟩,Z3566⟩,⟨⟨(R (R (R (R Z960 u3 3) u17 17) u51 51) u147 147),Z5792,(R (R (R (R Z960 u3 3) u17 17) u51 51) u147 147),(R (R (R (R Z960 u3 3) u17 17) u51 51) u147 147)⟩,⟨(R (R (R (R Z1789 u3 3) u33 33) u51 51) u163 163),Z6848,(R (R (R (R Z1789 u3 3) u33 33) u51 51) u163 163),(R (R (R (R Z1789 u3 3) u33 33) u51 51) u163 163)⟩,⟨(R u113 Z2513 113),Z7603,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z4664⟩⟩,⟨⟨⟨Z174,Z5094,Z174,Z174⟩,⟨Z1180,Z6092,Z1180,Z1180⟩,⟨Z1994,Z7083,Z1994,Z1994⟩,Z2965⟩,⟨⟨Z341,Z5364,Z341,Z341⟩,⟨(R u89 Z1399 89),(R Z6334 u77 77),(R u89 Z1399 89),(R u89 Z1399 89)⟩,⟨(R Z2185 u74 74),(R Z7236 u74 74),(R Z2185 u74 74),(R Z2185 u74 74)⟩,(R Z3258 u125 125)⟩,⟨⟨Z634,Z5570,Z634,Z634⟩,⟨(R u96 Z1607 96),Z6736,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2376 112),(R Z7483 u77 77),(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3713⟩,⟨⟨(R Z1014 u52 52),Z5816,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨Z1820,(R Z6907 u74 74),Z1820,Z1820⟩,⟨(R u113 Z2615 113),Z7658,(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z4763⟩⟩,⟨⟨⟨Z191,Z5163,Z191,Z191⟩,⟨(R u32 Z1209 32),Z6136,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2028,Z7115,Z2028,Z2028⟩,Z3009⟩,⟨⟨Z378,Z5459,Z378,Z378⟩,⟨(R u96 Z1450 96),Z6396,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u75 Z2231 75),(R Z7274 u74 74),(R u75 Z2231 75),(R u75 Z2231 75)⟩,Z3339⟩,⟨⟨(R u75 Z767 75),Z5648,(R u75 Z767 75),(R u75 Z767 75)⟩,⟨(R u96 Z1654 96),(R Z6760 u74 74),(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2428 112),Z7510,(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3861⟩,⟨⟨(R (R (R (R Z1065 u5 5) u17 17) u53 53) u149 149),Z5852,(R (R (R (R Z1065 u5 5) u17 17) u53 53) u149 149),(R (R (R (R Z1065 u5 5) u17 17) u53 53) u149 149)⟩,⟨(R u116 Z1863 116),(R Z6944 u77 77),(R u116 Z1863 116),(R u116 Z1863 116)⟩,(R u116 Z2680 116),Z4812⟩⟩,⟨⟨⟨(R (R (R Z272 u2 2) u5 5) u134 134),Z5226,(R (R (R Z272 u2 2) u5 5) u134 134),(R (R (R Z272 u2 2) u5 5) u134 134)⟩,⟨(R u96 Z1247 96),(R Z6194 u74 74),(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u112 Z2067 112),(R (R Z7189 u74 74) u77 77),(R u112 Z2067 112),(R u112 Z2067 112)⟩,Z3052⟩,⟨⟨(R u9 Z463 9),Z5499,(R u9 Z463 9),(R u9 Z463 9)⟩,⟨(R u32 Z1530 32),Z6488,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u112 Z2281 112),(R Z7413 u77 77),(R u112 Z2281 112),(R u112 Z2281 112)⟩,Z3451⟩,⟨⟨(R (R (R (R Z907 u2 2) u17 17) u50 50) u146 146),Z5730,(R (R (R (R Z907 u2 2) u17 17) u50 50) u146 146),(R (R (R (R Z907 u2 2) u17 17) u50 50) u146 146)⟩,⟨Z1750,Z6799,Z1750,Z1750⟩,⟨(R u112 Z2475 112),Z7564,(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z4392⟩,⟨⟨Z1095,(R Z5895 u77 77),Z1095,Z1095⟩,⟨Z1912,Z6978,Z1912,Z1912⟩,Z2797,Z4880⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z27 65),Z4897,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u54 Z1105 54),(R Z5962 u74 74),(R u54 Z1105 54),(R u54 Z1105 54)⟩,⟨Z1923,Z7001,Z1923,Z1923⟩,Z2815⟩,⟨⟨Z283,Z5234,Z283,Z283⟩,⟨(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),(R Z6206 u74 74),(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121)⟩,⟨(R u112 Z2076 112),(R (R Z7195 u74 74) u77 77),(R u112 Z2076 112),(R u112 Z2076 112)⟩,(R u116 Z3087 116)⟩,⟨⟨Z475,Z5508,Z475,Z475⟩,⟨(R u96 Z1546 96),Z6560,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u61 Z2303 61),(R Z7420 u77 77),(R u61 Z2303 61),(R u61 Z2303 61)⟩,Z3460⟩,⟨⟨Z923,Z5746,Z923,Z923⟩,⟨Z1757,Z6816,Z1757,Z1757⟩,⟨(R u112 Z2480 112),Z7574,(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z4560⟩⟩,⟨⟨⟨(R u75 (R u65 Z128 65) 75),Z5024,(R u75 (R u65 Z128 65) 75),(R u75 (R u65 Z128 65) 75)⟩,⟨Z1148,Z6046,Z1148,Z1148⟩,⟨(R Z1971 u118 118),(R Z7068 u77 77),(R Z1971 u118 118),(R Z1971 u118 118)⟩,(R u54 Z2843 54)⟩,⟨⟨Z300,Z5290,Z300,Z300⟩,⟨Z1351,(R Z6314 u77 77),Z1351,Z1351⟩,⟨Z2153,(R Z7219 u74 74),Z2153,Z2153⟩,(R u61 (R u54 Z3167 54) 61)⟩,⟨⟨(R Z590 u11 11),Z5554,(R Z590 u11 11),(R Z590 u11 11)⟩,⟨(R u32 Z1580 32),Z6704,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨Z2348,(R Z7454 u77 77),Z2348,Z2348⟩,Z3616⟩,⟨⟨(R Z983 u81 81),Z5801,(R Z983 u81 81),(R Z983 u81 81)⟩,⟨Z1800,(R Z6884 u74 74),Z1800,Z1800⟩,⟨(R u116 (R u113 Z2552 113) 116),Z7628,(R u116 (R u113 Z2552 113) 116),(R u116 (R u113 Z2552 113) 116)⟩,Z4734⟩⟩,⟨⟨⟨Z180,Z5106,Z180,Z180⟩,⟨Z1189,Z6114,Z1189,Z1189⟩,⟨Z2014,Z7093,Z2014,Z2014⟩,Z2985⟩,⟨⟨Z348,Z5417,Z348,Z348⟩,⟨(R u32 Z1419 32),Z6352,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2197,(R Z7254 u74 74),Z2197,Z2197⟩,(R u48 (R u32 Z3280 32) 48)⟩,⟨⟨Z694,Z5577,Z694,Z694⟩,⟨(R u96 Z1643 96),Z6744,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2387 112),Z7492,(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z3762⟩,⟨⟨(R u116 Z1025 116),Z5828,(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨(R Z1844 u52 52),(R Z6914 u74 74),(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R u116 Z2664 116),Z7670,(R u116 Z2664 116),(R u116 Z2664 116)⟩,Z4772⟩⟩,⟨⟨⟨(R u65 Z227 65),Z5184,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u32 Z1219 32),Z6143,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u48 Z2039 48),Z7137,(R u48 Z2039 48),(R u48 Z2039 48)⟩,(R (R (R Z3025 u51 51) u57 57) u187 187)⟩,⟨⟨Z391,Z5477,Z391,Z391⟩,⟨(R u96 Z1458 96),Z6420,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u48 Z2248 48),(R Z7290 u74 74),(R u48 Z2248 48),(R u48 Z2248 48)⟩,Z3395⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5692,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6781 u77 77),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u112 Z2433 112),Z7529,(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3881⟩,⟨⟨Z1072,Z5860,Z1072,Z1072⟩,⟨(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165),Z6952,(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165)⟩,(R u54 Z2748 54),Z4825⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z4910,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1116,Z5992,Z1116,Z1116⟩,⟨(R u54 Z1934 54),Z7031,(R u54 Z1934 54),(R u54 Z1934 54)⟩,Z2828⟩,⟨⟨Z288,Z5260,Z288,Z288⟩,⟨Z1325,(R Z6220 u74 74),Z1325,Z1325⟩,⟨(R u9 Z2096 9),(R Z7202 u74 74),(R u9 Z2096 9),(R u9 Z2096 9)⟩,Z3101⟩,⟨⟨(R u75 Z546 75),Z5529,(R u75 Z546 75),(R u75 Z546 75)⟩,⟨(R u96 Z1556 96),Z6588,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u61 Z2311 61),(R Z7426 u77 77),(R u61 Z2311 61),(R u61 Z2311 61)⟩,Z3510⟩,⟨⟨(R Z931 u81 81),Z5760,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨Z1761,Z6822,Z1761,Z1761⟩,⟨(R u112 Z2484 112),Z7589,(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z4620⟩⟩,⟨⟨⟨Z158,Z5056,Z158,Z158⟩,⟨Z1164,Z6062,Z1164,Z1164⟩,⟨(R Z1975 u118 118),(R Z7073 u77 77),(R Z1975 u118 118),(R Z1975 u118 118)⟩,(R u116 Z2873 116)⟩,⟨⟨Z320,Z5305,Z320,Z320⟩,⟨Z1378,(R Z6319 u77 77),Z1378,Z1378⟩,⟨Z2164,(R Z7225 u74 74),Z2164,Z2164⟩,Z3211⟩,⟨⟨(R Z617 u74 74),Z5559,(R Z617 u74 74),(R Z617 u74 74)⟩,⟨(R u96 Z1600 96),Z6719,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2359 48),(R Z7461 u77 77),(R u48 Z2359 48),(R u48 Z2359 48)⟩,Z3620⟩,⟨⟨Z989,Z5809,Z989,Z989⟩,⟨Z1812,Z6892,Z1812,Z1812⟩,⟨(R u116 (R u113 Z2602 113) 116),Z7648,(R u116 (R u113 Z2602 113) 116),(R u116 (R u113 Z2602 113) 116)⟩,Z4749⟩⟩,⟨⟨⟨Z184,Z5140,Z184,Z184⟩,⟨Z1195,Z6119,Z1195,Z1195⟩,⟨Z2018,Z7100,Z2018,Z2018⟩,(R Z2994 u121 121)⟩,⟨⟨Z352,Z5427,Z352,Z352⟩,⟨(R u32 Z1430 32),Z6366,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u75 Z2219 75),(R Z7261 u74 74),(R u75 Z2219 75),(R u75 Z2219 75)⟩,(R u112 (R u96 Z3306 96) 112)⟩,⟨⟨(R Z721 u77 77),Z5583,(R Z721 u77 77),(R Z721 u77 77)⟩,⟨(R u96 Z1647 96),(R Z6750 u74 74),(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2405 48),Z7499,(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3829⟩,⟨⟨(R u116 Z1030 116),Z5833,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨Z1848,(R Z6934 u77 77),Z1848,Z1848⟩,⟨(R u116 Z2672 116),Z7737,(R u116 Z2672 116),(R u116 Z2672 116)⟩,Z4781⟩⟩,⟨⟨⟨Z247,Z5192,Z247,Z247⟩,⟨(R u96 Z1235 96),Z6164,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u48 Z2047 48),Z7145,(R u48 Z2047 48),(R u48 Z2047 48)⟩,Z3044⟩,⟨⟨Z404,Z5483,Z404,Z404⟩,⟨(R u61 Z1482 61),Z6444,(R u61 Z1482 61),(R u61 Z1482 61)⟩,⟨(R u48 Z2261 48),(R Z7402 u77 77),(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3405⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5706,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1712,(R Z6786 u77 77),Z1712,Z1712⟩,⟨(R u48 Z2457 48),Z7536,(R u48 Z2457 48),(R u48 Z2457 48)⟩,Z4096⟩,⟨⟨Z1083,Z5867,Z1083,Z1083⟩,⟨Z1899,Z6962,Z1899,Z1899⟩,(R (R u54 (R (R Z2755 u50 50) u53 53) 54) u182 182),Z4857⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),Z4926,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1127,Z6017,Z1127,Z1127⟩,⟨Z1946,(R Z7041 u74 74),Z1946,Z1946⟩,Z2833⟩,⟨⟨Z292,Z5266,Z292,Z292⟩,⟨(R Z1330 u25 25),(R Z6296 u77 77),(R Z1330 u25 25),(R Z1330 u25 25)⟩,⟨(R (R Z2133 u73 73) u121 121),(R Z7207 u74 74),(R (R Z2133 u73 73) u121 121),(R (R Z2133 u73 73) u121 121)⟩,(R u61 Z3121 61)⟩,⟨⟨(R u75 Z558 75),Z5538,(R u75 Z558 75),(R u75 Z558 75)⟩,⟨(R u96 Z1560 96),Z6616,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2326,(R Z7432 u77 77),Z2326,Z2326⟩,Z3528⟩,⟨⟨Z936,Z5788,Z936,Z936⟩,⟨Z1770,Z6839,Z1770,Z1770⟩,⟨(R u113 Z2507 113),Z7595,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z4640⟩⟩,⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u132 132),Z5072,(R (R (R Z164 u2 2) u3 3) u132 132),(R (R (R Z164 u2 2) u3 3) u132 132)⟩,⟨Z1172,Z6072,Z1172,Z1172⟩,⟨Z1989,(R Z7079 u77 77),Z1989,Z1989⟩,Z2958⟩,⟨⟨Z335,Z5310,Z335,Z335⟩,⟨(R u89 (R u75 Z1389 75) 89),(R Z6323 u77 77),(R u89 (R u75 Z1389 75) 89),(R u89 (R u75 Z1389 75) 89)⟩,⟨Z2170,(R Z7231 u74 74),Z2170,Z2170⟩,(R u61 Z3225 61)⟩,⟨⟨(R u9 Z625 9),Z5563,(R u9 Z625 9),(R u9 Z625 9)⟩,⟨(R u96 Z1604 96),Z6728,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2363 48),(R Z7470 u77 77),(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3660⟩,⟨⟨Z995,Z5813,Z995,Z995⟩,⟨Z1817,(R Z6903 u74 74),Z1817,Z1817⟩,⟨(R u113 Z2612 113),Z7653,(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z4753⟩⟩,⟨⟨⟨Z188,Z5146,Z188,Z188⟩,⟨Z1199,Z6124,Z1199,Z1199⟩,⟨Z2025,Z7110,Z2025,Z2025⟩,Z2999⟩,⟨⟨Z359,Z5453,Z359,Z359⟩,⟨(R u96 Z1444 96),Z6376,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u75 Z2228 75),(R Z7268 u74 74),(R u75 Z2228 75),(R u75 Z2228 75)⟩,Z3333⟩,⟨⟨(R Z747 u11 11),Z5621,(R Z747 u11 11),(R Z747 u11 11)⟩,⟨(R u96 Z1651 96),(R Z6755 u74 74),(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u48 Z2409 48),Z7505,(R u48 Z2409 48),(R u48 Z2409 48)⟩,Z3858⟩,⟨⟨Z1042,Z5845,Z1042,Z1042⟩,⟨(R u116 Z1858 116),(R Z6939 u77 77),(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨(R u116 Z2677 116),Z7773,(R u116 Z2677 116),(R u116 Z2677 116)⟩,Z4804⟩⟩,⟨⟨⟨Z267,Z5217,Z267,Z267⟩,⟨(R u96 Z1242 96),(R Z6184 u74 74),(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u112 Z2061 112),Z7155,(R u112 Z2061 112),(R u112 Z2061 112)⟩,(R Z3048 u121 121)⟩,⟨⟨(R u9 (R u1 Z424 1) 9),Z5492,(R u9 (R u1 Z424 1) 9),(R u9 (R u1 Z424 1) 9)⟩,⟨(R (R Z1516 u77 77) u125 125),Z6468,(R (R Z1516 u77 77) u125 125),(R (R Z1516 u77 77) u125 125)⟩,⟨(R u112 Z2275 112),(R Z7408 u77 77),(R u112 Z2275 112),(R u112 Z2275 112)⟩,Z3436⟩,⟨⟨Z883,Z5723,Z883,Z883⟩,⟨(R (R (R (R Z1736 u2 2) u33 33) u50 50) u162 162),Z6793,(R (R (R (R Z1736 u2 2) u33 33) u50 50) u162 162),(R (R (R (R Z1736 u2 2) u33 33) u50 50) u162 162)⟩,⟨(R u112 Z2472 112),Z7548,(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z4236⟩,⟨⟨(R Z1091 u81 81),Z5871,(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨Z1906,Z6973,Z1906,Z1906⟩,Z2787,Z4875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z4971,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1142,(R Z6034 u74 74),Z1142,Z1142⟩,⟨Z1957,(R Z7046 u74 74),Z1957,Z1957⟩,Z2837⟩,⟨⟨Z296,Z5286,Z296,Z296⟩,⟨(R u89 Z1338 89),(R Z6302 u77 77),(R u89 Z1338 89),(R u89 Z1338 89)⟩,⟨Z2144,(R Z7213 u74 74),Z2144,Z2144⟩,(R (R u61 (R (R Z3131 u53 53) u57 57) 61) u189 189)⟩,⟨⟨(R u75 (R Z562 u73 73) 75),Z5543,(R u75 (R Z562 u73 73) 75),(R u75 (R Z562 u73 73) 75)⟩,⟨(R u32 Z1575 32),Z6644,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R (R Z2344 u77 77) u125 125),(R Z7449 u77 77),(R (R Z2344 u77 77) u125 125),(R (R Z2344 u77 77) u125 125)⟩,Z3569⟩,⟨⟨(R (R (R (R Z962 u3 3) u17 17) u51 51) u147 147),Z5793,(R (R (R (R Z962 u3 3) u17 17) u51 51) u147 147),(R (R (R (R Z962 u3 3) u17 17) u51 51) u147 147)⟩,⟨(R (R (R (R Z1791 u3 3) u33 33) u51 51) u163 163),Z6849,(R (R (R (R Z1791 u3 3) u33 33) u51 51) u163 163),(R (R (R (R Z1791 u3 3) u33 33) u51 51) u163 163)⟩,⟨(R u113 Z2516 113),Z7605,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z4708⟩⟩,⟨⟨⟨Z175,Z5097,Z175,Z175⟩,⟨Z1184,(R Z6102 u74 74),Z1184,Z1184⟩,⟨Z1996,Z7086,Z1996,Z1996⟩,(R (R (R Z2967 u50 50) u57 57) u186 186)⟩,⟨⟨Z342,Z5388,Z342,Z342⟩,⟨(R u89 (R u75 Z1400 75) 89),(R Z6336 u77 77),(R u89 (R u75 Z1400 75) 89),(R u89 (R u75 Z1400 75) 89)⟩,⟨(R Z2186 u74 74),(R Z7248 u74 74),(R Z2186 u74 74),(R Z2186 u74 74)⟩,(R Z3260 u125 125)⟩,⟨⟨Z676,Z5571,Z676,Z676⟩,⟨(R u96 Z1608 96),Z6738,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2377 112),(R Z7484 u77 77),(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3715⟩,⟨⟨(R Z1015 u52 52),Z5819,(R Z1015 u52 52),(R Z1015 u52 52)⟩,⟨Z1822,(R Z6908 u74 74),Z1822,Z1822⟩,⟨(R u113 Z2616 113),Z7660,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z4766⟩⟩,⟨⟨⟨Z192,Z5164,Z192,Z192⟩,⟨(R u32 Z1210 32),Z6137,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2029,Z7128,Z2029,Z2029⟩,Z3018⟩,⟨⟨Z379,Z5462,Z379,Z379⟩,⟨(R u96 Z1451 96),Z6402,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u75 Z2235 75),(R Z7275 u74 74),(R u75 Z2235 75),(R u75 Z2235 75)⟩,Z3341⟩,⟨⟨(R u75 Z768 75),Z5649,(R u75 Z768 75),(R u75 Z768 75)⟩,⟨(R u96 Z1655 96),(R Z6761 u74 74),(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2429 112),Z7522,(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3862⟩,⟨⟨(R (R (R (R Z1067 u5 5) u17 17) u53 53) u149 149),Z5856,(R (R (R (R Z1067 u5 5) u17 17) u53 53) u149 149),(R (R (R (R Z1067 u5 5) u17 17) u53 53) u149 149)⟩,⟨Z1866,Z6946,Z1866,Z1866⟩,(R u113 Z2719 113),Z4818⟩⟩,⟨⟨⟨Z276,Z5227,Z276,Z276⟩,⟨(R u89 Z1281 89),(R Z6196 u74 74),(R u89 Z1281 89),(R u89 Z1281 89)⟩,⟨(R u112 Z2070 112),(R (R Z7190 u74 74) u77 77),(R u112 Z2070 112),(R u112 Z2070 112)⟩,(R Z3077 u52 52)⟩,⟨⟨(R u9 Z466 9),Z5501,(R u9 Z466 9),(R u9 Z466 9)⟩,⟨(R u32 Z1532 32),Z6536,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u112 Z2286 112),(R Z7414 u77 77),(R u112 Z2286 112),(R u112 Z2286 112)⟩,Z3452⟩,⟨⟨(R (R (R (R Z908 u2 2) u17 17) u50 50) u146 146),Z5731,(R (R (R (R Z908 u2 2) u17 17) u50 50) u146 146),(R (R (R (R Z908 u2 2) u17 17) u50 50) u146 146)⟩,⟨Z1751,Z6803,Z1751,Z1751⟩,⟨(R u112 Z2476 112),Z7568,(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z4404⟩,⟨⟨(R u54 Z1099 54),Z5938,(R u54 Z1099 54),(R u54 Z1099 54)⟩,⟨Z1918,Z6980,Z1918,Z1918⟩,Z2807,Z4881⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29862 ok29862)
