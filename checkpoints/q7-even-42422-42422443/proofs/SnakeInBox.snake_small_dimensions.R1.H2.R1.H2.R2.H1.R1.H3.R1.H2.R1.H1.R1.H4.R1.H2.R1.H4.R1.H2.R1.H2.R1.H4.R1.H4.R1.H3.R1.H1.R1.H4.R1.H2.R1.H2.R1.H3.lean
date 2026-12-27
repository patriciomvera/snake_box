import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H4_R1_H2_R1_H2_R1
import Mathlib
namespace Q7.Orbit012556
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
def fstPort (b : Bool) : Nat := if b then 0 else 26
def sndPort (b : Bool) : Nat := if b then 36 else 56
def common (b : Bool) : List Nat := if b then [4,32] else [24,58]
def exclL (b : Bool) : List Nat := if b then [1,2,8,16] else [10,18,27,30]
def exclR (b : Bool) : List Nat := if b then [37,38,44,52] else [40,48,57,60]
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
    (degree : ∀ p ∈ [0,26,36,56], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit012556
namespace Q7.Orbit012556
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

end Q7.Orbit012556
namespace Cert012556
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
end Cert012556
namespace Cert012556
open Q7.Orbit012556
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,26,36,56]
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
  if b then [7,11,13,14,19,21,22,25,28,31,35,41,42,47,49,50,55,59,61,62]
  else [3,5,6,9,12,15,17,20,23,29,33,34,39,43,45,46,51,53,54,63]
def which (s t x : Nat) := if x = 4 ∨ x = 24 then s else t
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
end Cert012556
namespace Q7.Orbit012556
open Cert012556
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
end Q7.Orbit012556
namespace Q7.Orbit012556
open Cert012556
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
end Q7.Orbit012556
namespace Q7.Orbit012556
open Cert012556
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 26 36 56 = [0,1,2,5,5,6] := by decide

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
end Q7.Orbit012556
namespace Q7.Orbit012556
open Cert012556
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,26,36,56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit012556
open Q7.Orbit012556 Cert012556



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
private def s33182 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3506477) (lf 155653) (lf 155653)) (node (lf 90068884478223274941366282) (lf 1135006070465953844) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 876611) (lf 639588115719241740) (lf 876611) (lf 876611)) (node (lf 16040943843) (lf 8191201130125690634266) (lf 16040943843) (lf 16040943843))) (node (node (lf 3020136461) (lf 3195245) (lf 3020136461) (lf 3020136461)) (node (lf 4362477615) (lf 98415686270988) (lf 4362477615) (lf 4362477615)) (node (lf 101553901350691461298487368) (lf 8707709956493916209164) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 132507057660081) (lf 936845484885409834) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 153935386189846) (lf 1008905279020367896) (lf 153935386189846) (lf 153935386189846)) (node (lf 4362543129) (lf 891794094777851924) (lf 4362543129) (lf 4362543129)) (node (lf 14967070875) (lf 792711602964348942) (lf 14967070875) (lf 14967070875)) (node (lf 2072701) (lf 9445795912016963928112) (lf 2072701) (lf 2072701))) (node (node (lf 14966841503) (lf 8486285994806401679404) (lf 14966841503) (lf 14966841503)) (node (lf 12953575583) (lf 990890336124108848) (lf 12953575583) (lf 12953575583)) (node (lf 17248821469) (lf 7674584206371291693076) (lf 17248821469) (lf 17248821469)) (node (lf 116061638510497148122693696) (lf 9445732879214366670928) (lf 116061638510497148122693696) (lf 116061638510497148122693696)))) (node (node (node (lf 1335431) (lf 3178813) (lf 1335431) (lf 1335431)) (node (lf 59926672416805) (lf 9298185936127558189114) (lf 59926672416805) (lf 59926672416805)) (node (lf 1679437) (lf 7231790286609372577804) (lf 1679437) (lf 1679437)) (node (lf 139104127639781) (lf 8707800036183045177370) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 43433863536647) (lf 3252619) (lf 43433863536647) (lf 43433863536647)) (node (lf 1080969475564863656) (lf 1112511163147206668) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 51132995510293) (lf 8117504218126684389388) (lf 51132995510293) (lf 51132995510293)) (node (lf 2056371) (lf 936857579513495594) (lf 2056371) (lf 2056371))) (node (node (lf 8043618172539877081226) (lf 9297933718055750565916) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 105016045559963) (lf 936847139119169562) (lf 105016045559963) (lf 105016045559963)) (node (lf 139103322218701) (lf 8781442890692871716878) (lf 139103322218701) (lf 139103322218701)) (node (lf 141304224653533) (lf 8707800054874742849596) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 1017911383462019235) (lf 8855301941074556616748) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 12953575601) (lf 1112497972228702268) (lf 12953575601) (lf 12953575601)) (node (lf 15906676963) (lf 7305757411287486660628) (lf 15906676963) (lf 15906676963)) (lf 3547567))) (node (node (node (lf 10000375941) (lf 3162439) (lf 10000375941) (lf 10000375941)) (node (lf 130304812884133) (lf 1026943867054456904) (lf 130304812884133) (lf 130304812884133)) (node (lf 15906480325) (lf 8707556834106585333772) (lf 15906480325) (lf 15906480325)) (node (lf 110621361578709332299202606) (lf 7674638258362913259556) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 10134659219) (lf 711654507528044572) (lf 10134659219) (lf 10134659219)) (node (lf 103916265447589) (lf 792711603165724686) (lf 103916265447589) (lf 103916265447589)) (node (lf 14967038163) (lf 666610812995141646) (lf 14967038163) (lf 14967038163)) (node (lf 16443547861) (lf 7674692308155511570480) (lf 16443547861) (lf 16443547861))) (node (node (lf 14832345243) (lf 9371909845535072895004) (lf 14832345243) (lf 14832345243)) (node (lf 68723839311917) (lf 936847139790258212) (lf 68723839311917) (lf 68723839311917)) (node (lf 105785658228184424664186958) (lf 9445615749340171108366) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 141304358985919) (lf 8117504248913009967172) (lf 141304358985919) (lf 141304358985919))) (node (node (lf 6641602578041397330052) (lf 9298239971626505338924) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1630403) (lf 1071964470836232243) (lf 1630403) (lf 1630403)) (node (lf 13208400242012121219110) (lf 8117504222524730900500) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3227925))) (node (node (node (lf 13355901063) (lf 3178845) (lf 13355901063) (lf 13355901063)) (node (lf 97318524477583) (lf 9372081032898448162936) (lf 97318524477583) (lf 97318524477583)) (node (lf 7449731087) (lf 999876089398771724) (lf 7449731087) (lf 7449731087)) (node (lf 62129722499121) (lf 8781532974780047196196) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 954848892909928580) (lf 1080987063388209163) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1515699) (lf 1112511163281424398) (lf 1515699) (lf 1515699)) (node (lf 1794139) (lf 7674539167076483022862) (lf 1794139) (lf 1794139)) (node (lf 2105593) (lf 8707755012281399296048) (lf 2105593) (lf 2105593))) (node (node (lf 8117414155484147122316) (lf 9371720695450234617886) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 106115557073053) (lf 120958292295722) (lf 106115557073053) (lf 106115557073053)) (node (lf 1585320401457348688) (lf 8707863079980758712334) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 70927023808625) (lf 9445669823322025230406) (lf 70927023808625) (lf 70927023808625))) (node (node (lf 11342766245) (lf 8855464071760653877294) (lf 11342766245) (lf 11342766245)) (node (lf 98531217785703672605851654) (lf 1071971067906097203) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 136355549855972) (lf 792718200034115610) (lf 136355549855972) (lf 136355549855972)) (lf 3391773)))) (node (node (node (node (lf 548871) (lf 3326257) (lf 548871) (lf 548871)) (node (lf 26941055131685) (lf 9150593965840568942644) (lf 26941055131685) (lf 26941055131685)) (node (lf 1679555) (lf 7305550241306580729868) (lf 1679555) (lf 1679555)) (node (lf 68726792478821) (lf 7674728324857902694426) (lf 68726792478821) (lf 68726792478821))) (node (node (lf 774704907278172292) (lf 3342701) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 7583703085) (lf 846775145632071692) (lf 7583703085) (lf 7583703085)) (node (lf 1080987069898670284) (lf 7674728317161321299980) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 9445818464107209818288) (lf 1071953475719790634) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 32437673615379) (lf 1144046255204073496) (lf 32437673615379) (lf 32437673615379)) (node (lf 12416622761) (lf 990890334245060628) (lf 12416622761) (lf 12416622761)) (node (lf 53332555817045) (lf 936826793187688462) (lf 53332555817045) (lf 53332555817045)) (node (lf 70926889361469) (lf 8191237177614407335996) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 15100797085) (lf 6862999537914772619308) (lf 15100797085) (lf 15100797085)) (node (lf 17114325179) (lf 1062946276330856496) (lf 17114325179) (lf 17114325179)) (node (lf 17248821457) (lf 936830091722571796) (lf 17248821457) (lf 17248821457)) (node (lf 9482770506746634698944) (lf 8707863122861712195676) (lf 9482770506746634698944) (lf 9482770506746634698944)))) (node (node (node (lf 7158066364012550996100) (lf 3309885) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 33538124849165) (lf 8855446067257749012544) (lf 33538124849165) (lf 33538124849165)) (node (lf 5436448781) (lf 8191020978444014092300) (lf 5436448781) (lf 5436448781)) (node (lf 139104127590573) (lf 8781641055673546145818) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 927837190347636870) (lf 3506553) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 417827) (lf 1071955127001006092) (lf 417827) (lf 417827)) (node (lf 14295916741) (lf 9445669791436188024844) (lf 14295916741) (lf 14295916741)) (node (lf 9224480056518695862450) (lf 1153030364848504874) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 51129237069845) (lf 9297942725255005323292) (lf 51129237069845) (lf 51129237069845)) (node (lf 1126003273486450842) (lf 999897533902471194) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 9298167940976811344028) (lf 7674692289463813898254) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 139104127525053) (lf 8707854098070271393852) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 88255274414894044227608610) (lf 1008900880974020652) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 141300197728441) (lf 1112503469786923068) (lf 141300197728441) (lf 141300197728441)) (node (lf 130307497681061) (lf 8707709960891962720276) (lf 130307497681061) (lf 130307497681061)) (lf 3244301))) (node (node (node (lf 13221666949) (lf 3195211) (lf 13221666949) (lf 13221666949)) (node (lf 1062952877965025444) (lf 1144039658134208584) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 15906480269) (lf 6936714439023520940044) (lf 15906480269) (lf 15906480269)) (node (lf 8855513644349823500462) (lf 8781442902787499622436) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 14161207443) (lf 1134992876326379548) (lf 14161207443) (lf 14161207443)) (node (lf 134702859460757) (lf 846754799298174990) (lf 134702859460757) (lf 134702859460757)) (node (lf 14967038103) (lf 7305577264003856629774) (lf 14967038103) (lf 14967038103)) (node (lf 1040503) (lf 8781496952580097933360) (lf 1040503) (lf 1040503))) (node (node (lf 121506572230797) (lf 9372026939125384740892) (lf 121506572230797) (lf 121506572230797)) (node (lf 95509714830349899919687724) (lf 1062947929356861476) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (node (lf 123710025195735) (lf 8707754993589701623822) (lf 123710025195735) (lf 123710025195735)) (node (lf 140204578824383) (lf 9445669822222513602628) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 8412526040113556504708) (lf 9372080991117006307372) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 55531042054213) (lf 1112503470458011718) (lf 55531042054213) (lf 55531042054213)) (node (lf 16040911047) (lf 9445669795834234535956) (lf 16040911047) (lf 16040911047)) (lf 3375385))) (node (node (node (lf 11275387012) (lf 3293533) (lf 11275387012) (lf 11275387012)) (node (lf 131403384938639) (lf 135801497608240) (lf 131403384938639) (lf 131403384938639)) (node (lf 14027448463) (lf 7305703363693911605260) (lf 14027448463) (lf 14027448463)) (node (lf 132507192107217) (lf 8117504231320823922724) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 954862087519248516) (lf 864776894657298456) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 1564851) (lf 1153019920428040206) (lf 1564851) (lf 1564851)) (node (lf 6241869851) (lf 8781343811501069385742) (lf 6241869851) (lf 6241869851)) (node (lf 2056315) (lf 8191291214212866113584) (lf 2056315) (lf 2056315))) (node (node (lf 52228882915343) (lf 9298023791147809767454) (lf 52228882915343) (lf 52228882915343)) (node (lf 7084401006900703232156) (lf 846773490995847216) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 141302345490653) (lf 9445795893325266255886) (lf 141302345490653) (lf 141302345490653)) (node (lf 70927023743041) (lf 9445723866517553774662) (lf 70927023743041) (lf 70927023743041))) (node (node (lf 101716705222821) (lf 9372026949020989390894) (lf 101716705222821) (lf 101716705222821)) (node (lf 1035941177349128326) (lf 1153035865829670992) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 136355549855912) (lf 6936768489915630878746) (lf 136355549855912) (lf 136355549855912)) (lf 3195173)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3359031) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 33538124898341) (lf 9372026952319524274228) (lf 33538124898341) (lf 33538124898341)) (node (lf 1695939) (lf 8707502790911056789516) (lf 1695939) (lf 1695939)) (node (lf 62129722662957) (lf 7674737332057157451802) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 7527046286980775231620) (lf 3309935) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 91882494649641645491191848) (lf 1112497969007476748) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 102157552558725185994768402) (lf 8781532961585907662860) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 2007267) (lf 999902477677985834) (lf 2007267) (lf 2007267))) (node (node (lf 85232590957989897477251082) (lf 9371657643955939688476) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 16711622825) (lf 1071938082557026324) (lf 16711622825) (lf 16711622825)) (node (lf 68725718556701) (lf 1152999578522697742) (lf 68725718556701) (lf 68725718556701)) (node (lf 141304224768237) (lf 7674737350748855124028) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 123158188507292) (lf 8412526040109193527340) (lf 123158188507292) (lf 123158188507292)) (node (lf 1581121) (lf 1071955129416925232) (lf 1581121) (lf 1581121)) (node (lf 8634112179769926238370) (lf 7231916391796985692180) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3195139) (lf 9445795937305731367006) (lf 3195139) (lf 3195139)))) (node (node (node (lf 4630618117) (lf 3522881) (lf 4630618117) (lf 4630618117)) (node (lf 90673421238059478307602444) (lf 9298185939426093072448) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 7315628109) (lf 6051225687487578062860) (lf 7315628109) (lf 7315628109)) (node (lf 9298240007368015970476) (lf 792723697592254500) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 5435940877) (lf 3391869) (lf 5435940877) (lf 5435940877)) (node (lf 1466531) (lf 666610813599121422) (lf 1466531) (lf 1466531)) (node (lf 16443482325) (lf 9445723834631716569100) (lf 16443482325) (lf 16443482325)) (node (lf 8389566565) (lf 1071971067906097194) (lf 8389566565) (lf 8389566565))) (node (node (lf 33537050976269) (lf 7084387479601361141788) (lf 33537050976269) (lf 33537050976269)) (node (lf 68723839311931) (lf 1071941381091909658) (lf 68723839311931) (lf 68723839311931)) (node (lf 1826911) (lf 8781496933888400261134) (lf 1826911) (lf 1826911)) (node (lf 9445872513899808129212) (lf 8781650081564498575420) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 95119098552483) (lf 8486511174787770613804) (lf 95119098552483) (lf 95119098552483)) (node (lf 17248559289) (lf 1112511166368432188) (lf 17248559289) (lf 17248559289)) (node (lf 16443547845) (lf 7674728321559367811092) (lf 16443547845) (lf 16443547845)) (lf 3162383))) (node (node (node (lf 4765048839) (lf 3342667) (lf 4765048839) (lf 4765048839)) (node (lf 8707709976289488437388) (lf 8855446079352376918102) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 6376005711) (lf 8117306059743079727116) (lf 6376005711) (lf 6376005711)) (node (lf 70926084202605) (lf 7674692301558441803812) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 29139004497941) (lf 1135001672419401772) (lf 29139004497941) (lf 29139004497941)) (node (lf 9002839869819446395028) (lf 891811142040076302) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 15101255893) (lf 8707529813608332689422) (lf 15101255893) (lf 15101255893)) (node (lf 2089207) (lf 8117450194722365145136) (lf 2089207) (lf 2089207))) (node (node (lf 14832345237) (lf 6641602572536254922782) (lf 14832345237) (lf 14832345237)) (node (lf 106115557187765) (lf 98418102239274) (lf 106115557187765) (lf 106115557187765)) (node (lf 9371954918371161194654) (lf 8191291195521168441358) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 9445881521099733975230) (lf 8707863109667572662340) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 11342766243) (lf 8412553062806469427246) (lf 11342766243) (lf 11342766243)) (node (lf 97926681115943859833552900) (lf 1112518863621029958) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 131407143297191) (lf 9445732846229017837588) (lf 131407143297191) (lf 131407143297191)) (lf 3490073))) (node (node (node (lf 106507) (lf 3277151) (lf 106507) (lf 106507)) (node (lf 1071953480082833550) (lf 639588120886624268) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 16040845519) (lf 8707655913298387664908) (lf 16040845519) (lf 16040845519)) (node (lf 16175194289) (lf 9445669804630327558180) (lf 16175194289) (lf 16175194289))) (node (node (lf 10671546515) (lf 810742494416699416) (lf 10671546515) (lf 10671546515)) (node (lf 1564823) (lf 693635714461679636) (lf 1564823) (lf 1564823)) (node (lf 8255135771) (lf 6936714440123032567822) (lf 8255135771) (lf 8255135771)) (node (lf 16980599019) (lf 8191345257408394657840) (lf 16980599019) (lf 16980599019))) (node (node (lf 10671579287) (lf 9372026940224896368670) (lf 10671579287) (lf 10671579287)) (node (lf 4362592287) (lf 1112496871911751728) (lf 4362592287) (lf 4362592287)) (node (lf 1843423) (lf 6936669407425293664276) (lf 1843423) (lf 1843423)) (node (lf 70926889590849) (lf 9445795924111591833670) (lf 70926889590849) (lf 70926889590849))) (node (node (lf 12416524453) (lf 9297996781644673400884) (lf 12416524453) (lf 12416524453)) (node (lf 180325276262468) (lf 1071986461069115443) (lf 180325276262468) (lf 180325276262468)) (node (lf 7315742763) (lf 8117360110635189665818) (lf 7315742763) (lf 7315742763)) (lf 3326245)))) (node (node (node (node (lf 1335429) (lf 3522871) (lf 1335429) (lf 1335429)) (node (lf 59927477723179) (lf 9371810782835944980538) (lf 59927477723179) (lf 59927477723179)) (node (lf 1925339) (lf 6051198665889813790732) (lf 1925339) (lf 1925339)) (node (lf 110016382146554406048989228) (lf 8781541976481743814682) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 3154370575) (lf 3391859) (lf 3154370575) (lf 3154370575)) (node (lf 132504104607913) (lf 990890333708189708) (lf 132504104607913) (lf 132504104607913)) (node (lf 14698569875) (lf 8191246158425383026700) (lf 14698569875) (lf 14698569875)) (node (lf 2023651) (lf 999906875724562474) (lf 2023651) (lf 2023651))) (node (node (lf 6862900449933387776138) (lf 6862963500321660567580) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 34638576050203) (lf 1112485875318915098) (lf 34638576050203) (lf 34638576050203)) (node (lf 105181121517887267174711324) (lf 7674638246268285353998) (lf 105181121517887267174711324) (lf 105181121517887267174711324)) (node (lf 139105067180221) (lf 8781541995173441486908) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 1335331) (lf 7084387488397454164012) (lf 1335331) (lf 1335331)) (node (lf 11806492703664705601592) (lf 1153018270221000752) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 64328745918533) (lf 8191147083631627206676) (lf 64328745918533) (lf 64328745918533)) (lf 3318163))) (node (node (node (lf 1155205) (lf 3227973) (lf 1155205) (lf 1155205)) (node (lf 103915728511117) (lf 9298276011418640646208) (lf 103915728511117) (lf 103915728511117)) (node (lf 14832771277) (lf 7305604284502109274124) (lf 14832771277) (lf 14832771277)) (node (lf 69826438291503) (lf 1071946878649974820) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 149538950201356) (lf 3539327) (lf 149538950201356) (lf 149538950201356)) (node (lf 33538661720085) (lf 738668407637180430) (lf 33538661720085) (lf 33538661720085)) (node (lf 16443416725) (lf 8781713105571002810380) (lf 16443416725) (lf 16443416725)) (node (lf 16712114357) (lf 1062971565098647594) (lf 16712114357) (lf 16712114357))) (node (node (lf 10478020865789331144716) (lf 1080949679992668188) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 68723570860077) (lf 1112485875990003748) (lf 68723570860077) (lf 68723570860077)) (node (lf 69825498701855) (lf 8117450176030667472910) (lf 69825498701855) (lf 69825498701855)) (node (lf 70927023726687) (lf 9445804925813288452156) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 125905692598437) (lf 9298185928430976794668) (lf 125905692598437) (lf 125905692598437)) (node (lf 581699) (lf 1071960077420576828) (lf 581699) (lf 581699)) (node (lf 130307497435301) (lf 8781532965983954173972) (lf 130307497435301) (lf 130307497435301)) (lf 3457297))) (node (node (node (lf 1630343) (lf 3293521) (lf 1630343) (lf 1630343)) (node (lf 61026184060967) (lf 9372063005305799114848) (lf 61026184060967) (lf 61026184060967)) (node (lf 7449731143) (lf 792710503452721164) (lf 7449731143) (lf 7449731143)) (node (lf 70926084202545) (lf 9445579732637779984420) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 83418980732527781374738436) (lf 954870335869190202) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 516147) (lf 1112503466699915278) (lf 516147) (lf 516147)) (node (lf 136354475983060) (lf 6493947546356924235790) (lf 136354475983060) (lf 136354475983060)) (node (lf 13872528070710259515448) (lf 9445615768031868780592) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 103914386137229) (lf 8412490003615593103390) (lf 103914386137229) (lf 103914386137229)) (node (lf 139100906021037) (lf 107764152565802) (lf 139100906021037) (lf 139100906021037)) (node (lf 53332690051153) (lf 8191345238716696985614) (lf 53332690051153) (lf 53332690051153)) (node (lf 70927023841401) (lf 8117504250012521594950) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 1384489) (lf 1135002771931070510) (lf 1384489) (lf 1384489)) (node (lf 8412670172895966150788) (lf 999913478498795600) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16711999657) (lf 7305649328194964455450) (lf 16711999657) (lf 16711999657)) (lf 3244315))) (node (node (node (lf 1155211) (lf 3375461) (lf 1155211) (lf 1155211)) (node (lf 1450033) (lf 806229005090111500) (lf 1450033) (lf 1450033)) (node (lf 6510223439) (lf 7305757406889440149516) (lf 6510223439) (lf 6510223439)) (node (lf 17248952557) (lf 8781650068370359042084) (lf 17248952557) (lf 17248952557))) (node (node (lf 14429642887) (lf 1135001672419213336) (lf 14429642887) (lf 14429642887)) (node (lf 9076653869361316282518) (lf 792714901700608020) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 16846135515) (lf 8117306060842591354894) (lf 16846135515) (lf 16846135515)) (node (lf 17114816731) (lf 8707863098672456384560) (lf 17114816731) (lf 17114816731))) (node (node (lf 10671546511) (lf 783720897994670124) (lf 10671546511) (lf 10671546511)) (node (lf 8523341871) (lf 936845484885434416) (lf 8523341871) (lf 8523341871)) (node (lf 15101305041) (lf 8117261028144852451348) (lf 15101305041) (lf 15101305041)) (node (lf 70926621089857) (lf 8781641085360360095824) (lf 70926621089857) (lf 70926621089857))) (node (node (lf 1450153) (lf 9298023803242437673012) (lf 1450153) (lf 1450153)) (node (lf 745551) (lf 1153052358504087662) (lf 745551) (lf 745551)) (node (lf 8255266859) (lf 9445525683944693301274) (lf 8255266859) (lf 8255266859)) (lf 3244331))))) (node (node (node (node (node (lf 286725) (lf 3359023) (lf 286725) (lf 286725)) (node (lf 90068884532267570048622602) (lf 9298113875234985246772) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 876635) (lf 6493893502061884063756) (lf 876635) (lf 876635)) (node (lf 16846282987) (lf 8707709964190497603610) (lf 16846282987) (lf 16846282987))) (node (node (lf 81000834017453136196747268) (lf 3244397) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 62126769446959) (lf 135799081615372) (lf 62126769446959) (lf 62126769446959)) (node (lf 1080987069898670284) (lf 8781496932788888633356) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 17248952529) (lf 990888681219162154) (lf 17248952529) (lf 17248952529))) (node (node (lf 153935386189844) (lf 954868679756480536) (lf 153935386189844) (lf 153935386189844)) (node (lf 3825541145) (lf 936830091722645524) (lf 3825541145) (lf 3825541145)) (node (lf 16846119067) (lf 846754799298101262) (lf 16846119067) (lf 16846119067)) (node (lf 68727732019293) (lf 9445804919216218685488) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 122606218076303) (lf 8855220876281263800364) (lf 122606218076303) (lf 122606218076303)) (node (lf 17114341567) (lf 999895880608145456) (lf 17114341567) (lf 17114341567)) (node (lf 17248821457) (lf 8117306064141126238228) (lf 17248821457) (lf 17248821457)) (node (lf 141304224751809) (lf 8781713142954398154832) (lf 141304224751809) (lf 141304224751809)))) (node (node (node (lf 1597575) (lf 3195197) (lf 1597575) (lf 1597575)) (node (lf 33538393350157) (lf 9372080998813587701818) (lf 33538393350157) (lf 33538393350157)) (node (lf 5436448837) (lf 7305577262904345001996) (lf 5436448837) (lf 5436448837)) (node (lf 139104127639725) (lf 8781587012478017601562) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 81605370723245044522893318) (lf 3408249) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 1466419) (lf 1062947927746248716) (lf 1466419) (lf 1466419)) (node (lf 64327135043605) (lf 8191291194421656813580) (lf 64327135043605) (lf 64327135043605)) (node (lf 1859795) (lf 990900775847247914) (lf 1859795) (lf 1859795))) (node (node (lf 1286173) (lf 9371720694350722990108) (lf 1286173) (lf 1286173)) (node (lf 138001394393243) (lf 1112503467505221658) (lf 138001394393243) (lf 138001394393243)) (node (lf 139103053717661) (lf 9445525677347623534606) (lf 139103053717661) (lf 139103053717661)) (node (lf 141304224653501) (lf 8781587031169715273788) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 1351717) (lf 9150449846254446313516) (lf 1351717) (lf 1351717)) (node (lf 17248559295) (lf 936852081955274803) (lf 17248559295) (lf 17248559295)) (node (lf 15369789637) (lf 7674692292762348781588) (lf 15369789637) (lf 15369789637)) (lf 3383707))) (node (node (node (lf 11074117765) (lf 3211591) (lf 11074117765) (lf 11074117765)) (node (lf 130303739076749) (lf 1080987063388209224) (lf 130303739076749) (lf 130303739076749)) (node (lf 13758931085) (lf 8781343810401557757964) (lf 13758931085) (lf 13758931085)) (node (lf 132507192090799) (lf 8117360116132747804708) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 10403094675) (lf 864776894858919964) (lf 10403094675) (lf 10403094675)) (node (lf 103916265447573) (lf 806241099852414990) (lf 103916265447573) (lf 103916265447573)) (node (lf 14430134471) (lf 6493920524759159963662) (lf 14430134471) (lf 14430134471)) (node (lf 16443547829) (lf 8117414165925346115632) (lf 16443547829) (lf 16443547829))) (node (node (lf 86322065875085) (lf 8855446047466539712540) (lf 86322065875085) (lf 86322065875085)) (node (lf 68723570810925) (lf 1112503468176310308) (lf 68723570810925) (lf 68723570810925)) (node (lf 105784551419033653416149022) (lf 7674737325460087685134) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 141304358887647) (lf 8191291225207982391364) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 8412526040113757855906) (lf 9372026947921477763116) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1728707) (lf 1071964475467087940) (lf 1728707) (lf 1728707)) (node (lf 16040911075) (lf 8191291198819703324692) (lf 16040911075) (lf 16040911075)) (lf 3277077))) (node (node (node (lf 13356032135) (lf 3195229) (lf 13356032135) (lf 13356032135)) (node (lf 105015240155279) (lf 98415686901772) (lf 105015240155279) (lf 105015240155279)) (node (lf 14027448519) (lf 1062926485121482764) (lf 14027448519) (lf 14027448519)) (node (lf 70926083956785) (lf 7674737337554715590692) (lf 70926083956785) (lf 70926083956785))) (node (node (lf 954862087519248530) (lf 1144046255204073483) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 1564857) (lf 1062947927880466446) (lf 1564857) (lf 1564857)) (node (lf 6376104027) (lf 8117261024846317568014) (lf 6376104027) (lf 6376104027)) (node (lf 17249018041) (lf 8781541988576371720240) (lf 17249018041) (lf 17249018041))) (node (node (lf 1302559) (lf 8855220868584682405918) (lf 1302559) (lf 1302559)) (node (lf 139101174472877) (lf 129754385449002) (lf 139101174472877) (lf 139101174472877)) (node (lf 1585337444088922192) (lf 8781650056275731136526) (lf 1585337444088922192) (lf 1585337444088922192)) (node (lf 70927023808609) (lf 8191345269503022563398) (lf 70927023808609) (lf 70927023808609))) (node (node (lf 11879653543) (lf 9150611976940543574062) (lf 11879653543) (lf 11879653543)) (node (lf 98531217821735768159698950) (lf 1071971072536854608) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1117024664420122792) (lf 891797393312661530) (lf 1117024664420122792) (lf 1117024664420122792)) (lf 3359007)))) (node (node (node (node (lf 286739) (lf 3391797) (lf 286739) (lf 286739)) (node (lf 33538393350187) (lf 9298167918430513791028) (lf 33538393350187) (lf 33538393350187)) (node (lf 1794253) (lf 7674485122781442850828) (lf 1794253) (lf 1794253)) (node (lf 59930565189677) (lf 8191237158922709663770) (lf 59930565189677) (lf 59930565189677))) (node (node (lf 918820095354028164) (lf 3211631) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 4362477609) (lf 882803942651101196) (lf 4362477609) (lf 4362477609)) (node (lf 131956429430990) (lf 8117450174931155845132) (lf 131956429430990) (lf 131956429430990)) (node (lf 111830139851395718072385586) (lf 1153018270220419114) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 50031738740763) (lf 6346391615862070296604) (lf 50031738740763) (lf 50031738740763)) (node (lf 16711622837) (lf 1062930883168067604) (lf 16711622837) (lf 16711622837)) (node (lf 68725987057755) (lf 990869989521440782) (lf 68725987057755) (lf 68725987057755)) (node (lf 68727329366109) (lf 8707746011679214305340) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 15101075613) (lf 7084360466799689891884) (lf 15101075613) (lf 15101075613)) (node (lf 12819226783) (lf 1062947930162167856) (lf 12819226783) (lf 12819226783)) (node (lf 6913040483) (lf 990873288056324116) (lf 6913040483) (lf 6913040483)) (node (lf 9482770504547611443392) (lf 8781650099156684619868) (lf 9482770504547611443392) (lf 9482770504547611443392)))) (node (node (node (lf 1089541) (lf 3326269) (lf 1089541) (lf 1089541)) (node (lf 59927477723173) (lf 9150593972437638709312) (lf 59927477723173) (lf 59927477723173)) (node (lf 6241755205) (lf 8707529812508821061644) (lf 6241755205) (lf 6241755205)) (node (lf 9298240007368016167116) (lf 8707863086577828479002) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 927837191354310794) (lf 3539321) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 417811) (lf 1112519959240359948) (lf 417811) (lf 417811)) (node (lf 14295916693) (lf 8191345237617185357836) (lf 14295916693) (lf 14295916693)) (node (lf 2007157) (lf 990906273405468714) (lf 2007157) (lf 2007157))) (node (node (lf 33537051025421) (lf 7084360458003596869660) (lf 33537051025421) (lf 33537051025421)) (node (lf 1548349) (lf 999883787658313754) (lf 1548349) (lf 1548349)) (node (lf 9298167940976811278492) (lf 8117414147233648443406) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 9445872513900345131228) (lf 8781641074365243818044) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 88255274378863047984037892) (lf 1026915279751938092) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12953559217) (lf 990895284127760444) (lf 12953559217) (lf 12953559217)) (node (lf 16443613413) (lf 8781496937186935144468) (lf 16443613413) (lf 16443613413)) (lf 3260685))) (node (node (node (lf 13221798021) (lf 3244363) (lf 13221798021) (lf 13221798021)) (node (lf 1062946280693858444) (lf 1135039055815114824) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 8707854109071898083468) (lf 7231862344203410636812) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 9372026984762365821102) (lf 9445525689442251440164) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 14161240211) (lf 1080950779504255006) (lf 14161240211) (lf 14161240211)) (node (lf 6936804533563976614036) (lf 846775145766289422) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 14430036119) (lf 7674512145478718750734) (lf 14430036119) (lf 14430036119)) (node (lf 974951) (lf 9445579739234849751088) (lf 974951) (lf 974951))) (node (node (lf 121508719730843) (lf 9298275991627431346204) (lf 121508719730843) (lf 121508719730843)) (node (lf 95509714830349899919622172) (lf 1071946878650048548) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 140202699579551) (lf 8781541969884674048014) (lf 140202699579551) (lf 140202699579551)) (node (lf 140203773386943) (lf 8191345268403510935620) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 8412526040113757855876) (lf 7822230230848925761582) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 97926681115943860034904130) (lf 990900781685899334) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 16040911015) (lf 8191345242015231868948) (lf 16040911015) (lf 16040911015)) (lf 3408153))) (node (node (node (lf 11275387012) (lf 3342685) (lf 11275387012) (lf 11275387012)) (node (lf 131404458745999) (lf 135805658841139) (lf 131404458745999) (lf 131404458745999)) (node (lf 14966972615) (lf 7674638245168773726220) (lf 14966972615) (lf 14966972615)) (node (lf 132507192107185) (lf 8191291207615796346916) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 1237015) (lf 1080949679992307736) (lf 1237015) (lf 1237015)) (node (lf 1466535) (lf 1153057303823384590) (lf 1466535) (lf 1466535)) (node (lf 8255168603) (lf 9445426598155821203470) (lf 8255168603) (lf 8255168603)) (node (lf 8523833435) (lf 8707800048277673082928) (lf 8523833435) (lf 8523833435))) (node (node (lf 52231030431759) (lf 1080950779504295966) (lf 52231030431759) (lf 52231030431759)) (node (lf 9298023808194401697948) (lf 846775148047990832) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 15101321437) (lf 9445804900524521013262) (lf 15101321437) (lf 15101321437)) (node (lf 70927023611969) (lf 8707863110767084290118) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 11879653541) (lf 7084387492795500675124) (lf 11879653541) (lf 11879653541)) (node (lf 1035945575395639430) (lf 1153057308252569680) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 136355549839528) (lf 7231916395095520575514) (lf 136355549839528) (lf 136355549839528)) (lf 3227941)))) (node (node (node (node (lf 1106053) (lf 3408183) (lf 1106053) (lf 1106053)) (node (lf 24741897609229) (lf 8265006138411358617658) (lf 24741897609229) (lf 24741897609229)) (node (lf 1794255) (lf 8781289767206029213708) (lf 1794255) (lf 1794255)) (node (lf 68726792429613) (lf 8117459189826991996954) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 1171471) (lf 3342703) (lf 1171471) (lf 1171471)) (node (lf 106114751783085) (lf 936847138179645452) (lf 106114751783085) (lf 106114751783085)) (node (lf 14430150867) (lf 9445615748240659480588) (lf 14430150867) (lf 14430150867)) (node (lf 2007251) (lf 1062952873400696874) (lf 2007251) (lf 2007251))) (node (node (lf 85232590957988797898440714) (lf 6420223628153316507676) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 1116998273120764072) (lf 806234503587856410) (lf 1116998273120764072) (lf 1116998273120764072)) (node (lf 105181121531399715726983244) (lf 6936768483318561112078) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (node (lf 141304224768221) (lf 8117459208518689669180) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 123158188507292) (lf 8855247897879028072492) (lf 123158188507292) (lf 123158188507292)) (node (lf 70922862567473) (lf 1112519961656279088) (lf 70922862567473) (lf 70922862567473)) (node (lf 1876069) (lf 7305703368091958116372) (lf 1876069) (lf 1876069)) (lf 3227907))) (node (node (node (lf 2483200005) (lf 3547567) (lf 2483200005) (lf 2483200005)) (node (lf 103915728511141) (lf 9150666030031676768320) (lf 103915728511141) (lf 103915728511141)) (node (lf 6241755149) (lf 6493947545257412608012) (lf 6241755149) (lf 6241755149)) (node (lf 9298226494919463764140) (lf 882795691481841700) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 5436219407) (lf 3416479) (lf 5436219407) (lf 5436219407)) (node (lf 1466515) (lf 806225706689396750) (lf 1466515) (lf 1466515)) (node (lf 14832803989) (lf 8707863078881247084556) (lf 14832803989) (lf 14832803989)) (node (lf 8389566549) (lf 1153035862406725674) (lf 8389566549) (lf 8389566549))) (node (node (lf 51129237020685) (lf 7822284264148849655836) (lf 51129237020685) (lf 51129237020685)) (node (lf 33539064504365) (lf 98417296883748) (lf 33539064504365) (lf 33539064504365)) (node (lf 69825498701915) (lf 9445579720543152078862) (lf 69825498701915) (lf 69825498701915)) (node (lf 9335178535360133824700) (lf 9445732868219250393148) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 125905424130211) (lf 8855446056262632734764) (lf 125905424130211) (lf 125905424130211)) (node (lf 17248559281) (lf 1062952878165819452) (lf 17248559281) (lf 17248559281)) (node (lf 15369543845) (lf 8117450179329202356244) (lf 15369543845) (lf 15369543845)) (lf 3211535))) (node (node (node (lf 1171591) (lf 3178833) (lf 1171591) (lf 1171591)) (node (lf 1433647) (lf 9150666047623862812768) (lf 1433647) (lf 1433647)) (node (lf 7449747535) (lf 8191093036038052151308) (lf 7449747535) (lf 7449747535)) (node (lf 62129856946257) (lf 8191201135623248773156) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 46731190542357) (lf 1080959575597277230) (lf 46731190542357) (lf 46731190542357)) (node (lf 9002857884217955877012) (lf 936826793187762190) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 16711868629) (lf 8781316789903305113614) (lf 16711868629) (lf 16711868629)) (node (lf 2023655) (lf 8191237171017337569328) (lf 2023655) (lf 2023655))) (node (node (lf 12684861581) (lf 6862963501421172195358) (lf 12684861581) (lf 12684861581)) (node (lf 106115557187741) (lf 135801497583658) (lf 106115557187741) (lf 106115557187741)) (node (lf 9371954918371161129118) (lf 8707800029585975410702) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 9445881518900173848766) (lf 8781650085962545086532) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 11745435815) (lf 8855274920576303972398) (lf 11745435815) (lf 11745435815)) (node (lf 954875284410613892) (lf 990906273405468723) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 9076870067985174806694) (lf 9445804903823055896596) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3522841))) (node (node (node (lf 122891) (lf 3318163) (lf 122891) (lf 122891)) (node (lf 1071961176731410574) (lf 1112467182681440268) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 14966972559) (lf 8781442889593360089100) (lf 14966972559) (lf 14966972559)) (node (lf 141303419363537) (lf 8191345250811324891172) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 14429642899) (lf 94562832187416) (lf 14429642899) (lf 14429642899)) (node (lf 2023615) (lf 738671706172063764) (lf 2023615) (lf 2023615)) (node (lf 104576584825608357357961242) (lf 7231862345302922264590) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16980599003) (lf 8707854091473201627184) (lf 16980599003) (lf 16980599003))) (node (node (lf 10671579279) (lf 6641611587432091074604) (lf 10671579279) (lf 10671579279)) (node (lf 4228341791) (lf 891809487940640816) (lf 4228341791) (lf 4228341791)) (node (lf 141302345490641) (lf 7231817312605183361044) (lf 141302345490641) (lf 141302345490641)) (node (lf 70926889525313) (lf 9445804931310846591046) (lf 70926889525313) (lf 70926889525313))) (node (node (lf 1384613) (lf 7822284277342989189172) (lf 1384613) (lf 1384613)) (node (lf 647245) (lf 1071986465699643500) (lf 647245) (lf 647245)) (node (lf 8255299691) (lf 8191147086930162090010) (lf 8255299691) (lf 8255299691)) (lf 3375401)))) (node (node (node (node (lf 1597573) (lf 3391803) (lf 1597573) (lf 1597573)) (node (lf 59926403964941) (lf 1080966172667084858) (lf 59926403964941) (lf 59926403964941)) (node (lf 1794187) (lf 666609713483513868) (lf 1794187) (lf 1794187)) (node (lf 110016824881924623630434348) (lf 9445624763136495632410) (lf 110016824881924623630434348) (lf 110016824881924623630434348))) (node (node (lf 5301854223) (lf 3424627) (lf 5301854223) (lf 5301854223)) (node (lf 1080961229026328744) (lf 990868891822161932) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 8043744303020015894674) (lf 8707754992490189996044) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 2023635) (lf 1062957271447273514) (lf 2023635) (lf 2023635))) (node (node (lf 8043492070650799079562) (lf 7895981168451274506268) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 67623924883483) (lf 846775146571595802) (lf 67623924883483) (lf 67623924883483)) (node (lf 105181121531399715324264476) (lf 8117360104038119899150) (lf 105181121531399715324264476) (lf 105181121531399715324264476)) (node (lf 141304224719085) (lf 9445624781828193304636) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 2885984291) (lf 8412553061706957799468) (lf 2885984291) (lf 2885984291)) (node (lf 11806492703664705601584) (lf 1153057306105086000) (lf 11806492703664705601584) (lf 11806492703664705601584)) (node (lf 59930162274341) (lf 8707655917696434176020) (lf 59930162274341) (lf 59930162274341)) (lf 3326211))) (node (node (node (lf 1220741) (lf 3260741) (lf 1220741) (lf 1220741)) (node (lf 130304812916909) (lf 9372062987713613070400) (lf 130304812916909) (lf 130304812916909)) (node (lf 15906513101) (lf 7674539165976971395084) (lf 15906513101) (lf 15906513101)) (node (lf 110621361578709332567834702) (lf 6936768495413189017636) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 149538950479886) (lf 3178881) (lf 149538950479886) (lf 149538950479886)) (node (lf 93091568025198314593337380) (lf 806234502782550030) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 121510330671253) (lf 9445795892225754628108) (lf 121510330671253) (lf 121510330671253)) (node (lf 16980549861) (lf 1071978764487606314) (lf 16980549861) (lf 16980549861))) (node (node (lf 10537361557) (lf 8855392004271011168284) (lf 10537361557) (lf 10537361557)) (node (lf 68723570860061) (lf 882803944261713956) (lf 68723570860061) (lf 68723570860061)) (node (lf 52232909938719) (lf 8191237152325639897102) (lf 52232909938719) (lf 52232909938719)) (node (lf 70927023726655) (lf 7674737355146901635140) (lf 70927023726655) (lf 70927023726655))) (node (node (lf 125906229469349) (lf 9150620983040286703660) (lf 125906229469349) (lf 125906229469349)) (node (lf 680003) (lf 936856486645727300) (lf 680003) (lf 680003)) (node (lf 9003074083391570215076) (lf 7674737328758622568468) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3490065))) (node (node (node (lf 10134610055) (lf 3162451) (lf 10134610055) (lf 10134610055)) (node (lf 61026184060943) (lf 9298276037806919712880) (lf 61026184060943) (lf 61026184060943)) (node (lf 5302181903) (lf 882782497342308364) (lf 5302181903) (lf 5302181903)) (node (lf 62129856716849) (lf 7674728330355460833316) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 83418980840616371454885892) (lf 1080969471201927232) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 417831) (lf 990869989521514510) (lf 417831) (lf 417831)) (node (lf 16644751572) (lf 6936669404126758780942) (lf 16644751572) (lf 16644751572)) (node (lf 1693419988264583224) (lf 7674737344151785357360) (lf 1693419988264583224) (lf 1693419988264583224))) (node (node (lf 121506572181645) (lf 8486276979910565527582) (lf 121506572181645) (lf 121506572181645)) (node (lf 106115557138605) (lf 114354578415658) (lf 106115557138605) (lf 106115557138605)) (node (lf 70925010329693) (lf 8707854072781503954958) (lf 70925010329693) (lf 70925010329693)) (node (lf 70927023841393) (lf 8191291226307494019142) (lf 70927023841393) (lf 70927023841393))) (node (node (lf 1333096279248805926) (lf 8412670156396781273134) (lf 1333096279248805926) (lf 1333096279248805926)) (node (lf 1630279) (lf 1112511167710609488) (lf 1630279) (lf 1630279)) (node (lf 16175112361) (lf 7674584209669826576410) (lf 16175112361) (lf 16175112361)) (lf 3277083))) (node (node (node (lf 1171595) (lf 3359079) (lf 1171595) (lf 1171595)) (node (lf 3288719405) (lf 1112473779751305228) (lf 3288719405) (lf 3288719405)) (node (lf 6510223433) (lf 7674692288364302270476) (lf 6510223433) (lf 6510223433)) (node (lf 16175177937) (lf 846773490995822634) (lf 16175177937) (lf 16175177937))) (node (node (lf 963857191810515078) (lf 1144008871808172056) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 1515577) (lf 806241100255068180) (lf 1515577) (lf 1515577)) (node (lf 14832853147) (lf 8707601871202370748430) (lf 14832853147) (lf 14832853147)) (node (lf 17114816699) (lf 8781650074967428808752) (lf 17114816699) (lf 17114816699))) (node (node (lf 14966579351) (lf 7822203208151649861676) (lf 14966579351) (lf 14966579351)) (node (lf 8523341855) (lf 936847140595564592) (lf 8523341855) (lf 8523341855)) (node (lf 17248821469) (lf 8191048004439824875540) (lf 17248821469) (lf 17248821469)) (node (lf 70926620958785) (lf 9445723872015111913552) (lf 70926620958785) (lf 70926620958785))) (node (node (lf 1515689) (lf 1008905279020531764) (lf 1515689) (lf 1515689)) (node (lf 876623) (lf 5460875833932270125068) (lf 876623) (lf 876623)) (node (lf 16040960235) (lf 7305757414586021543962) (lf 16040960235) (lf 16040960235)) (lf 3260715))))) (node (node (node (node (node (lf 548869) (lf 3178801) (lf 548869) (lf 548869)) (node (lf 90068884532266470469812234) (lf 8412724202890844700724) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 99740291233317385855844362) (lf 6936615359831718608908) (lf 99740291233317385855844362) (lf 99740291233317385855844362)) (node (lf 1941613) (lf 9445579727140221845530) (lf 1941613) (lf 1941613))) (node (node (lf 95118293049477) (lf 3260781) (lf 95118293049477) (lf 95118293049477)) (node (lf 7583703087) (lf 806241099718197260) (lf 7583703087) (lf 7583703087)) (node (lf 123159329751244) (lf 9445579719443640451084) (lf 123159329751244) (lf 123159329751244)) (node (lf 17248952497) (lf 999895880608120874) (lf 17248952497) (lf 17248952497))) (node (node (lf 1269787) (lf 139646433034264) (lf 1269787) (lf 1269787)) (node (lf 8120639513) (lf 936847138716516372) (lf 8120639513) (lf 8120639513)) (node (lf 9224371956933029675162) (lf 882783596853936142) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 70926889492573) (lf 7305793462074738245692) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 8191210140077751713934) (lf 9150368781461153497132) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12819325103) (lf 999897535378866224) (lf 12819325103) (lf 12819325103)) (node (lf 1843409) (lf 792714901499232276) (lf 1843409) (lf 1843409)) (node (lf 141303419248833) (lf 9445795929609149972560) (lf 141303419248833) (lf 141303419248833)))) (node (node (node (lf 1335443) (lf 3244349) (lf 1335443) (lf 1335443)) (node (lf 59927477755949) (lf 1080969471201968192) (lf 59927477755949) (lf 59927477755949)) (node (lf 6241787981) (lf 7674512144379207122956) (lf 6241787981) (lf 6241787981)) (node (lf 132507057823917) (lf 9445669799132769419290) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 783713206178758790) (lf 3424633) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 434227) (lf 1112518859728715788) (lf 434227) (lf 434227)) (node (lf 12544308438262509879316) (lf 8707800028486463782924) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 1859763) (lf 999907975236206634) (lf 1859763) (lf 1859763))) (node (node (lf 15944730714125) (lf 7084333436405832597532) (lf 15944730714125) (lf 15944730714125)) (node (lf 855787295844221082) (lf 990890334647713818) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 9298167940976811344076) (lf 7231970431693979353102) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 141304224522429) (lf 9445669817824467091516) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 55528894275619) (lf 9298023798844391161900) (lf 55528894275619) (lf 55528894275619)) (node (lf 106115557171377) (lf 936852088599216188) (lf 106115557171377) (lf 106115557171377)) (node (lf 15369789605) (lf 8117414150532183326740) (lf 15369789605) (lf 15369789605)) (lf 3178765))) (node (node (node (lf 13221601413) (lf 3539273) (lf 13221601413) (lf 13221601413)) (node (lf 130304812884109) (lf 1135030259721961544) (lf 130304812884109) (lf 130304812884109)) (node (lf 15906611405) (lf 738667307521572876) (lf 15906611405) (lf 15906611405)) (node (lf 140203907735727) (lf 8191147092427720228900) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 14161191059) (lf 1080949681804935196) (lf 14161191059) (lf 14161191059)) (node (lf 101716973625493) (lf 792711607729127438) (lf 101716973625493) (lf 101716973625493)) (node (lf 14430134423) (lf 6936642382528994508814) (lf 14430134423) (lf 14430134423)) (node (lf 16443416757) (lf 8191201142220318539824) (lf 16443416757) (lf 16443416757))) (node (node (lf 103914386186389) (lf 9150666010240467468316) (lf 103914386186389) (lf 103914386186389)) (node (lf 68723570810909) (lf 990890335318802468) (lf 68723570810909) (lf 68723570810909)) (node (lf 105785658228184424664121374) (lf 8117459183229922230286) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 141304358756543) (lf 8707800059272789360708) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 8412490009117514285188) (lf 9298276000423524368428) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1859779) (lf 936857579513495603) (lf 1859779) (lf 1859779)) (node (lf 15504007367) (lf 8707800032884510294036) (lf 15504007367) (lf 15504007367)) (lf 3293461))) (node (node (node (lf 11275387012) (lf 3244381) (lf 11275387012) (lf 11275387012)) (node (lf 131404458762415) (lf 135799215906830) (lf 131404458762415) (lf 131404458762415)) (node (lf 14966989007) (lf 6936768482219049484300) (lf 14966989007) (lf 14966989007)) (node (lf 16175194349) (lf 8191246171619522560036) (lf 16175194349) (lf 16175194349))) (node (node (lf 954862087049461892) (lf 1144046255204073539) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1515687) (lf 1071955127135223822) (lf 1515687) (lf 1515687)) (node (lf 6241869907) (lf 8191048001141289992206) (lf 6241869907) (lf 6241869907)) (node (lf 17249018041) (lf 9445624775231123537968) (lf 17249018041) (lf 17249018041))) (node (node (lf 17044242358287) (lf 9297942726354516951070) (lf 17044242358287) (lf 17044242358287)) (node (lf 139101174472861) (lf 130849266098218) (lf 139101174472861) (lf 139101174472861)) (node (lf 15101321437) (lf 9445732842930482954254) (lf 15101321437) (lf 15101321437)) (node (lf 70927023808577) (lf 8707854103567829532742) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 11879653543) (lf 9371972905825460846638) (lf 11879653543) (lf 11879653543)) (node (lf 1035945575865442498) (lf 1112519963803762768) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 131956832239784) (lf 936833390257455130) (lf 131956832239784) (lf 131956832239784)) (lf 3490079)))) (node (node (node (node (lf 548883) (lf 3506485) (lf 548883) (lf 548883)) (node (lf 26941055131661) (lf 9298185932829023305780) (lf 26941055131661) (lf 26941055131661)) (node (lf 1925325) (lf 8117206980551277395980) (lf 1925325) (lf 1925325)) (node (lf 68726792478765) (lf 8707745992987516633114) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 918828891447050372) (lf 3260783) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 7583703081) (lf 1112496869495832588) (lf 7583703081) (lf 7583703081)) (node (lf 131956429430988) (lf 8191237151226128269324) (lf 131956429430988) (lf 131956429430988)) (node (lf 2023669) (lf 891816085010481194) (lf 2023669) (lf 2023669))) (node (node (lf 85231410240267290920763402) (lf 6420178592157042720796) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 12953526441) (lf 1062947928283119636) (lf 12953526441) (lf 12953526441)) (node (lf 68725718605853) (lf 999877188910399502) (lf 68725718605853) (lf 68725718605853)) (node (lf 68726792364093) (lf 8781532987974186729532) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 12886196380) (lf 810742495758942252) (lf 12886196380) (lf 12886196380)) (node (lf 17114325167) (lf 1112518862144634928) (lf 17114325167) (lf 17114325167)) (node (lf 15504023779) (lf 999880487445282836) (lf 15504023779) (lf 15504023779)) (node (lf 9482761497348356702400) (lf 9445732885811436437596) (lf 9482761497348356702400) (lf 9482761497348356702400)))) (node (node (node (lf 1409392645) (lf 3350935) (lf 1409392645) (lf 1409392645)) (node (lf 59926403915789) (lf 9298167925027583557696) (lf 59926403915789) (lf 59926403915789)) (node (lf 7315497029) (lf 8781316788803793485836) (lf 7315497029) (lf 7315497029)) (node (lf 9298240007368016167084) (lf 8781650062872800903194) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 7600842271574514024582) (lf 3187075) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 1482931) (lf 1153019920293822476) (lf 1482931) (lf 1482931)) (node (lf 121510330785941) (lf 8707854071681992327180) (lf 121510330785941) (lf 121510330785941)) (node (lf 8121131109) (lf 999913472794427434) (lf 8121131109) (lf 8121131109))) (node (node (lf 51129237069837) (lf 8855247889082935050268) (lf 51129237069837) (lf 51129237069837)) (node (lf 35738222026805) (lf 1112511164086730778) (lf 35738222026805) (lf 35738222026805)) (node (lf 9298154428528259072156) (lf 8191201123528620867598) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 9445872513900345131196) (lf 9445723861019995635772) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 88255274414894044026257412) (lf 1080958476085690412) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 17248559293) (lf 1112510066856788028) (lf 17248559293) (lf 17248559293)) (node (lf 15906676933) (lf 9445579723841686962196) (lf 15906676933) (lf 15906676933)) (lf 3293453))) (node (node (node (lf 1105927) (lf 3260747) (lf 1105927) (lf 1105927)) (node (lf 1062952877965025420) (lf 1144046255204073544) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 1695823) (lf 7305649320498383061004) (lf 1695823) (lf 1695823)) (node (lf 9372022478413690945710) (lf 7231970443788607258660) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 7748434236364146507923) (lf 1080958477897957420) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9002857885867424759972) (lf 882803942785318926) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 122609976533143) (lf 8117234003248553295886) (lf 122609976533143) (lf 122609976533143)) (node (lf 974935) (lf 7305793455477668479024) (lf 974935) (lf 974935))) (node (node (lf 10537312397) (lf 9372080982320913285148) (lf 10537312397) (lf 10537312397)) (node (lf 95509714816837451367415836) (lf 1071955128611618852) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 9371954918371161194702) (lf 9445624756539425865742) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 9445881521099734106334) (lf 8707854102468317904964) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 6912548903) (lf 8412526041208705155118) (lf 6912548903) (lf 6912548903)) (node (lf 97926090784102505085681668) (lf 1112510067527876678) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15503777959) (lf 8781641052375011262484) (lf 15503777959) (lf 15503777959)) (lf 3424537))) (node (node (node (lf 1376390) (lf 3162463) (lf 1376390) (lf 1376390)) (node (lf 855780697969049742) (lf 639588116323221516) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 16040714439) (lf 8117360102938608271372) (lf 16040714439) (lf 16040714439)) (node (lf 17248952559) (lf 8707800041680603316260) (lf 17248952559) (lf 17248952559))) (node (node (lf 2080579607) (lf 774706000279355416) (lf 2080579607) (lf 2080579607)) (node (lf 1466519) (lf 693635709898276884) (lf 1466519) (lf 1466519)) (node (lf 6376087579) (lf 738668407033200654) (lf 6376087579) (lf 6376087579)) (node (lf 8523833403) (lf 8781587024572645507120) (lf 8523833403) (lf 8523833403))) (node (node (lf 10551960982613777399830) (lf 8855446048566051340318) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 9298010295745849426076) (lf 1112492473865175088) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 15101321425) (lf 6051225691885624573972) (lf 15101321425) (lf 15101321425)) (node (lf 70926889590897) (lf 8781650087062056714310) (lf 70926889590897) (lf 70926889590897))) (node (node (lf 11879653541) (lf 7822257255745224917044) (lf 11879653541) (lf 11879653541)) (node (lf 8486466157489704943750) (lf 1062970470351863900) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1925227) (lf 7305703371390492999706) (lf 1925227) (lf 1925227)) (lf 3260709)))) (node (node (node (node (lf 1138821) (lf 3473719) (lf 1138821) (lf 1138821)) (node (lf 59926403964965) (lf 8855301948771138011194) (lf 59926403964965) (lf 59926403964965)) (node (lf 1925327) (lf 9445372553860781031436) (lf 1925327) (lf 1925327)) (node (lf 110016824881924623630630988) (lf 8191246166121964421146) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 2080497671) (lf 3482023) (lf 2080497671) (lf 2080497671)) (node (lf 106114751783081) (lf 1112503466565697548) (lf 106114751783081) (lf 106114751783081)) (node (lf 14698586323) (lf 7674737324360576057356) (lf 14698586323) (lf 14698586323)) (node (lf 2007219) (lf 891820483057057834) (lf 2007219) (lf 2007219))) (node (node (lf 85232590957989897410068490) (lf 9297915703657241051164) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1531963) (lf 792718200235491354) (lf 1531963) (lf 1531963)) (node (lf 105180088500219139439820828) (lf 7231916388498450808846) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (node (lf 141304224768189) (lf 8191246184813662093372) (lf 141304224768189) (lf 141304224768189))) (node (node (lf 15033958558) (lf 9150395803058917769260) (lf 15033958558) (lf 15033958558)) (node (lf 70922862534705) (lf 1153018270220443696) (lf 70922862534705) (lf 70922862534705)) (node (lf 59930162520133) (lf 7674638249566820237332) (lf 59930162520133) (lf 59930162520133)) (lf 3260675))) (node (node (node (lf 4630683653) (lf 3178821) (lf 4630683653) (lf 4630683653)) (node (lf 97318390243469) (lf 9298239982621621616704) (lf 97318390243469) (lf 97318390243469)) (node (lf 7315496973) (lf 6936669403027247153164) (lf 7315496973) (lf 7315496973)) (node (lf 9298240007367613317292) (lf 936838887815594020) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 5436219405) (lf 3383707) (lf 5436219405) (lf 5436219405)) (node (lf 1482805) (lf 693632411363393550) (lf 1482805) (lf 1482805)) (node (lf 16443416773) (lf 8781650055176219508748) (lf 16443416773) (lf 16443416773)) (node (lf 7852433461) (lf 999920069864292394) (lf 7852433461) (lf 7852433461))) (node (node (lf 51131384569877) (lf 8855301932278463594524) (lf 51131384569877) (lf 51131384569877)) (node (lf 33539064504349) (lf 792723697793630244) (lf 33539064504349) (lf 33539064504349)) (node (lf 69825498701911) (lf 7305793436785970806798) (lf 69825498701911) (lf 69825498701911)) (node (lf 9445872510601273245884) (lf 8781713131959281877052) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 99517413531813) (lf 9298167914032467279916) (lf 99517413531813) (lf 99517413531813)) (node (lf 9445602264933595545776) (lf 1112518862949941308) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 134706081079493) (lf 8191237155624174780436) (lf 134706081079493) (lf 134706081079493)) (lf 3408145))) (node (node (node (lf 1237127) (lf 3211601) (lf 1237127) (lf 1237127)) (node (lf 26941189349391) (lf 9298240000213807661152) (lf 26941189349391) (lf 26941189349391)) (node (lf 5436465167) (lf 8707601870102859120652) (lf 5436465167) (lf 5436465167)) (node (lf 62129856946225) (lf 8707709969688055742500) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 46732801155093) (lf 878304193998700596) (lf 46732801155093) (lf 46732801155093)) (node (lf 466995) (lf 936847138313863182) (lf 466995) (lf 466995)) (node (lf 16711950549) (lf 9445399576558056931342) (lf 16711950549) (lf 16711950549)) (node (lf 2023639) (lf 8707746005082144538672) (lf 2023639) (lf 2023639))) (node (node (lf 14832345229) (lf 774706002158518302) (lf 14832345229) (lf 14832345229)) (node (lf 139101174472891) (lf 103358119960618) (lf 139101174472891) (lf 139101174472891)) (node (lf 9371954918370892693662) (lf 8781587005880947834894) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 9408965512754617893054) (lf 8781713136357328388164) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 11342766215) (lf 8855301942174068244526) (lf 11342766215) (lf 11342766215)) (node (lf 1026932878448541828) (lf 990906279244038224) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 15504023721) (lf 6493992588950267789338) (lf 15504023721) (lf 15504023721)) (lf 3162395))) (node (node (node (lf 221195) (lf 3514795) (lf 221195) (lf 221195)) (node (lf 8781505959783715618958) (lf 806225706555179020) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 16040714383) (lf 9445525676248111906828) (lf 16040714383) (lf 16040714383)) (node (lf 141303419363505) (lf 8781641061171104284708) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 10671546503) (lf 1080958476085461016) (lf 10671546503) (lf 10671546503)) (node (lf 1368215) (lf 806234503185203220) (lf 1368215) (lf 1368215)) (node (lf 14967087323) (lf 7305649321597894688782) (lf 14967087323) (lf 14967087323)) (node (lf 16980598971) (lf 8781641067768174051376) (lf 16980598971) (lf 16980598971))) (node (node (lf 12819095707) (lf 6862972516317008347180) (lf 12819095707) (lf 12819095707)) (node (lf 8523341883) (lf 891811144321777712) (lf 8523341883) (lf 8523341883)) (node (lf 15101321425) (lf 7305604288900155785236) (lf 15101321425) (lf 15101321425)) (node (lf 70926889394241) (lf 8191345275000580702288) (lf 70926889394241) (lf 70926889394241))) (node (node (lf 12416589993) (lf 8265006135112823734324) (lf 12416589993) (lf 12416589993)) (node (lf 876621) (lf 1112519965682810988) (lf 876621) (lf 876621)) (node (lf 7449960491) (lf 8707655920994969059354) (lf 7449960491) (lf 7449960491)) (lf 3162411)))) (node (node (node (node (lf 1138823) (lf 3506491) (lf 1138823) (lf 1138823)) (node (lf 33538393350181) (lf 8855446063959214129210) (lf 33538393350181) (lf 33538393350181)) (node (lf 1925259) (lf 6493920523659648335884) (lf 1925259) (lf 1925259)) (node (lf 110016824868412175078228012) (lf 8117504225823265783834) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 5301985295) (lf 3506547) (lf 5301985295) (lf 5301985295)) (node (lf 1080969475564880044) (lf 1112510063635562508) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 1744981) (lf 8781541968785162420236) (lf 1744981) (lf 1744981)) (node (lf 2056419) (lf 1071964470836232234) (lf 2056419) (lf 2056419))) (node (node (lf 8043618172539944263818) (lf 8264916049926136627228) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 94905178124558541550665770) (lf 882803943590625306) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 139103322218715) (lf 8191147080333092323342) (lf 139103322218715) (lf 139103322218715)) (node (lf 141304224719069) (lf 8117504244514963456060) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 11208532131) (lf 8855274919476792344620) (lf 11208532131) (lf 11208532131)) (node (lf 12953575613) (lf 882808893070671932) (lf 12953575613) (lf 12953575613)) (node (lf 64328208785445) (lf 8781442893991406600212) (lf 64328208785445) (lf 64328208785445)) (lf 3416479))) (node (node (node (lf 1351813) (lf 3293509) (lf 1351813) (lf 1351813)) (node (lf 130304007577741) (lf 9372081002112122585152) (lf 130304007577741) (lf 130304007577741)) (node (lf 14027432077) (lf 8117261023746805940236) (lf 14027432077) (lf 14027432077)) (node (lf 110620845065368920025317422) (lf 7231916400593078714404) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1204243) (lf 3211649) (lf 1204243) (lf 1204243)) (node (lf 93091568025198314593337364) (lf 78068748468238) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 9003002017000365523092) (lf 9445804899425009385484) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16980549845) (lf 7231970450385677025328) (lf 16980549845) (lf 16980549845))) (node (node (lf 10537361549) (lf 9298113862040845713436) (lf 10537361549) (lf 10537361549)) (node (lf 35738221977645) (lf 891811143516471332) (lf 35738221977645) (lf 35738221977645)) (node (lf 69825364451359) (lf 8707745986390446866446) (lf 69825364451359) (lf 69825364451359)) (node (lf 115457138711704186634616894) (lf 8117459212916736180292) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 125905424130181) (lf 9298194935630231552044) (lf 125905424130181) (lf 125905424130181)) (node (lf 811075) (lf 1112503470323793988) (lf 811075) (lf 811075)) (node (lf 1892455) (lf 8191246162823429537812) (lf 1892455) (lf 1892455)) (lf 3178773))) (node (node (node (lf 11208351879) (lf 3490133) (lf 11208351879) (lf 11208351879)) (node (lf 61026049810447) (lf 9372063014101892137072) (lf 61026049810447) (lf 61026049810447)) (node (lf 7449862223) (lf 891789696731267084) (lf 7449862223) (lf 7449862223)) (node (lf 70926084186193) (lf 8191237164420267802660) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 83418980840616371656237060) (lf 131948912115723) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 516119) (lf 990890333842407438) (lf 516119) (lf 516119)) (node (lf 16644833494) (lf 7231817309306648477710) (lf 16644833494) (lf 16644833494)) (node (lf 17249018101) (lf 8117459201921619902512) (lf 17249018101) (lf 17249018101))) (node (node (lf 121508719730837) (lf 8855211861385427648542) (lf 121508719730837) (lf 121508719730837)) (node (lf 106115557138589) (lf 114361222430762) (lf 106115557138589) (lf 106115557138589)) (node (lf 70925010329681) (lf 8781641049076476379150) (lf 70925010329681) (lf 70925010329681)) (node (lf 70927023841377) (lf 8707800060372300988486) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 97318121824421) (lf 8855392014166615818286) (lf 97318121824421) (lf 97318121824421)) (node (lf 56630687899719) (lf 1062963873282097232) (lf 56630687899719) (lf 56630687899719)) (node (lf 16711983273) (lf 8191093043734633545754) (lf 16711983273) (lf 16711983273)) (lf 3293467))) (node (node (node (lf 1269899) (lf 3457383) (lf 1269899) (lf 1269899)) (node (lf 3288719401) (lf 806234502648332300) (lf 3288719401) (lf 3288719401)) (node (lf 7583965257) (lf 8117414146134136815628) (lf 7583965257) (lf 7583965257)) (node (lf 16175177905) (lf 882802288551657514) (lf 16175177905) (lf 16175177905))) (node (node (lf 153933305790484) (lf 1080959575597105176) (lf 153933305790484) (lf 153933305790484)) (node (lf 3825639449) (lf 846775146168942612) (lf 3825639449) (lf 3825639449)) (node (lf 14967070931) (lf 8781388847497343172622) (lf 14967070931) (lf 14967070931)) (node (lf 16846119099) (lf 9445732861622180626480) (lf 16846119099) (lf 16846119099))) (node (node (lf 12819095695) (lf 7895990184446622285868) (lf 12819095695) (lf 12819095695)) (node (lf 12953575611) (lf 1112503468981616688) (lf 12953575611) (lf 12953575611)) (node (lf 1843421) (lf 6493992585651732906004) (lf 1843421) (lf 1843421)) (node (lf 70926084087873) (lf 8707863116264642429008) (lf 70926084087873) (lf 70926084087873))) (node (node (lf 58827831894059) (lf 1080962874132201524) (lf 58827831894059) (lf 58827831894059)) (node (lf 647179) (lf 5682236762817187397644) (lf 647179) (lf 647179)) (node (lf 15906726115) (lf 7674692296060883664922) (lf 15906726115) (lf 15906726115)) (lf 3309867))))) (node (node (node (node (node (lf 286727) (lf 3211569) (lf 286727) (lf 286727)) (node (lf 1417261) (lf 8855446060660679245876) (lf 1417261) (lf 1417261)) (node (lf 1695949) (lf 7231763265011608305676) (lf 1695949) (lf 1695949)) (node (lf 68727060930667) (lf 7305793443383040573466) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 112711552966797) (lf 3309933) (lf 112711552966797) (lf 112711552966797)) (node (lf 4362477613) (lf 1112485874379390988) (lf 4362477613) (lf 4362477613)) (node (lf 131955422773452) (lf 7305793435686459179020) (lf 131955422773452) (lf 131955422773452)) (node (lf 16174948529) (lf 1062946276330831914) (lf 16174948529) (lf 16174948529))) (node (node (lf 32437673631771) (lf 1135039055815114776) (lf 32437673631771) (lf 32437673631771)) (node (lf 12953526453) (lf 1112503467102568468) (lf 12953526453) (lf 12953526453)) (node (lf 1810525) (lf 891790796242894862) (lf 1810525) (lf 1810525)) (node (lf 70926889492541) (lf 7674728343549600366652) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 12953313437) (lf 9371729710346070769708) (lf 12953313437) (lf 12953313437)) (node (lf 12819325087) (lf 1112511165563125808) (lf 12819325087) (lf 12819325087)) (node (lf 2105569) (lf 891794094777778196) (lf 2105569) (lf 2105569)) (node (lf 9482770506747171700960) (lf 9445804936808404729936) (lf 9482770506747171700960) (lf 9482770506747171700960)))) (node (node (node (lf 1597603) (lf 3277117) (lf 1597603) (lf 1597603)) (node (lf 59926672416781) (lf 1144019866924679232) (lf 59926672416781) (lf 59926672416781)) (node (lf 7315529805) (lf 8117234002149041668108) (lf 7315529805) (lf 7315529805)) (node (lf 139104396091565) (lf 8191345245313766752282) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 927828394254614662) (lf 3449251) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 483379) (lf 1071933684510515212) (lf 483379) (lf 483379)) (node (lf 14832804051) (lf 8781587004781436207116) (lf 14832804051) (lf 14832804051)) (node (lf 1728691) (lf 1062958370958917674) (lf 1728691) (lf 1728691))) (node (node (lf 33537051025429) (lf 8855220867485170778140) (lf 33537051025429) (lf 33537051025429)) (node (lf 1126004373065261234) (lf 999883785980239898) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 8265136760400524181660) (lf 7305757407988951777294) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 139104664527069) (lf 8191345264005464424508) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 88253503491431971867082756) (lf 9371810775139363586092) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 12953559225) (lf 936852084572684348) (lf 12953559225) (lf 12953559225)) (node (lf 130307497681093) (lf 8191201126827155750932) (lf 130307497681093) (lf 130307497681093)) (lf 3195149))) (node (node (node (lf 11074183301) (lf 3162443) (lf 11074183301) (lf 11074183301)) (node (lf 846773498580074636) (lf 1080989262411497544) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 14832738445) (lf 6493992581253686394892) (lf 14832738445) (lf 14832738445)) (node (lf 9372026984762366017742) (lf 8707655926492527198244) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 10403111059) (lf 1134992876326060043) (lf 10403111059) (lf 10403111059)) (node (lf 103915996881045) (lf 1112485874513608718) (lf 103915996881045) (lf 103915996881045)) (node (lf 14967038151) (lf 7231790287708884205582) (lf 14967038151) (lf 14967038151)) (node (lf 991351) (lf 8707709976285125509168) (lf 991351) (lf 991351))) (node (node (lf 121506572230805) (lf 9298239962830412316700) (lf 121506572230805) (lf 121506572230805)) (node (lf 95507501207548606221221916) (lf 999897534573559844) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 105785658228184424395685918) (lf 8191246159524894654478) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 140204578824415) (lf 8781587035567761784900) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 8412526037914533249156) (lf 9372062976718496792620) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1613893) (lf 936857586157355078) (lf 1613893) (lf 1613893)) (node (lf 15504007335) (lf 8781587009179482718228) (lf 15504007335) (lf 15504007335)) (lf 3326229))) (node (node (node (lf 1097860) (lf 3277149) (lf 1097860) (lf 1097860)) (node (lf 131403519221903) (lf 135800021213210) (lf 131403519221903) (lf 131403519221903)) (node (lf 16040730831) (lf 7231916387398939181068) (lf 16040730831) (lf 16040730831)) (node (lf 141303419363565) (lf 8707755005684329529380) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 7822230220957683957892) (lf 774704900767711256) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1515671) (lf 1152999578522771470) (lf 1515671) (lf 1515671)) (node (lf 8255152219) (lf 8707556835206096961550) (lf 8255152219) (lf 8255152219)) (node (lf 2039993) (lf 8117504237917893689392) (lf 2039993) (lf 2039993))) (node (node (lf 52228882915351) (lf 9297969747952281223198) (lf 52228882915351) (lf 52228882915351)) (node (lf 139100905971885) (lf 130853897093162) (lf 139100905971885) (lf 139100905971885)) (node (lf 123710025212113) (lf 8781713106670514438158) (lf 123710025212113) (lf 123710025212113)) (node (lf 70927023743073) (lf 8781641079862801956934) (lf 70927023743073) (lf 70927023743073))) (node (node (lf 1384615) (lf 9298239972726016966702) (lf 1384615) (lf 1384615)) (node (lf 963883583311200390) (lf 1153035862406725683) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 136354878750888) (lf 999883785980166170) (lf 136354878750888) (lf 136354878750888)) (lf 3178789)))) (node (node (node (node (lf 548899) (lf 3522869) (lf 548899) (lf 548899)) (node (lf 59926672416811) (lf 9298239976024551850036) (lf 59926672416811) (lf 59926672416811)) (node (lf 1679499) (lf 8190993956846249820172) (lf 1679499) (lf 1679499)) (node (lf 68727060930661) (lf 8781532969282489057306) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 918828892453707914) (lf 3285391) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 7583834161) (lf 891811141905858572) (lf 7583834161) (lf 7583834161)) (node (lf 6107603027) (lf 8707745985290935238668) (lf 6107603027) (lf 6107603027)) (node (lf 2056437) (lf 936852081955274794) (lf 2056437) (lf 2056437))) (node (node (lf 85232590831888008332066826) (lf 8855148809891132719132) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 16711688377) (lf 1112518860265586708) (lf 16711688377) (lf 16711688377)) (node (lf 68725987057693) (lf 1071934784022069262) (lf 68725987057693) (lf 68725987057693)) (node (lf 114852675792889672658288700) (lf 9445615774628938547260) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 15033680028) (lf 8264952087519248678956) (lf 15033680028) (lf 15033680028)) (node (lf 17114325151) (lf 1071953475719815216) (lf 17114325151) (lf 17114325151)) (node (lf 15772442787) (lf 6936768486617095995412) (lf 15772442787) (lf 15772442787)) (node (lf 3162371) (lf 8781713150650979549278) (lf 3162371) (lf 3162371)))) (node (node (node (lf 2483134469) (lf 3440961) (lf 2483134469) (lf 2483134469)) (node (lf 59927477723149) (lf 9371954901322555981888) (lf 59927477723149) (lf 59927477723149)) (node (lf 5167947789) (lf 9445399575458545303564) (lf 5167947789) (lf 5167947789)) (node (lf 8855504637150434525356) (lf 9445732849527552720922) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 3288457229) (lf 3219847) (lf 3288457229) (lf 3288457229)) (node (lf 1532083) (lf 1153057303689166860) (lf 1532083) (lf 1532083)) (node (lf 14832804037) (lf 8781641047976964751372) (lf 14832804037) (lf 14832804037)) (node (lf 8121131061) (lf 1062963868517138474) (lf 8121131061) (lf 8121131061))) (node (node (lf 51131384569883) (lf 9297969746852769595420) (lf 51131384569883) (lf 51131384569883)) (node (lf 35738222026797) (lf 1062947928685772826) (lf 35738222026797) (lf 35738222026797)) (node (lf 9298167940976408625308) (lf 8707709957593427836942) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 9445872513900345000124) (lf 8707863105269526151228) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 88255274414894044227608580) (lf 1116987273641525292) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 12953526449) (lf 999902483382517820) (lf 12953526449) (lf 12953526449)) (node (lf 15906676901) (lf 7305793440084505690132) (lf 15906676901) (lf 15906676901)) (lf 3326221))) (node (node (node (lf 4764852231) (lf 3293515) (lf 4764852231) (lf 4764852231)) (node (lf 1062952877763625100) (lf 1144050653250650184) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 5436465223) (lf 7674584201973245181964) (lf 5436465223) (lf 5436465223)) (node (lf 1974385) (lf 7305757420083579682852) (lf 1974385) (lf 1974385))) (node (node (lf 1220629) (lf 1080958476085649452) (lf 1220629) (lf 1220629)) (node (lf 9002857885867424759956) (lf 1112496869630050318) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 9076798001593970114710) (lf 8191020979543525720078) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2040055) (lf 7674728336952530599984) (lf 2040055) (lf 2040055))) (node (node (lf 12684861589) (lf 6420241643651337650206) (lf 12684861589) (lf 12684861589)) (node (lf 95509714830349899516968988) (lf 96760446189610) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 8265145767599913156766) (lf 8117504219226196017166) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 9445881521099734106302) (lf 8781641078763290329156) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 6912598055) (lf 9297969756748374245422) (lf 6912598055) (lf 6912598055)) (node (lf 97926681079912863791333380) (lf 1062958375723958342) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 131407143526599) (lf 8781650059574266019860) (lf 131407143526599) (lf 131407143526599)) (lf 3473689))) (node (node (node (lf 1376388) (lf 3211615) (lf 1376388) (lf 1376388)) (node (lf 1071961176731410598) (lf 806222408020246540) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 13893165199) (lf 8191147079233580695564) (lf 13893165199) (lf 13893165199)) (node (lf 16175194321) (lf 8781587017975575740452) (lf 16175194321) (lf 16175194321))) (node (node (lf 5838725143) (lf 783720896249823256) (lf 5838725143) (lf 5838725143)) (node (lf 1564839) (lf 806229005626982420) (lf 1564839) (lf 1564839)) (node (lf 6107586587) (lf 6493992582353198022670) (lf 6107586587) (lf 6107586587)) (node (lf 17114833147) (lf 9445669811227397324848) (lf 17114833147) (lf 17114833147))) (node (node (lf 10551960982613777367054) (lf 9298239963929923944478) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 1564735) (lf 882803945067020336) (lf 1564735) (lf 1564735)) (node (lf 17248821471) (lf 6493947549655459119124) (lf 17248821471) (lf 17248821471)) (node (lf 70926889590881) (lf 8781713137456840015942) (lf 70926889590881) (lf 70926889590881))) (node (node (lf 12416524453) (lf 8264979113515059462196) (lf 12416524453) (lf 12416524453)) (node (lf 44535120453701) (lf 1071977664975962163) (lf 44535120453701) (lf 44535120453701)) (node (lf 7449976939) (lf 7674638252865355120666) (lf 7449976939) (lf 7449976939)) (lf 3309861)))) (node (node (node (node (lf 1204357) (lf 3506487) (lf 1204357) (lf 1204357)) (node (lf 33538124898317) (lf 9298023806540972556346) (lf 33538124898317) (lf 33538124898317)) (node (lf 1695883) (lf 5682263784414951669772) (lf 1695883) (lf 1695883)) (node (lf 110016824881924623630630956) (lf 8707755000186771390490) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 3154239495) (lf 3359091) (lf 3154239495) (lf 3154239495)) (node (lf 132503030849705) (lf 990868890009886732) (lf 132503030849705) (lf 132503030849705)) (node (lf 14430134419) (lf 8117459182130410602508) (lf 14430134419) (lf 14430134419)) (node (lf 2056439) (lf 936856480001851434) (lf 2056439) (lf 2056439))) (node (node (lf 120407194837147) (lf 6641602571436743295004) (lf 120407194837147) (lf 120407194837147)) (node (lf 33539064422427) (lf 806241100657721370) (lf 33539064422427) (lf 33539064422427)) (node (lf 105181121531399715726917660) (lf 7305703364793423233038) (lf 105181121531399715726917660) (lf 105181121531399715726917660)) (node (lf 139105067180253) (lf 8707755018878469062716) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 15033958556) (lf 9297969755648862617644) (lf 15033958556) (lf 15033958556)) (node (lf 11806208975238779568176) (lf 1153019922709741616) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 55531981545509) (lf 8117360107336654782484) (lf 55531981545509) (lf 55531981545509)) (lf 3293443))) (node (node (node (lf 4630814725) (lf 3195205) (lf 4630814725) (lf 4630814725)) (node (lf 130304007577765) (lf 9372026958916594040896) (lf 130304007577765) (lf 130304007577765)) (node (lf 14027432133) (lf 7231817308207136849932) (lf 14027432133) (lf 14027432133)) (node (lf 1957999) (lf 1062939679261016100) (lf 1957999) (lf 1957999))) (node (node (lf 149536802717708) (lf 3441023) (lf 149536802717708) (lf 149536802717708)) (node (lf 31339638464533) (lf 806229005224329230) (lf 31339638464533) (lf 31339638464533)) (node (lf 14295802005) (lf 9445732841830971326476) (lf 14295802005) (lf 14295802005)) (node (lf 16980582645) (lf 1071977664975962154) (lf 16980582645) (lf 16980582645))) (node (node (lf 51131384569869) (lf 9298023790048298139676) (lf 51131384569869) (lf 51131384569869)) (node (lf 68723570860085) (lf 806241101328810020) (lf 68723570860085) (lf 68723570860085)) (node (lf 53332690001951) (lf 7674728318260832927758) (lf 53332690001951) (lf 53332690001951)) (node (lf 2089087) (lf 9445795918614033694780) (lf 2089087) (lf 2089087))) (node (node (lf 95119098552453) (lf 8855464070661142249516) (lf 95119098552453) (lf 95119098552453)) (node (lf 565315) (lf 1071960072789655603) (lf 565315) (lf 565315)) (node (lf 134706081079461) (lf 8707745989688981749780) (lf 134706081079461) (lf 134706081079461)) (lf 3440913))) (node (node (node (lf 1368199) (lf 3244369) (lf 1368199) (lf 1368199)) (node (lf 61026184060971) (lf 9372026976508780085344) (lf 61026184060971) (lf 61026184060971)) (node (lf 6375989319) (lf 8781388846397831544844) (lf 6375989319) (lf 6375989319)) (node (lf 70926084202577) (lf 8781496945983028166692) (lf 70926084202577) (lf 70926084202577))) (node (node (lf 46732801187861) (lf 954870335466537012) (lf 46732801187861) (lf 46732801187861)) (node (lf 466967) (lf 936826795805245454) (lf 466967) (lf 466967)) (node (lf 15034138836) (lf 6051225688587089690638) (lf 15034138836) (lf 15034138836)) (node (lf 2039929) (lf 8781532981377116962864) (lf 2039929) (lf 2039929))) (node (node (lf 14832607389) (lf 8264916051025648255006) (lf 14832607389) (lf 14832607389)) (node (lf 103916399665325) (lf 103366105989162) (lf 103916399665325) (lf 103916399665325)) (node (lf 1843297) (lf 9445669792535699652622) (lf 1843297) (lf 1843297)) (node (lf 2105473) (lf 9445795923012080205892) (lf 2105473) (lf 2105473))) (node (node (lf 15503581351) (lf 9298023799943902789678) (lf 15503581351) (lf 15503581351)) (node (lf 1026937276495052932) (lf 999913472794427443) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16175128745) (lf 7231862351899992031258) (lf 16175128745) (lf 16175128745)) (lf 3195163))) (node (node (node (lf 352267) (lf 3539297) (lf 352267) (lf 352267)) (node (lf 1071961176664227982) (lf 1112470481216372748) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1712209) (lf 7231970430594467725324) (lf 1712209) (lf 1712209)) (node (lf 132507191877809) (lf 8707863092075386617892) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 14429708439) (lf 1116987273641295896) (lf 14429708439) (lf 14429708439)) (node (lf 2023591) (lf 98416223141908) (lf 2023591) (lf 2023591)) (node (lf 14832853203) (lf 7674584203072756809742) (lf 14832853203) (lf 14832853203)) (node (lf 17114816747) (lf 9445723854422925869104) (lf 17114816747) (lf 17114816747))) (node (node (lf 14966579355) (lf 7084333445201925619756) (lf 14966579355) (lf 14966579355)) (node (lf 4228243487) (lf 1112497971423395888) (lf 4228243487) (lf 4228243487)) (node (lf 17248821471) (lf 7674539170375017906196) (lf 17248821471) (lf 17248821471)) (node (lf 70926621089889) (lf 8707854109065387671632) (lf 70926621089889) (lf 70926621089889))) (node (node (lf 12416589993) (lf 8855301945472603127860) (lf 12416589993) (lf 12416589993)) (node (lf 647235) (lf 1153051258992459884) (lf 647235) (lf 647235)) (node (lf 7181459499) (lf 8781442897289941483546) (lf 7181459499) (lf 7181459499)) (lf 3195179)))) (node (node (node (node (lf 1204359) (lf 3522875) (lf 1204359) (lf 1204359)) (node (lf 26941055082509) (lf 9371954898024021098554) (lf 26941055082509) (lf 26941055082509)) (node (lf 8634058124478226382986) (lf 6936642381429482881036) (lf 8634058124478226382986) (lf 8634058124478226382986)) (node (lf 110016824881924623227781164) (lf 8191291202118238208026) (lf 110016824881924623227781164) (lf 110016824881924623227781164))) (node (node (lf 25840603750407) (lf 3539315) (lf 25840603750407) (lf 25840603750407)) (node (lf 1080969475564880040) (lf 999897532962947084) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 46734814781461) (lf 9445624755439914237964) (lf 46734814781461) (lf 46734814781461)) (node (lf 2056403) (lf 1153029265336860714) (lf 2056403) (lf 2056403))) (node (node (lf 8043618171440365453450) (lf 8855211860285916020764) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 94905178124558541550665754) (lf 936833390257528858) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 139103322218709) (lf 8707655914397899292686) (lf 139103322218709) (lf 139103322218709)) (node (lf 141304224719037) (lf 8191291220809935880252) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 15235063971) (lf 9297996777246626889772) (lf 15235063971) (lf 15235063971)) (node (lf 141300197744829) (lf 891816092325429308) (lf 141300197744829) (lf 141300197744829)) (node (lf 13134604257418382426148) (lf 9445525680646158417940) (lf 13134604257418382426148) (lf 13134604257418382426148)) (lf 3514795))) (node (node (node (lf 1613957) (lf 3342661) (lf 1613957) (lf 1613957)) (node (lf 103915460010125) (lf 1026937269984591944) (lf 103915460010125) (lf 103915460010125)) (node (lf 14832738501) (lf 8191048000041778364428) (lf 14832738501) (lf 14832738501)) (node (lf 110621361578709332567638062) (lf 7305703376888051138596) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 1812111379) (lf 3309953) (lf 1812111379) (lf 1812111379)) (node (lf 93091568007182266614972436) (lf 98415820488718) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 1761367) (lf 5682263785514463297550) (lf 1761367) (lf 1761367)) (node (lf 16980549813) (lf 7305757426680649449520) (lf 16980549813) (lf 16980549813))) (node (node (lf 12684861595) (lf 8855401011470265925660) (lf 12684861595) (lf 12684861595)) (node (lf 68723839311925) (lf 936838887815667748) (lf 68723839311925) (lf 68723839311925)) (node (lf 69825364418591) (lf 8781532962685419290638) (lf 69825364418591) (lf 69825364418591)) (node (lf 141304358985951) (lf 8707755023276515573828) (lf 141304358985951) (lf 141304358985951))) (node (node (lf 125906229502117) (lf 9371981911925203976236) (lf 125906229502117) (lf 125906229502117)) (node (lf 1614019) (lf 1062957276212330564) (lf 1614019) (lf 1614019)) (node (lf 61029808365639) (lf 8781541973183208931348) (lf 61029808365639) (lf 61029808365639)) (lf 3195157))) (node (node (node (lf 13355835527) (lf 3490139) (lf 13355835527) (lf 13355835527)) (node (lf 91277957943850287122137102) (lf 9372081028500401651824) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 6375989263) (lf 936825693676060684) (lf 6375989263) (lf 6375989263)) (node (lf 70926084186161) (lf 8707745998485074772004) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 810733704834072708) (lf 139646433034251) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 93696104730989123072213014) (lf 999897533097164814) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 16644833492) (lf 7305604285601620901902) (lf 16644833492) (lf 16644833492)) (node (lf 2040053) (lf 8191246178216592326704) (lf 2040053) (lf 2040053))) (node (node (lf 121508719730829) (lf 9297933719155262193694) (lf 121508719730829) (lf 121508719730829)) (node (lf 139101174472885) (lf 135803645329450) (lf 139101174472885) (lf 139101174472885)) (node (lf 70925010313297) (lf 9445723835731228196878) (lf 70925010313297) (lf 70925010313297)) (node (lf 70927023841345) (lf 8781587036667273412678) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 11342766245) (lf 8855446057362144362542) (lf 11342766245) (lf 11342766245)) (node (lf 98530627489893313900199942) (lf 1112518864292118608) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16712081577) (lf 8781388854094412939290) (lf 16712081577) (lf 16712081577)) (lf 3326235))) (node (node (node (lf 1155085) (lf 3178861) (lf 1155085) (lf 1155085)) (node (lf 62125695688745) (lf 1112479277309526028) (lf 62125695688745) (lf 62125695688745)) (node (lf 7584096337) (lf 8191201122429109239820) (lf 7584096337) (lf 7584096337)) (node (lf 141303419347153) (lf 891809487940616234) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 1261038683667218452) (lf 864790088797028376) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 8120639541) (lf 882803943187972116) (lf 8120639541) (lf 8120639541)) (node (lf 16846151899) (lf 9445471634152094990350) (lf 16846151899) (lf 16846151899)) (node (lf 9372081034554964132026) (lf 8781713125362212110384) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 14966579343) (lf 8412499018511429255212) (lf 14966579343) (lf 14966579343)) (node (lf 12953575599) (lf 990888681219186736) (lf 12953575599) (lf 12953575599)) (node (lf 15101305041) (lf 7305649324896429572116) (lf 15101305041) (lf 15101305041)) (node (lf 116061638510497148659695680) (lf 8781650092559614853200) (lf 116061638510497148659695680) (lf 116061638510497148659695680))) (node (node (lf 90067113590792198824411146) (lf 1116991671688036404) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 745539) (lf 6051171644292049518604) (lf 745539) (lf 745539)) (node (lf 16846266603) (lf 8117414153830718210074) (lf 16846266603) (lf 16846266603)) (lf 3326251))))))
set_option maxRecDepth 524288 in
private def p33182 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x21cc1298de30fea1eb41008003010541e603d83fb07e6427c30d87fd1d4f014c24547fd87fa0fe483c87fd1d4e21cc18b87dd0221427e1fe83f907e621fc44388ad10e61f543d6810f0002020a837c3fd07f641ba84ecfcb10fd426e091908c9d1b058c0b98dfb202e3a343ef861b105a22226dfcdbf08ba36f284cc07b213205cc708812f024e3d647eb8dbaa133048c03d9075014e3d6400f8013025e022c70890978816046a84ac5892059405e1fe83f9202d424e1fe83fb07f20fcc7ae8e110c3621fc45687d502220c5c7504e19993a04ac70c5091993204ac70a508f887a4236045908b811e010c1244e1b9c3219cc70d5089840e08741128e679cce3f947ae5087911e209a841c2250446326a7f4c82d0f5d11e61fd83f308aa11447468fe902c6420c6a48d471a4e186c43f8885115a223c3ea886708f202d46048079007205dc66f9087024604bc04584471a89421e03c83fd07f20fcc0878517017e35147eb8cc8a1073fa40b1845102fe05cc78a90551c2a21fc45687d52106421605a8c98a10701ec1fe83f92102044409781271ec63f5c6de5081862e3a9283fc4b30a4d218e45788629fd311542298e8d08a211341fd83f907e63fa48358d4b1a92351c6a68d2720be1d0c30d8d45110a223c43385770aa6140466f812f08f2145a83ec05d00b641ee2078194a0f30ff41fd825320de3a9a83bc3fd07f6094c8378c5ca0eb01ec82b8013014d41ce44290719f86145a837c317040541b627a8552a0bf13d43a185690aa53a3682f8f17041e3a3282fc22504163a9a7f4c75708a2114c22a844d07f60fe41f9905f0c362214447886708f202d48358d4b1a8e3024693906900f200e46a28517026a048c0978cc90116337c2058fe8a0d7113482e50698ad6111c0aa84f50aa6149c295874720cf1af4396505b80f2416a832c3bf088601142d983d4a0c701f4830c0c30e69417e22a844d1a92417603d905b80a6029a82cc0c30a02046a82ac3fb07e63dac82a8f14a0af111c03d815501154156112861aa0a7102c20390518daa1b442a6504f82ae065a3edc88f0fb541360bf817719c5412e3a1855280d700fc03547158e2a1c7c354504980b20fa2823c40d080e19b42e48646a08b12dc07050438dc219b43c65041a06621a2207c3a307620be2204c409081e40fe15982b100513e567ca861aa07b17241f4503b83f601aa81cc049087e12ec1e9503782f205f417c5035886a00b40418f950c3140ce4398886a063110c048455580960f5a2a8c555082615423a8c6d10ea140be01f83d6a05b19cc244502b8586037a814c57d0a550b9e17382e30309409e2b5852a90a321442025025906e21523e8c8750fa20402811c8af110140861868064863f0a9c18f501f89da05a40875017817e043a41bc8af106d105e20b807b1a4601e480b8c74a03b043c80dcf9b0f4940663d7882d107d405e2c2901581623bba365c86d115a214a20bc07900f6348c63a80b1082e3bba0dbc6cb036d404e1c5826ca023330c6ca80b11839202e2d086a8857b202c15e4417882e103c242500f894e1aa200ac01d002a019a806c69f0e5d30f61c68648901f04d461e47a18f42203a15ec2a50579402e36886ef0e99206e156835f060e1afc167479d8f3a206c18e4da5860e0ed2452c8a711490b4e15682d2864b0abc192480b9016228a2b0c7d30ac21e8443b4d718d3a1caa44bcd71025a3692418c7a1106120be2be8526872f0e5c41781008f9b229c3e6432586fa0c9243ec89510f903fe06a80fe8f471e8c44b868aa0131f2c405c8b3101520463d1881105bd401e1cb882f8f9a229c41750058d420be2801c6ef0d511e7e3cf87d0859b0ab416642d1855a0b42800ced50e0a3b427ffcffd1d0e08b462c4ffd842608546384ffb845e39ea18ec2a7063921ee7238c470607086c71841cd8d96073418181b703b621ec45a87f284e7007400a806884e309c417782729ff315f47fbc151032d3fd641d87c3911e1f0a39ac4fb02350b2e15682ca8e631cd4347873086530abc37a83289fe70abc1924ff18d7a1cca7d1c40501063e8c4234fef945e295c3bc8a589fdb28cc52d875f14b93fae6078d59026e34b27f4c0c302353f9e0aa804501153f960218f929fc705347f0c0790082022a263c4c707cd3f7e03c82430892010c0464fdd91063f6e45088389fb30bbc1da4fd7888e01040ad808a8b8301142e043e987820fa27eac079008a110c0464fd3861a06527e8c23501193f3e03d80a89f2701e47c94fcd80ee08027e5c8ad0fe93f261db87a5106a0f3424e8083024614b27e3c5171f8b1eac7e1c88f10cd3f061db859b079d3efe1db842d0b3600dc1e747998f321ff27dec5fb083d3eee01b83b7079e3ee60d68fb7907a1fbe43987ee9f6b13f435447f7915e1fda7cbcf970fed3ece280841e9f63119c33784869f5f17d412b82009f5b07e40344841915a21027d5c6550c313ea62f886189f4f07ac0344fa58fea3e8e45687a49f4307cc0344f9f887619a47cec467090d1ec645687b09f3722b43ea4f998fae3e5e45787b29f2b221c43987ac9f2710f404647eb8f52123645087ea891711a40544399881a105424242dd8916101c24641bd85ae0b741cc41b3836606f401445c188860f520f2c1f703ca0be20dbc58b0b8106c60d881b7005126ee36386cb1375) (ReplayFast.packedGroup 6 0x1f9643a87e49ed33f5c6654f6780f23f5a7b2c3171a113d8e1058eae9e270d2c0888c799f3620825e5c31718bd2e862c986188ae71d0c8534201889a08042b98f1717423d8c78987051e3616245e58c79087a12243398f1908ba118478a90ad1a4d2f2e5e587051e3616247b68f1508ba424c78c4f63a1162e825e5c0af1a4d2e862b98f1704023c442288f1517963c4c3828f1b0aee2e82751c86310a92e862b98f1108a23c5478b820117963c4c3828f1b08aa349c03d8b9f174211340bf907d014d2f2e2b98f1108aa349c13c8bcf0ae63c4405a8c788ae708042268bcb21363d947b1905508c2117c8548ea3087a3d9c3868f710ae63dba7b3c43d1ed23d9c2b9c57320593a8e82a80af1d4542be03e817720b13d8e5e5820121363d8c7b290af0e1a16247b850af9eca16247b447bf915e1efa856c17f20b53d8e100909b1eca2f2c7b18f711eda42a422e90931edd3d8e100909b17963db47b2870d1ed23d8c22e90931ecd426e5e5908b889a42227adc0db0f8322843e04e67887211342424bd18faa2f3645688349797080438082791cce2f2c7ae90830e0e2f347ad845f1a862f3e223807902aa422a5e6cf61088e13d42b481550a552f2e7338201089a1154228909b20aa42a47b2807902fe029c02e805b17961c345e88bcf215a3dc25e5c17f17962f347b490ad881e42ae2bb8194a1533d8c3868f6aa14f19b43708786a14b014c7e7509b88a21154733807904021c0413c844702aa409c6a3908ba116415a813c4f5204d423e30186010d51399e1008e671d4602d48414f658e0e1c247b250839eba1c347ac507980f602aa82acd490e1a3512751cc9b0e1a325a733d083040211341fe83f91cce3a8c41c9055192a3d6c22f8d4300a641747e7816302fa05cc12990791c223a84837d06f062e1fec3ed81109d47420c38083fd07f20fcc27a856b0a5614940918151028212747518c951b76384401680bf211e020a751c4551eda3a8a847c7a50f5222b445087d50f82044c19b80da9ccf420c22683fd07e610fc733883920aa32547ad8f3b08be00c46a1805320ba3f3c0be817304a6384483c8ea101063e948375085881e0be4371878ca0ab11448424e679cce42047b6c44d1ebf05fc82e4e679cce02d464d4e6788aa399c751c0b51811399e100870708a6102c226817f016a327c7468c9c907311e47af845d1eb511e622984511ed908062268479040220e46938f1108be3c540578c79145b10f484d4839840211e413c8e67211e01e441c843d145a3f8c04d845f1d46429482a8f631b7a21fc09a8039115a022c3ea813d202e3852852c839211e428e21e844d213715d42424ea380f205548464839a11e11e4733820107f60fcc7ae8d430c36026c04e845f10fe220c4428f5b115a228444787d50fea20e44338ea31eb2428c708850121363a82851c03907fa0fe41f9812f202e043c28c8dbb017a12740a680e0a13701e41fe83fb20de080c708831502ee04f408e508f88f2399c1009081211e02bc22f8c990aea118464e90978cde0b72849c67305b9423e22683fd07f60fe41f98d491812186c4428887111e21cc43387ad2112351409b85170106155c0188485086e34d2844c4392095420664a80af1a85399e103821d044a399c8414a2d887a3f8c22683fb07f20fcc6a48cc90c36221444788672102351409a8a2ca10310f4226904b8afe1212751c07907ee0fcc22381550ad613d47f3852701163cec24e802b00860f442cd8e629d1b15dc825474b8e96154a70dc03d03de01ba321c643083d38661268e179fe62672709c7430c951ade35b87329b4310f43fec03901151bd637a8326840311e413c807b04021ff4788843d21361ff410084791e2210f47f18da11e2e0fec1f98e8d087a01ec22683fb07f20fcc83a80a71e26004c7c982071b7f36fc30d47fd840201ec23c8279089a1ff4091908f21311ff623c820121120fec1f987fd1c32058c0b990931c2e186c442888f10ce00e40b9817f1c2a117421e807b089a0fe41f990570116384c0c485170912156c70d4e1980f611341fd83f907e641d4053801f0026275c70b8e111c26186c21e8dbf910a223c4338a2d8a2e155c24249d7827a425c04547fd88f20804844807b089a041470c816302fe05f4849843d1fc636fc3fe80a90026415c0458189030e12243398731020a11e410090891fe6275c1408a17145a0c5c8408ea30ab63aa24ebc9d70726428a3fec3fb07e6094c3fe861b10fe22b43ea87f5202e41bc6c34dbf9b7e429480b8f9b10fd42961fd83f320aa186c22e8f6ea1470fec1f98ea91ee24286837909d0c3542464038823915e208a83bc31720de0d2c810c7f5115a208270cc201089a416a6fdc55b0a2d080623c844d07f60fcc1008f1717422e7c63c8f11044e186c029905d1f9e058c0bf817d02e605e478a8dfb08ba427c092812d1e32048c6d08f1304d200ec2bf82f92042065a100c07b08f211341fd83f321060804835817f02fa05cc848845d1c3241e464a8c9b1872186c43f88ad0fea41dc7535079824609e409b812b0262384c7088d75087215fc029803b0912065c03286731bc70c341da4201a1060ff41fd83f907e641ac0b181730402326c61c861b10fe22b43ea8111062e3172100c479212611341fe83fb07e641e470b861b00a621fc4438fcf115a)) (q (ReplayFast.packedGroup 6 0x359c100845b104e35a41c98c110446275c2ba844d165212146b48575089a0ff41fc83f3081610e421b85531ab634f439b803101061eb43d78873105a22fc435877f1af614626d0c49d09bd2ca66b488818e1242246ad48279ace080422d845913ae1914594857507fa0fec1fc83f3044a22040b181771c32368460a8bfd07261c1c30d887f110a22b444787d5104e219c80b810f069e2fec05e82b51c5e10e47b44e2f87f20fcc6068519093a038a6d0c2250aea11346d08e2b8cde122270cc17702c6089413c83fd07f60fe41f981871c3230545fe83930e0e186c43f8885115a223c3ea882710ce405c087834f17f602f415a81510e6230344d2851904a2127402380e49c3308942ba844d090a36861fe83fb07e610e421b90a90c36221c84f887319ba1eb40188082910315d40c782250aea116c13c844d07f60fe41f98881182a0e4c383861b110a223c4138867069636846068519093a121426f819508160c3c3a583b49b4305048534881844a15d422683fd07f60fcc84590a90c36221c43987ad010600c424283f307f60894854861b110a223c4338881115e22f42ba844d07f2102c21b85531a72350439b851907261dfc6bdc49d0dae137a6b3c20108b611644eb864516522cb62ba9092965315d42268b29215a304a594cd67089a2ca48448d5c965308941fe83fb07f20fcc386861b110a221c447887310ce1eb428c8083093a00ac01890751a7d19164eb820108b2115c13c844d0c8a048c4da8da11c32423475c8173165232cc0958e2a965305cc717857f00f63a9c11281730246094c1348f5f025604c45948b2d1af642dc81b830d032d3d7e1fd83f3196e318461f870721413ae6091807b0156029c135801f031e15fc717811902360abc193c503064d3866091807b1c3232d421e8fe30116373c0098127014e05cc7164da1824601ec13c844d1b42423484a840b087238bc0b98e779ede046a717ce2f195604bc61f4e2f825604dc7134da1824601ec70c8da119693866091807b025604c409b8e2d1b9e3e2c5e6c17320c126d62ba817f031d19164eb807b0402116422b8279089a3db45e6908b0c8a3e244da843d211a39dc84a813d1f2238ac1c987091c3202ac0b18f13062e3ae270cc25320ee3ae24dac4571f1209e42268cb3044642fc3988f9107261c2412689a51242061c82e464588ae11645e6908b04f211341fd83f3044a191421e8fe3211a04f484a90b90c3621fc44088ad115e1f54403805320b600e4852816304a626d403283932059374637c8750936b38bc80b8dd08c8b089422b8459179a422c03d8279089a014c82e80a902c605f40b9824d217e1cc470c86451ebe1c1c4da818912413d7e1fd83f31f1a32dc717870d1ebd38661268e19123e27040c38331134142fe2c490929f1f1c3430d49b5844a09e41c98707134a27244da83b50ec60c3c4e24bcd889a0ff41fd83f907e63e3c112908b1f161c34858861b0aae2214443888f10e6219c3d68519093a42b465a8083005600c483a8f528feb2f343fa50bd8e6242ee12689c09cef081c10e8fe51ced42e6383870d1f1942de02990b580760192859c6f50a55399e4eb85791ccd190e03d86429ccf399c4eb508d887a01e484650b187f60fe41f9870d20e542b621e84848c87029c05580230c8542a6383870d1abd429e5fe8317180141fe1578326a0eb0efc21b83d2a0bf093448f4f5fa13e186a4ebc201089e275c2268f5e9ecb05fc2bb90a89ebf116c69484571ebe3c7a4ebc20108b6115c22789d71aa2354c82f817719c23d94091812b024e04bc6058ccb1a9e111c2b58f6989ea41fa7b2c44f08b6115c6a8817719c2058c11283fd07f60fe41f98f691a9e1c3430d887f115a1f547b281109ed3113c22d84571aa211646aa907500f205dc6708163044a0fec1f9844702aa409c380861b10fe22b43ea90171ed141d60bb8ce102c608941fd83f31816427c30d87010e0e355c834c5770ae5417e100845908b6113c4eb8d5508ae35442269069024641d4605807920be353c097813519c241646655075824604ac098813719c2332c8318d4ea0d3080422d844f13ae354c11284591aaa115c6a8844d07f60fe41f990751816417c6a7870d0c362214447882710ce145c2ab906919c206541c890a6a15705340c7506980f204f4280811d1d1a0c546ab83930695417e82f9068a0eb08941fe83fb07f20fcc83a8d4f0e1a186c4428887111e21cc41388670f5a145c0418557005a332c0c7819502760e4467090a79eca0d2a83ac44d07fa0fec1f9856b20be355c383861b110e21cc3d68083005a063c0a88cca93af080422b844f04f2429c85689d702fe05cc70f8bcf025e3dd24ebc44d0402113c8539075215a01ec0538013003e275c22b80ab04a6048c0448207215615c40c750ada14e080422b844f04f20ff41fd83f907e641ac0b1817f02e63df470f8bcf1ec63dd4386861b10fe22b43ea907d022142ae1fd83f31efa3dd470f8ead0e1a4282854c07b014e016c02e87432156154436a840ea14f01ec1008457089e11341fe83f91ec641ac0b1817f02e6328c70f812b00a602a4129906f1d59202641688089ec708947b15073a0e6186a84dd05b1a51226644c868aa0fb0c5c7564f1387fa0fe47895055877e110c02283d2a05b07641484fd7804207127b7c01f014d) (ReplayFast.packedGroup 6 0x452086c0750219044e03a8112822301d408843e187720f82087c075021d0aee15282ba857f0a9415f40a380e6028a1efc3b907bd020e0388082907304ec5e646f5855e1bd223cc4791071212e23988be88f3113c23c483388da40f240fc833103d1f4e41987d2905b229c425479b905a1e6a415c82d10551ffe41687fe8fe320b43f847df905a1f7a3e3c82d0f8d211e45788468f2322bc3c847e9915e1fa2279c87509e5217643a885c8f7721d43dd47b9912a1ee242fc8b31131216e45988b08fc322cc3f04803916a200a3f1c8b50fc520a643988288f2722843c94491915a124240ac8ad10291e3e456878e909f22b4436468b913e1a2a426c89d0d15212e44d868a89e7217c279449190b61242202c84d080921264258404908f21242024817909e101240ac84708090b7e40b82de9027205416f479590260b7a008c79500211e463c880108f371e6c00847978f2e00423c9c79300211e3e3c780109ebf04f4045840b02353c4e01f83d49d730efc817475580f240c22aac3bf0aa91cd603e8734823b01f408e411980fa046208fc07d023d048603e812087db0f041f643e587820f92052c07b014902b603d80ac8e9b1b443a6474f8da21d5224dc6d10e9d046e03e811a87870f0c24d408f80f2023a048c0790121022603c808887a70efc1e947538da21d4a066c2b301990b3e15682ce8ba71b4c2e943eb87820faa1f3c3c107cd16461e2859087b30efc1ec43d7877e0f5a1eac3bf07a9068615881a0814f01ec053448b80f6122a046c0790119022e03c808a899f1b5426740a988ea02a2753c3bf207139de234905c8b830efc2e0488f8c7e15144468871911e21c2733c071024a02fc80e80829c5f0164715c03b00cd35ee17c82c501bd2cb6236841e83eb13e459641e3a16e07d40f190371af606325e6c07b1799386620384130a4d378e13082f8912321cc44845b18b4616c43544dbf8e7218fa6bdd03700f60e8414a82f900b60292257c03f087e0efc25783d29acf01bc7604d61875e333a69dc5f11d1d333e02a8cce84cb0e84132829e999f015c17c4bcf803e01925d5c7fd18f52ca67ee86188ffb01e422387fc864f086c7474283887e01e47f3406f83f201b6036801300dd080638685168157080422680ab05062e947888f2108ae116432f8f1f1e463d9479242838402113c3308f16815708047b68b2901560c9c22b8f7d0cbe3e02055c2011eda2ca47b1844d01562eac22b906b02c605cc7088bcf21323a8418b8d3b05063c4a5e7c2011eda2ca40558bab08ae41ac0b98e11089a058c7b18c95025642941298d3b1d412eae7b1827920d6058c0b98e1f17562f3c7ba812f199e0a0c7568d3b87fa0fe48374bab9c3e3d8c651812b051e333a0e5c1f105f1070e0e58019038502ae7b68201165220e4327844d0e022eac2c080a91a76115c5e38bc9015534ee054864f17b22f6c055c0ab02fa05e484240a980f6017413480a8815701ec05580a704d209ac02d9084999f387c83e8f12975b0c2406f4baba106115c7ba870d1ef92cb627b86a8907320e422b84591efd2ca622784510cc23daa516c4ff0d6d26d60fd82f8910f1e643ee481985be20cc40c46b78f121adc3c548678dc2137a3ebc8af0fad19162f585e90b1a174a321c03d03e6072a193c3271eba198c7b843278cbe19847b04201889a080422b845b13ae19141938d2d0c8628b460246438402116c32283271cce34ac69784571a5a116469889d707fa0fec1fc83f3044e15d45968d330e0a186c4428887111e21cc43387ad0c861464041849d005600c483a8d248c87048c0968cdb0b1305dc0c743278c8a275c100845908ae09e4226807b0b12048c4da8baf1e62423463f86431e4e04b40998e011b4e05cc06180ab0236046413583268c87048c22684390afe42542448b291b4e0494700817309f6190a594c44d0afe09e482e817d032e378c85b49b58b12048c4da89d6917f01ec28081831ced162632289d70402116422b844d07f60fe41f98f6d1e5e3cc42c4843d165222fc79390951e661c146df48bf8b1215e445f4b29840e08847f28e52917f115c22c8f31089a10f4715458988ae3cbc1fd83f907e631fc11388bf1e4e2ca42ab85891e661c148394b2988ae116484b8f30917f115c22c8f31089a10e42bf8e2a8f4f22bc3d3488197562eb417c47d58786107a3bfc227041a3a4a322c9d70402116c22b82790c8a1dfc6b087d5024642340918adf181e3fac0958131087215fc6728ccf00fa13ec0618735023e0e1c85947d5844a115c22d844d07f60fe41f987d51ab242c438685570c36221444788670a32127444090ad181d22061f983fb0c36221c43987ad07fa020c015803120ea34ea3fec1550ff91f562bf843908ae116c22c8d63089a38aa3bfc9d704f21dfc091908d0fa9209e413812f026a32fa413cccd024e338a3eac77f024619144eb820108b6113484487d5026e04bc09a8bfd215e2fea3eac123181a04ac098904d19c6333403e90588f5f219c447883a8eff275c851820108b6275c322857504f211346b38827182235a411183930efe05dc6738881090a058c60883fd07f20fcc21c84370e62356c69e803101061eb43d787a510e620b4456882910d61f541a78519202e043c15a849d19a202f407180e5030e011c12889a491031134440477f8c8a))) (q (q (ReplayFast.packedGroup 6 0x10d40b5861d0b2607e42e485e4849f22bc78e8f21086a2e945d485a51ace0c9c40f90611b46093c69481731bfa04b4041802f0152394481b81ef216d093e7908435115e3c74193881f20c2368c2d280010c9e01fc5d28ba91fa2048c0968dfd02ea05c406188b3007607940328057199e35ec1d7824f0541207e2d281630f4a23046948173103e37f22d2cd671ee222d4694419f833e16927e8c083015e00bc80f8ec09f5f161c26e4fa782763faa6b3cf2100023c8c32a8d669a7707e414f44e584ba3f32000c8af1e3a3c8421a80011a520c9c27283f907f6113469d817f02e63c7c6fe8457025a3c4402f8fa7010600ac0334fa782e637f40b187ad0f4a1e647cd810f00163f3c1298fae9a77139422680011fa1139679080011a520c9c4578f1d086a2e945d484e502c605cc6fe812d103e1e94041802b005e3944029806503ce07bc81b481f915e3c740968f21086a01c469d84e689cb000469488af1e3a3c8421a84e51d82089c40f90611b46230e0298e2a903f3c844578f1d000234a440f8f711e4522fe4618f24903f1e94694843500e217bc82e847308de3c7c78884e3117d139621a8071179a3c8c19384e520c2368c40f8083024604b46fe80c31fd6046420986fd20f2098c83f481f805600bc728858b80a63e9a272c5ef17462e9c3d68fe9206622443cc861b0c321c0c385903904a618fc31e8e8f0b163f34101800f06ea2144272868b09d2207c18f5039814a41e402f84731e223c7c1dc84e310a100064578f1d1e4200041fd846108b6117c7918f111e3e22cc193843502d6186c4448fe920c238bc6d1416b8e0a236c2bb8f24800322cc790832702d623044578f1d174a2ea481c843520c2368c01d816300e22e945d48083000200140178e5103d6019400f80f500ae41ac6fe8175027635ea835c4e9021e1f6c69d8404918322bc79087a5118222ca816c4e90221230678e8ba5175240e421a80711a7623020b5cf21115e05ac4598435064e3c748308da300762e945d4902d024606341d083af199e019a816c435205922e640f88b8a0c304cc016808282d705ac4594f6982763da280bc50111290e6e25083d082d705ac4578f1d1e4210d403883271a760e6a46dc7010e0a3c941d986750e861e22465c557202e145a358c5bd0bc10e6e13c87ad20663fa45d18ba70c32186c35887050e063c941d98675118621441de83bb1196236c345837110620e6a461c4e109c6225478f416b915e3c747908f2302d6230c4595059a046211c286c50d0c35230e5d28ba9118640e60968dfd02ea05c4817c1e500d935ee0238d7a9187230c21a902e9f23224431e48c182c6139c4608dfc9187058c2f7843500e21e940578ec1118237f409684e691832e945d4817702ea05c478f81e509c620541db83b91e0e3c4401f88a780b201a2273cf9b09d240e4087416b91663c8479188af1e3a2e945d484e7114e05ac460812d026637f46d180c30076063407080df07420ebc3628f9103d60b32460c435174a2ea41938083005600bc72881eb031a0e847c8416b84f217bc21a807117462e9c3d687a520661e6419386190c361ac438287031e4a0ecc2bb8f1f09c6205400783bd07761a2c418816b025a04cc6fe8da30186046418a82051d1d05ae46088c302d60e6a826c49d0a2940ee7cd84e9022640e60068814a06b13a4818c0bf0225229e79084350246229c817c327205b020c017901f9ca240760f5806c914f3c8479185ef115e3c7421a87ad2066229c30d90178e0a161c7924ffd807a3e9a273c18f1e46139c7888f21086a048c7fe8059064e020c015802f1f4e39427fecf231e4217bc4578f1d086a1eb481988a70c361c1479283b30329139e79088af1e3a139c0c74feb8186046a273c435174a2ea409184e7064e020c015802f1ca207ac0ca8d6180ca142e1d08d6089cf048c02783b904f217bc21a807117462e9c3d687a520662244420881509d2139c27284e31bfa3c7c09d8da31fd616fc193889d0c361ac4382850b0d163c9441883b30d0a28a44b6837107353fae31d83e30e6e12fc2a84fe7887e012425d83d89fcb099c7e74fd1a0ba34a27e4c4ed11353ebe7e68e8e9f2306347c6cd6100c93e2623683e69ee311d482e45a58b4a170c2c84bcd84ce11d483c41a5834a1e3a457cf21086a2e945d488a7116a34a45e681731bfa22bc6d190b703ce40dc1868ff8979b15f45e64f6f823a37f27b6c53b10292f365e6818e9ed711bc02f80ac9ed3030c0704f658be209541014f639f9a001c0514e8d88de017c0534e6783da0a825e6c1511b4605046fe802d02463c8421a88a701061e947cd806f1d822f34226901702c641740578d28979b048c790843502a2368c01688a701061e940a08dfd00e222d469488af20ba11cc23a846f1e3e3c8c78884ed0bde22fe1dc8814916b01bc459c0af1d8122c621f8f12915f058c0bf889b09da3c7a456c44d20f2029c133805f1e46116478848a7864e3c82450c42f1f91227e0298066913b01c481a489b805a399a44cc03b207522562388e8c8e9711c43a5487580ea407a439c2091ff9131e23584c690db01e47e841ff80ee07fa102c07704090f361db83cc840701dc10146d980ee3eba1e8c3b707a10f2e1db83ca879f0edc1e746c78d8e1b6236dc6c70db51cf6364873c87c70ee41f1411580ea) (ReplayFast.packedGroup 6 0x2496218883d106a40cc40a861d09c605ac78f46ed8dda3a3a45bc83509d22052376cf210be201dc04f83b7064e10c40008c7b00723f8c0458da3027a00d46fe84e9102a20d41cd859b0dd9027e790832708620c640008c7b174a2ea47838443008a027c6948475179a02a474680a71d82022c7ea8f1100b6048c09e820707723a3c6fe80770be213a440a887f10c22034465907b1e49027e0008c7b1e0e027c091831a813f000463d8f07013e0c6a2a8c4711f65133627084e3083e11c478f409f800231ec022809f009a019a04fc09f1d1d066602c8028813f027c760800118f63f541038327027a37f4274814d00e601142218f2108620c642f882550c261ecc42180a302d23c7c2388199001e0ee47e68f111f96172443f8ba107a9066679085f1000231ec7ea8207064e37f42748045088610c418c807910a220543ff887f10c23f344658199101a3c943a18551099a22be20c8894899b12fc23883bf083e13f44578f1100b213340668028915f0f8c2de83d50c8e164c3278618901b10c4382865f0c35027e0008c7b1faa081c09e8dfd029a368c05f832709d201cc02284431e4210c44368e511d1e00cc2f8819b101a0ef442887df0ffe043c04f8fcc901b000463d804507721f46788870b80b2019a33ac675112a0ecc2bb87431459184e3fb80730be20954423800f1f990ef62f8819b0f36214218ccf211e46184c32886551e4a3b041d98319024622da18ccf231e42184c32a8ec10ca23c941d988b71e463c8430986551d82194479283b3063234a40008c7b1d1a3c441dc850d1e3a10c42f7813d1bfa01d4274881510c20ef2309c80d000231ec18c8d290c26048c18d8f070a1a3c7445782070fa23a3478883b91e4210c479185ef1249184e4068f211e4617bc2868f1d063234a40008c7b1d1a3c441dc86130e160c6c78387d10862249640a887f0c32166c72880430116101c82d480d80ee3a3a3e8c4e909c637f44258f1e8e17184c18c8d29000231ec7468f1107723c842868f1d08623c8c2f7813d029a37f46d1807509d202fc42888150f8e1f7c43f810f0c36186438589251e0e00d4250859b01b2036c07682fd05761f4440649258bde10c46948e8d1e220ee440a887f12271864486c5930b8122e642887ff0f363f3402682530149184e2868f1d000231ec18c8d291e423c8c2f782071faa3c1c309808f0112101c00980a68c27000463d813d029a37f46d18075006a184a286c00117550c667908f230bde000463d8073064e10c418c86510caa3c9476083b31fa2143409188af0636064c11a8f070aee3a3c72883b71e3e09740cd84e30d0b1a147e6450d9e42195476086511e4a0ecc28688b78b0e064a307c8610a29143679086551d82194479283b3064e10c403985ef000231ec09e814d1bfa368c274850d1e0e0edc01a84a1102a20d4430839b0c1e1462286c00118f604f46fe832709d23c842f78fd10862110c022886d1ca23a3c12e819b1f9a1fec7e183bd9196065218ec49d07a50c667908f23064e01cc2f7800118f60c6476083bd063a048c18d8f07076e00e4045840b116e37f408e83150a1a3d94747450d88623f2c3cc887f0a1a205a45bc3b7024610c45d28ba909d2205443f861b0c320634382859b1e4a39440f9882d87620e8c39ecccf00c90dd62189058863b0c741de8f2306323c8419384310bde000463d831b1e0e0dd46fe80391ebe007c0618da3006a1cf4728859b0f0b18647ee839a8e7b00e47d0437586363c1c1db8f231d82096c2188073012617bc2748847102a222c43f863f0c36186439b87050b3600e47928e5103e6022c203840b04e2244c4868927051605a44928f1f0f0a154a18ecf211e460c9c18c8ec1077a000463d813d1bfa05346d184e904b610c403985ef06ea3c1c1db8851063a1ffc36c819b0ddb01b40f98e5086eb000463d8f2306323f544168248863b02fc274843100e617bc4238851102a222c3ef887f0c7e40d443a861b0dda0dd4382831d11721cf2416c00120ca31ea1decf23064e3c842f78fd086333c8419384310bde000463d8fd10632048c457831b07790c6679085ef064e000463d8fd1086200e418c831b01120ef678382351d1e394412e819b0b363f3484e86188633000463d8f21086201cc2f7813d029a37f46d184e906323c1c1db881510fe0ef218cc4e9086201cc2f7844310da3944747803304ba066c18c8fcd00121a163ff8850877b000463d8f210862186c30c87050b363c9472883b30d0a08d4733431b888601140454319817e10c403985ef17462e9c221804510da3944747825d03363f343fc87fb1f961fdc3c987db10fe222c1de83bb206a21d430d863f06320c6c382870b0e7a20b445b4fd180e6000463d82071faa3c1c45780390112053430980351b4522be091808f0112102c00b80410236368c0948dfc8c270edc7908431000231ec09e814d1bfa368c27484a1102a20d4430839b0c2614622d2cfd51e0e0edc42884e109d237f409e811b002e0222193c00118f61ff478e424f80863942000cf21115e3c74000824f0b4a230479183271acf34a40bf8f1f08ae3c4440fc05f10650c9e4608f23064e0fec21a845b08be3c4478f81771bfa04b47e8881f1165230622e84611e3e05fc69445c98c9e197c7928743112a172420c8646903f1eb481983270c9e)) (q (ReplayFast.packedGroup 6 0x368c405c1fb216d1b8e1dc8053014217d422c88510dc6094c7e6819b1ca21e1601e80668dc7014c7e780a508e605cc78f84ed1bf919d601f854d0b93227c69445b983ca01922c5c71b0d5115ce01f870a8a9b22d463d451189420f32132c23704c9133637085870f190fde33284cd07ee18aa287c78d0f161bbc3a7450d87121bec3a744e78b56202a25ac407082a18ba1fec87d10250fe6053805b05f10fde38085188143000410380a1089200e404643f38f86036a1eec7db0809093e2c9862e815717ec332862e814331ec0508d290156093c01e858a815702ac63d419d895212d435440a198f606740508001040e2e945d48e5104ca22ca18cc4e90225099601e866b03d609947c682a0833b31ec0ce80aa84ef138c28a41c5908220d20cec093040e0004747820d1d8207ac01e867d0b5e0a6c15081c50742067413b42938cfa16bc317424f9d82083474741f1838a0084032416b807e039e25b83d281573944050c2131d1d027635e872e800b110402585b907a90006002844d000234a405588c11e4605fc78f84571e22017c81e409b86322eaa000c00508be3c7c22d8f1108c23c8c0008c7b03e2143478e83fb1e423a3c127809b1d8209540508e510492066c0478fcd213a0272050c00118f6001422d8f1100860f7204ec80d1e4a1d0c823409b9e42000463d81f1049e001422f8f1f013605dc6fe84611e460c6c783850d1e3a0ff41fd83f707e605ac04e8e51006e166c0cd82930c3a028443f88830f1e12347ed80bd017e06b41e88da3056a127402080e6813b010c11a808881373a3c002845f1e3e116c78884611e46000463d81f106363c1c2868f1d07f60fcc790824f0136368c7f08041081622547928705013a0a4c72883dd80b23e82149c59b0336187484e8fcc81373c840008c7b03e2093c002845f1e3e116c78884611e460c6c783850d1e3a11341fd83f907e6128404d8ec104aa1724193859b1ca2010c045840b112a3c94382880d10fe22147e58fc30406146418a81291edd026e2868f1d03e2001422f8f1f08c23c8c790816b0cea1cc404d895f013a25942b88293032502ae0558004864f00d43c241f1800231ec0a68da30246143478e800507f20fcc79081f102c623040c4818709ce3c8c7cd886107ba3c1c6b3845b064e3c421eec4a10a321c0438290431e490c9e022870a83e300140f88d29015722b474680ab1d8107c60008c7b029a368c091850d1e3a00141fc83f31e42118422f8f231e3e07c478384a1064e139c7cd88611196146438087050ae63c920f8c00508be3c7c2308f23000231ec091850d1e3a0fec1fc83f31e423f54103832709ce1f747cd903310c207c4465824911b6243430e4327813600120f8cf21000a117c78f845b1e221184791844d000231ec11a8ec10b92081c1fd83f31225027e3a1854c800b3a3c5d38f1d1e42000463d80051a520c9c18d8f07085a0edc04f817f1e3e05cc6fe84ed00ea058c2f8824f080a214442487db0fe23f6c5d58da3008207c45d18e5083e30c9c0008c7b000a34a404f816302e637f40bf8f1f09da2e9c78e807506363c1c1db8f21085a17c420287db1756368c02080891fc2101c40b903310923f6c423888b10a21ffc438824f02f205f45d28ba9046a3b044068f251af6043c0f8805d01523f3c791825303ae195436c863d0c3614442878003079a150c1ee83e91e2107c60bc9037081e0b1437181f1062535ee5d28ba9017a002c6bd86d901523c8a433c58710cd2eae05f8129021d2e9e790800118f60014694832706363c1c04f817f1e3e05cc6fe84ed02c6111c82b8f67011e00ac0218da3040e3944747859b017e10b41db80750be2066c202885110921f6c3f88fdb021e06b406b83d0864f027c0028d2902fe3c7c0b98dfd09da000463d81631e4205542738f1d086237f403a87db0fba1e6474785f1080a0edc00783b91e0e3c447ea805f08de081c7e782531f990a7e17c80f581e203d401440059d1e000463d809f02c60c9c14f8f21086201cc2f880051e0e0edc42887df09ce21247ed87ff0fe2211c3d9824f007202245d18e51046a3b0412a8f62974710c401b859b03360e6c1e881ad1b46127415a80e8849f081c10a824f0111139e091813d029a37f46d180bf021d0a7e27484e31bfa05dc78f4005800231ec02284431e4217c4193843100e6027c0b18fe306363f546d18123027a061c1038dfd09d202fc273810f10fe1f9c3ed8405001e001400486ed04a60954760886d1ca2243430c81ab0c9e076414f492582ea047c37a90288ddb028c7cb8fcc813f000463d86ed080e426c04f8e8e917f161c0c7460d8d8212f2305c4310e0a197c30f4609894200d421887d91f363f6c430839b0c1214622d2c4a1006a10c4306860b0a321ebc1cd431997a20e6a04fc0730dda102c04f83b71e420c9c21883190be23f442d289251d82095445f8f651f9a0c54003811d1bfa13a442388150f6621fc051880d031e05a479285771e3d22fe2188fcb0f3221fc40b880d117d24960008c7b0072022404f83b71e420c9c2188319046a394401b859b124a0e6c1e88da3174312740708a2d803e019a2d2c00118f63c842f880730dda102c04f83b7064e10c418c8123027a05340438dfd1b46169427480bf09421f7c40a887510c23c7c28c88950e0a3c92493c19b1f99) (ReplayFast.packedGroup 6 0x265c19d891692330d1419b833512410d1615782ad133e26241a28918a267085c11186171d0d44c615782ad2265445689891149ff7445c6384999931626cc23e89a8931711ec23f89ac8c3f187c4d28997065a267a30fc61f13320cdc4c5461f86620cfc4c4461784363fea1fac61707ea187a89cd13914e602cc54a5139815e02d456c51378cda17aa89ac1570e4a14a2899c157075a1c941b5512ba25244aa898c227222d44be0598bfe8ccf199c858512d8fde069a895cb7b158602c45425129a25202bc05a8ad4a2532a4c0598a6ea24f32240598c06a24b1eb404151238b4207d2079c0f3005144865fd80b31849447e88e8c71182202cc652511da23a3bac0588d1ea23b02d488dc0af1aa54466117822d1c75445e88b8ec70452391a88bc223043e395288acc491902087462a511383ea1c7425885288f4312c40fa468b8f421a2a888c04f08b6028a887c0af1a6d44360598ec4a21700d48614c49844e08841128c48a213106420586670c551b1e35786c6a20f1b8426e51058832104c881c6d30da2191a880c04701bd43fe21a842f177d43f62f78453102943ee09684e9021d43e602c90dea1ef215441b8494a1eb13a428b4fd189c61144423452f80ee3f42294c529081614ba879c43d011543c601c8f649f2700e47c950ef88d21212876c46509093e5621a8f9501050a761d5829ca1d7050439a50e9809e0f7a873c58505b9439601f889ea1c740d406d83370a3143863868518975713a45d550df8072019a86ec7af0a3120ae415886aa1b710f47f150d988923f8a86bc58721ab0eb40cb50d38fbe21aa868c1810329433e3d28082a19b16140c750cb879a1ebc28a50c9a192065a2dcc17502e240ac66785b8a19300ec1d083ab075e22b466780c10b71431e21e8ba8a18b05cc73b4fe188923f82492c9250235430e21183cca14b17c41024f6588923d9231ac475214918b6316840d0c6943060808563217f1f4c43b50b98a020472379c0ed02011bc637886f3083d09ae135817d20f142ce12b82028fc70164419443f877e10fc20f46e380be1b8a365c4371e2505be058810102de1f8c3e4454188a212043658540a16317ec31850af8dde1d42241c67b0876120a6fdc4e31bf542b627a8471083d42a62ac8480a14f1ce452b50a3871e1d3a850c55f0cae1202837c57b20dd162609e8588a13f205443f861a90db010c436509b883218ba84cc14109f6149a84ac4a7096222ca849c155174d027e238809ea11b1014845cfc30a253fae09d81771fd542160b9818e8bc71b3c2f1508380e2084c0cd80830f261ea283ec19b0f2141de1d982a0a0e7205442943bd817e13a41de47f18fe22222837c7210a4906ae0cd81aaa0d7173417c4fc1885a3f020dfc6c3037d3e467c88816a0b30f740895057844217bc8218f069f2f01d42f888510fbe1ffc7cb5047888605aa822cfb70355203622c880c9f2f3e5c0875043a066205a81ec0370b360f4281cc5f11029407e26583e69fcb01040a1808a837f06fc1664fd18be2211a7d9c7430c8d3eae0a1831a9f4f09540ff4fa180b2131a0a4c03902913e5e0058fcc8293052404546c785fe1b1a7c6c2f504dd1fd63fa83ce9edf14ac29386bd0de21aa2263c3c1098d1bee37d83890935125601a84949ecb08f40464f6384ba1bb2791c5a70b6a1aa2790cfc308093c7e2d981c69e3b1f6c0084f11808a110c4364f078b36399a450cfcb11413b062b285249d1f07640d34e678bde3eaa4dac1e71369183e7cd860e9ca3117440a4de3814e378c7e747c78f8e21aa6fec38f0c99378e1c58de29b47030c08f4d7b89ea149242ec3d307aa168c0ce44f189da043a277c5f51f99129627784f1094a21744264d67809211040734d298042071a596c3c11659154603182f88a9b030c01d84b301c10f0e26083c2814317ec03e855080030004050854d08922ea263dc55b0a252ea601c808a965b17ec5964ba7889208f40474ba58f861eaa4afc7c10fb115360508ba5175201bc2a68d2900a601b40fd81e712bd06960d280da974705a444d4965888216b62d68f128d8b037c36280e092bf40dc052818d031e0dfc2c383b488e705fc239905c922711d4054903720b924362ab818e91b712cc07148cb8afa063a460c5810a5522d623a8fe4916717fc2fe86a8915b037c07088958d8a0b3243ec0bf024a21d2417c21309cb17d40cd84e4902707d435485ff083d20362fa88468fab0efc220841e8fa3127441740e9897e0f7a071c0e9002e038a056c17301591e6e222862b0e4e1c5c0fa87d50d511bd60b98fa68ceb11142d585a103ea14ac2938717201d17261c286f48a23012482240a18cea00e43e88675007202842e44495885614421fbc47520b502861dc867500023f7c728844900720234747819b047a3b040a68da3006604f46fe80bf02aa3c7403a80790142048c5d28ba9009e09543cd8793107e21ac3ec87f910ea1b647e68f1f1e460fd42f68471092a3c1c250839b0b26019c01183f6892b0efc1ea83d3083e169c2da849509fe1aa2371c46f1f9d19d663d80a10a9a34a402986751d1a058c0bf81731e3e37f427685731e0e10bc44d8e2b1b4519d6747854d1a5231ec03880a102462e945d48f110cea3c1c018842f01061eb47f487990dc63c8c23a80a920ba40dc0b1817f02e63c7c6fe84ed1136)))) (q (q (q (ReplayFast.packedGroup 6 0x17b412982a7054a19f4315870106920e4469d4f339e4a2e3c11c8aa7005e0d345f7820705520a9479987ad0fde06b42c9859b11622f02799cf25171e08e45538435005e068c2dc8bb7069a2fbc1038a6b0546020c058812302622f84588857f219116e67928b8f04722a9c10382a705520a9411d823316ca2fc45a590a5005e1fe424681ad0162164c2cd8be10d962f021a6cf25171e08e45538a6b05463ccc5a5834d024604dc099812d176e2c4459883ab0076030c2dc818c9e67081c15382a9046608dc5b28bb717e242948108f32869b3c945c78239154e10cc10382ab054e0aa401780830f5a1e645b2820503fe100404b90828473081c15382a9054a43c411c823517e22edc5a58b65214a3cdc3fc87fb091a421c0d68033006e2c445e08f6706362fbc091834c9e6f164c2cd85c117813cce15382a5026e0d36386834c9e5b0aa4152802f034d3c961038b651e4a1fec3ed82a7016602bc5f08aa7218e436c09e87fd02462c44598903517dd3c9615382a91f4d3c1e1108f069d8313d47604f0f89f6052c2964ecba04a120208cc13f064205d408c4e5980ce01548174e0582ee140409f811a9b5b09140464d3382b22ea2642c43920951a0621d868084ef0e2c13740e780de3b2c8d68f251c0a321403681f31cb234cc6d680e71e5a10e42bc90ef04ed34ce7028c8500de3b2c01d806700a609de0578d3281cf3814642806f1d96087c0738f0f085e46b47929061026612843d487ab1fb63f0c81e8f37087619ec8a382dd1e66155c13b40e780de3b2c8d68f251c0a321401f84370d9625942578fb101ce164c79b8f2d1e7236b432a85ef026622728d6ce05190a02d48d651af803e0382702d1af1c0a3c928d7c039235e227c69951af816646b60378ecaa357015447f84dca3530fbc7df51a78236469620980a6a34712343fc451d8a3a107a8d0c05f098d19de33b8f9ca33f0ee4271845710293fae2808feaa33b118c24346818d02121a822d045079d466e24e91448123010404846878d0e0b728ccc03f00cd3c6e2718e509c0b00e403380591e3600e4863889f1a6610f47d88f390246436c09e8dad1c0a02fc8cd857500de46628cdcfb11e72121416e84650d0e46667998ecb232f096c7ab5195817e3d5a8c9c3590b91416603a83170bea41628c8c0c30231433609d81712199463e264854ea31b04940948caca3170d54194518981ee06128c3c5391ac912262c28488a30b02c46895183860e45f635f82cc871b0e343a942df85be1e7c37943bd80660ef2101cfcb1f36080c0ff84030016044a8b3c7eb035943b6392852aa00f0c2c35c82cc9f33421c3d54f55a00e03f27a8c7290c613cfe10d8e9b886a020a424cfdb109138360b9813d1ebe022c00f8407014d36de3a281810aa519ce0378ed50ce6323c0578d3d00a638347158db69c1b45f40378ed50ce6323c0578d3d218a38342398f5109da11a402980a702c642247a684331136083474d46738ce63d548be806f1daa431c21e81232306436c09e8db71c1a02fc86f805300b234f479f825b1eae43b47a84f5782d221d47cc911092d313a418b9161110e42ca339d17d00de3b5433984671eae459c69e80af191e1ff4863843d1e9a054c09e8f0b0e6238341c98709230a15d40c4818b1ea205a44b45185890a45f28b3d17d08ce01bc76a8053014e058c74d9181191e08348c184731ea245f48628e0d09da014c87780670842459a8c1c58522f9460602990de8f030e4c3848780a2ff00e48ad517d9e8a01bc76a917ba2f602cc69e517b80de3b5402980b521be323a8bcc19b0db145de0b9813f023241e4190826e878b1aa484783c521590d2e1c9834aa16717d4859517588de017c74683e702c612fc2a15173887a451a8b8c1fb00d93f462128fd0a07701d418b85f5207545be1148082a0e741cc2404fd780263f5a8b6c63d11271ffc449516b88c641228b4c5570329122e029848aa2cf00ec44d8db686971c241a5504f8756413a1ffc175031900361ff800d0802458418b87dd22cb1e64102516382a608e40445161862e04bc0894149888e05228afc0c702e2046a8aec3090595456e0a980888c7717d431d45b78b6e16a4354488f814e3f3c0b18253111d456622984511ea5426e205909aa2af1c342f78f94a2ab114c2118495204a428240cc2a706e620628a9c67b22a310ec243514f88761ca42bf81570c6614ac2db85a903e945362c28194848716bc224824301553f0603a85f104320c5c20288170fb61e64089800b21490db601b8fc1107a1e64819859b085a066c10a85f11f76429430e82b5062a1c041b6514b889209140475149887a21b28a3c56d21d94516217906f80620f32825c46320953ebe2b3848492670f343d785128b07160c16e49178b0a1212481c1731d190e96205848485af0e940f482a0820713d4222906e81ff0bf407f40fd82060b5c07e45518dc23eba030c0610aa123fe2318465099d060e0c181208c771ce431d48e991561b6a1ecc2b9043a245a06bc04507b1034e49980d701a603444f940d791d223fc06b8902a287017c23783e69a53004c6945141897e43a622d90e8a27f40dc73b493391d224ac06a8932a27b02fc43a415d82ba038a89dc6610cba3b2a80dc42d084632924cfc42f08522eea48cc0bf005a0d16089901b01050cee15683451232) (ReplayFast.packedGroup 6 0xd1a1a2c2ab054e10bc0188001044611cc5eb863d163e04ac27683448c7b0aac152842f006220e4581863d0262036c5d280828a7f05040b98735003e029a244c11500de2da442582ab054e10bc0188473170614fc58a812b09da1224089453f88e62e0c5b48105028213ec0b987352036457c08e8e8d20ba032c0988475099e14345aa890b123614fc491484b822a212c05a8fad17a507be0f7806497a70a9c152842f00622f4c00081370446020c3d687a50f5220a47cd87c106960d1c5f88b6517ce0e4458f8b030b0e05cc09d819090970454037842f00622da45bf813711722de4862884a91732da409b842f00623584425cb1517e212263ed87ab16aa020a08ac84b2076212c394844502ae045482e8413205104564258729088a055c8138489016a2f5c81a8b1f09da014c15582a7085e00c40b181150fb61eac45c8125207b38ac58144899096122481dc46921111226037884b0e5211140ab902717060aac153842f006201c45bc8053206a2c54276903b02260494244503b88a20edc3ec87db0fae3f6c202886f0bda18cc2c983cf07de11ec8ba8b72a06b055c3948445205f13ec814484b80de017405a884b1f5a2f127fac2a7055210bc0188ff4978b10bc0188bd3163e2fc409687db0f5622e6041820d16b5212e037805d016a04fc0b9884b218a19a674682ab055210bc01883b700e22f4c5eb8b5b178a138c82e820d08ae11d445c85f517c1017615582a900620edc0388b7f00ba2c545f887d90f821e4c5b2804d091338ac57c405d82e635845bc84690876029c00f805d22ee19a42444d6182e63a345b9810507de358482e841320353fd61068ff503fd40ae20c852aa043102c20c8632a0372c5437a8af896ab406c111820d16a9406e5b48217169d0b3636182cc87f340dc1fc50178daa03dc17c45e38da6178a7fec4450e52055c8134dbf88ba36fa7fac79922493eb623491529f4f00dc8224f5b825e40ea7a8c22f22ad3cfe0179082813700d404d4613841e184a193c431064d25a610589688c77117431d4f398c9e26625d1c4ed1745246609289189e6f109c87e480d80ee2032799c4532141182620186088b4b100c2d24db789d24582007c5771b6d0036007800c9e4b1ab436d4f0f865644ca783c2272231185e11386169b5b00ec8154293846e0a4a248c42d1e0d0eee1dd8490873700d41cd4d3b889236b25f7c42f20352ede2c09134971f10b481e426b88ea09aa1e1c4fd07852e262199060966b05dc80b4b29825240d2585c42d16520f3a1afc35f2305035e22180d6833f18040cf4af38afe14ac209848494d710543184a69911618fa3f5c2a705521f462fa82048c2311147a841ad87560a8204bc09700de02c40578b790cf606b204bc06f012e18423e2c7ad0bea45922a6c1470a991ef605880008d0313ec0a0852a8c7b050427d87d08c2302bc5bf45b986fe09d211cc7291e1d06b62bf82dc812f02bc2dc809710761f0c5b2823915f20edc018807305560aa441a878f009e2c04026883d0fde02c40408b0308c62bcc34081ad0b362c2a11cc09710761f0c5b285b9076e00c403982ab055220d43c780af016208e458145b9812e20d41db803100e60aac154878f009a38aa04bcb8f015e2edc04b85b90346030c01d82a302764334037806d0d8a037c53481fb136a046416645b980de2cd42a1c1f300d9025e05780970266150a04bc0af012e150e0378af884732be4018842f009a013c580846315e61a04585822d0b36020c3f58d3a812f02bc5c78bef04721184018842f00e60e6c2dc8a6b0f8a1ef43e1804d009e025404b8891109e1eac830806f16e6118c8b583e70b7a12fc3088b890876451c2428b830aae138c2a146118bde184431e4bb7815e3ccc79280af171e2fbc11c8461006210bc1db807305560aa409684e9176e1f643ed87c10f2610142dc804f0bde2be45808b0b08c61a02799c0af00e600c41db82ab055238ac02687930fb22fc4792c06f16293c46109868496cb12845b24d61806204cc24a8ff50b712bce57c8ffd15e534ee11681ac987b12745e04bef97de2e3a5f8c12d176d2fbe33790e68a1704ec0ba919106fa06421ffc03b1c5604ec72c850b07fd2e3e0578b8e978300ec7b44bb785560a9c18c4b8f816201bc5bc4aa7987a191a11cc239154e02bc0378b8e96cb0aac152802d0266036a5a5c56b0a4d15562d98554835b0aa4152802f03591d567ad87a884731d545c7823901662f82535c2ab05520edc2dc87c3002108e611c8f928eab08e43aa802b14d62c440a6808894d700cc01a8b4b1e222f023aac755009a00e47d64755847201cc15582a900723f5404680891782111c09183b717de1e3c3de85b9029a2c422dcc2ab054a128406d4401808a1d521a6c14720c508e67928b8f040e29ac15182a7055208e4553834d17de16e45db8401169600f411b81eb16ca2fc485287990f5a02c45f0857f1a762c4401681311e7d34ee0a88d61032d10062dc8bb7069a2fbc7928b8f04722a9c103807305560a9c15482a5005e3ccc5f8844516ca34ec79b81ad0fce3f2c10281ff0802025c3cb4f37805e1eb403982ab0552164c7898bc1076e10bc3cb8083009a04c47158b109a773c945c78f3317e22d941a68bef088a08e4553802f0b722edc10382a705520a943f78799105206b410281ff0b26)) (q (ReplayFast.packedGroup 6 0x2dcc62086950d4a29f455685bb0b3615745204c4183ce26d480b8c2b8d9e13725b9caa1153e40da552cc5316e632d245fcaa500a622fc7158c2a917f11cc6598cad09c6156422884230942125441d8fdb1f86215c28a8481024646343318c41197605cc45f4aa595e615f455282511ac2054485b8ff909660c342948da3a2fa038a6b0cc55190208746158cb985722636036915d13192a962be847319662a8c5528157031e065c0be83ad074e32ec48986630aba32e43448753214d2fc61bf826e97cf10b41e78fdd0c392f86380852897af17bc22c881495f30e0c3a9484d89d214ba1e1c4ab07851c762598af889e713cc42643c58e261c741e24bd389821aa25e8c52509a61e1a1e1c0c507852f362f8820f0c35076e03b81da978b130404f4b7980ea2de20acc04302b12e962c983ca8287050c6d14b8384fe20f25bfc1cb00c92de62748f3696e717bc5aa4b6985e23e325b2c83d20660fd25adc4ed20b12c462cd8b1096ab00dc2cd82211615071e15682b1038d2d3e22784511dbd056611f815887e720ec15c80bf07e52cfe01c8447175202340afc15f04912cc63a18b3082b305640444b318ade1e2a060c03b0182038258fcb0b10e631620a2c145023d0b161629100962b17c410a8926962317bc5854b0389d204bc7e04899913241ac1f44b01870a09ba57cc2c702b92bce01e889e83db11bc0f6427f844240cc2f8827f15b52b9e1128f8e95b7083c7d4427f8f321fbc0d5827f124d2b262f881ab0fe21872560c5ef0caa427a55ec00b01b52ae62768ab494cf08842f88a6683c3088427680750be2066c0f181e0956b0edc82b4ab183ce172c2f441e18fce1a1413f81aa839707840e54a6b818e0482533ca671025212e12b820f1095299e84e892694cb030c0a29100917313ec08e48b58af61e820f1c07503c52286237805f07d2173413b484b85b2427424848138b36088430c42779d1a09dc3714803936a01b23f9c2530dc51e8629587a10a511fae03d8053007a40fa3e2c2ad0562072233fc217045238d2334c42f0062178e09685e30c7b3f1404145e389d204b428b44ef88161064318448980be3a340bc8de283db1b4c36a805f07d907960b9811c838708dc33e85af03da178c0e182ad03c90ffe041901907990d36217803102560c5c3e280828693098c0be80a4853712545e88baa83cb12d40f2826104c60fe40fbc3af03ee0a820f2cfcf20f20a6c02d817d03c90d1624a9019171103ee06080fa85b71b4c1f642d9833613ba16ac44510250aae222862b08321492154c40714d5097e22881e389da20520edc4e30bea394208ac4e909c6387a04bc2b3055e047a02ec42f00620a9415482a7012e0454103805d03b609e40f18ad304be2b2415580830f5a1e644148347050207fc55e42ab959210ec0918137025604c456d8ab5156215fc27d834d018600ec295817501be065c3908da484bf076c02e8115040e025c15482a5085e00c41208abd1572097c0418ff50f5a09f4896425f80ba025c0f18ad30876048c12f8adb0e522bca12fc133025a2ac45818ab483c702d40edc09700ba0454560823715722af411d820705b60b6415382a9085e00c40f180830f5a1fbc3cc81db03fe1fac3f9880304bd078e5648a65054604ac0988ab507fe2ac202ec1e3207601720f1c05d088a0b540f180b50689078e16a805d088a045410382ab085e00c41db81e316f200045ad8237167e18f458f812b01063cfc3d6804d0f3222d43f58be083c70b5402e8445022a081c15582a7055210bc01883b700e2122433481e301061eb43d287991f361e3c10281ff0fd601342018253022602947e7817308ea2cc20f1c207024604c4095834903c613ec0b9867f21d6047400f91930149078e1518aed14ce078a33fc03100e213ec0b98839179a3a345888b010fd60fbc450466980de2da2244c06f169d0d26098812b15f220e458a42d580ba111408a8207054e10bc39482d502ae409c05a8bd700a60d2458f84ed123240f21a4c157205d0b5602e8729022a08ec2228207054e10bc5bc8b4f02ae409c5c1805305aa2c5427688c312322be216ac2a7055200c403884fb02e63a340528b7304a60fbc45081fe80bb3eb402e80b508e62f140b9866880bb01740378b7f11722de202ec115047601720edc2d505b6076c7964115812e0a9c152842f006201bc08a8ac109122b241118349156a04ac04187ad10520d1c1408ff515790d2608a809700de2b04425867f15b615fc21d84891592088c15582a9085e00c41db8071028213ec2958349104220a43c787ad009a020c0988b5486930a9c15287010e420d241c98ae68cff212c0378097022a2b042448ac904460a9c152842f006204dc04187ad0f4a1ea44148f9b0f820d2c1a38bf116ca2b9c55a8ab10cfe04ec147891e909701bc04b8115158202d4569448980de025c08a8ac114ca0a8c15482a5085e00c42448adb088a1ca40ab884b15a615fc2958529083212748a786331572164c10f8fb907a1122604b811505560aa401883b700e2122455a8bf10fb21f043c98b65009a2d567158ab08913045404b806f1582212c569848916062ac45c48ba516c92c0e09f8a650546030c01d81191b5a4334491c9b50e79212e0378097022a02d45604489841a2af208ac1151096111424480b520760d1239ac0831f32) (ReplayFast.packedGroup 6 0x6441af80e28d17050427d81e486eb12ac26743138dce0c4a0f0c1330e0a3e520bfc25f098e10bc1e3805308e605fc23783e71c5e3a34579806d0996058c0be817303c2089c40f869b0be62f8c5828b210b3617bc32a8125113907867be8dc51c4238dc7e4417f88e6014c12f84c7085e00c403883c71d5e1e14715889f00da005c0ec81e703f6078423c837502fa05e40b9817f0d3617cc5f18ab916410dd6113847300a610bc0188071076e417405282531eba17bc1ba80830f5a1e94819881509221a2c2718ff5115239a21bac6550bde0edc091818f031a15f41c88291100e408c1ba84911cd13d76209842f006239bc6e3859b1eba020c3d687a90fde3f6c0d783d1073612747bc857d057238640ab80009ebb048c092811b1c45078603681fb03ce014c7158785078e0edc23a826b20ba3f3c0bc817302fe094c2f9859b0d362f1c5ae8b2108ae0784533469b83f6079c34d4eaf88e6014c12f84c7085e01c41db8bdd17be3d747be84570f0a227c0368e6d002e079c0fd821f206e244c82e80a508263e0c757826f14820e1427681211c413fd67378ff51bb53fee15680e4921b15bc26491068d173dfc2488e6a8be72d045a189b485771a2c15d44eb8be613ac40a425fa04e131c217805304be11bc0f68fa107ce132c7158af320ba01b40b1817d02e624345c589b484bf3fec029902704be0fbc2638ee11dc62ddc5ba86530bde38ac5798d931c7e01b42cd822d03ce07ec44e8327206e048c4658edc9ff7207c813825f07de2ddc5ba8a3e9e73124c2674ef98966137a65cc66d0dc22cc261cc1570a512d4e18382f884bf131c217805308e6409c61c825f08de07b471783e71d1a2bcc03684cb02c605f40b9890d936a2cdc116883e84bf30e48138473098e01fc5a78af316a601b40f381fb0606097c32e86531e062e445c98587206e3ce40c7819506c2094212fc06d03f6079c44f801700a638ac239842f078e097c0b1817d02f205cc41f869b988226d480b857d0d1a1a6c36784bd09b520fe5c28b171f922bea12fc42f0062097c7df883f1fb63fa442b80830902048c486425f885e00c403883b71c9239146be85ef068a390c2be90eb031e3754091825f219d2d4e5798c39204e131c217830300da07640fd8cb90b363e9c0cd8b5116a6244a65ccb39166e244a181c22d060530e68138b8b171a014c263807f15e6391c77c8eff1c5601b40f381fb206e029465c8ffb1872195c7808e878b0e0eb40ca4c3980fe30e265ccd9b1c8e01fc1a28ef30afa063c0ab8ec704a232e261cce4717162e34743824b16d221cc65d8c389df311cc77c8053085e01fc23a905d1d0e058c0b988731bea13b444d8e2b1b35409e05a84c6a04b1b8489b4e37843e083471b501b82c6226a263d181098d026e274809a963f010c58f4a77893a2e3a263c4c717de329453b8c6b194e406c61d86550bde05cc029889f1c562bcc00b8c25189e43ac2cd8221064e328280dc5ef076e2bcc627849110fe3ee42398ca294ef11d42638a95152641741358a769c1b05e44da4de39bc638327fac5ef1f7311740f1456b8ad613d43a54fa9862e42ca7ccc14d01bd05fe0bf8bdb17b240da46ec0530149031e0b9857d1152050401280c703220be40e583a7060e23727c7cd6121a62eaa7c6d04107e92c463298b10935317c44d44f2d892a1ebc6b04e5182c63a326f1c013002e05cc09e91a69ac313a425081290a2932ee2c3907a98731a244d64c23a04a430a5b9c9b500c9131e8c084c6963f08fc8ad4aa5844a1c341fa4a4184ae17d40cd8684935f00dc34cc49d2185131e34c83ef135e131c2288a41150e2a146348a9d9d1a29fe0be8a7782f2200a520c42307de198453b88a11481211e423888a9483131c1db8c9d00a638ac44f85ef0f0a308c00b8c4d0b360884248832710fe325c0f188a91871131e520805f08de0fa4263905d0b9a01b40fd8b7294ef207c5488a8f147d29062398c98935f326c03687e303ce09da4d5c07720711a6634c8c71150a2a1c4d58c6d135e194c6398a3fa2e2244a4d7c47318de138c2288423076e22fc42a852f18b126ae34c847318de11446388423135631cc32984230d3231c42398c6f08a226ac63985ef00a626bc3c28c46935f31c401b859b163d26ae2398c6f00a62a1454383b708ea244c29f81ef18b230cc62380770be213b44d4c8491f7d2636264840e92ab11bc1f448f38dce0be246ec24d038122fe22890a8915305cc87546f38282063a356cecb092907be01e81ee8d33014c3568e2b08e622fc3308af311521a6437948a9884629f454f88a915311a661e3868d0d321a6c54e8a7714fe12f42dd84a10b3628fa379caf3117e198423986f304a2312403689ad03f6176c48989ab154a1a242cd858718a215644d446f395e622fc330847308460edc03681fb03ce244c81b8aa508a21bcc1d6839d0d121d4c46e896b149a14e429e848110aa214c41b8f371f7e315a379c423076e06540c68557027e120442a8853106e1bcc7df849518a122a67df855908a23b2a3cfc37f07691bce6138c1716f230b2356c8bf0cc2014c2be8af3148209446248e2b131a01b44d688f305fa07ec0f385df0bb613744d789ab0daa1ab436d859b115229f43cf90370de62552520caf30afa22fc0ab818f032e0eb41d3817902fa11cc1e3806d03ce))) (q (q (ReplayFast.packedGroup 6 0x2c725b1c075017e2cbe0cd8bbe877f0bac17482e105da464c01f896515c601cc05980b117162a8c1419163077e110c8e691611fc63f545f68bb3009a2cbc5a48b0f040e2cec5b14bbf8f261f646db4b599f36455c1014b3b83360c5c0198b1d817e003478e8b2887830abc1568bbf00de2dbc05a80b315162b3403c8fdf229600e46f1805316b22cec5ce8b1d207e0f0418b88d48783436457f914b0781476e01d80dea38f140415782b3238d29ee17582e905c20bb415784e309da2a643458a7a9c2711c470951d990aa475e24e883721853e6615682b300823e628a5c1532295475612e8b50a3a7085c1118b50a15b17ec22290aca3a30c5c4c451cf80de02ea8e6c443239704f45d451c985722bdc18b8aeea38f05dc090518d855e0acc8c651c5a38a2cdc1098b50a38b087c1068b32a32701ec8c94b6796ce095c12d8abe92631d3c3c3492b855e0ab4498892a96cf2b9412a8b6696af4714106822316ad471617582e905c20bb4540820b1511190e12085af0c85470e2018518891b12340d3419980f206621dfc079077e011481f5161846a45820ccc0390331470611b91609e3f0ac41568f1ea2c307ac8b04b2d888a2cb21e0c2b91739099e13384750bf619ac324419985620acc1e08198a37f12cc7fd519380a6464a498c937066e24c27fdc03b1ff546f601d903e869b00c4217821701060d343d2800b1f3636da8ddc433085e3d0216ac5ab05a905160618323028946e618b8e96a36f14ac268852ca2e310b48b851238b56448a1ebc049096e0f5a8dac7090a2d37fe2178dfea3670fbc5415095884a3f4442a88be8fa3066c03b87d081bb03741e643d187a21ea2155c57b0e42111415590950c553cce2128f32a3630ae44fe51ad817e3cfa8d3c4331eed1f4605f83170f261fe43e851a384220c5c3e843bd886201dc1de51a1a33e3d0a48dc2131235464e1df803f207d46360b980a7082604828c1c427084a3d328bbc12b22df00bc8b75171886a109c644516d82c63f22788c0770bea066c7884e59807e396216cc5f522da0b628b4c69f0e59459e1d590a68fa3066c3e850c582620ae48b38082835708540d54b0f961e2c3417c4b11806e08548624a83806e2c4253dca7b14f20be2540ca8315020be28b0c03d219d1fd601b87f505b10f467ed83d08fdb1f0c3f6515b989e0fbc6264dff884610ac6504bf588a6114465a490b824a37fa29bc90b0a6d2fce5f98bf505f1429e0b990a6a01b1a4c80650678e72195c2ae90058afa295a44bc897025604dc6bc454b8a961e2a70cc57b0e421e2248dc0831f4a0b621aac355023d242e34b90048a6f104c2038e1920ce14aa256c91d121614dc48d40c5895a03140704111829e1ca4294410d821a044400584030409455e04c902c83d3016485a41dd83d2077417c48b982ea0c8445c41f9892a20ec7e1829b1ac2058c8b441138226002c10241ad83f219f411d81aca29f066c1a64b4b89ea05445a5448388ca15b42415137885e00c431ec1370c7a44d63848dfaa267106429640e981d2135a28dc7090a3544b6061813b01bd449622d845f1e29446605e90faa1fb1c4435446338e52111431950e18706192a7fdc2b31ff507c601e81f08bd31b4c36785e8a19f0ab415881c0a19b10e47d84b53855a2d4a864c19b214943162cd8b15234606aa854c03d00c9429e09f818ca14704dc0958e1ca143141420f509f90c237ea843c59b17cd420e2ae8480a03310bc5c49019073541ee30c8fdd07a141e624e8c3881bb20ec3e180dc8033008400c806690fb3f0c28c43dd80e213b41ee887c87d701641f5506b8d3e1caa827c57d209d22de45b8494a0c7054429450618e0e0fd282bcce1024a332a61cc57d1871412e2018512a08b104c20584869b4705442598da30a5140f632885ef207941062ba82dc96cb166c5b28fbea07b1c1c0988f94a07304c40414f1b87563c6a817c6cf0da21e2a813c557032d403e2f786530c353ee62f786530c313e8e09684e91f453d462f88be69e3708cc1504d7b826e3d425f0d0a30321299637085ea8b1b17ac2f4858d0b7522762f88d0890b71b842f4481f862e04ac10190ce8f6b12c4807474580621494295849d02460ffa2c1c6830b05052e27d814b0a551c3e1638a648d670e7c3a2878a8acf10e42b38d7a898f3ee43d2425f824a3ee4867417f862e080a063c05303de244a05dc4c704be05fc7758ff50176017c12f817f018e38ac6ca40c7817611bc12f817f1dd6131c217803100fe01c41db881f23423bb477485ef0d661eb43d287a9018e40cc78d8fb91fb639047738def171e166c2be8141093a2f8430e46b381062e2481340c7a3423ba440f8eed08ba3bac2f7805f12aa17345be8b7b0f4a3c6c7dc88151dce37bc2708173115205047b58017023a0e1406340bb84be05fc77584c71fea097c0bf8eeb098e2bcc72080bb1186365205dc59b1db62df45bd842f006201c41db8093113e02ec23980170f6a3ba4036885b08ae07640f381fb122640dc776905d0bde104c8178083113a1eb43d287a90ca240cc3f78f1b09d63f6c30e81af07a21acc15c870ea05f048c092811b1bdd129627484a4a04f0494773853f8a7e37ba7fac21b1d013e0e37085870f1522e60a088b89ebb128427190e09d5f0eb455cc13f032114a62be84b30a511a6e2be81510a52) (ReplayFast.packedGroup 6 0x10dc5d4812321ca34bc8e68fe31c0646546d443a1815e3b1a008ca411e1600442b98f16802329047858a5f0886298c69780b31d8e3a4c4368e5503363f8c6d48033239a380c05f82831e5213a4039831b02462ed45d983b9009e00443ed810f10ea058c11a8e590ae20e840ca4a63948243947854a5f990202d452f406b83e601aa530c05302e6469437a4a419482297e0378ec6948311dc8e78a4094b30fbc0e2d10710ce12fc24e90e9038a430a520c0b31a5d002612a845f02d2184c7cb87b30012028a4f9c06d11b222b40da80de87630ec40cb489980b2226245bc84f22e9140e1dc8bd6888f10dc8a343f78c2e3a4c1068ec6846b27cc2818001046a02d463f4235807208d444f8d2c846b140c000910d088e081c1fb8503000208d411e8e531e5e3a4421384e51f9621fc7dc85930b361704784444780e6140c00083f708a600e47ea808d01123c2421084470892048c09e814d076e3c9c7978e011b4e2de425085ef09d222dc430847b0a2928e602c878487ef0fdc7988a39203a3b1251cc50300022ec45d780b3018e34b21fbcf310a0600041fb8a391e12473c69680b313e528e61fb806f04923f521fbc503000243c476283f7016634b2516c19b0f1d0fde01c8bb1175e014c1fb8475144f1224029817916e51f5e3eb8baa85ab168416a46258c062172281c585144e28b4784850313e6439469680af18fe466402c8f150772449479391cb1c0213a47c9820700e61b2c2c984850c4a119c7978f31086217bc8218e66945b28b46968a2f852e122a516ca271e4e140c4f980af18fe472c70084e9007201cc215806700da016489290e71f6219ec0f98f311e5e2ad4729462585ba18942e04a2b8c8e2a9c6e84a039e2600fc2c983d30c3a12748e14415882a18aa281c9f3087a31fc14b848b140501260248502922f10dc48b4a2793e61ff463f857f087243bc501c0af1a5927ce0378ec489a313441f249ed899e25ae2ef84dc92ab0fbc83748e98e0a1c3407348db8246431a46cc0171459235e1138e3691ab08bc1118f0091831d6c3ee8a269103053c0c6487982663f1c5c4483f9bd63b4c0b48d148d771aec6b885ba90333c1c88b47ff8c5219ca3efc37f071606523eec7791fda1e8e3bc87a28eb71d6c7f687790fb91d6e3b087690eb628e23d1c77314c11de63bc87650f451f763b0875914691e8e3b88a5e8eef0e2c80b4295852a0c343cf43d180620f440414629845a089c71e452d8ce6319c1108c4a852f01b42c282dd052e074c29685df0cde175c26e84df04ea45ac24984731cee05e4267452d86fe0e2c8a645298892472a281c4b720e9051e27d81470a4d0516281814488031c84460435f9ff20544151835f0a51035e06b84010c5214b23b3c5ef08621954573456988ca3eba1e2c56909ea027c3a184c1078a2f4234cc317040620841a345fd8412290215fc0ed103223a206ac2fd01aa0afa0e4c1c90bfa28ac3b48a588ccf08a41098e7a8bfb1d9c3be8a3a83931de43bb8761145d011e02382c7039117de63e8c1f025230d229cc5fd0b21134e26983e689133f3c1c580a68823111439086668783290c4b5853914990efe2378488876715ec87641138fbe1ffc0894277881a102c1c1837d0dfd097e12f84770766220212fc3bf078209dc01880b508460edc037805308e646345c28b170bee1a648e28b9100a601ec17582e916a209bc2fa8fcf04be10448de8afa8d33014c17582e90fd609bc321c4111f9d17de0378277016a014c8c6847317160efc1e0803108460ab423a905d1f9e2d440b182530bee085c8e2864316d517de58b82ad056620fc40f803b16d6053c06f459f80be2552151c15111b509de1d988d514de014c13b8e2b14e909de1d988d514de11cc54f8a7b08a2014c8c68a79077e0f0405f82771512049c151847b07de2a3c746917502c621bc3eb810e85470ecc46a8a6f00a6463453c82771512049c05f83bf078200d403a8473153e29ec228806f150a298c21183b705d60ba417082a305da2a045ab831720b240c455487dd0fb21f6c23a87991fb610147e783cf218617e42fb82530946127c3d181ff10f2066c2cf42778766235c54c83bf078200d446a8a6f08e62a7c228806f150a2a8c21191310e522ab433182772106215441b8699187109de1d988d514de01bc1df83c105d60fbc54787e304ed235e1df83c1006a0ecc46a8a6f08e62a7c53d845100a6463453c84230ab204a42508d61219621841f7884f22ea2a3a46ac3b308ee024c440c06f22550ece1df83c1110202cc3fe8f990d421a5417582e905c21a9c17682af055a12f446a8b0f17162fb48b0803909422d248b18bb30e660ae450189ed0e120cc45fb83b313e5235646a90f115f5235646a803522963f7c2248039033243c45d4808d16ea2cdc09e8207009e066c58e48d5a1e22d42440c3bf1f3201e41e086950d4e0ab45df84491fbe452c3fe84bd007206645d48123027a3c7446c888111aa2afc59988d716c123661568ab716262c6c59288d780a60ae425088d7207d23561578881062e23545a28abb0942014c46c903e910300d421182eb05d20b841768acb11022e7c23984a109d20fbc5d785592195235615882af055a0acc15c831713da2354250802900a62b7278ed18115652efe1df83c108ee473c5714b1d80ee2dac5c08b17062e)) (q (ReplayFast.packedGroup 6 0x5341aac08b1b3e0ee41aa4375a08e3b621aacfe11e0214bc74541498116367c0a690db21b202ec18d8ed8818b031477783db0a62022c6cf806d0b0a38ac16e80550bbe137c1ba84dc818b052442440c1896605442be80c1018a133c26b42bb87020ed20a4ca810117052463a808b1db209168728d23021e40520a4c08b1db21ff418d91cd1dee048c0a98df901ce13a40a48eef084a0aec77e9055093a091428c870d1f423c0486f8ee5000a01341dc8a991c9509160458ed9239a37e405f831b02a6039c3fe82451ded0aee3fe8ef702923bbc2ac842501163b648e68df9017e13a418d815301ce048c82a849d0a2a09164308f9b1b6e3a2a0a4c08b1db2043e12286ca8117022c77b81491bf205040878d23029705cc465410f81163bdc3fe8c75021e40520a4c08b1dee1ff463a810f1dde21240878eef172e05241f7806d1dca450c74686e303f61b1a0a4c4731dfa13b40878eef08a2022c77b80bb017e1ff463a812500e2108c01a83b70292058c2788fc90fb21f6c1038fdb080a0f3c2f685930c6616620a4c0530afa02940ca818f02ae0a54036410f8292043c77e808b0ad23bda0a4c08b190a3bda087c149021e3e6c298808b1dee40ec691814b227a37e20a5c08b1dee15e421c84fb0282426416e915f00da129c4f6414981163bdc21c8123218e31d409881250afe039c6fc814b09f6065c46c8354821f022c77b8b971736043c09190c718ea04c409280e71bf222e427d915f1005043e3d2808b1dee00d45cb8b9b021e37e427d814918ea10bc041857f0282457c16e867b11aa01b40cb80e7073a26d2087c0bf09da0aec587810e857713b403a87a501163bdc01a83b70fb60aec63a842f010632141038ee508ae10142f6859501ce236c78085ef219a3c0a46dc67b0c210aee04587fd1ded022e01a842b0942022c77e82bb18ea00e446d8eef218e048c52f81531bf2039c05f8b1b0fb23e6c3e0886101b63d7415c8f011fbe392a58dc0bf17562c3e43a81631cee348a46dc08b1dfa156415d8c7511b60fbc87c8ee491b7022c77e82bb18ea138c250842b006a0edc24a90cb163620d2045cb1d01163bbc46d8b0e81172a7c0458557161e048c094818f02ee37e2045c49510763f0c41e879914c637e40bb8501027a046c08e8017062a022c0448449040e2c3c780813501ce2c7c74590c91c952c3e58e91731dde2a7c58e80390ae223645878df902ee3d7a58ec2bb18e92c6e27181231752431c2248eef1e0211444d58e8a961f125441d8fc30f8620d47cd84a1085600d427480bf053640c428c80db02c60cdc43dc18f02a6039a15dc07f10f611cc69190150576451a54fc3ef07112a2611683d090f73bf443d85431c9521ee2718c7502661284217803510f60d14865822d0ab22a24780487b89c631d409984a1085e21ec5c490190f56166c7e18f010a2a11ec544ceef123319ec873487b98ea084c7454703a062434c531462589623b022ccc0e70b2b085c7454575809e0ef21ddc40d0c490e267d08ee4857704cc21b8ed909420aec1c48df8857710dc76c843b1e0215d45cc8b950ba602fc27484a1026600b4205840708662e241e8891911361e943d487ab0b32166c2ca81630f823f0c2a780d901b6146425f833705fa1c0c1dd82ba871315d42328b97173605dc2808553228e10ec780887b07a2166c72587851c36007c66783890241245e23988498162348a122c03f20ea12a42c2891700da46642ee91aa81231124122809087e7109422783b900ea13a45448d230162013c63a803915323b641f980e71a763c0474591a90be221221f9c3b91512348c02780b118ea2a6476c83ef007213a4212812f07e6367c7f1814d08920224780820723521c3441d8b651f8611fc28b43f3825e00dc24a84a107e52a6603a831b208e054c6cf80e7006602fc5978e8a951f40b444381fe9513439476c83ef08e63bf42ac888f1503230c6cf4a7b86363f544f8c153049127ae7e08e8a90f73c042e9c21b1d150bd634e869f099e0bd42e94777861245f2363c1d30eed1abe156830905f10d0e0da900686730d0c19c89ea857b1abc15e86c6867b3ffc43d432f865e0d0419e89f08ef31cdc7f68779146d29e633086531d9120660088c4910323192537c42b1f1d0ec62c383b087ef3c3c1fb4955887a121a3adc42312a91cde39b875a87a310bc1e84401888a1002333c21f0ccd298e2158d609483109c7dc48bf884e403a447c42b1e590c0e11383028d3712cc34d42d7884a22fa119c23305ad0efe0f683be901b0ee4406409b8856026a35ac20922f1012e0258f1e81ab1ad406a4569887215a2436c42323051a1e21491ba8ad706042b540fb80aa03ea1cdc42b07351a1612f8bdc8cef117444741a5806606920b7c0ed02dd121603b8684874310647b740118022000451780110002121421e8c81074234ba242cd2f090a32041d0c3a1002200042c280110d0e0002242cd2f0022000487c8f17148208d45d481230cee3ca40a485791ece380c2428da9017e119c7ab8f3504ba3a4a33bcd2f21f23c5c7f18da90cee3b1c00880011752048c52082350b0a472c2428e0308ce02fc8cb8f348cef290411a84e3002200047c9820708b60ee4039867722923cd472a8e9304ba17d40cd8685085621b47854a5f827a43ca520c011228e0002436c0110002) (q (ReplayFast.packedGroup 6 0xcf619e82210f79203e01c80888ff70e041bf88dc8fe302ec88f47db81763b523dec20f18891e764bf83c912f51e5646b833c8ec305a453743dd88be0f723a2cc271b8202d46cb46f7802231c41058c628d8f112431546a38b36278234ec65504ae260a319c5371941188631086330d46209c34e80b31b811a8e69580b300011a76413812701663872319c0951b2e049c6f846218c1e18840598095026a04bc6b74621904e33140948cda8c1f000409a812f1aed182604a8137025e30ca303c4070816154a2fbc217103d16662cc876d0eb225222cac5950bee225c099890a8bef16542fb45d3881a44ca2dac6cf0da21e1a2ccc94712961d844a645958b2a166460b812f184d1666093880e8b2b04c444b4569845e1c34490453798da02cc6064447888e13c689380b5221d111e6338ecf016234520eac70d026a128449e41d183aa0742052c79d0f29025604a8c65014a11cc68984f1088e1ef2278c0a50ae2025475e84f100020b7448c856900da0044761858303e6176c39888e91c76094440c859b137113c604a8c65014a11cc8c240a580da07cc052447796d232ea052c4f1233214dc0008b6d16d6029475f84771a263a342c7c17d1c19029611a8537000213c47158d8f1d7a0254632848d014a3b0a246c4e30ab2123229bc4f116da2dac7158d8f0b0607ec0f3810f1d7a14dc89f8d128a6f0254632842f1c7608d448c88d9002220642cd8ba3203237a4761857f211243ac0a0817502e214da278c09500b201540298d130b2a133c24984f1000216142c784de8b2b31943de858509ba163e2ef82dc89e3014c6898477812a02c46324405884a13a443a85590c1d06e65bc887f1481025604a8ebd00da17047ea81b912ca092204ac0952302344a04ac7fd1d8610ac1db803900e6025421e90c721b6297c0918d8f1bd202fc27490f9228e449448c8235002221d43ed8609080902560398001012a08d43fe8ec30ab200e423b84f1002243e475f856d1b1e0534044857980da23645d689f28adb138c2ac842b0942125441a883b1fb6467c7e188570a26181c16b44f18ffa3b0c29484491bd23f8c4478d8e88ef0fbc3858ebe812b000404a83ef08ed025603983b70ffa3b0c278852908923f7c6f48fe31c76363c01b8495053602fc73d8835012a28b2278c7fd1d86000422a84f110aa00442b68d8f006a15e42ab855f01ce3e8452c8ebe8af3125441d8fc30856298c2408de914f22cd489d456d96da2dac2b88567a15606040bd880289e310ac41b84951b1e3f8c7f584491bd2004427483b70a5e39ea25dc7051bf511de7d08ebe814b12bc75e847707de02c468980bb088a014c2148b6d16d615f403681fb03ce40dc82e80a5032a104c3ef83b50e4219e415482070e8912360998429005a0fbc25090ca890712cc5a5443f8cda1b8465c8551156226320e8c1d1005110860cd83170d320d1c13e848d1049105e37b874c87e717c48b243cf896e137a1c4c59b15110dd61db842b03b506a633c81a8848b0ae400142058fc634820d7c07b08ea3ef20d4c1a911661c6c2d5862c835318bc31885ab0b4243f2001c1af000606a20fac67b233906ae2fa8f62834339346eb83171c65056e2f8819b0c3a42741024159885a3efc0a4883b080641c20a4c037210d035e4f3809912dd009e01381a10d461a742c790a081233f0c3fd408b82d20954547404983561fc456d40418092056c0208efd0116367c0488eef153e0dd2048c09102b501260ad80491dde024621e8041228e3bf2024c15b00923b64221808b1fc6367a024c15b00920524691404982b6022c6cf804908aa01cc0ad80d700823bf40458d9f1fd607d46fc812f09d2039c0ad808b1b3e05340488f01076e056472589a91d1507d622a83b702b6035c0208efd0116367c7f58df909d23f8c2248f0103ea3b941f98e4b02b227ac07341f580823e8477e415b98ea010477e815b122e3bba0adc15b1dee01042b48efc82b7010477e838900823bf463a81f50ada1e940ad80710116367c7f58df909d209147808503212e3c0a122c04109063bf20fac0411dfa07d42418f0083eb31d40fa8ed9048a056c01885d301050d560bd8181039509160208efd0116367c0968feb1bf107d61228c7482b7010477e808b1b3e105c2178435086610a476c8f011dee3bbc25d8fe709ea11942b38621087d035e210808b1b3e2e5c5cd8423084e109476c8f011dee12ec7f3815b0b6a169c0fa80d68083022c6cf80411c5e3b92062c17320b901060458d9f018a31d486d808b1b3e3bbc1e783551db2031463a844309e2010478184570772022c6cf8fab1faa0c6c6998df9040e048c07380751d1617d418b811310a10d5677784f100823c0c0628c7508ae022c6cf83ef0af23bdc0a683551fc22154780865305ad15e60458d9f018a3d9c63a44f1818a31d404584f11b3d01060628c750116367c02084f189c601267b38ef68083022c6cf804100923bbc1e7c423084a3b647538ef6809301040628c750116367c7b38ef70856012476c40418116367c0628c75079e10f40208457077243cc7f28d33024637e40738e8b1f823e7c78043cf879e3bbc42a8843018a31d422b808b1b3e2e5c5cd8149208e1ff47f18d231db23bdc203840d009e0fbc16b83e10c9e38ac03685bd154e01544da43cf8116367c0628c7508ae) (ReplayFast.packedGroup 6 0x23c59b803d010e2dec12f82b1055a07cc04b804b0382164c5b7820707de06ac57d803503421ff458f8b8116d62d443868f5083570ac40478b37007a0ab40f981c1040e012c5b780970b263fec48b849d024605341e88a84833306640e3408f835606e4231808f22a62e2a047c1ab0332023c0d18605049506e60d58199034106ae0fa8b91011e081c5ba81b916de06ac5bd91b304bd06ae0d5846900a606e45b7808f040e010c7d689551716121c542859b087210245c0803b20322bea0d5c1f517222dd422c808f040e010c561804f16a2066c10d81ab162e05a48208b8484372dd402781f517221164047820700860abc159819b0356058c8228120837307d45c88b7508b2023c1038043055e0acc8c98ac3009e06e421b8487208a11945c28b51033606ac0b1816902422c5a0dcd19316ea0ee40fa8b91011e081c5bd912b04be1ff48e685c117022c5c2c981b883eb07d40d0804308ce45440fa808f0346092a0fac08f0346010c0fa821b16f6097c18d860513e1086e2218f9c83eb010c5b781f516f6119c4aa41f5806e2d440cc8b75011e081c0d1825f07de1ff430285f10b362e041248be70e0a054c380890b008106865bd825f0c0a071a0afc7370fba28f2047c1a302be181412f8b7b0342471404741a182be2d440cd821b150a181412f8b7b087607d45ba83b916a20bac17486a705da3eb44b28f9f22a62b0c1368b6f1722068422688ff08ca013c21785f50dda12144be853b1709086e0af860504be3e4c5bd415f82be086c7ea8a848437021c03f81c7904a44aa0afc08716f62e2c0d186a50d2a16ec5b780bb16a244ac021859b042a26dc1568991055e266c23e85f1042a052419b809502a60db2047cf931509021e02190e6810b1c14020404380de021c0478b8b010a081c0e38b3716a2086c10c8a85012a010c0af85db219d071e043806f011e2e2c042821516a1023e03780870c0a19ec46a4087810a023c302825f010e082433d8b5c810f023c302825f010e19ec5a0408f810e02140478221041e2cca047c1c7010e0214103868516922a8c21e821d0022054c04741c7810e01bc8e28084810f0214103803d03e6433a042c06f066a0214174808705d609bc2454087810e01b20d0cb67172247545614087866a175c042864f0bb6177c341867b03e6021a0afc043047e1f12043d16b05d61b2c0ec82e904ea021c44b815f17222a145b78b8b21fe166c2f7861911063f6c2c28da1171d057e17486a10936057c0d08ae3159a212c55f41a184b602bc5458aad154612442cd888913ca278c40487650521057e55480af15c9021e17582e10d960ba417690c7010e2fcc5fc8b4d1786166c41381531771021e86381230072021c59b8abb167a096c86d8a5f22e62bd45899195168d021e365808715862dbc5c5842d0b3617bc30c887f1f9613945a8408785d61b2c17486a10936076413a808716ce06840af90db15fd068686d8b0c82bf0abc156842d0bde204c2cd888913ca27444f189cd10120bfc148832d0eca0af2043cf93218e057c36590c700721a5406786a7097a297c0a981a0810b0cd434a82eb05d21a9c156806d010a2f8c5bd808704ea2b54895825b00721ff45ea85db03e617045a08bbb1f322c1425e84a113b6272c2cd82b90d0a34ec0004087866a02145f1806d0bae167c5e38459077201ec17582e900a607cc5a08087152600e41378643207d021e8c9805316f601c44cf8473231a2f6459084ed11ad0216327833500da097c30286890bb6021418e825f010e44ac30288491049068617582e904ea0abc1568b67049225e44ba89730f3a06848e48b9c810f1a5406786a70ffa12f4433408584be071c2298605063a0da489587fd1f322bec042808686d302ec4618afe863b464c2e0912a838f2e4412f8605038e2f0c2e08848838f2e4412f860511b5025e01e81c6810f097c15782ad010e2bf41d6890b06d21c0411f88bf15ee2bd443f8fcb0d69021e12f85ef1612181421386a10d2a0cac3868ae70e6621fc043812f15de378c0598ab2810f097c46388c916f23cdc57784e1012d021612f85ef1612181421386a10d2a048c05a8a75027a054c577873315fa01d4274870d15ce2b0444283b711a23f0c57f8087010a0c7428c4917855a0acc8ed490b855e0ab41d6836a91b702ec0598ae491af17f45ae48d584be2dea44bca7d157602bc59b4849a252212405a91cf23262eea2bac3b908b615d2413c6a10d2a0ba417082af055a0cac38383b50e5a28c4506832d144120968e7919316dd19c60a9831a83070abc15984e109d2060c59043358a8619b433786650ce2193c4138039113e1f8c44b833517d202cc57443358d0a1a8434a882515a22aec56a87fd0e562b74382833502a62afc18d85f1159a22ce1f78b54866b0ba417082af055a0ed4565839313f2285c15c833511662aca412c68501661ff45ea843114f62092459c14d1255225e342804115862dd45bd807308aa109c3fe8b810e0a225c2f88b50912f0ee430d887f233e20545c284e9238e2c5a413c6650cde1a14338864f112e209c21a8825232644aa413c8972256473c8c98826912f44ac424d1cf23262a2a413c0b516dd20963428b7b16822eec5ae80bb14ce095456a481f8be2166c1f78b0a8d3b083c34e48199be604946cc45d38ba618423dec1291865)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x17aa28dcb8f1fba146a353cdef062e3a02352c0bb19111a4e89c8ac7150e02c45be46838fe23b5233dc0b119dd19be3298c728c8f38f46ea8e43111e35f2322c0bb1e8918e631c8d1904ae342231cc25b0c71190e7768d190c73097474046198f0a094230acecf0b363baa2fec59b1dc117ce68a83ef1a3117a667a80b31cc5174e35586da8aff00cc2bf456d826a15b221cc663087117461058fa88767055c1d9433588620cd20dcc3b9037112ee4248096868310c425d433986820ce2292c7690a4908be016822e88c711b4231406388da018a2e7c1fb188116ee10887d08b0b11745ad458380ee17f206ec03501b915fe11490c48af310ac86541e1805a07822b6c4311eb9154e0f985f28a7710b455a43a1881a0e82296c5e90c89149632787a28a4310cc43c434d82560d3228ec217229d08be117903c89d71174275451b885a204a284c42d14cd14062188ae684cb4704132435186fa0c1c1a883b486ff0dfc87040d581da0352279c7ff0a59131605a8c4a89371af425e4491800246e4704442183e61dda1aec3051e4904061ae84210202097473e44219a0a095c68a430985ca3f6217bc777061206fc36342f390c643d2145c6d305e60bdc368826d0c99080e00581a6814f0c5c0cd842105160a040d382030fcd008e51380a68037006c0118066891f02bc6ab4487824e121a245cfc50a31121e2158035063911a610a8ac88433089410c8e8088cf2fbc8b8867288cb01641f34443987630940948ca08873197432b8efe882f04c48b743fd8d2645a21d2d0bf01f90e6609f817721710dee2af851a856715f429240cb8566032c2db437982e229aa1bbc45121050d9621590dd07350d7676b81011a7d0d4e21890550b8212742c98f8d0a310bf61db842310a10b7621c87bd18d906d60da915c82db00ec2bc4107820e05b215fc64703ae192a152c44107a50a662fd86650c8d0a5e26f84d70dbe2f4a0e7c21f0412316a0dbc815021f13a46f9410184aa096c74e40eb882e06da04cc585087a01b416e8043021e06547e982990202110c667806721be00f4075867b0cde02640dbc79518c621cc62a40eb8b0a10f4036810f1fa60b7402181010886333c033803d21be065414c8605082e03aa080c58505ba119403640eb8c0a161416e866f0133161416e806d021e065414c843d1fa6010c2218ccf21be019c01e824b07320e9414b8a2f0bae03ac04c896b099226d2075c58505ba043c0ca806d1fa60a642c183b4813301b40ca818f0086006421e83ad06a60d741b2896b0ea61bfc2ed85df136a16444dd80eb098a1aa435581b701320a9408089731312265447881cf060a0afa152c37b06ee261a04cc9bd137e26c44c0875d0132461a080c10111de23dc47c88fb0c721d6404c8d6a82030a9417e81010f921f4c40888ab039e1b6c4c241b7929e254c4ac896112b623b44a88379036e0a9c0e782fd07f9043e2c282dd00da25ac2c2843d00da0b74021810f0d2603dc4da80f70302133c232c5d722d5105e3ca833c801313b4004410f81ee161416e804300da10f408785df09be124c47f84652112133c25e8181007607d2204c417081111966428e2f0979110e2c283a505ba0bc40ca838312d6110c24985df09bd110e26788ff0aa510f636a8c2a874b104c1d243e985aa06ba1c0c2410c5904961c0843d024a048c21c81310002110c1f444638b9e41221f4c4af1c1210bc1db857d1bde2c8c590807108c611143948ffd0cea0fa42958e1f2042384420c84e108ae09043158ddb1bca19942fe8e2288c712bc7048def017611360578ce0888704c41c0843d0002413c21c443d80de10f421c8381024a02c405a8cd9239e12bc6f5443d88720494091860504be02c405a8cd9163229fc465443982660e040928e1d016a01bc6f84381824a04cc067807f02460e0421c85948877222c6df4439945e16140cb8ce3075602bc6f84381824610e42bf88cb2076451c036819705ba0e048c4896a87cb1b5436983e4886f0eb439184cc87d3111439486750f4214ac2e284130a7200841f4441b8622137220bc417134a1d644d144178eca1d7c4e244099392269c3b889c687e71ca42e942d589ee106c20982d486d7157c44740478482011a1b4c83b1f8620f481981350e1a14642018614866b138c3828c7a863f3edc00142d984120b6218ec0bf09d2128424a883510763e6c3e18fc321c506de0e78639036d05b61b9831f02da1f9440e42ff89c61174846424f89420edc28a886110ca20547ed85ed049e0e6a08dc50102350bb621887051f1a12ea170c2210129018e03185d107d10b6612b82d885a30fbc21184530cb600dc1db807704ae1ad42fa82d90bfa1fd43fc87990fee16fc2ce8fdb10b2222c86184810c7e123c28485330dd613ca15ec4e30862182c382855b21162212158c70d16c90abe018812d09d2432a156c5210a390a7e1c18dd081ff0e2c14f40d581aa402407f42758d720c2c16840f381f203ca137c417201618c211fc2b9132d086e7cd887483eb019c02a8802838f11542298c128383053c1b541b980ee17d422c885083570abc1568211057247420d0c5ef08c221420a4c2190336166c2f8842d1f7e05247dd883d066e0fca0ccc2b9141d060e1f7856c812f01bc025408f8e861ada043c18309c62f62025c08716f6097c302819916ea) (ReplayFast.packedGroup 6 0x24c31081610f421d44169900722ba1b0c2f547a18da61d1a3a8cc6b189e328c61d82b9017e24b41428f568e8f02bc7748ba31bdd1cbe049912b0dbf1a4c33a46d3815e08a472046c7984a02bc6ca4675888a19942fd806d0afa091c31786310bba242c33a46918942332a2e1c0750772313c6128c5f181600cc05f83170336084444b4549805e00b46c0443f825e30ea14bd13510560d2a04ec0790bf61124238841f0cca440c357843f09ce0a5c36385490da6027436f84da8533030c01d866501423da409d84b9095619240a284371b5a046435487510e7a170c4da82990826457a324c0c3007604ec45682e303e90a5e33285fb0d5e139c14b862a8157199422285fb0afa05044768675048e02aa31ac125025635da14fc413053e192a303c05300f601fc4b28267133e20745ec8b211f9200ec58245e582e61e82251cfeb1bdd127e1098e8086e7030c09d88ac85bf04dc1a542b7878615c423881e704d2170c2ec84df09ba12e426486a9136a13fc076c1810e95036624f84a310bd01462508f9b005a04cc219807107722b5c67084e9017e226c59481a501b60364076837300a20adc16f40a1814215c40bb85048b9726d4532454f8942199485880ab0e02164c1b242978e5e027434882968a0b11c4332840b0c0e1d2c2a7918f0e8e13044da84e70bca17ac2e588f28243087415c8135006a12845498a950f7e1fa4411883701b60e6c05e800b0b2604840d3831503b20d2c8128ca886f3156c654412182420de40ba8802835f00e422484a1006a2ea469d81230002045c67b8ce11a120ae405f80db12be36da08bc449022e06ba24cc5fb1996309403d84750892045c20f4029843e083471a40278a0a009c24c802884d31924553826c822f11d403d80530c6a416c01c8ba904d2045c2398179019b009c01484990199254e105821d1c69073e63381cf189525466008c03041630124a7cd191a12082c0004411888a17ec2088475145606ba34bc5ff0f691a36370857b1df10b1e163814f220119ae0f982c1104e0462035c5b300d5193641380e4862712dc07142c183e600f439e83a705820c4a1c0c729070108e6222823881d31e1402680e884cb198c60a42378e9219320f5c2370cd617ec13281eb0d1a1a5c88190771e361cbc154494d80aa252a44fc89f181d252e433843f1e721542023c2c7029e44040718025093a2e94023493d88461094645492b980e11cc646492188823c4a48ccc0d095e301a173c1731ee1051e22284b3028e0b9a485c52309bd23fe2af8c1491f7109c2128cac853b08ec14e48f98afa135a0e2c3ef0b0e071238dc6790dc210f42d5c71b0b5613343c383830d55008e029802291ef05f446e4501a046218c3868501026a470a478c60504be099a477d0e5181d14460a7851091db11142be872902ae19d431548db8e4a0eb426648d7826e44d2457c8af1c2516c620584fd0b623c4a46ad02317990b5616a8d5a91a3460466348c990ce32ec2a881811e71231e27483528fb71f6c68f48bf9de63f7c7214897809e225a047c6af011d22d605f83170336225e3ec87978f2e100c8b2488f806641f2444c9651b211f6609380bf00ea066c18b87930fb240c234dce8f00d90b9e241869b05ce368a442c221043a0042369c4710d5e1b4c39785c31f65202e405891290f31c3482585008d5f11c435743e9825e0fa2357c4ff0c06107a16ac0bb1e99099e23a84450bf6199413381af22060b5489186ae85571c842da82aa8d33095c34c472792ca34fa2d6c5ad19e516ee01985ba8ddb224c6df46258e4e18922b2c5650e42040c33c86e10b6a1e1c25386ed055519be330866e81f7132407d487380de38f2432ccd7239e375a428ccfb239e397a424c471220a4142413c017179d1b4e23886f108e2440c7da841e8b17112403c85fb0b151b3e10e82b90e120d3a2c5c4710b16107a035cfd700d506ee01f81ba8d5f1ca431543e390860f8a0ddc4b71d7201b446c81bb01c9179e46c851087af1b4c36785e6855b00fc0b584b707ae38ac0368407081a236402a80570bb617540729103154e1aba00dc01b055903d600d80f481ff006c07f40f3803603ca0e8c01b03a106be00d81ae8143006c0504825803642b23f5c01b0fd5207600d903e8de3006c37841b3803606ca20fc01b083d06c600d81b08053006c01446ff833a1d2437f4813849626ca064c0c90b6d20460f98a649013084427247ffa2ba01b216ac01b0cca11140d782d5048e426a17ec70d0456056423f8b648227044c17e47e783961cf2389c1d90005149e45a91130e261ed429347e584aa14223eec3ef111d1f1e28a87c701b51f4625085148f930ae4169899286a71984112870d06a51f16274800d001612123dec4e30ab2145a3d1c00d160519f6019867c8f3700dc33ec2b9014d0fa62fa84e9062e06e608981b884cf17ec33e847504ce440c2e183e8840304dc10043e9803617ec23a807b088a0fa43cd458b89fa1d0c2c585c30531162e83487110b151e8609d91908f3b1f0455e431d82520c723caced3017634720aec36702b91dc612381a88b730c242dc47698dca333a3afc02d024a020a3aec0b11a2d1d661d6878c85c308ac17047238d620f8a376c73f09cd1bae77a812f1bed1b2e2718f7c84eb401c0a782748d73000c7db8b8e8d6f138c2c146ab936a)) (q (ReplayFast.packedGroup 6 0x6ac06e8051007606b40a78d1915aa302c56c8cf71a6e338410f8031085e04446a7812d09d2020c3d58fc3086e0adc46c8d571aa203842ad904c80a306ac06e8965011604240288d3719123b3c6d88e5b1e82382423a847320ba1a1c10f81152035014604581ab01ba042433285fb1bfe014423a9103010e2a4c51f4087810e00a424f8e40810f11d482e8163147e2f540438b2111362c12028cdff1a32302c5698cf71996353c10f875f20321e943d487c100a1042633285fb1ffa18440848207035e11d482e81630c0d06be56a8ad911d906ae4b2808b00fe11247f187fd022e126469b81af1a9d03764b2808b0cca17ec06e81ad1a6e022c2fd866501ba06b4605800106be00ec6ff8247129e06aa0d6c03b00f611d4029905d220620742c790b6835700c468c8ad515b2338468485f7062e0a0414289a1133a0df40fa40dd8002259404580dd0b2a06ac0d68d368357000433285fb08ea09ac82e9103048e05e403689b50aa62d7459081ab160906b66ff8c0b19ee33846658d4f0a9245bc15c80bf09421d5206ec06d0cca17ec22282470c5e16842ea85dd01b904265498267181503762fd84450c621c5c2be8015087a137c41287b5082244aa045c54301150276019819b062e08443ec80bf0f2d022e037808b013a11248e580b3229602542248fe3009e0ee406e89650ffa222471e8ed11cfa37ac0198b6281bb02cc8a580950892181431b842307de3f8c059804f08b601cc1dc803917521ff40468123040e042401a81650942121c24a8dd51bc220f441a82b903361fbc4208fbb01ba069c0e683e082cb37c445f88b51d05042621180b31afa36146b78d97006e0c5c2748b5910c20714020855f2369027604580b10166181412f80930d26311c4b2844707de00dc04e8109186631640cd8165106a430c24e8239178214dc250901082cb013c039809307721e3c05e8e0502c904260498965088e00dc05980b10d26181412f86650bf6042429b81a5183a06b415b8c6e835b02c405981a5183a00ec0a784e908460fbc04986930ab2071402081f511b20e740708881032e12741c784d512661c0446041a588460fbc0fc87dd075a04862af80408213024c349860504be23b204ec08b016202cc04986930c0a097c0848c1d0532022c05880b30212307401d8095188e024c4b28447006e108c1f786930c0a097c027845b0cca30cc04e85370c1213a40e2806d056e010446c81fb18de157c38491351266218424e884101ca0f8480382cd0d61042604580b3012a02c4623809312ca111c01b842307de04240908537026a128424a883b1f860dec0e280408243022c04986930c0a097c0554109811602cc04a809312ca111c1f780b11866121c319809d8116024c349860504be19d2045c08b035a022c8a5809d1c82028e0578c4e813b022c8a5809322561a4c04e86c70532452c04e86c7029e024c4b28447006e013c22d80730cca0ee42fd81211bfe06947738c6b1d0237bc2748213025a3cfc04187a50f6220545ac810903fa028a0d2c09312ca111c8958693015e30ec62f819b04aa08240d282b71945069601d8037009e116c03983b902d2028c3d987e90f2202f406f82b50d3502860508164813b0274049914b22561a4c0508093229644ac3498165827e19942fd806d086e23640f381fb023209b417c817122be0a7c0c641218126452c89581078d2623b204ec09322962594223804f077202746358e811bde10bc09291ac813b024c8a58965088e00dc89586930656013c22d8073077202bc61d8c5f017e066c12a8209111e1e4c3d987f90146249c0ff816302d2059408585f9020e328c7fe8ca10ae214140c7819506c2153a045c12121e2048402783b9011611247f18001239625943fe8db11cb600cc0d2408b82421ff42248fe30002024c8e580390c420234103808b1c822d045a18e351b02376c7348255017e0c5c0bf8f57104239ac1a5858b1ce1022e0908449007202341038fe3078e1ff404991cb0c42000401b808b0572170c21580010892472c7f180930c4200e404682070572170c03c804f0cca17ec03690df03ce01542f584710ae2107c13484fd0bb2027426f8695097917ae1dc83db022a17ac3ec8b23164237bc70f894b0f4238922f5ce8116ba2d7c756894b0f423aca2e1cee71c3a029c755408b8242112401c808d040e3f8c04991cb0c4200046ca8b051b822c1c6bb8d89062e066c5ac808b1042370c1a5858b1b910f8e27d8924834b3d0472d8db11c122d8c74b412180de024c89586930242069415bc6650bf60adc03641a58242024c4b284470e5e44ac34980a10d8e37fc0498001009e0ee431081a50b8630ea0d2c03500e602bc36980831c823b9c6f787a50f52128480c80bf0f820692090c72f01262594223912b0d2604843248dff012644ac349800107b60f8c6358633189e328c61d821d025e38ac02a894b19522f2c14b43e3812644ac349800107b602bc3698ee71dd244dc020894d1c5504860498965088e1cbc6ff8001009e116c33283b90d8e17ac3618c6b0c66313c65187a11952219c3708587220e12fc24984bd0c1a1af42f091090b7a04841f147a1826a0e4c3848dfb0ea320ac36746c3806a37fc03980af02621b4c0418e411dce1eb43d287a90572128480c87ef0f820694036800b1d1d17ae3638dff0002) (ReplayFast.packedGroup 6 0xdae635836b1d9d0aee0c782bb032d0ffe01883fe8933010405980b51829124625c80e285b71b5416d4289867e000213dc49105120a1c13d89d4892312444c1828113411246147828512ed0cfe04a80b3016a3012198c331067e0cdc509433193de0cc44fa42bf857e09b4325443f87b600021c5c38f0716192a208c6bd200510162028ca1026a3092202c137026237021edd0a3087e32821bccca106f2328a19cc42912790cce0e48fef14a61d94514432f865e187c19c89f90666285a0afc73702be1de4292876d14750cbe1c8832f0c3d0b0e76e80951cfe37b424c8d9284cf025415c8cc2838304d41324117884a1ef2066c213043e3a02054cfc522dd02760968df2804f02748c087e3004e02740288bc704ce009c0288e63013a01bc76d8c95043e00bc7ac843317922f1c029847505ce11cc82e89131f9e384408a8ea102c6094c096889b0bee020c6dd80010f4a053c7cd91191b59009e04e8117013a0704013860504be01ec59684f903da02a44894027804e070404e8051019a0b0c17380b518a230c423a847320ba314c0b1855914de38bc60c42c3a1ca13120e0c051004e033405a8c4c819b01bc3f18e3e804f027408b87e3004d02a6231857d00da1ed418884de804f0f6c302825f013a01bc02882b7004e108c05480b508ea41740b1847300de3b7c6f68b771f92202c6c940a980a20274302825f152228fa013c06f080a009c05a8ecd095e3b72013c02f0852181412f8507016a014c23a8fcf04a641740bc80a908e601bc03d85fb1d9a37b45bb8e7f088200fc3ea85f71226009c06680950de21bf416183a7038110164b28c8687b70b9c04e434588560f6a15bc2b718d2082462e409d80a20d1422490f1007214a43fe8fe31a76023410390f912ca437c0268491013a3cf47ac8edd076e104204ec405093e0edc2088d43000238446dd8ea100e60272208c4110166349c66f808b1a0d127e7828e951c0e36bc24cc077167512462f48e3e882302cc66444059a2e02546f68d931cfe01cc59d417f800234dc2488e971d9e3d247a08e0904aa05fa1a2c7e306890f8e0578cf687c302bc66543db87361ebc3e8437b9a9e4064665436b80823b9c89b8ee886cb12841b243618cce33c41118cee869702cc607434580a201bc14f42f78cce38fc1118e4e81570ae409880aa859b127443342c5980631bc6198c1d017e101215bc213043e39fa14fc29f21023b6a14fc29f181202cc634429f816a1d7214cc45108aa351a135c03f09520a92134c31702fd030e09d858701860b1401e818f0a1605c43f34265894200d42bc417f841604bc1a5817f104108e60938086822f11243fe8fe3022d080e7678c6b1d0237bc018842f0bed07fe1c986ce83573a0403b81aa81f705ec07d41fd8572105c2bf879d0f51073622281cc83f315f44a141cd82820f8a0d6ccf91a16021c67141659b2e059401988be835739046ca8def013a3a020d3c7ed01b5037606e8d1482133aac7348ee71b82021c70e4107a1ae0102050c3ef090d022e03b809c810f082433e40518a8601bc028852900a20b9c028896501161a4c8958447010e041c0508c0319de346c0848299198504261f7834504263402050c965088e041c1f780871bfe022c895869300a202d43198bff0532448408480a11809042610e8037016a128415c8495026a20f441d8fdb0fde1f0c7e1885701b60dec0058c15034e2cd414682d7181d041e4b28447010e37fc045912b0d2601446058d191a9e041c0508000820f022c67b821f006204dc041806d05321eb43d481d919961fbc3e084a1057202ae10180da810f44ac34980ab00a3259433285fb0c0a014412f808722960424028860504be19942fd81ab00a20fbc04381072296022c33281cd0076053c0d68cd91806346c2748031025a236449c80e108fe12742bc41ad81160144043914b020e073401d869307de181412f8665016a18cc21b81f903ea06b4143839d144907e605a814f0076452c302825f0cca10dc15b88d9113e07d40d68c1501c2037c2ac839d135a290c26a836711020e3c46041cd839a02d466c8d1b034a40420e6c3ef084618cc5fd8bfd03f21f741d688fe820f452c302825f0cca17ec4788106835b02d4132408780a2259404586650bf6021c2248fe300722ea43fe8117011a048c10381ad1a0a349466385ad1a2a19f466e41ad88921ff47f183ef01ba112401c808d040e2ea409187fd1fc6181412f896500da437c17b8055035a219c2c385510e3606be24984bc81bb336468d80dd198506b60d681af19b633141b580e6835f06bc6758cd7197e198c8d841af890e330466a83170cc61c2450d8329149506b66668cf919c634ac3cd8d0a810f1814028825f12ca022c33283db0bf6021c01d81ad0d26111c1f7835f035e18cc5ff8bfd18063014097803709d201b471582b711b2227c0fa81e700aa15644648579182a1274331870901ca1ddc52541af92ca17ec33281ad088e108c349860504be02d40188cd91a3633bc04a917704521ea47ed90c3056e127468e8867226e0102043c60500a2097c4b286650bf6021c084c1ab088d021e043860500a2097c04586650bf60fbc08481ab88ea440c51f4109821202d43198bfb17fa121c602410999b2346c80880dd890e0252043c60500a2097c47886de80a3259404586650bf6))) (q (q (ReplayFast.packedGroup 6 0x3b8c45b8860821f01bc76b40a380de043c0518d511dd20d2c0578ca30ffa11247748235004e3dfc6a88f751d5a096c13491cb1c3d0d2e08780a30696452c651434b821e028c0378ee9055f02bc6a840a3821e01bc05182af0696196439c86390eae009c8a5800107261bb41c685b9146d1bb64f48af913a90d2e15780a3021e01bc76787fd0a8639041db8d191dce10ac271914b012a18c474042af8146043c03780271e8e3bb42a18e6f0ffa009c2248f790856452c00087a11fc6371a051c10f00de0abc39c845d0696196405186ed0de11bf601b82b9017e036406d46f18c7218f468446ed821e0abc1a580a30cb2117439c825b015e317c31ec5f50c7a1ad21edc6590e721d5c0578ca106f2138c3d087090f02309445e8863226a144c61e83da8dbf160c68446d78b06317a051c0a30a8633da051c54301450d2e1578739021e01bc3ab8c6b0a8639041a584450d62199c013824704e218e413789868d63025c332cb7d0cf50d2e037810f0a8639046358ecf085e0edc157845d1dce0bfe27182dd8c723c4474042af821e01bc01382931dd9043e15787fd05ba0abc037802705fe043c1a58d59229608d4686852904ae09a4672434b8166043e013806f0a860abc16e82ff1da639147788d1d076e108c8a582351d0a14a4087863085ff3bec0598d6285bb0abc3fe82dd0cae11442ae82af0892150c17f80b322963f8c1a583b70846199435886d7199a2ea4294812303591b5e27187a10b063302358c73919f233b43c08375117519966788d2b0d6e340a1a5cd3919e6349466384250f410bfe16e855d055e1124037834b1a2a346c1db8423229602543848fe31a02330c03b82fe86970b7432b855d055e11242a1806f004e0d2c8a58fe3012a1ac43698e830cca1d846c246d38bea097437688088d6309c47688e7d0202109427188d30c6119962948de0869701cc2ae84491c8638f421283b722963f8c04a8e31066335f438482ff8bea128417f42dd855e1ff42ae82af0892150c037802705ba0cc46ae8cfd084a452c7f18d310f42334a198c55d01660b762248ed71dea34842948fe31bee1d846ce42af80de0abc16e834b00de0abc05a82dd85ba3472157c2af0eae01bc013855d0cca195c39c8331016a02cc3588289072615f4361ca5715f228a2358ca730d850cc6358802700de1d5c302825f0a860abc33287390cae15743698a870afa0d7c33d8a57183a1ffc04a850d15f2402c15c8331141d1b4e358802700de150c15786650cae15740588ac70d8615f432482670da31ffc50346c38c0a097c33dc1570e5211142be902b11d919d633d8c468c9702c463942af80de0abc3258d1d016a303a325c0b305bb02c463742af8c960edc19c806f08a219d435882dd055e02d4606859589c6160c60042af86721574302825f18062b1c68d862f012a01b40fd88d903b640440a78e2b1c5e00ec0708ccf053e127408c83ef055e33620edc4e3180615741db81330b6221840ed8d0085bb02cc03986b10c9601bc2a186750e72195c1db8027016231b446c82dd1c5e0a7c1f790950bea316216ecc6d0cae1d5c60e84a1058a0b7404a87ff0e120ae4507900b14210b7608c827118b21d4c2ca42c5983a31b416e82c4872f0c041cb46b180de150c3588cef016a2ffa358c06f0a8602cc34dc0b1188d19d601386658cca19d233ecc73195e30b43d08c828ceb348405a8c128ccb02c40598c728c9701bc22344e5817e16120e6ce6b1cb639a42ad8624817b30946448037076e01cc0138ca70002317c0cd82110116139461d87f9039a02f43c946498afa051a321c2b9142118fe222872902ae08ec27790288c7b224c31f4229805e08a431e46379fa229a2318c461033617d412e8211090913de27b8f788c5f08a489b46259cd633dc7348ddb0ec2360230fc4e90a410cce667919881ab23ac487893b01aa24b20e4c1c90666187c3bd876b14b9187e19981c9146e1d8c51941af89be06bc26e4607827e04722fdcebb042e32d22fcc9450ec625222dbcf790ab63dfa2cac25d13d115be2af855d1e9513de89b8f7e86731a1c6ff833919111316222841909f213dc2db862a882b16544a24293994e090e0578d548407190c10141eb880e1052028c56f1789009e0138af3098a01440f585fb004e11141498243053d07ae013824303d517ae1c190ae85bf088c16f45b188561f4227fc4ff0b610aae2bd82aa840310c410045e988621e8a2ecc4311605175633088b2863b00d418e4497802e125a1ffc42f07fd10463688410886f10cc46b406b83e601aa19ec679086d0c0e181833c818f1fac0634299889e0a622e1c42911f516b62228624849f10ac12745998daa248a1b4c43114050b4610482d0814f082c053421588620da2004c20f0011056e10a815a834301cc0d042af88660aba19ec6050679165636b85988ad304dc2b440f581ea06122c5c57d0f6a137a2bfc57d09b907ae02884c5053e07ac01343558ae20d540ca457986161cf219bc393066d154e3ae8c68892f125c079c0f3099d0dfe2478ca885b70dfc15f406180b20b6c030454f9e82156c7a145258ab232da285c50b0ab6157c774450b9de21574773406180c2407c17c45059b863dd41b28f4289fb379c75a8d8d090e3a62262ca39004d10162028000866f28544fb83371469127e768813718cd) (ReplayFast.packedGroup 6 0x17e237805f0cb21ce42fa867680370294077806f03ee01bc05280270eae028c0648739003603bc76780ad006210bc1db86b103720002056c1e308de017c2228097004e1ca40ab81b31bde13ec34580ad160246dc0eb83ec83673a042fa872908de10bc03883b716fa111422e84ed0366205c72088910482131431d83f30a5616f42684259822a13b470e40a9908e36fa00dc0a501de006c03781f68037028c06480a5015203bc00d825900020edc39c8757004e10bc018806f037306e474041c38afa01b40fd858f046606520dccedb00e2117403d85f5042e06e40a088a902e620e43458025092e365437d8131010625044888f6d0f4906e610b85f51bde1a9c276812b0371006e12c80970e72070c00d81f78ffa31aa00dc46f00be000403d8757004e0efc481909306920ebc61d8c5f0ea63fcc18b81f714321dcc3be8a23143e188c00d41c384b2000404b81c303c710bc038846f000211141db845d00f63a042fa8217052e1e9440a81e309c237bc20f868b0bfe41fc1c286e2852f00c42178083025614fa0e1c42f00be117439c8757004e0efc48183490dc63a341d7875304a6058c0e181f70cfe0a5c71a8de509da45dc7e487a51b12213c0a890270a890a5e018842f08de111403d85f71bb606cc270841f0c461b9c0af4259812e18fc33241b3885e0edc3f98f1081df02a41db80a50192028c0d9800101de01bc6358ee71bc643642158def1b2a183c2728e80836702948a580ef00de31aa077c0a301520294064806f1d023b9c271850b06ea21844618d95026616c205bc753071a05f47b540a9814a01bc76740a581921ce40518757004e157432b80a9016e03bc3a9850d0e9a0e34178836f02fa1a7c3748f6b099e15f405240ef836602de0518757004e043c05b40a58eae1b0c50e89df12da29441c98395054e095c12c86cd01de029205bc0b70152032405182b323020a5a159c6570e720fbc52642978cae1ce405a855d08460a5c22e8c9709c60edc5798c4d0553160c62e429788ba017c237859f1f9e16f412986411d1a0f9c4468163097e21c42a340b781461d5c013810f016e06ce83380c8816f028c3ab8027021e02a406486570e72028c05a80b72302195c13c875718ee0e4c51b87fb076a036e186806c816f014c39c88e508ba452c19c8c8b09c61e14625858318b502a606480a30eae009c0d980a30eae009c087806f01b602a40d180c90cae1ce40518093004e242414b8095055202dc3db88a50f9a03f406782b91422401c16582d314ba0bec2e942a9812a01fc333862f1386230c03681b50c861d1214bc6570e72181412f914b052e2a1c036858f149a3a341f78c68852f452c32b855d0e722284526826f87de230c76e82b71b26059e27182608153032432b855d0e72028c3ab80270152043c80240a981b6032432b855d0e72028c3ab802700de3b44087842514ae02a48c08c6681532424137894902ce0254054843684df04cc4618d9082cf0cac09f8189031637ac4b88a3706e2059c1cb42318806150206dc0c90cae157439c80a30eae009c06d823103ba21cc1db842300de025462387fd021e43647188e4311c60cc2118c0db0192028c013914b046201bc62342318656195c302873901261d5c120805304621d4c80582a9091108c64e18231016e1eec40040db8192157439c80a30eae009c06d810f0cae4012131c26f138506ce833810f8ea60e3447b40db83ba036c302825f014601bc721810f118635f2087cb39091a2a7471f40db83ba21ca064c0a3004e03240878f47036600041c981dd1cde087406d8ca71bc643647118dc71d6213b409382b9062e40c463c834681b7000410e8393004e09e43ab84f7088a00045f28be301b61cdc6e340db885e00dc098841705721eb43d4873510521f0418a834f0d161c047118fc9017e058c06d905d093a104c15941b3821e009c13185b70365098e0138be517c619ea0d9c10f004e028c8a58ca701920774737821f1e8e3de427181b304c304cc5c48fc50b61077657980a28367230c6e3410f8192028c013860504be06cc08780b503ba09843fe86630aba02d413c875715561cdc64181a3185a0ae42be86d084c3009c8c08423016a09e4461867c83bb3c346488de321b2383c6dc82391d39043e08780b503ba09843fe8c5684c3198c2ae82790eae3f7c641839300a607bc119857d145108ce3fd83b483bb02d42118af31cea395c62b8de31bbe38e418b812f04160a5a087ce611fbe043a0d9c0c90c0a097c0518027229606cc05a8c91155619ec33180b5006e108c5558caf118601b4616858f09423a3464e83ef18460dda0d9c027014603248a580b515e6315a087c0b519210326013810f00de3bb202dc29d04c6098411d83ab054201ec11981dd07f2016c25a82a903661c64064410f81461d5c013855d069616e438b810f00de2e4c04b86eb0e5e1cde85b815103f6163c46e879f03191cbe04a81a31b3a0ae42be806d22ba27ea38dc57d13311c5e051802700de2bcc72446eb87de228477145b9804e16e4087842300de3bd404a862f18e6378c86c8df70dd6367474483171652434c89a45b9804e043c0378ef5012a39242dc8fdf18e516e60139137042e3a221a5c097004e0d2c31f8b930cf50d2e051914b08a21574013810f00de31cc77a84e311863674099848d0b62)) (q (ReplayFast.packedGroup 6 0x3dd40138f7f02e6459c7568ee9041a031420986f50c0e370c18a8b891f4a42ca02dc0a30026378c00d802700b601d46558cb5010245545308c28810305cc6f183ef1d1a326203ac0a30036004c02d808100de01d2040c0b502e60324746806f1dbe03141f7841322aa1bd46cc4075816a3bc202dcde3191a02d407140138036028c01380131e863dfc7ba8e1f0856045402d82350e1204bc03a8ca321b23f7c6e18e6b1d5a12848d180910a3101d67ba805b046a009c7bf834d1d59016e7ba842b076e452c65180311d5a009c7bf914b194604b402d8ee900ea08342fa80830f5a1e943cc8f9b102a1b6423c800b1ca243ea02dd14b1946009c7bf8bdb17b20a7402d8ead04a6246c73540138036028c0138081046a02740098393014a108c05b80cb1956389c86c8fdf1b9639cc75a81270572082434c40cb846a02740528423016e09e42af80cb21b23f7c0898d8d1bce1f744508ea4822708d41c9866304f21d5c0f182570d9209a45938ddd05a2228470a40cb8abe30fc06588c3185102de1c98cb51f1638b486c8fdf0abe1c2409784e91b9e39e43a88516814b323470590d91fbe36d472e82391d31004e01380a30036020404e8235014a195c05b8ef11956389c7ef823d1eca3ad47398013062e08441a48e16816f009c00d8081046a027405b80a508a6195c2af87090226379c03a812f09d205bc22490d91b1a3a1411e824e8227009c11a80a508a601dc2fa816f21b23f7c0aa8211036e37cc09784e9062e044a0dbcfdf174e08f44d989c103160ca44d082a1133a4574196899282df01bc63740b7a2b23d4c2b78f4b1c16109438484e9025e3a6428b8f5b10c1027605a823501c602dc04e816f00de3bc20b7c34d00de37ca05bc07f1f1638b42af87090bf619a2040c01b0146009c8a58339010232ac61f8bf5191a32d42af807509d2195c0378c6f016e3182065c7dd14de394464c40b7876e17d412b90731f220fbc2de859f1931020605a801b010202760378e848103032c22980b70146452c19c801b0eae009c2fa81dd01c60edc018809d04760eac14e81b7071a02044e1821302a902062fa84530e76020204ec0711de239146f982131f450206195876b02de0494040809d11ea0c047aa416f806205540cd821301061eb43d3879910aa3f34240816f04a60fbc11d86e31dbd05be48f89b3031223d44ae830102dd06de0db80811342027611d809d1de106de01883b700e2055410989a1010608ec3d281b71de105560378e4481c701bc76940cb8036032601380a4816f006c0138657014b01bc77d401b8eae009c064873908ba029400d865901c6032c05b81b900020e4c0f18155004e1d5c06487390036196422e80a501c6032c05b81b900020e4c0f1842f1d2d06e6222914b02ae06e454a8a9318be095c31e8c4f04820e0430883f30b521a5a0dcc027085e047474b8241041a098a065c0e30192006c32c8279014a1ce40518757004e05046f188390d161bec4a4903500020e4c0f18a3706a22844065890901a23092065c0010262362205bc0b7076e038c064801b0cb2029439c8757004e032c0dc80010726078c0aac02718be379486c81551b12049c4a48af9126906e68a58c3b18be01d427681b8819702dc1db80e30192006c32c80a508ba1ce40518757004e00c406580010726078c0138757088a00041118263072601fc0388279048e3794276812b01061e9440a85ed03ee1d4c2868af920160b8c19b81bf0c5507de13c8a3700a607bc11941e384f2095c376838d146e0c240f140cb81461d5c013810f014a038c064801b088a02dc1db80cb02ae196439c8949024a04446c440cb80e2196422e87390eae009c12b820d037218f413184ed0482376a05bc0e30192006c32c80a508ba1ce40518757004e2ef405b81411bc622a441c868b191236c437d894902620004191811d01960e0205bc0c900361964052845d0e7202dc6448fdf023902de0528e0909da032400d86590e72028c3ab802703ee00041c9812b016e3cec0568e9683ef13b403a865908ba1ce408e8e970482083446781b881c7032400d8659014a117439c80e306723f7c08e842b1d5603bc734411d9cb63a5c077c2570c79038e00d80a503ee00041c9811d0192196413c873901461d5c01380ef076e09646f18ca106f2138c3c08709117a218c89a85130246101424e85e501c61bec1a88a3684b3196439c825903663aac000855b0f0222f44319135087e436430741f7823a006c05280c922960ce46508c8909c60edc0ebcc5f036701dc0dc411d8192006c32c80a50e72028c3ab80270d0e06cc08e80010726088c89b81d703ee1d4c2868af90e9a402c17185e50d1e0b3c19b41f784f2009c51b83091d56078e13c825717e227a20ebc11d0002088c89b83b700e209640dc8eaa816f02dc4a48a37030e3a3208ec3b70cb21ce43ab802703c605cc09f811d1d56138c2ad81d70a1a1d3437c860683af3aac0b981d70266362437a841320b90476038865908ba1ce43ab802704ae08340dc863d09c2138c734811d04821bec4e141e3876e01c412c81b91d56196439c8757004e156c6f2812d021e075e4a48a57029e062c6c48a37050e09820dcc65908ba17d412b80a883671a1c077c0a51e82153c05280a30192006c271805f9d2e017c79d80ad8cb217d412b880d0875) (q (ReplayFast.packedGroup 6 0xa5e05d80a5223d09a62a8849303bb126c0df860d0d55029613480b303ba00cc05290f9007201e48c081131a810a0e112870d13660a0c4e041dd8a86077405d8269014a43e40598cf91a8a0a1e2ea85f11a1507760528269004602ec87c803900f2044c2718451016634440ee8cfe8507161c39840c789be031c26e427f8ada1ebc24a4269814a00cc134826b1e9109e62c18e9684d743e41354269814a09a487c8f7b04d700e403c811284d3029487c85430046138c05d82691a8633dc684845703b909a605280230072138c03c845f022639c40ee8eb284c700e403c811300da437c6e481fb003e05344564259826a0d92127c0491a1107762cd8037085a0edc0ee41bf8f1a0e0c3c341138b0e219c8838019018f124c07940a5818e00cc01180a5016a324c6458559088e2bcc62582210cc2161c40940a5818e19840118451014a00cc8b883b7017602d4059829f0c660fbc27182d710aa14bc60040c7814a008c063824f1942150c27180bb1816117c0398c4f0a76329c627859b017632a42c38a95152606fc4a59107022603dc715818f184a048c1b2424f818e02ec052803322e2008c0578d570a86091e05d80af1a9e0a7c038824f106a091a127c0bb113a467a123ccf714ee219a063c0a5006645c40118c891e823d2479d8071044e138c22380c71cb600bc11e87a517123a6c6d88137025a000470483ad02e6220211ed19f0be23a5a063cf3b044e01c45de80c71e8e140c3d28b89118636c2052c033004602942288661016a02cc11e80bb0a6e12642ac84e30e16161c01e88e117fe14ec3f18c12847b02d422884471916156423780c5186e3a340b184e322ea230c43787d718410296019802300b228e405180a5017604946278c0b0c6601cc22f84e30a761f8c6534125815e33dc2cd8e2b06f5029625d805922e232245de844708de3a34062848902c605e47048fc9113236c2022c1cb114d00ce2578023024a011405290650636411c8e686710246004405990e520aa356c67d8cd119ce1274212855909c600cc15c80bf0f8d08ee029806484531e2c287838f0321011605287fd0ae60294011812520aa12a40228079063643940918153003203cc2a880e70166357c2718352842f0f1c0598918814b04948728573007e12ec349849900da02948cc420f8166300208bc2d71d46045a092c20f008a04947c2868517be15cc0fa82f104270bbc46442118b02055c86a40618b0e441c3708060841f0494106d0e5223d082e2c087250eb108260ba83210c0d07f654980af15a907e621a8431194107de12588cc83c7052c65041a7857202fc0d3800283bb01dc2f8827f102d06fe380870d099a0eb400041258ae6049401190e50636054c0009065208e1ffc3fe91cd20aa170403c803f21be01b425480210bba03cc26e855103123dec7388dc91aae3894398870d057205a44b341b9893a06de000813103f9068e02b8055081d05be0898066829702bc6a7412985e207d2092c573024901862c38867007e229c0f38059095e1b542658b73081e1334071885d1fe2101c0304125a1ca4664089c05500da07ec0f384bb0d26333c464837e82231e945c4410d844e083c62f40e38e821e2a06ac025092d028e1108227189d01a617082b08047028c011804100d243e401c8b87012e01b486f80a583ea079c02a88c880d331bc0588d1d21ca1e52011c0a30046029405a80b30ffa01a2052c023014602d4059828311dd008e01180a3014a02cc6b28ae115be437c87c805700aa0322065c4cb0aa103264648802814b4604011c0a3004602d465940238146008c05a80b300d3323405d8c0e8047028c33085c3007e02d405984bb1542303c57980231186014c6298407185201a4789803303b2164c0248c6080c31b841f284652092130c2e685c50e2a1e341cf83a900c1028e7c080a51efa028c77480c91efe3d0c06585431cd5032e2f78655059a146a064cbdb17b21f8c4a690de8147028c7a140a5814a03248328e6a8193068c53d40b78f5a1eac8198fc306d102967748ca321ca0aba051c0bb1aa23ba40578ca2813b10cc114409184d63c8c4904081848e18b202dc125195e04a4621401b8b260f42009c757004e028c00d801300b62f6c7a18f7f00de3ba432c8091028213ec6f1817310721a2c8af8ca31b860c5437d842f0062020411a8393044604c449a873506120df41da8b53061e0ae42fc841501aa147c4a140919dd2387c0488ca3229643647ef82351b8639ac11c8eac8123387c0138f7f1dd210bc0188081046a088c09580830f5a1e642e88eac81032f6c5ec867a80b7004c051805b0282052a02dc0130036028c013805b0102024411a8663013a0e4c02987fd187e318410582570ba23f2c402829103b242dc61482392152314a04eccb51c5a43647ef8dcf1cf208e475d40918036004c02d806f0ffa31ba040c60504be452c550867a80b7006c051805b016a08d421480e3006201bc6f98e8500eb04ac10b83170bee020c12987ad0f4a23743cc8f9b02c6043202dc0b50026055c39480270c7e10a4222801b1be63bec02d85570a56138427781111196081c80d8d9880b7055c0888657103207e2009c01b0146004c6f1833900b63d0c7ba8ca3006201d411a813700de3ba41c9822301061eb441482df062a17946e186cf15e639aa03acde31946) (ReplayFast.packedGroup 6 0x1040bc8ca9155e2ab454e849882f302d45f58be9015e2a746ab40f9803a01640118027019603e4715803281f31b842c3843d0e421e1c0df874f0d42200a040c0b11a41007601180270c0a11e400e825f0102010407c8c93196e32f45578c9f0846196c1f7849900da230c087858f185e0f042ab857d090243dc65840f98102010405a801c8103008c302801d04be009c2c3855110ce0cf40d8843d0926133c07c8e2b006611143b8401d8046009c23c801d00823d845f58ca917d2020433d81c3091d02067a4842f07723e0401180271f0e01047bd84e3015e355c5798e7100fb160c759401d804e161c00e84450e4216d4831868100fa000437081b10aa2219c0df87870102124c24e874f0b26168426786a105ea079407c81a910b6048c033820703b200ac0bc83d11c1236c40d38e5a82f330ec61281a7189d01f6222858707660eb40ab84f917c2386200ec027003a00ce2c386e110ce06bc34786bd037e24c2012c6911a9d007601d8113003a38aa011c0230066010403e81790ffa038c7758ef3012e1f6c76a802521f23b82012c0930ab2138c1f7803900f22e342c381c11bea1f746cd814d2156203c1d890d7032e03c41d18024838300e403c8b8d027a203c1d890d701e202541b981c11b3505e6019807d0d0631c4872911c82db37ac2ec8e7c80fb00cc020826b00f9045e0a6816d101d03d62348e8081c715cc01c80790b0e01b42e080190bba031a061c15321ad00961b988ad004a03d203ec07d0066010408b8573012e01640718bb70416030c2694117804600cc020807d022e05e4114821118d908a608b80230066010403e817918d2025c1148c67150e0182114c0bb180601cc0c18229202105e6108817921ca025c349806082f3109c0bc8e2f02fa02ec7468af302e636440b186291f9237aa0bec0b100e2109c22884471a3640441db84e30ab204cc25082610a2a16947904179816208a41d68427012e161c86b902f032a04fc0b1822b0176014c0bc817d1b2237ac7e48629007a2dfa115c447053e346c2f9901105363362114c14f21ad081621a87a510c23a6c28c822d093a155472041b9829e065a08bc03318d601f40208023022e10d487290d71a32053c09f8d951fea1d1a08bcecf017634641088ecf1dce435c1db84350246053c09f8d951bde1d1c2d283dc8187101c20983b280fb00cc020802300fa030c25780c30b02045c63384470c2e2bcc1288998822f030c2578ece81ab00b481c40c381aa319c54380c281ab035404a811721ca0566213849f1da2138c2ac820110d63fa48b78af31c79045e05884271a36138c2ac8137040221ac7f4916f0a8633ba06acecf16fa030e04b8061807e07d417782f100c2232203ec07d017600cc04b80410186045c60180d5053e071415980352021045e30b8581022e016430c8998822f185c2c081b1059503561e380d4818700cc020807d017631ac30b8d1901860f1c04b80d5947208a2061c581052e06c4720407d81760edc01980950082008c06a845100fa030c3198c330bb23162061c0950c2e02c468d8cd90e1a1564334407d80fa035405d80c30ca611fc23e8159022e02c41024159812a06e430b8158837318cc27181c1202200ec08941598162346c386813702b233bc2c381b0822f1f8c33740c381aa02ec1e38095012e030c1f780e3053d030e3498097022e02c40dc8633045609fc0618c46822f346c601870d026e045a0dcc693012e02c4319870d04fe2d9434d80c38186404206ac42d01760edc04a8ee718d6346427181370062185c22f80830f4a02964d58e80806700cc05280d503721ff47a282b7816a323a0f2c57b0a4d06e605287fd037203540198af3088d03160a084fb02e603140f288dd080e172434041b9814a2cfc0dc80d5014a00cc15b80b519260844165c2510e350ade1108227189506e606a80a50066008c7a481b91a6e014c3c287fd22e23224113807b0b02005a03dc7fd191216040ab83ad1fee064c6d8816302e63f2470440178ffa322472d802f22e2000400b8e0900eb01d474b40179cb61ff4644807b028220e40b98017115106e6049803301aa02943fe8446802f005c6d840d583720352114c7e30b02219c06586e1087a12c42c681e7136a103c0df8523045106e60dc87fd014906e60dc80a5056e02ec1088498856f0adc0dc80bb014a0b2c24c8581147206c2159c54d05650b2e24c8c4904a2198405a8bff180a166c4db88670d1a1b043e48bfa856f02cc0dc42b38b02054483184b31ff21e0c26c818f07464622157c19123120ba41d0838a854f250c49f85351291057683184b302b906e60dc80d5814a1ff43f84017802e087c000825102620f64256915d114e0352150c59b17062e3a14ec5ef0a3506e605d80a50ffa0dfc05280bb0a8606e20d1c5811fee068c85a41b98ffa028c0dc8c0b189e0a5e2cd87fd0d1a236c433806d0d8e000424e81d905721ae20dcc42d006202bc67b859b0d1a236c43381b9199506c60f9803d0dc21e141398021018d029601980a5036245ec7a241dda30234f20d8c297036202ec05280b304d635a20e5c0570a59038e2c3855101961b84433843d098607742c3843d10ce1b8406587e303d2079c4da840f037e038c114814f1fe106c60528f8504d60a5a078c5870762063c0cb83a3199e1cf40d880f10395))))) (q (q (q (ReplayFast.packedGroup 6 0x1b2081c0010e6223a40978947050a0a3c1468929126e0a5448a40e3800a038c078d06514f5038e00280c3000a002c00780918aee1ff401c86e110ce243421e81af0d2a1af40894033894208541cd400f8aee00e403c8f991fc60534829808901e20922002c00b08e600cc00780410aee00147fe84450e421a042578001004e080a002cc6b1dce10cc0718441007e15dc5be804b01220014490816b0e7e1c4472085490b260a946ca8789093a0eb40db40e3867a3b3c6358ee70aee2df4025800101c6009c7768feb1bde0d34740400f8016003c654803302062a4c2b241038016003c654803312ca15dc54a8a931f42040c01d80fb07861b8443384b902261c4427386a90bc21aac2e388c882271b8426681bf136a20b2081c577152a2a4c071c6e1121a16ac0d7400f8066002c007812301c63ff427a80010802044a071c00f001611cc24781a10aee0eb4239809f089a04b40a5401b9ef204b4071400f8066002c239800f06fe12bc7fe800108e6040c24e82232256111c00d82aa801f002c239848f001e0cf4019400f801611cc24780330016003c4b285770dc2243421e81af0d2a16aa007c001044600cc6b3800b01f6033c2bb803308e6023c21e844706723e840388473076e00c404187a50f563f0c0e581d3029613a416688150a320f442f687010b2618ac0f5840b001e02bc56a85ca83a7118422c8d428397009c14941bd875a15dc0dc41ad825604c40d641b5826604b40d6c4a31b29068621f8feb0809044e09581311c4a3fac6e440e39c463fac6e3409f82ee2ae2047c44d1fd60f82019c08f006601047758c6b1dce08442578ecf0002185c433868d093a365409883d10712164c4088e408067023c019800b1f42038c6528ca9194212bc6448ca70bde19543708867093a146c04f8c4e81c7023c019800b08e6123c00584732236002c2398fa1048619542f780af1a9e12bc69b8867093a1b8428d8cf7013f1e140f981ca811f00cc005857108e603e4043808f18d62df404f83ad0dc2219c48691071f06133435984c10e3e10444da86ab0582168c2c6409f800204dc071408f801611cc07c803304e215c4298808f06560eb40898ca51816329c32a825b013d044e13882430c72027c32a911a813f277c4ea88fd0ac60c0443b90c1106206f2047c033001611cc138824d011e329462f869d194d023e000847308660fdc09b809f011e0352071cfa11db611cc68c804f1dda116477585ef086215c400086170e1a038c6ca80d50f5a1e9481988410dc2441c30e84bf0b261c8a071c61700023e8476d83b9086211cc68c8feb1bde13a40d08fe922de3a6c720803103763b3a04fc223086611cc04f8051034e020c0578031199633dc0dd8446813f11cc121408f848601463d690330ece447a019c00b0ae211cc2388849006603e4043874300a215ac15f841d081a0f12028cca102963b9a019c00b0ae22124238847301f21d0c01983ad16621b740438051057e1f7c709405188320144847408783fa025a019c00b08e603e459a8033019e141c0b0824d000200cc283800b010e3e1465487310ad1021e12680010a0e15c4424847108e61d0c04786030c02021c206803f07a606747f88a9323a60cea043c57108e611c43a1808f0832027c26480510c0621247d080871295023e15f82db07160642043c001019e141c34a8685177612f439981d48067002c2398033184a0f846ca40338a0e002c2b888491f4203ec01980870082012c4a5403381f600ec2b8816b096e0f3c26b840b1ff600cc0768598810f002c1e18571109211c4239837f0e86021c1d6814f0322245c00e8181211e0afa043c00b08e60dfc2258feb007615c4298843f0002093404780870432088c37b408f8ae22124239808f0fbe09b417582e503a61cf2047c8af1c26061c20e808e810f247447383a50ac500ce01d830b0622193200ec2c90921002e00e90f90015008e2fa82570f8a25a2005c023003a11247f18027001601043fe80e30065002e01189650046009c23c8113003a11245d4815302461ff47f18fdf0a52002c04340a7884a08a2005c449007202345d481530ffa3f8c7ef8529001600cc073400b82461ff400580a70ffa02cc8c081ac814f36cc6e58d831af2362c1db842309da160a005c20702a6048c3fe8039084a029c0da822b046a002c1db800d1c0d002e2fa82570b0612147328dd90016161211ac4e909c63852115c0331d5106d6212865b040e048c1dc81b507d208ac6eb86b71c1508ae1158b2b164e0b446ee41b58166048c11a8e331d323a7c68282b90ab2161c11d81b5140d08d61f7822b09f9029e21280a71b7a361c6ba8d7f09c600342c140a7884a029c114c3e915da2bc46b982d11ad9029e05991811981021e04382351e1a3cac78c822b1b55021e0438f4f1cea37347148eb7006a029a043c229010e00cc7b94087810e0fbc11584871c59021e7308e9d010e383a053c2b9014d08ae2ac84e307de0992114c0331ba5044e00e90f9022507966e18db11b02362422e81e484170c5c38141138046044c00e41ed9c463ac411c8e6e83cb0edc21585828383382474b81a9817e25a2089c4491752054c7ef852912ca000401c807904c6437c089804d1e9239c47598e25076e022a0d3c02f043e020a0bcc1ed153903e61bf8040803b008c4b2801d01f2) (ReplayFast.packedGroup 6 0x317c12a8509189e00f4022410d9946117c64483b70cbe45c4650870509c6064a085c10b000a197c8b880091f420164039875700020e4c1128707015e322465183b708be04340608c3b09da2b044198ca6818315f4002875701810436398840506f228d44a3818b14a9042e71780098126447c0a280af0012042c64a845b000a45c4644810d02ae2a4c2b8818f02f6060409c419181a2065a086c65f19421c140868ca1076e30942b88191187613a40c9419182ee04fc0688190824f1c14068410b828a001432f9171001215c403987570002275c1c982250e0e42f40578a93152a322461283b702ba30ec093806d037606f40c3830d052a035c1da918b0ad6329c12d8ac112c6042c4e941bd93420d5412841bb926a0c3415d415d8ae205dc3794145800a197c00485710a62033c0a281bb0a0e1c740ae80a311ea26cc2b080fc837700247f580050cbe45c40578c3b1912328464a84e9076e1c1422d819398be05a64d5887f1799051601d80050cbe15c43ab800107260894383813b237e120c83182a3080e414c35f872d0dde41b40c08da5039226841a185788277001406dc75721790026049911f22e200240578c3b19463254276845f02d2317c12a86130f664442004c00901b604fc0578a93194215f427d88b91196457c09cc5cf00d9034609c8363103623d448f80d1132504e648389c1128e03441ad8a0e81b700140048757015e32842be80c18282065c06d82ba812f00ec06040098126447c00480050272150c04b4139800a002428380930eae1b1c22380af19460de427183450b3604162a18c4e80130014004865f015e3292004c093223e024c00281050012048c22380af1946150c01d80a3189e166c5d082bc8013141c19c80af1876328c0048c5e820b1c1406785070eae04145e0813b093a12e40a28947120e02bc07e8ca306f21f2c3e9833514aa1f84455886909aa04e48198a5b06ba2a920a2c731028a1caa04fc7050a0e0bb428240978146025c0998c891946313c250800a812f02bc612409189361af483540618f0a007c163400f9c3e38246ed800b8b360af2002c00b000a0244007806100820c6c0918671239a1ff4239896501ce02cc6af8ceb118e35a2030c09f001615dc048800f0636048c33891cd0ffa00142398965087a01843428097156e2b744638aca813f002c00780050aee259421e80610166025a007c00f008202443fe8005001611cc87c85710b1202cc6a08d4d1abe33ac21183ef013e335414d831d02c621ea04fc4730ae22bac5748566801f002c0488005001e1814224825f1fc6027a07dcd05084a0fa2007c00b01221ff400781928123001400584730932002c00280910c0a097c07d8441007e0f542d382a50aee10f40ce873f0e221e1c3c486e507460cca07dc00b1f42002c239800501221a4c302825f013e181412f803b01f6084c0fa41af87de3e8414f409f8aca064a048c00b08e6447c04f8091035e002c239800520221a4c020804b1f420a7c0dd806118cd06ee2398c03006a07120d2c4ff01da07d204fc00b08e606bc34980410aee012c04f803f00da466400a88d903a2015465d840f0302333c372854b0835027e0058473000a02440d78fa1053e02c480880410aee111c2f981a502ee3abc0c78123013d069600280b1001611cc2f9804119b206fc0d282111a3506be00584730d26001424c912b00c2002c239911f000a002c2398499001600140d78473016a14dc108833f044a06de38d854304a106be002800b08e6126400585070122064a0d1c1771d5d064e2b886e1087a06bc34a85710dc2219c4868268812302440058193008215dc072c03b096e0f3c2f381bb11b209d407241938016024402081bd001611cc88f819300160244020800508e6111c349857700963fac07d81b707de06fc6368ff703460d7c0ef840e837f0254058809f025633620dbcfa10aa5064e0058473223e002c2398005012201042238feb0c1202547d0829f07de0bf404f80e38a86311a04fc617059a0ffa04dc3a7073a0be2048c091000a002c23981bd09310246005800508e61264048800b0aee0014239912b016a14dc34981511fee068c0c783a302f626d2048c00b08e60a240058473223e001405a82250cc2002c7f584731f42275c0598bfd0bd23002002c00b000a00e43fe809100823b9c04d8027089214a47ef8d3b1dda3f8c6f7860f1c82000474086a72346365405f88870631026e2bb87fd1dce003c6ca80e3163e054c33883ad1c823b3c04f81930c2a37bc0b1809a81c7003c3fe8ee71dd611cc68c800101c647342b98fd51bde3b6c103845b0bd23a02071ceeb0ffa3b9c3868d951d9e038c6f784e904b218540b5c5431c81038e2bb8588801f15dc0a68197075a003a048c0050ffa00e400580e3004e11242948d3b1fc600040488f7b1f0e389475981a91b9102462248fe312ca024208dc1c11e8d040e6bb8ccb1b62371c6c4842b08c2008a071c0050ffa002c23980e31f0a355c7bd8103239a15cc3388e251ec200041dc845b0bb23aca081c7fd1ef63e142188f4902063724250803502362c7c73882a11d65046e7a481031b921ff47bd8f85000223a409a811b1c4a13a41b2859b0a8639c208dc13d02ee046c00f90de82071ff47bd84731aae3e147f5814d1c4a040c58f8e711d660954588811383b2)) (q (ReplayFast.packedGroup 6 0x43e4059806d03b201d41f7810b19f2342c086c5f116a9042e1f7844f0cc6157c38284810172215446a8cec80eb33d403a8d0681eb33d46a28d27199200ce2cd80328017081c112822122fe33c2003c0070d06150c003800b18ce18a45b88009000a19740258757016234542398795147e3b5c08787390496270a005d1cf0012001432e80070016300c623806d021602e463487e31c5e31cc80885ef0606311c2cd832701ea31b2085c59b0cba155c2ae847b18de3efc5238fa1106a1774634884122821372005d1cf0012001432e8007016233bc116800b01720a7c7d08e2f0f2a05f407ac24b0e3502e6213844f07de3b2c8d4400b8496262a003c00700120adc3f88007800e02e45468a8b0012001433187570166301c495847308a215740bc8a3f00da321c648810f0b1e0ee42f7873911c6237452b82530afa18dc64540078172473c004800700b21f8c3c280b317fe304c4258c00800f150c05c91cf0016002421380050cc602cc14f806d17fe113c1f781d90442166c5b28fa7148e03d438280070bba210c29b83df097e15fa07ac4270cc6408c41b83f50c160f2c38090790a6d002e00480050cc61d5c00580b90166111c495855d151a2a2c63b8543038609441418c8a81b71cc44e040d78e0a1c1c63e400ba39e002c1128288801700240db800a817302d4004400ba39e002400287570e62002c33187052175002e05a8536801300140048eeb1d9e10b400587fd1dce1c1405c8b1f1c823a0430a8037022611a205cc00b00123bac2a180b905c2390205cc0010ffa3b9c767854300da045c72081d91b2a185415c831f0735002e05c8009001636546358ecf1dd63fd477591cf1a32035c773857d02ae10b45be804b00da232c0cb81e7013605c40bd874681af04cc250838902d5034e0998705171207843d5840310f902e6004800b1b2a3bac767842d18d6185c00080d50f5a1fbc036854303b2390430a824480170024002800b1d9e31ac0188eeb085a0184720861506be01b477381d9005b1c1407a401d805a0074773402d829e00ec382803500c23902005c00500123bac000870700763b3c216806d0a8607ec72083730c2a3a04353815a801300240058f45005a371405c80c18072054c3fe8f7717be1a1486f801f00ae01540fa809b0232065c0c68e210aae058c53740b980121ff40058f77005a00143ab80a980021cc438480011b8a150c73687ff110a024615c8249132d00b6002802d022d018e8968357028500b601c814d17be1a1401290df003e015c02a81f501c2026c0dc888109aa00b2022c7e51d5500d62cd83f5110623647ed8a7701c1002e002865f00121ff487c800b1e823cec3828431006a36c4022815322fe081c74b80d100ee17c45e6819710fe15c48d040458ffa3d04382865f0eae00043988393026a28d44a3818b030e29542a7847300da34dc14a80d6806b00243fe800b1e8210c400287050cbe00e403f80cf1fc6102c01a8b1f004a396c74b8907179a03f443f87cf1f961ee458a8255017100d60a68f410eae00043988393128e28d40978e09225a0d440a1400b801201140a98ba9081645fc58f800b085a473c002865f0ffa1d5c86f806d003e015c0ec8097006a02443828e6900c63aaa048c20701a206340cb90130aae15c4054809106ce0d6435d80d3023e0a043518624815328d414089e6812f10b46c08d8900eb00dc031c59b009101162a180050002197c00487fd0eae1cc4383822504922702005d1cf001200e40028fe3029a102c044800b004a437c00f805501c2037c1ad8357037222040a1857109aa0614016c38f02bd009601c814d01120d9c46c80de8017045c004c009001619146a9400b801201140029171044e00b40058157003a00942be80bb08e642146d88e091e8645b446540258cbe089c00e81570afa2b5456c8d37004a1c0461c849d00c6415c4a183890eea33dc49a839d0581018e61c849d15b22b5445c8063058233da031c89d0a35009666581570afa064200ec71d06bd002e0048045005a089c002865f22e2112c00e803b0e16002a00ec005003a009405d84730a9e3d046d88e090e0a187a012cd371a9e332c6709057004a1c14274848b17110076002813f003a02ec7a08db1024e429a00ecad515b234dc1bd859b0cd633da005c227000a197c038814f003a002c03180bb08e63d047048f3b1e861c14096823d213d018e3ab8d371a9e33840188705025a19a47ca8947118a156c2f7872b1aa21abc6aa400b9fd629845e0870f1a6e353c6a8849d001633da022c6a5181500b600280010e0e089432f9171001200b402c8fa102760114060806301763a346d88e0922da3d0a031cccb045e20cc6aa404583d2418c21082a2805b00140008707044a0e4c32f917100121d5c0228063012e18d40548d371b62382401680748153473c018889d1f29025e2be84fb0282457c842815d000235446658131128e24d41fe85eb099e0a9a031c001012e05442a6847319c204ac82f4045800a000438380da8013024c88f80091f4201cc049800522e2197c08580af15262a546448ca3076e117c0868045187613b40a287011872129c0318ca704b617bc054406382ae15f47d0805908da3e242318063055e132c04d41459f42328c61d84ed000a197c0c9404582ae02bc6448a951526197c27d88b922be) (ReplayFast.packedGroup 6 0x27f206bc3ef2362311a068c64b1a4100be0018007000a004c2398023004e18142b8802f007211242948d3b1fc602343108095040e03447668edd1bda39fc6c9855f09d2082a068c09501a217cc06e40d18142195c1dc827100e6013c0b2855f13be040412e80cf1b09028676b8ef51bee02846ce402f800e00140098571000611cc0118027088e0a7c1f780d1016231b40178c7281a30fbc6908d1b005f195c2af8a428007001c002801308e6008c7678e411db634641db8037009e00bc635842f01a211147fe80950cce06b404187ad0f4a1ea43f788410f8200dc239848300da40440ec82b90156000c24e83c9228223e2068c0231db63b3c0038005002611cc68c8c6b08b63b9c023c1b5085e0edc0138eed08e6346446c8047012a45bc025c7ad0f3220bc7404047804e3bb47028def09d20b72017c007007211242948d3b1fc606ac04a4023800e25940038027000a004c23980231ffa1ff40238663016a02cc144815d18260e4c5fe82711802095c18b802e808f001c01187fd000a004c7fe8473004e0004223829302ba011c6708c0b025610bc111803101061eb43cc85d11a11011e00280070026008c7fe815d004e11cc3fe82930cb200041c980af04b630ec5e58271005f274c19289d48047001c002801308e6009c01780b50166008c7ef8339088e0a7c29b8c13035e033c2af8f33224221547f58863106e2ff402384e9051204bc8da4023805e02cc0038005002611cc013804b007211242948d3b1fc6023410380b708a6034c21280d119be349c0118d0681a7338c6858cf91a5608e466640d1884a029c0678cdd1a0a0fa469240cf87de4552053ccc1014e331205bccfd1a62334c67482391a1d012e01780b5000a198c003801308e6111c29b81af0abe15c4521402f8a8600bc0038005002611cc0138757007211242948d3b17523f8c000817f12a609c4091804b0212040c38484a103da096c32c89e713ba403424d404b9aaa353c6708d0903a610ac011402f800e00140098473004e0ce4223829f076e00bc6278ca11816329c22d825b0cb201b446c81d900ee44840478e050095023e00081a1043a0e4c0ff9091052101de0138ca71fd6012e61d84e90dad00be0038005002611cc2238339004e02bc67b8d551a9e087c004802599962e243d687990d6a3422004c473004e35540e98d4f076e033c04784e90dbd001e00380f1001208340034011816a18ca004c543000e29ec00384af000e15cc0128011000e439433a8011001231a41818007004a236400890e51806013c22783b9000a31b4543865d009600fc06b81f5023230cc2889011077a3162004c00721ca0014012865d084e0044025803f0eae08b401780b10d26236468d855f0e0a00240fa81190bc63362012c0070ae6001c257800500223b9c3828c6b1c8208b45be804b000e00fc01286511dda0ab40fa8d95171204cc3d680b70fde102c03b80a58ae203b2012c00700223b6c46c90e51a32116c0028ee70e0a0ee463584351c8200bc1168b7d009600fc01281f5023237bc09684e9014a081203bcee71dd2142c271809d0a42000403b8d948023004400390e501a244bc00382210ae6034a06bc75701ae0022069c0050cbe034400384af21ca00442138757042e1c1400484bb01661a4c14f919911b20ee42278055100604645fe84e902d23002068c0b50021021e218865f01a62e2424e87ad1d7240cc2c9860a8023028c002865f0022092c4d64011800e12bc872801103c501de01f84b7029e0c4c75c80e1056a164c3898826804b1d5c00087070011004600287570cbe028c00384af0e0a00240fc90e5002200942ab857100ee048c09f81150a42145c6058c3b1946218405f821a80ef033c003919900ae006403680050eae12bc00490e503ee00fc068818d09761a4c0fd80ff049609ea012c007087a466402a8057000a1d5c257800921ca00fc125808703ea026c3ef827a8023001432f80a3000e0f1c1f888450fa603f412588f48013094406d40078226001c3fe8025000a00244368ed50fb6150c22a8e470ffa3bcc2af8b8d009600e487c8ee107de01dc7ed8857090210e486f805700aa07d4008815301362ea40c68407081a0e2a008ce470ffa3bcc3ab80110e62045c3848d9b0ffe0ae45004077806e1ff47798039092a0f340938d9a804b150c0028113000e00940048e3d0ffa3b44800865d10da43e476683b9089e047c8bf82071cfa01dc2f8819b0c3621fc7e5919f102a429476984e9062a0e646f5411f8ffa400432e87570e62025471e81171b221ffc0cc40258a860024002865d0226001c3fe886d21f204ec8bf8207004a390c76e8e83006e207a012c1531752102c8bf90f9000a19743fe855f0e0a437c036801f03b2050c1f780b9149600941ac811f0c8d050e71f8e7f006e166c234413ba1f219743fe8757012a1cc43838a4b022e0fbc6c987ff033238fa089c0090226001c09d80b303b904ee2a181130012001400391cf0cc61ff4436803921f202cc6a488511ab6113c1f780370abe120442a8837092a430c6688127893a437c0a691ae8227150c0028009000e044c05991810cc61ff43ab8d390e0a43e469a844f07721ff469c8acd159e21b401c88d903ea049c08c8d0519ba13a40b4412799e61ff46928731022e1ffc0cc88d08227473c33187fd10da))) (q (q (ReplayFast.packedGroup 6 0x2d542f88d06807b108c021864f089e00f466884951fb6215c01784810abe35a201ec4230086193c085802f19fe0434688401f8072193c0a68067003e038406f8013007a0fec2278cf516aa352201ec49d007205340448fe30816108c1db803d00c60d6c0dc85570902215441b90c3006e33ec676884d10c900f624e8423112a0c1c0cb8557090221544319023106e430c01b8cfb10f233c2009c42307de01b46a481d900e900460598006801f0bbc036818d0bae404c6fe4009800e003c00480b5191500260048003008605e4007800901260ce40038003016a24ac64384e30022009c33c8c91192602b462d40118006010c00886890ce6230c6108a8d00a6010c327878500da161c43384f303b2163c24e88dd032a094c1c883ad052231dc280880680232a3451f400f8012016c00480bb004e11cc003800f00a60ce400188c30cf2043c1db864f0f0a01b42ef85db016a325c54d8a97184e32ac6578cb118a20fbc39c837711be2924527890510aa214c2ce8597060a20dc27586db22160364451400f8012016c00480bb000e004419c800308e6230c33c864f004e004c01e80530f0a003a01eccb71852033c64c400f88e6009c009800f17ea138c01e86ad09c611cc0138bf5076e0fbc154915a807b0edc61781b31835004e64e8cb5185a0fbc87b82d6802302d4003400989e2001c0088009076e0ce400380030c9e02d405991210942004c0e38c130a862ffc14e911f0cf212648aa81af0b2a303a009c64f0fc619b46048499089e0fbc2af86ac801f157c2924009800e00440048339000e02d4059814f0076000c327870b21ae302424c844f07de01842af88d917fe1204070803723b10026003801100120ce40038027016a02cc60982890076000c3858c0907de19e4036854311b212640fd88ad0abe1c247998373024621541798bfc8013001c00880030c9e00ec3858007223e02d4059829f05120fbc11282b10a862ffa003c0072302000c0048007004e14a47ef803908923f8c69d80011752048c0078679011a189c87c90df0ffe013408483b712a610ac08180131cc639bc6ed83e91c69004e15c80130e123acc0458e24802709c44e7863903d9003e7a0811b1b6100260048f451a6e3d045de80070072000c02190f91e76150c036802f1cb607d446c85d70bb63d24344822100661c146d8800f02323a5c2ba8e08801f000439887ff01210026001864f0a8600247bb8d4f008a39a2004c0030086001c00987570d1201b42eb85db006600246e280c1015100260018043000e004c3ab868900da175c2ed803321be01540f381d911b2150c327800902a645fc04b8ba9040e1284203840d0516200c04d8119032e06342ab857102c629bc007400980261c140018043000e1d5c344806d0bae176c01981fb03b2150c01c864f00021cc41c980090492025c044808d134a04d409e840b03160ed40c3874b039a04542cd809e8067437c02a806d03f6079c00c88d9007201e47f1814d022e037c36280e1080e1034044835b110212ac145859101fe1aa411b88028027150c00380030086193c0098001022e00bc7bd8f851ce200cc6e4402fa1be015403681e721f2161c21e80c88027030c7598d571f0a1f947384009843a089473640078672001c0048f41002611cc2a78f4309c600bc013805f1e8d00be0018757177a010c51f8688802713c4004c003000e0ce41db8009017611cc01380131942328c65384e303ad004e2398027008605e423c864f00a6230c3c2802900263dd47358ead1efe370c35a8fa51711004e0098f791cd23aac012c73901dd004e014855b09c609840f28dc68013150c0048c0b000e0ce462780131816009c653825b08c232841db80030c9e23640128c5f0c7a160c39c84e91946381461d402580da07640138ca704b6118465083b70002009403b808f184900960138ca707b6328a009cc4f0006193c0098ca48013150c0a5802f004e001c14980af19ee087c0048fa11c5e3544665855b02cd002610f802503a600bc00180070672193c0048d510e721bc2017c5430672447c00180310c9e02bc0368cf703b2166c12740238146087c73640078672000c0218007004e008c7a48bbd1e8213c4029805b005e009c7a38f3b077211cc7a184e308f209e472d40238046016c028402f807a07bc03281df005d016e001804302f101460118473076e001c0138339000611e433c8af31ef63e1c7c08e7109c601f2017d03708ee2372011c007000619e41bf401b815e3422003c3390006010c01180071e8a3d1c7a08c89044e17bc03884f108e605e44618f431e7636c48cf8110800f000c011868910ce12743278007194a329c2f7851b0209001e8e7800700b21e1488f91cf01460492003d1cf0006008c34488670b0e12743278007003600f40b7401ba23600bc0d183e30a360e242f7805b003500be0518031000206841c48e9b1cde01447344007a39e000c34485870362001a011c003004602ec3368f48804703e4336800280271f9462f40078672447c27880af048e3542002cecf1dda34647738def1c823a041db842b09d218c2001c0050ae6000a002c003000e00147d080128007001c4b28543000e001400984730046000c01787fd088e0a7c0028007004e11cc3fe80d10cae0fbc7fe8095088a120c2d6901105a6035c0588cef04ce) (ReplayFast.packedGroup 6 0x10bc1db8ee7008e0bfc77440118482004200dc01b0016004a00dc01b0026001c001864f003a300c6388c6d0a86311c2cd802318d21f8c7d08e2f0d1231bc60e90d70ab2138c0918344804700dc0e28121017100762a1801b0026001c001864f01621f6c68d8cef045a166c80c8cc30076053c86b80850069006e009800b000e3b9c635801302d6001c77580030c9e185411690191b2a00740a781068027001c001801b002600a401285430afa19e40208095188e192460e82b900da1ffc0fd85df13f60aec26f89ff0a46008a012c029004a004c00380030036150c2be80950c9200c40588360806302c4661813100da0ffc2ef8da08053009400980070006006c33c8041004e00a46018c7318da3ccc8aa885510a6307441b88410076019c02c8c6921d212fc03685430bbe311c4d784da8053108c00186790082009c04a80b101a2150c68d8cef1e6604dc42a87a722dd004e0038003003619e40208027012a193c01283ef0026300c6398c6900b23e843c28c6f188e1b4c62c4013804a001c00d805d07de108c04a8003008600a42be843d08f602c414f806d0a8638bc3ff8019158a0d846778cc304ce175c2ef85db0026281406a8131120214e42c58a0919b2165c3d486e906ba1f0437e88a28053000c33c8041012a02c414f85431a3633bc7d0809d1a3900960038c6b085e006c0138eed1a3202542a18e410cce00942be81471b2a012c06a4025800e3b9c0138eed08c231ac0018679012a199c023836a8037009400d8007000600a463880e3012a193c1708b6515061c1c639866d093100a62a18007012a02c467787db02923402012c01b07de000c23380070c9e00946388c6900b21f8c3c2868918e6311c43385ef006e0b842cd849d20f50096012857d00360fbc00180070d0611ec14f80b10a8601b47178cef04ce176c8ae859b1409009600d83ef000e025400180430d260a7c2a1806d0fc638bc12881e70bae1a248ae83eb10ce032c24989b5081e32ec24d8387065d006e0018467000e31ac0038003012a3bac30b801b1dce34641db80250d121f8c76d804f0afa01b42a181fb06be06ac0a082ba804b001c775868d10ce150c6ca849d1c8204c41c4401b8062193c09b870d1af6020c7ca8eed0f5a1e943d583fb08061f8c336903310823f0c10085191db601041fa8557093a017c1e480e91c81001e2a18006802f088c3bf401183e616bc0f84007800e000c0218017002205e401e4011802e001c3fe800300360044012912f00061ff400d80250c9e1f8c0e380290092304c2fa825710961ad416c8c110fee16f433c888b209230546df846b181d0126001801b0ffa02cc01240298ffa083a012c64f18be313c60587e5194a009c653846105b216f433c904908d60092008c0b5002e004400dc0bb004e2282008c01700b2001c3fe80030052004433c837f00360f8c21787fd0006193c14986390bea02bc35a87990fee1eb444581a71b7e3544715815d20ad00a6001864f004e006c1f180492239005e00387fd0006193c0288017039e316c6448c4b190e0ee422784f1016624ac0148c9104ae18f439c8c930cf21604233824b0b0613b429e8533186e05cc4ab4029951a010c51f4017816a000c00387fd00a213c4239864f1e763d0c22b8017004e19e47a38f490e72047200bc003000e1ff402884f1118636c42398f430052119c00b868908ea0b9c82e916d1c110146003800300a202ec33c80458006010c0058044804b317c6278ca3194e0094654405180a2001c3fe80030c9e01841078063004e19e40328ffd038e02cc24c8bff1826009460740658ffa071c1078423076e02cc4a88c05181229b45ff8a7118260fbc01b86b505b2095c16885830ff216fc3fa82391fb6167425290c280c7083c125806507de018c059911f02ae0db45ff4065981231343f28c9a80c70fbc059911f067e05245ff406180a2001c3fe80030c9e317c6058c4f192a095402787e508b632940138679194e0dfc31e873919463ff432480bc80a3001c030800b0176000c33c805080c3001c3fe800300c202d432783e300c6009c33c8ffd05260dfc23c8639003602bc31e87391aa1018e00d911b009300c421785090b3609f40244061816a001c3fe80030c9e0004030829307c6074c008867906fe02bc68486f10a3a1ce4670815d1aa10186018842f0c9e009c33680f9015e447c67b8d090a121c1c2cd827d08d1017e2cd906080a3010c022c57d087a070a00bc0070b021ff48e7800309e619cc23384731e8601ec00b403d8ffa13c2011c76f1401004e22286810c4e263a008c7fd0006193c3448867093a0a4c88e80af053a33da005c57d0006010c0ab88cb032e0e74036813901ee25aa004c0a300463292003c0092302002487c80090072001c008800b004e11242948d3b011a081c0598d351a721c9c66e80fb1a49002e2a180030086001c0048011016634e469a844f159e19cc01c800b0026007e0a98ba9080e10340fa802f073a003c34440139a0a349412485e9011204f466e4011801200e400380030022009c22485291fbe34ec33c8fe3011a081c00980b301a5004e059801307de02dc053915519fe33ac688823901cd004e6938d4b19be33240d48d068023001c00880b305aa35142a1828719f100462a18009000e000c3278011003e004c01e8cf51a92)) (q (ReplayFast.packedGroup 6 0x148728965000219c401f8003008619b4156800d00222a1c03688d903ea176c08c8eb9093a0b12008c003000a00043388965000e4394004866d055a00342e1829f000e001487280010ce2085c001866d0532259432783b90166126488f8c0f0e0a138c0b4820e801b02d4020911f0a1602c48088d1b1a3a33bc38284e3045a1482004c005000e259401f800300860024005c68910ce161c88384a9087a04a42674009800a43944b280010ce2000c021866d055a00246548a95194a32846518c0b184a002c61d8443017e0d048698874801700fc46c811903e900260018005055a19b44b280091dd639047738ee900823654116855b09c61c142904009800a259400182ad0cda43940008671001202bc6658d531a9e021c6ab4001800243940024007800a00fc0038002800300142b98001000a000c02189650d1200bc0008003000a25940068688800300142578027000619b43988003000a0044000866d0082009c01f80430d2601b42a181f500320eec2eb85df0bb609442c88eb91e2603ac0ce82770e921022000c005007e000c0008007914e175c2ed9049080e3c4a000c003000a00444b280430002002c34440018006001400885430512001c00280030022000410b84af12ca19b439882ad04a24454059911f22421ffc5ff870d047d000600284af12ca000c3368731055a00440008ca1194a08943868013049a01aa009cc250002094462782b90ffe265a008c5c1001f176c0364007816a150c002896500fe00fc00180070d121d5c0b74007800a000c003803f008615c421e81a4800f0014257807f00060ab42028965002e001c2a480830f563f0c3d487c10f5a1fbc8198001007e193c0368015003207642ef85db018e3ae42ab849d001e39a40558dc0801f21e43658514801b010c005c587087a12bc01f9199002a0064072805700aa103c65d819702c205dc0ba8769018d001e21a91a6800b001c0098ecf001e0014006914b18ce10a4239802722b23b5c7698b7100a6000c021800b00223b4476684e307721e140368e3d0b1e23741298f111cf900360078027000e004c76b800508e63b4c7678095003600e43fe84490a524364768808d1bd639f46c88425026a081c00684e48037004c0038c67012a00142398ed3001e014c00186790f0a01040228e3d013a3b42009c0052302006c009800f004e00142398053000e000c021864f00160044461867900da019c02085df0056142c00e8c7318d200a4636401d80da014c3c28473169e108c00e848110aa216441b8891228a127426d84bf0daa163c46e8253003e125477a8ef10e7208c46df401f9b2e36746cc84e30e72150200ec47307de38fc1378ede80370044009800f004e00140038003118619e4020801b18e631a460e80cf008a31b200dc0070006003c33c8041000a11cc5a780950846014c021864f0f0a01b402281fb0bbe142c119801b07de120442a87a710c620dc3ad849d09b61b542c7818d024645bc721843702a9006e04a8edd1dbe0bdc89b4013800e31ac0038003001e19e402080051186365400984731dd2014c00587851dce142c72084e3019a0982009c007012a001c00284731dd2003c02980030f0a19e47208041008a0274773400f801e001c00291cf16e2000c0218a3f00da1a242c78e86801f00148e7800700223b341dc8ecf08e6024c3ca84511daa025400787fd1bc605b4768401180b60012007c005239e001c76683b9000a473c0038ed518ce0254767842716e211cc04987950006010c57988c302b228fc71e8d910afa031476b84171bd617bc2634005800a003c008914b088d00460038005012a004c76690f90021004e0028007001e009c76b8d150772013c22384490a523f7c7f18deb1c7a39f42dd8d9080230014223400f801e001c0028b710006010c2238039003d003e0038095000a3b3c0018043088e01b42a187fd005e045c8ae8e3d1da201043988d910abe1c2415c8135141624bc2b88189027a20fc4b34005800a00443fe8039076e001c001804321f2150c01790df008201340078605004e11242948d3b04e23f8c0468095040e189c00d83ef01ba01cc009816480370b0c71f40138e120fbc050915513b209746c2400f8022437c02a80570006010c01780390d12004c0a98ba9080e103414581f50136003a009c0030086004403685d70bb600bc3448033000e01042a190f9000a1ff432780950ffe1cc400987db1a3603d467783ef00d1004e00e80730026391c7218e3f1afa060c2af83ef1c8a15c4522401380260ae400d401d8e0e1c24779401b940228341f785fc8027366c6cb80231b25001600887fd0072001c2a18013004e14a469d80050129004e00380110a86390401b800300da0764021802f00821ff4773842b1dd618540164011800e004c00d801d0016004400186790082009c0218025150e31b46398c47006e00a46348fa100da38bc2eb8c1d07d6412425084cb08260b1410489b480530fbc0678f33183a236442a803b029e475c07040258846000c33c8041004e009402c8fa1010202c468d8d1d1c56076c80840258846193c0588d1b1a42345c2af80cf08a60fbc2408cc310aa00ec0a788d9106e466c070401d800e006c0098d19004e3bb42308c6b085e0edc0088e41003a111439481570afa14ac27082dc803b34640138eed08c2) (q (ReplayFast.packedGroup 2 0x1c2398005000219c401f800300861a4c0fa84ff014900262bb8001075a11cc0028671007e000c021869321a207d2003c007000a2594000803f0006010c00481f30f0a16cc2aa827307ae00847eb8d291e2612a416080f306ce0d5c205840d0aa21a240cf86fe801300140038965007e000c021800b0012) (ReplayFast.packedGroup 0 0x9900de00140018001001e22c2000c007001200144b280030d12)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33182 : (runProg 6 (evenMask 217) (s33182,get4 s33182 0) p33182).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H4_R1_H2_R1_H2_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z892 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1367 := (m.upC 26 0 [24, 30] (by decide))
  have Z1368 := (m.upC 26 0 [24, 18] (by decide))
  have Z1372 := (m.upC 26 0 [30, 10] (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [27, 24] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1383 := (m.upC 26 1 [24, 30] (by decide))
  have Z1384 := (m.upC 26 1 [24, 18] (by decide))
  have Z1385 := (m.upC 26 1 [24, 10] (by decide))
  have Z1387 := (m.upC 26 1 [30, 18] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1389 := (m.upC 26 1 [30, 58] (by decide))
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
  have Z1391 := (m.upC 26 1 [18, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1893 := (m.upC 36 1 [37, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1897 := (m.upC 36 1 [38, 4] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1902 := (m.upC 36 1 [44, 4] (by decide))
  have Z1903 := (m.upC 36 1 [52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [4] 1 0 (by decide))
  have Z4181 := (m.poolC true [13, 61] [4] 0 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [4] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4573 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4585 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4657 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4717 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [24, 58] 1 0 (by decide))
  have Z5882 := (m.poolC false [6] [24, 58] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [24, 58] 0 1 (by decide))
  have Z5906 := (m.poolC false [23] [24, 58] 0 1 (by decide))
  have Z5946 := (m.poolC false [54] [24, 58] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 6] [24] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 6] [58] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [24] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [58] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6077 := (m.poolC false [5, 45] [24] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 45] [58] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6093 := (m.poolC false [5, 54] [24] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6101 := (m.poolC false [6, 9] [24] 0 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6105 := (m.poolC false [6, 12] [24] 0 0 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6113 := (m.poolC false [6, 17] [24] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6117 := (m.poolC false [6, 20] [24] 0 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [24] 1 0 (by decide))
  have Z6121 := (m.poolC false [6, 23] [24] 0 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6123 := (m.poolC false [6, 23] [58] 0 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6125 := (m.poolC false [6, 29] [24] 0 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [58] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6137 := (m.poolC false [6, 39] [24] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6139 := (m.poolC false [6, 39] [58] 0 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6145 := (m.poolC false [6, 45] [24] 0 0 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 46] [58] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6165 := (m.poolC false [6, 63] [24] 0 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [58] 0 1 (by decide))
  have Z6169 := (m.poolC false [9, 12] [24] 0 0 (by decide))
  have Z6170 := (m.poolC false [9, 12] [24] 1 0 (by decide))
  have Z6171 := (m.poolC false [9, 12] [58] 0 0 (by decide))
  have Z6177 := (m.poolC false [9, 17] [24] 0 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [24] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [24] 1 0 (by decide))
  have Z6185 := (m.poolC false [9, 23] [24] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [24] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 29] [24] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6197 := (m.poolC false [9, 34] [24] 0 0 (by decide))
  have Z6201 := (m.poolC false [9, 39] [24] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6221 := (m.poolC false [9, 53] [24] 0 0 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6225 := (m.poolC false [9, 54] [24] 0 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6245 := (m.poolC false [12, 23] [24] 0 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6261 := (m.poolC false [12, 39] [24] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6273 := (m.poolC false [12, 46] [24] 0 0 (by decide))
  have Z6274 := (m.poolC false [12, 46] [24] 1 0 (by decide))
  have Z6275 := (m.poolC false [12, 46] [58] 0 0 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6285 := (m.poolC false [12, 54] [24] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 20] [24] 1 0 (by decide))
  have Z6353 := (m.poolC false [17, 23] [24] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [58] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6369 := (m.poolC false [17, 39] [24] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 46] [24] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6393 := (m.poolC false [17, 54] [24] 0 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6401 := (m.poolC false [20, 23] [24] 0 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [24] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [58] 0 1 (by decide))
  have Z6405 := (m.poolC false [20, 29] [24] 0 0 (by decide))
  have Z6406 := (m.poolC false [20, 29] [24] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 33] [24] 1 0 (by decide))
  have Z6417 := (m.poolC false [20, 39] [24] 0 0 (by decide))
  have Z6418 := (m.poolC false [20, 39] [24] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 39] [58] 0 1 (by decide))
  have Z6426 := (m.poolC false [20, 45] [24] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 53] [24] 1 0 (by decide))
  have Z6441 := (m.poolC false [20, 54] [24] 0 0 (by decide))
  have Z6442 := (m.poolC false [20, 54] [24] 1 0 (by decide))
  have Z6449 := (m.poolC false [23, 29] [24] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 29] [58] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 34] [24] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 45] [24] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6473 := (m.poolC false [23, 46] [24] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6481 := (m.poolC false [23, 53] [24] 0 0 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6485 := (m.poolC false [23, 54] [24] 0 0 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6489 := (m.poolC false [23, 63] [24] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [24] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [58] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [58] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [58] 0 1 (by decide))
  have Z6501 := (m.poolC false [29, 39] [24] 0 0 (by decide))
  have Z6502 := (m.poolC false [29, 39] [24] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 39] [58] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 39] [58] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 46] [24] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 46] [58] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 53] [58] 0 1 (by decide))
  have Z6525 := (m.poolC false [29, 54] [24] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6561 := (m.poolC false [33, 54] [24] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6569 := (m.poolC false [34, 39] [24] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6609 := (m.poolC false [39, 46] [24] 0 0 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6621 := (m.poolC false [39, 54] [24] 0 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6625 := (m.poolC false [39, 63] [24] 0 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6665 := (m.poolC false [45, 54] [24] 0 0 (by decide))
  have Z6701 := (m.poolC false [53, 54] [24] 0 0 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 45] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 20, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 29, 46] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 33, 46] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 34, 46] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 34, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 45, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 45, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 46, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 46, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  intro h8 h52 h68 h80 h85 h108 h116
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u72 := (R u8 Z353 8)
  have u76 := (R u108 (R u80 (R u68 Z609 68) 80) 108)
  have u16 := (R u80 Z777 80)
  have u27 := Z1360
  have u91 := Z1361
  have u100 := (R u116 (R u108 (R u68 Z1864 68) 108) 116)
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s33182 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3533,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1065,(R Z5615 u100 100),Z1065,Z1065⟩,⟨(R u37 Z1883 37),(R Z6888 u85 85),(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨(R u101 Z2738 101),Z7348,(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨(R u8 Z261 8),Z3811,(R u8 Z261 8),(R u8 Z261 8)⟩,⟨(R u8 Z1209 8),(R Z6050 u85 85),(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨Z2032,Z6989,Z2032,Z2032⟩,⟨Z2901,(R Z7570 u85 85),Z2901,Z2901⟩⟩,⟨⟨(R (R (R Z590 u4 4) u16 16) u44 44),(R Z4984 u76 76),(R (R (R Z590 u4 4) u16 16) u44 44),(R (R (R Z590 u4 4) u16 16) u44 44)⟩,⟨(R u27 Z1400 27),Z6197,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u101 Z2317 101),(R Z7095 u85 85),(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨Z3158,Z7686,Z3158,Z3158⟩⟩,⟨⟨(R u80 Z760 80),Z5426,(R u80 Z760 80),(R u80 Z760 80)⟩,⟨(R u91 Z1585 91),Z6470,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u80 Z2477 80),Z7207,(R u80 Z2477 80),(R u80 Z2477 80)⟩,⟨Z3288,Z7811,Z3288,Z3288⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3598,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1108,Z5696,Z1108,Z1108⟩,⟨Z1905,Z6907,Z1905,Z1905⟩,⟨Z2784,Z7374,Z2784,Z2784⟩⟩,⟨⟨Z319,Z3854,Z319,Z319⟩,⟨(R Z1253 u72 72),Z6084,(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨Z2135,Z7010,Z2135,Z2135⟩,⟨(R u121 Z2941 121),(R Z7597 u85 85),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z670,Z5100,Z670,Z670⟩,⟨Z1476,Z6262,Z1476,Z1476⟩,⟨Z2369,Z7116,Z2369,Z2369⟩,⟨Z3198,Z7709,Z3198,Z3198⟩⟩,⟨⟨(R Z878 u85 85),Z5460,(R Z878 u85 85),(R Z878 u85 85)⟩,⟨(R u80 Z1640 80),Z6500,(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u116 Z2568 116),Z7239,(R u116 Z2568 116),(R u116 Z2568 116)⟩,Z3339⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3642,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1139,(R Z5768 u100 100),Z1139,Z1139⟩,⟨(R u101 Z1937 101),Z6929,(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨Z2831,Z7504,Z2831,Z2831⟩⟩,⟨⟨(R u65 Z434 65),Z4123,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1344,Z6121,Z1344,Z1344⟩,⟨(R u108 Z2197 108),(R Z7040 u85 85),(R u108 Z2197 108),(R u108 Z2197 108)⟩,⟨(R u121 Z2980 121),Z7635,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R u80 Z701 80),Z5171,(R u80 Z701 80),(R u80 Z701 80)⟩,⟨Z1515,Z6370,Z1515,Z1515⟩,⟨Z2403,Z7136,Z2403,Z2403⟩,⟨Z3241,Z7742,Z3241,Z3241⟩⟩,⟨⟨Z930,Z5504,Z930,Z930⟩,⟨(R u101 (R u65 Z1698 65) 101),Z6561,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R Z2616 u52 52),Z7266,(R Z2616 u52 52),(R Z2616 u52 52)⟩,Z3415⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3742,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1180,Z5872,Z1180,Z1180⟩,⟨(R u37 Z1974 37),(R Z6966 u85 85),(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨Z2875,Z7529,Z2875,Z2875⟩⟩,⟨⟨(R Z507 u76 76),Z4657,(R Z507 u76 76),(R Z507 u76 76)⟩,⟨(R u91 Z1378 91),Z6152,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2276,Z7060,Z2276,Z2276⟩,⟨(R u116 (R u108 Z3095 108) 116),Z7657,(R u116 (R u108 Z3095 108) 116),(R u116 (R u108 Z3095 108) 116)⟩⟩,⟨⟨Z722,Z5221,Z722,Z722⟩,⟨Z1540,(R Z6426 u85 85),Z1540,Z1540⟩,⟨(R (R Z2457 u16 16) u44 44),Z7164,(R (R Z2457 u16 16) u44 44),(R (R Z2457 u16 16) u44 44)⟩,⟨Z3269,Z7775,Z3269,Z3269⟩⟩,⟨⟨(R u116 Z1019 116),Z5573,(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨Z1788,Z6621,Z1788,Z1788⟩,⟨(R u116 (R Z2694 u100 100) 116),(R Z7320 u85 85),(R u116 (R Z2694 u100 100) 116),(R u116 (R Z2694 u100 100) 116)⟩,Z3452⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3551,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1096,Z5635,Z1096,Z1096⟩,⟨(R u101 Z1890 101),Z6892,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨Z2758,Z7354,Z2758,Z2758⟩⟩,⟨⟨(R Z294 u72 72),Z3817,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R u8 Z1217 8),Z6058,(R u8 Z1217 8),(R u8 Z1217 8)⟩,⟨(R Z2061 u72 72),Z6993,(R Z2061 u72 72),(R Z2061 u72 72)⟩,⟨Z2909,(R Z7576 u85 85),Z2909,Z2909⟩⟩,⟨⟨Z630,(R Z5053 u76 76),Z630,Z630⟩,⟨(R u91 Z1422 91),Z6210,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2330,(R Z7099 u85 85),Z2330,Z2330⟩,⟨Z3174,Z7692,Z3174,Z3174⟩⟩,⟨⟨(R u80 Z807 80),Z5431,(R u80 Z807 80),(R u80 Z807 80)⟩,⟨(R u91 Z1592 91),Z6481,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u80 Z2481 80),(R Z7219 u85 85),(R u80 Z2481 80),(R u80 Z2481 80)⟩,⟨Z3314,Z7834,Z3314,Z3314⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3603,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1112,Z5734,Z1112,Z1112⟩,⟨(R u37 Z1909 37),Z6912,(R u37 Z1909 37),(R u37 Z1909 37)⟩,⟨Z2797,Z7386,Z2797,Z2797⟩⟩,⟨⟨(R Z349 u72 72),Z3863,(R Z349 u72 72),(R Z349 u72 72)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z6094,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u108 Z2145 108),Z7015,(R u108 Z2145 108),(R u108 Z2145 108)⟩,⟨(R u121 Z2945 121),(R Z7604 u85 85),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z678,Z5113,Z678,Z678⟩,⟨(R Z1498 u85 85),Z6274,(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨Z2378,Z7120,Z2378,Z2378⟩,⟨Z3204,Z7720,Z3204,Z3204⟩⟩,⟨⟨Z905,(R Z5466 u100 100),Z905,Z905⟩,⟨Z1645,Z6504,Z1645,Z1645⟩,⟨Z2574,Z7245,Z2574,Z2574⟩,Z3375⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3663,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1143 u85 85),(R Z5778 u100 100),(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨(R u101 Z1941 101),Z6948,(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨Z2855,Z7510,Z2855,Z2855⟩⟩,⟨⟨(R u65 Z447 65),Z4183,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1352,Z6125,Z1352,Z1352⟩,⟨(R u108 Z2203 108),Z7044,(R u108 Z2203 108),(R u108 Z2203 108)⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7641,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z706,Z5189,Z706,Z706⟩,⟨Z1522,Z6390,Z1522,Z1522⟩,⟨Z2409,Z7142,Z2409,Z2409⟩,⟨Z3252,Z7747,Z3252,Z3252⟩⟩,⟨⟨Z934,Z5508,Z934,Z934⟩,⟨Z1726,Z6572,Z1726,Z1726⟩,⟨(R u116 Z2626 116),Z7271,(R u116 Z2626 116),(R u116 Z2626 116)⟩,Z3432⟩⟩,⟨⟨⟨(R (R (R u68 Z190 68) u72 72) u100 100),Z3747,(R (R (R u68 Z190 68) u72 72) u100 100),(R (R (R u68 Z190 68) u72 72) u100 100)⟩,⟨Z1193,Z5906,Z1193,Z1193⟩,⟨(R u101 Z1988 101),Z6973,(R u101 Z1988 101),(R u101 Z1988 101)⟩,⟨Z2888,Z7540,Z2888,Z2888⟩⟩,⟨⟨(R Z511 u76 76),(R Z4910 u76 76),(R Z511 u76 76),(R Z511 u76 76)⟩,⟨(R u91 Z1383 91),Z6166,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u37 Z2285 37),Z7066,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨Z3105,Z7662,Z3105,Z3105⟩⟩,⟨⟨Z739,Z5266,Z739,Z739⟩,⟨Z1547,Z6449,Z1547,Z1547⟩,⟨Z2464,Z7171,Z2464,Z2464⟩,⟨Z3273,Z7786,Z3273,Z3273⟩⟩,⟨⟨Z1026,Z5583,Z1026,Z1026⟩,⟨(R Z1814 u100 100),Z6626,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u116 (R Z2698 u100 100) 116),Z7332,(R u116 (R Z2698 u100 100) 116),(R u116 (R Z2698 u100 100) 116)⟩,Z3489⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3572,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1100,Z5649,Z1100,Z1100⟩,⟨(R u101 Z1894 101),Z6898,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2766,Z7362,Z2766,Z2766⟩⟩,⟨⟨Z298,Z3824,Z298,Z298⟩,⟨Z1223,Z6068,Z1223,Z1223⟩,⟨Z2086,Z6999,Z2086,Z2086⟩,⟨(R u121 Z2932 121),(R Z7583 u85 85),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z642,Z5072,Z642,Z642⟩,⟨(R u91 Z1429 91),Z6225,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2348,(R Z7106 u85 85),Z2348,Z2348⟩,⟨Z3186,Z7697,Z3186,Z3186⟩⟩,⟨⟨(R u80 (R Z826 u76 76) 80),Z5437,(R u80 (R Z826 u76 76) 80),(R u80 (R Z826 u76 76) 80)⟩,⟨Z1606,Z6486,Z1606,Z1606⟩,⟨Z2537,Z7228,Z2537,Z2537⟩,⟨Z3319,Z7847,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3619,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1121,Z5741,Z1121,Z1121⟩,⟨(R u37 Z1913 37),Z6918,(R u37 Z1913 37),(R u37 Z1913 37)⟩,⟨Z2803,(R Z7489 u85 85),Z2803,Z2803⟩⟩,⟨⟨(R u8 Z357 8),Z3874,(R u8 Z357 8),(R u8 Z357 8)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z6101,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u108 Z2155 108),Z7026,(R u108 Z2155 108),(R u108 Z2155 108)⟩,⟨(R u57 Z2951 57),(R Z7610 u85 85),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z688,Z5127,Z688,Z688⟩,⟨Z1504,Z6285,Z1504,Z1504⟩,⟨Z2382,Z7126,Z2382,Z2382⟩,⟨Z3208,Z7725,Z3208,Z3208⟩⟩,⟨⟨Z910,Z5489,Z910,Z910⟩,⟨(R u80 Z1651 80),Z6516,(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨(R u116 Z2581 116),Z7249,(R u116 Z2581 116),(R u116 Z2581 116)⟩,Z3382⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3670,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1147,Z5819,Z1147,Z1147⟩,⟨(R u37 Z1960 37),Z6953,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨Z2861,Z7514,Z2861,Z2861⟩⟩,⟨⟨Z471,Z4363,Z471,Z471⟩,⟨Z1357,Z6134,Z1357,Z1357⟩,⟨(R u108 Z2250 108),Z7050,(R u108 Z2250 108),(R u108 Z2250 108)⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7646,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R u80 Z710 80),Z5209,(R u80 Z710 80),(R u80 Z710 80)⟩,⟨Z1527,(R Z6402 u85 85),Z1527,Z1527⟩,⟨Z2431,Z7147,Z2431,Z2431⟩,⟨Z3260,Z7760,Z3260,Z3260⟩⟩,⟨⟨(R u91 Z964 91),Z5526,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1737,Z6592,Z1737,Z1737⟩,⟨Z2639,Z7286,Z2639,Z2639⟩,Z3437⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z3754,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨(R Z1197 u85 85),Z6031,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R u101 Z1998 101),Z6979,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R u116 Z2892 116),Z7545,(R u116 Z2892 116),(R u116 Z2892 116)⟩⟩,⟨⟨(R u91 Z550 91),(R Z4953 u76 76),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u91 Z1388 91),Z6171,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u37 Z2296 37),Z7084,(R u37 Z2296 37),(R u37 Z2296 37)⟩,⟨(R u121 Z3136 121),Z7673,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨(R u80 Z751 80),Z5309,(R u80 Z751 80),(R u80 Z751 80)⟩,⟨(R u27 Z1559 27),Z6456,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u108 (R u80 Z2468 80) 108),Z7177,(R u108 (R u80 Z2468 80) 108),(R u108 (R u80 Z2468 80) 108)⟩,⟨Z3277,Z7795,Z3277,Z3277⟩⟩,⟨⟨(R u116 Z1030 116),Z5596,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨(R (R (R Z1844 u4 4) u44 44) u52 52),Z6701,(R (R (R Z1844 u4 4) u44 44) u52 52),(R (R (R Z1844 u4 4) u44 44) u52 52)⟩,⟨(R u37 Z2710 37),Z7337,(R u37 Z2710 37),(R u37 Z2710 37)⟩,Z3496⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3579,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1104,Z5662,Z1104,Z1104⟩,⟨(R u101 Z1901 101),Z6903,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2776,Z7368,Z2776,Z2776⟩⟩,⟨⟨(R u8 Z308 8),Z3835,(R u8 Z308 8),(R u8 Z308 8)⟩,⟨Z1245,Z6078,Z1245,Z1245⟩,⟨(R u121 Z2109 121),Z7004,(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R u121 Z2936 121),(R Z7592 u85 85),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z665,Z5090,Z665,Z665⟩,⟨Z1461,Z6248,Z1461,Z1461⟩,⟨Z2354,Z7110,Z2354,Z2354⟩,⟨Z3193,Z7703,Z3193,Z3193⟩⟩,⟨⟨Z830,Z5443,Z830,Z830⟩,⟨(R Z1629 u16 16),Z6491,(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨Z2558,Z7233,Z2558,Z2558⟩,Z3326⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3635,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1135,Z5750,Z1135,Z1135⟩,⟨(R u101 Z1933 101),Z6923,(R u101 Z1933 101),(R u101 Z1933 101)⟩,⟨Z2824,(R Z7499 u85 85),Z2824,Z2824⟩⟩,⟨⟨(R (R u8 (R Z375 u4 4) 8) u16 16),Z3886,(R (R u8 (R Z375 u4 4) 8) u16 16),(R (R u8 (R Z375 u4 4) 8) u16 16)⟩,⟨Z1324,Z6113,Z1324,Z1324⟩,⟨(R u108 Z2159 108),Z7034,(R u108 Z2159 108),(R u108 Z2159 108)⟩,⟨(R u121 Z2976 121),(R Z7624 u85 85),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R Z692 u16 16),(R Z5153 u100 100),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨Z1509,Z6356,Z1509,Z1509⟩,⟨Z2392,Z7131,Z2392,Z2392⟩,⟨Z3219,Z7732,Z3219,Z3219⟩⟩,⟨⟨Z922,Z5497,Z922,Z922⟩,⟨(R u37 (R u1 Z1672 1) 37),Z6526,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2586,Z7255,Z2586,Z2586⟩,Z3395⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3694,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1155,Z5851,Z1155,Z1155⟩,⟨(R u37 Z1970 37),(R Z6959 u85 85),(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨Z2868,Z7521,Z2868,Z2868⟩⟩,⟨⟨Z481,Z4480,Z481,Z481⟩,⟨(R u27 Z1367 27),Z6140,(R u27 Z1367 27),(R u27 Z1367 27)⟩,⟨(R u108 (R Z2272 u76 76) 108),Z7056,(R u108 (R Z2272 u76 76) 108),(R u108 (R Z2272 u76 76) 108)⟩,⟨(R Z3074 u52 52),Z7651,(R Z3074 u52 52),(R Z3074 u52 52)⟩⟩,⟨⟨Z714,Z5216,Z714,Z714⟩,⟨Z1535,(R Z6410 u85 85),Z1535,Z1535⟩,⟨Z2437,Z7158,Z2437,Z2437⟩,⟨Z3265,Z7770,Z3265,Z3265⟩⟩,⟨⟨Z989,(R Z5549 u100 100),Z989,Z989⟩,⟨Z1763,Z6610,Z1763,Z1763⟩,⟨(R u116 Z2682 116),Z7311,(R u116 Z2682 116),(R u116 Z2682 116)⟩,Z3445⟩⟩,⟨⟨⟨(R u101 (R u65 Z227 65) 101),Z3775,(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨Z1201,Z6038,Z1201,Z1201⟩,⟨(R u8 Z2020 8),Z6983,(R u8 Z2020 8),(R u8 Z2020 8)⟩,⟨(R u116 Z2896 116),Z7559,(R u116 Z2896 116),(R u116 Z2896 116)⟩⟩,⟨⟨(R u91 Z558 91),(R Z4964 u76 76),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u91 Z1393 91),Z6185,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u101 Z2310 101),Z7089,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u121 Z3143 121),Z7679,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨(R u80 Z755 80),(R Z5421 u100 100),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u27 Z1571 27),Z6461,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R u108 Z2472 108),Z7182,(R u108 Z2472 108),(R u108 Z2472 108)⟩,⟨Z3282,Z7806,Z3282,Z3282⟩⟩,⟨⟨(R u116 (R u68 Z1034 68) 116),Z5606,(R u116 (R u68 Z1034 68) 116),(R u116 (R u68 Z1034 68) 116)⟩,⟨(R u37 Z1879 37),Z6710,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R u37 Z2720 37),Z7342,(R u37 Z2720 37),(R u37 Z2720 37)⟩,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3536,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1066,Z5623,Z1066,Z1066⟩,⟨(R u37 Z1885 37),Z6889,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R u101 Z2740 101),Z7350,(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨Z272,Z3813,Z272,Z272⟩,⟨Z1210,(R Z6052 u85 85),Z1210,Z1210⟩,⟨(R Z2058 u100 100),Z6990,(R Z2058 u100 100),(R Z2058 u100 100)⟩,⟨(R u116 Z2902 116),(R Z7572 u85 85),(R u116 Z2902 116),(R u116 Z2902 116)⟩⟩,⟨⟨(R (R (R Z591 u4 4) u16 16) u44 44),(R Z5003 u76 76),(R (R (R Z591 u4 4) u16 16) u44 44),(R (R (R Z591 u4 4) u16 16) u44 44)⟩,⟨(R u27 Z1402 27),Z6201,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u101 Z2322 101),(R Z7096 u85 85),(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨Z3166,Z7687,Z3166,Z3166⟩⟩,⟨⟨Z765,Z5427,Z765,Z765⟩,⟨(R u91 Z1586 91),Z6473,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u108 Z2478 108),Z7209,(R u108 Z2478 108),(R u108 Z2478 108)⟩,⟨Z3303,Z7815,Z3303,Z3303⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3599,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1109,Z5707,Z1109,Z1109⟩,⟨(R u37 Z1906 37),Z6908,(R u37 Z1906 37),(R u37 Z1906 37)⟩,⟨Z2788,Z7375,Z2788,Z2788⟩⟩,⟨⟨Z326,Z3859,Z326,Z326⟩,⟨Z1254,Z6090,Z1254,Z1254⟩,⟨Z2137,Z7011,Z2137,Z2137⟩,⟨(R u121 Z2942 121),(R Z7599 u85 85),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z671,Z5101,Z671,Z671⟩,⟨Z1483,Z6264,Z1483,Z1483⟩,⟨Z2374,Z7117,Z2374,Z2374⟩,⟨Z3199,Z7710,Z3199,Z3199⟩⟩,⟨⟨Z883,Z5461,Z883,Z883⟩,⟨(R u80 Z1642 80),Z6501,(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R u116 Z2570 116),Z7240,(R u116 Z2570 116),(R u116 Z2570 116)⟩,Z3341⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3644,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1140,(R Z5770 u100 100),Z1140,Z1140⟩,⟨(R u101 Z1938 101),Z6930,(R u101 Z1938 101),(R u101 Z1938 101)⟩,⟨Z2836,Z7506,Z2836,Z2836⟩⟩,⟨⟨(R u65 Z437 65),Z4147,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1345,Z6122,Z1345,Z1345⟩,⟨(R u108 Z2198 108),Z7041,(R u108 Z2198 108),(R u108 Z2198 108)⟩,⟨(R u121 Z2981 121),Z7637,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z702,Z5174,Z702,Z702⟩,⟨Z1518,Z6372,Z1518,Z1518⟩,⟨Z2404,Z7137,Z2404,Z2404⟩,⟨Z3245,Z7743,Z3245,Z3245⟩⟩,⟨⟨Z931,Z5505,Z931,Z931⟩,⟨(R u101 (R u65 Z1703 65) 101),Z6562,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R u116 Z2621 116),Z7267,(R u116 Z2621 116),(R u116 Z2621 116)⟩,Z3417⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3743,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1182,Z5879,Z1182,Z1182⟩,⟨(R u101 Z1985 101),(R Z6968 u85 85),(R u101 Z1985 101),(R u101 Z1985 101)⟩,⟨Z2879,Z7531,Z2879,Z2879⟩⟩,⟨⟨(R Z508 u76 76),Z4717,(R Z508 u76 76),(R Z508 u76 76)⟩,⟨(R u91 Z1379 91),Z6158,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u37 Z2278 37),Z7062,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u116 Z3096 116),Z7658,(R u116 Z3096 116),(R u116 Z3096 116)⟩⟩,⟨⟨Z724,Z5231,Z724,Z724⟩,⟨Z1541,(R Z6438 u85 85),Z1541,Z1541⟩,⟨(R (R Z2460 u16 16) u44 44),Z7165,(R (R Z2460 u16 16) u44 44),(R (R Z2460 u16 16) u44 44)⟩,⟨Z3270,Z7782,Z3270,Z3270⟩⟩,⟨⟨(R u68 Z1021 68),Z5574,(R u68 Z1021 68),(R u68 Z1021 68)⟩,⟨Z1791,Z6622,Z1791,Z1791⟩,⟨(R u116 Z2695 116),(R Z7323 u85 85),(R u116 Z2695 116),(R u116 Z2695 116)⟩,Z3460⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3564,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1097,Z5636,Z1097,Z1097⟩,⟨(R u101 Z1891 101),Z6893,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨Z2760,Z7357,Z2760,Z2760⟩⟩,⟨⟨(R Z295 u72 72),Z3820,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨(R u8 Z1218 8),Z6062,(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨(R (R Z2062 u72 72) u100 100),Z6995,(R (R Z2062 u72 72) u100 100),(R (R Z2062 u72 72) u100 100)⟩,⟨(R u57 Z2929 57),(R Z7577 u85 85),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z634,Z5058,Z634,Z634⟩,⟨(R u91 Z1424 91),Z6221,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2332,(R Z7101 u85 85),Z2332,Z2332⟩,⟨Z3175,Z7694,Z3175,Z3175⟩⟩,⟨⟨(R u80 Z819 80),Z5432,(R u80 Z819 80),(R u80 Z819 80)⟩,⟨(R u91 Z1596 91),Z6482,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u57 Z2490 57),(R Z7221 u85 85),(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3315,Z7835,Z3315,Z3315⟩⟩⟩,⟨⟨⟨Z35,Z3604,Z35,Z35⟩,⟨Z1113,Z5735,Z1113,Z1113⟩,⟨(R u37 Z1910 37),Z6914,(R u37 Z1910 37),(R u37 Z1910 37)⟩,⟨Z2800,Z7389,Z2800,Z2800⟩⟩,⟨⟨(R Z350 u72 72),Z3864,(R Z350 u72 72),(R Z350 u72 72)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z6096,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u108 Z2147 108),Z7022,(R u108 Z2147 108),(R u108 Z2147 108)⟩,⟨Z2946,(R Z7606 u85 85),Z2946,Z2946⟩⟩,⟨⟨Z679,Z5116,Z679,Z679⟩,⟨Z1500,Z6275,Z1500,Z1500⟩,⟨Z2379,Z7122,Z2379,Z2379⟩,⟨Z3205,Z7721,Z3205,Z3205⟩⟩,⟨⟨Z906,(R Z5467 u100 100),Z906,Z906⟩,⟨(R u80 Z1646 80),Z6510,(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R u116 Z2578 116),Z7246,(R u116 Z2578 116),(R u116 Z2578 116)⟩,Z3376⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3665,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1144 u85 85),(R Z5784 u100 100),(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨Z1957,Z6949,Z1957,Z1957⟩,⟨Z2856,Z7511,Z2856,Z2856⟩⟩,⟨⟨(R u65 Z450 65),Z4239,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1354,Z6126,Z1354,Z1354⟩,⟨(R u108 Z2205 108),Z7045,(R u108 Z2205 108),(R u108 Z2205 108)⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7642,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z707,Z5190,Z707,Z707⟩,⟨Z1524,Z6393,Z1524,Z1524⟩,⟨Z2427,Z7143,Z2427,Z2427⟩,⟨Z3257,Z7754,Z3257,Z3257⟩⟩,⟨⟨Z935,Z5512,Z935,Z935⟩,⟨Z1733,Z6578,Z1733,Z1733⟩,⟨(R u116 Z2627 116),Z7278,(R u116 Z2627 116),(R u116 Z2627 116)⟩,Z3433⟩⟩,⟨⟨⟨(R (R (R u68 Z191 68) u76 76) u100 100),Z3749,(R (R (R u68 Z191 68) u76 76) u100 100),(R (R (R u68 Z191 68) u76 76) u100 100)⟩,⟨Z1194,Z5946,Z1194,Z1194⟩,⟨(R u101 Z1995 101),Z6974,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨Z2889,Z7541,Z2889,Z2889⟩⟩,⟨⟨Z512,(R Z4917 u76 76),Z512,Z512⟩,⟨(R u91 Z1384 91),Z6168,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u37 Z2290 37),Z7067,(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨(R u57 Z3117 57),Z7664,(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩,⟨⟨Z744,(R Z5273 u100 100),Z744,Z744⟩,⟨Z1549,Z6450,Z1549,Z1549⟩,⟨(R u80 Z2465 80),Z7172,(R u80 Z2465 80),(R u80 Z2465 80)⟩,⟨Z3274,Z7788,Z3274,Z3274⟩⟩,⟨⟨(R u68 Z1027 68),Z5587,(R u68 Z1027 68),(R u68 Z1027 68)⟩,⟨(R Z1815 u100 100),Z6628,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u116 (R Z2699 u100 100) 116),Z7333,(R u116 (R Z2699 u100 100) 116),(R u116 (R Z2699 u100 100) 116)⟩,Z3491⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3574,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1101,Z5656,Z1101,Z1101⟩,⟨(R u101 Z1895 101),Z6899,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2771,Z7364,Z2771,Z2771⟩⟩,⟨⟨Z300,Z3825,Z300,Z300⟩,⟨Z1229,Z6070,Z1229,Z1229⟩,⟨(R u121 Z2093 121),Z7000,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u121 Z2933 121),(R Z7585 u85 85),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z643,Z5074,Z643,Z643⟩,⟨(R Z1446 u76 76),Z6238,(R Z1446 u76 76),(R Z1446 u76 76)⟩,⟨Z2350,Z7107,Z2350,Z2350⟩,⟨Z3187,Z7699,Z3187,Z3187⟩⟩,⟨⟨(R u80 (R Z827 u72 72) 80),Z5439,(R u80 (R Z827 u72 72) 80),(R u80 (R Z827 u72 72) 80)⟩,⟨Z1621,Z6488,Z1621,Z1621⟩,⟨Z2541,Z7229,Z2541,Z2541⟩,Z3321⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3620,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1132,Z5747,Z1132,Z1132⟩,⟨(R u37 Z1914 37),Z6920,(R u37 Z1914 37),(R u37 Z1914 37)⟩,⟨Z2804,(R Z7491 u85 85),Z2804,Z2804⟩⟩,⟨⟨(R u8 Z363 8),Z3875,(R u8 Z363 8),(R u8 Z363 8)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z6102,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u108 Z2156 108),Z7028,(R u108 Z2156 108),(R u108 Z2156 108)⟩,⟨(R u57 Z2952 57),(R Z7611 u85 85),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z689,Z5139,Z689,Z689⟩,⟨Z1505,(R Z6350 u85 85),Z1505,Z1505⟩,⟨Z2385,Z7127,Z2385,Z2385⟩,⟨Z3209,Z7726,Z3209,Z3209⟩⟩,⟨⟨Z913,Z5490,Z913,Z913⟩,⟨(R u80 Z1652 80),Z6522,(R u80 Z1652 80),(R u80 Z1652 80)⟩,⟨(R u116 Z2583 116),Z7251,(R u116 Z2583 116),(R u116 Z2583 116)⟩,Z3384⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3689,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1148,Z5847,Z1148,Z1148⟩,⟨(R u37 Z1961 37),Z6954,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨Z2862,Z7517,Z2862,Z2862⟩⟩,⟨⟨Z472,Z4407,Z472,Z472⟩,⟨Z1358,Z6137,Z1358,Z1358⟩,⟨(R u108 Z2252 108),Z7051,(R u108 Z2252 108),(R u108 Z2252 108)⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7647,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R u80 Z711 80),Z5210,(R u80 Z711 80),(R u80 Z711 80)⟩,⟨Z1529,(R Z6404 u85 85),Z1529,Z1529⟩,⟨Z2432,Z7149,Z2432,Z2432⟩,⟨Z3262,Z7761,Z3262,Z3262⟩⟩,⟨⟨(R u91 Z967 91),Z5528,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R Z1760 u100 100),Z6605,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2646,Z7292,Z2646,Z2646⟩,Z3439⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z3756,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨(R Z1198 u85 85),Z6032,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u101 Z1999 101),Z6980,(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨Z2893,Z7552,Z2893,Z2893⟩⟩,⟨⟨(R u91 Z554 91),(R (R Z4956 u76 76) u100 100),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u91 Z1389 91),Z6177,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2299,Z7085,Z2299,Z2299⟩,⟨(R u121 Z3137 121),Z7675,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨(R u80 Z752 80),Z5418,(R u80 Z752 80),(R u80 Z752 80)⟩,⟨(R u27 Z1565 27),Z6457,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2469,Z7178,Z2469,Z2469⟩,⟨Z3279,Z7796,Z3279,Z3279⟩⟩,⟨⟨(R u116 (R u68 Z1031 68) 116),Z5599,(R u116 (R u68 Z1031 68) 116),(R u116 (R u68 Z1031 68) 116)⟩,⟨(R u37 Z1873 37),Z6702,(R u37 Z1873 37),(R u37 Z1873 37)⟩,⟨(R u37 Z2714 37),Z7338,(R u37 Z2714 37),(R u37 Z2714 37)⟩,Z3508⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3591,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1105,(R Z5668 u100 100),Z1105,Z1105⟩,⟨(R u101 Z1902 101),(R Z6904 u85 85),(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨Z2777,Z7369,Z2777,Z2777⟩⟩,⟨⟨(R u8 Z309 8),Z3837,(R u8 Z309 8),(R u8 Z309 8)⟩,⟨(R Z1250 u72 72),Z6079,(R Z1250 u72 72),(R Z1250 u72 72)⟩,⟨Z2112,Z7006,Z2112,Z2112⟩,⟨(R u121 Z2937 121),(R Z7594 u85 85),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z666,Z5094,Z666,Z666⟩,⟨Z1467,Z6250,Z1467,Z1467⟩,⟨Z2355,Z7112,Z2355,Z2355⟩,⟨Z3195,Z7704,Z3195,Z3195⟩⟩,⟨⟨(R u1 Z836 1),Z5448,(R u1 Z836 1),(R u1 Z836 1)⟩,⟨(R Z1630 u16 16),Z6492,(R Z1630 u16 16),(R Z1630 u16 16)⟩,⟨Z2560,Z7235,Z2560,Z2560⟩,Z3327⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3637,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1136,Z5751,Z1136,Z1136⟩,⟨(R u101 Z1934 101),Z6924,(R u101 Z1934 101),(R u101 Z1934 101)⟩,⟨Z2827,Z7501,Z2827,Z2827⟩⟩,⟨⟨(R (R u8 (R Z378 u4 4) 8) u16 16),Z3887,(R (R u8 (R Z378 u4 4) 8) u16 16),(R (R u8 (R Z378 u4 4) 8) u16 16)⟩,⟨Z1329,Z6114,Z1329,Z1329⟩,⟨Z2161,Z7035,Z2161,Z2161⟩,⟨(R u121 Z2977 121),(R Z7625 u85 85),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u80 Z698 80),Z5161,(R u80 Z698 80),(R u80 Z698 80)⟩,⟨Z1510,Z6362,Z1510,Z1510⟩,⟨Z2395,Z7132,Z2395,Z2395⟩,⟨Z3220,Z7733,Z3220,Z3220⟩⟩,⟨⟨Z924,Z5500,Z924,Z924⟩,⟨(R u37 (R u1 Z1677 1) 37),Z6538,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨Z2592,Z7257,Z2592,Z2592⟩,Z3397⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3697,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1158,Z5869,Z1158,Z1158⟩,⟨(R u37 Z1971 37),(R Z6961 u85 85),(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨Z2869,Z7523,Z2869,Z2869⟩⟩,⟨⟨Z484,Z4539,Z484,Z484⟩,⟨(R u27 Z1368 27),Z6145,(R u27 Z1368 27),(R u27 Z1368 27)⟩,⟨(R u108 (R (R Z2273 u76 76) u100 100) 108),Z7057,(R u108 (R (R Z2273 u76 76) u100 100) 108),(R u108 (R (R Z2273 u76 76) u100 100) 108)⟩,⟨(R (R Z3076 u44 44) u52 52),Z7652,(R (R Z3076 u44 44) u52 52),(R (R Z3076 u44 44) u52 52)⟩⟩,⟨⟨Z715,Z5217,Z715,Z715⟩,⟨Z1537,(R Z6417 u85 85),Z1537,Z1537⟩,⟨Z2438,Z7160,Z2438,Z2438⟩,⟨Z3266,Z7771,Z3266,Z3266⟩⟩,⟨⟨(R (R Z1014 u4 4) u52 52),Z5553,(R (R Z1014 u4 4) u52 52),(R (R Z1014 u4 4) u52 52)⟩,⟨Z1765,Z6612,Z1765,Z1765⟩,⟨(R u116 Z2686 116),Z7312,(R u116 Z2686 116),(R u116 Z2686 116)⟩,Z3446⟩⟩,⟨⟨⟨(R u101 (R u65 Z233 65) 101),Z3784,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨(R u8 Z1204 8),Z6040,(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨(R u8 Z2029 8),Z6984,(R u8 Z2029 8),(R u8 Z2029 8)⟩,⟨(R u116 Z2897 116),(R Z7567 u85 85),(R u116 Z2897 116),(R u116 Z2897 116)⟩⟩,⟨⟨(R Z560 u76 76),(R Z4965 u76 76),(R Z560 u76 76),(R Z560 u76 76)⟩,⟨Z1394,Z6186,Z1394,Z1394⟩,⟨(R u101 Z2311 101),Z7092,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R u121 Z3144 121),Z7680,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨(R u80 Z757 80),Z5422,(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u27 Z1572 27),Z6462,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R u108 Z2473 108),Z7183,(R u108 Z2473 108),(R u108 Z2473 108)⟩,⟨Z3283,Z7807,Z3283,Z3283⟩⟩,⟨⟨(R u116 (R u68 Z1035 68) 116),(R Z5610 u100 100),(R u116 (R u68 Z1035 68) 116),(R u116 (R u68 Z1035 68) 116)⟩,⟨(R u37 Z1880 37),Z6884,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R u101 Z2729 101),Z7344,(R u101 Z2729 101),(R u101 Z2729 101)⟩,Z3522⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3545,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1067,Z5632,Z1067,Z1067⟩,⟨(R u37 Z1888 37),Z6890,(R u37 Z1888 37),(R u37 Z1888 37)⟩,⟨Z2753,Z7352,Z2753,Z2753⟩⟩,⟨⟨Z290,Z3814,Z290,Z290⟩,⟨(R u8 Z1211 8),Z6054,(R u8 Z1211 8),(R u8 Z1211 8)⟩,⟨(R (R Z2059 u72 72) u100 100),Z6991,(R (R Z2059 u72 72) u100 100),(R (R Z2059 u72 72) u100 100)⟩,⟨(R u116 Z2903 116),(R Z7573 u85 85),(R u116 Z2903 116),(R u116 Z2903 116)⟩⟩,⟨⟨Z618,(R (R Z5020 u76 76) u100 100),Z618,Z618⟩,⟨(R u27 Z1404 27),Z6202,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2325,(R Z7097 u85 85),Z2325,Z2325⟩,⟨Z3172,Z7688,Z3172,Z3172⟩⟩,⟨⟨Z776,Z5428,Z776,Z776⟩,⟨(R u91 Z1590 91),Z6474,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u108 (R u80 Z2479 80) 108),(R Z7215 u85 85),(R u108 (R u80 Z2479 80) 108),(R u108 (R u80 Z2479 80) 108)⟩,⟨Z3310,Z7816,Z3310,Z3310⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3601,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1110,(R Z5713 u100 100),Z1110,Z1110⟩,⟨(R u37 Z1907 37),Z6909,(R u37 Z1907 37),(R u37 Z1907 37)⟩,⟨Z2792,Z7376,Z2792,Z2792⟩⟩,⟨⟨(R Z347 u72 72),Z3860,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z6092,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R Z2140 u44 44),Z7013,(R Z2140 u44 44),(R Z2140 u44 44)⟩,⟨(R u121 Z2943 121),(R Z7600 u85 85),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z676,Z5104,Z676,Z676⟩,⟨(R Z1494 u85 85),Z6270,(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨Z2376,Z7118,Z2376,Z2376⟩,⟨Z3200,Z7711,Z3200,Z3200⟩⟩,⟨⟨Z892,Z5462,Z892,Z892⟩,⟨Z1643,Z6502,Z1643,Z1643⟩,⟨(R u116 Z2571 116),Z7242,(R u116 Z2571 116),(R u116 Z2571 116)⟩,Z3372⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3660,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1141,(R Z5772 u100 100),Z1141,Z1141⟩,⟨(R u101 Z1939 101),(R Z6946 u85 85),(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨Z2841,Z7507,Z2841,Z2841⟩⟩,⟨⟨(R u65 Z441 65),Z4174,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1347,Z6123,Z1347,Z1347⟩,⟨(R u108 Z2200 108),Z7042,(R u108 Z2200 108),(R u108 Z2200 108)⟩,⟨(R u121 Z2982 121),Z7638,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z703,Z5187,Z703,Z703⟩,⟨Z1519,Z6378,Z1519,Z1519⟩,⟨Z2406,Z7139,Z2406,Z2406⟩,⟨Z3247,Z7745,Z3247,Z3247⟩⟩,⟨⟨Z932,Z5506,Z932,Z932⟩,⟨(R u101 (R u65 Z1704 65) 101),Z6569,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R u116 Z2623 116),Z7269,(R u116 Z2623 116),(R u116 Z2623 116)⟩,Z3418⟩⟩,⟨⟨⟨(R (R (R u68 Z188 68) u72 72) u76 76),Z3745,(R (R (R u68 Z188 68) u72 72) u76 76),(R (R (R u68 Z188 68) u72 72) u76 76)⟩,⟨Z1183,Z5882,Z1183,Z1183⟩,⟨(R u101 Z1986 101),Z6971,(R u101 Z1986 101),(R u101 Z1986 101)⟩,⟨(R u116 Z2886 116),Z7534,(R u116 Z2886 116),(R u116 Z2886 116)⟩⟩,⟨⟨(R Z509 u76 76),Z4719,(R Z509 u76 76),(R Z509 u76 76)⟩,⟨(R u91 Z1380 91),Z6162,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u37 Z2281 37),Z7063,(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨(R u108 Z3097 108),Z7659,(R u108 Z3097 108),(R u108 Z3097 108)⟩⟩,⟨⟨Z735,Z5233,Z735,Z735⟩,⟨Z1542,(R Z6441 u85 85),Z1542,Z1542⟩,⟨(R u108 Z2462 108),Z7166,(R u108 Z2462 108),(R u108 Z2462 108)⟩,⟨Z3271,Z7784,Z3271,Z3271⟩⟩,⟨⟨(R u116 Z1022 116),Z5576,(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨(R Z1812 u100 100),Z6624,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u116 (R Z2696 u100 100) 116),(R Z7324 u85 85),(R u116 (R Z2696 u100 100) 116),(R u116 (R Z2696 u100 100) 116)⟩,Z3465⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3569,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1098,Z5641,Z1098,Z1098⟩,⟨(R u101 Z1892 101),Z6895,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨Z2762,Z7359,Z2762,Z2762⟩⟩,⟨⟨(R Z296 u72 72),Z3822,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R u8 Z1220 8),Z6064,(R u8 Z1220 8),(R u8 Z1220 8)⟩,⟨(R (R Z2063 u72 72) u100 100),Z6996,(R (R Z2063 u72 72) u100 100),(R (R Z2063 u72 72) u100 100)⟩,⟨(R u121 Z2930 121),(R Z7579 u85 85),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z639,Z5059,Z639,Z639⟩,⟨(R u91 Z1425 91),Z6222,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2339,(R Z7102 u85 85),Z2339,Z2339⟩,⟨Z3178,Z7695,Z3178,Z3178⟩⟩,⟨⟨(R u80 (R (R Z824 u72 72) u76 76) 80),(R Z5433 u100 100),(R u80 (R (R Z824 u72 72) u76 76) 80),(R u80 (R (R Z824 u72 72) u76 76) 80)⟩,⟨(R u91 Z1597 91),Z6484,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u121 Z2516 121),(R Z7222 u85 85),(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3316,Z7836,Z3316,Z3316⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3613,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1114,Z5736,Z1114,Z1114⟩,⟨(R u37 Z1911 37),Z6915,(R u37 Z1911 37),(R u37 Z1911 37)⟩,⟨Z2801,Z7390,Z2801,Z2801⟩⟩,⟨⟨Z352,Z3866,Z352,Z352⟩,⟨(R u121 (R u91 Z1284 91) 121),Z6098,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2150,Z7024,Z2150,Z2150⟩,⟨(R u57 Z2948 57),(R Z7607 u85 85),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z680,Z5123,Z680,Z680⟩,⟨Z1501,Z6276,Z1501,Z1501⟩,⟨Z2380,Z7123,Z2380,Z2380⟩,⟨Z3206,Z7722,Z3206,Z3206⟩⟩,⟨⟨Z908,(R Z5469 u100 100),Z908,Z908⟩,⟨(R u80 Z1648 80),Z6512,(R u80 Z1648 80),(R u80 Z1648 80)⟩,⟨(R u116 Z2579 116),Z7247,(R u116 Z2579 116),(R u116 Z2579 116)⟩,Z3378⟩⟩,⟨⟨⟨Z88,Z3666,Z88,Z88⟩,⟨(R Z1145 u85 85),(R Z5785 u100 100),(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨Z1958,Z6950,Z1958,Z1958⟩,⟨Z2858,Z7512,Z2858,Z2858⟩⟩,⟨⟨Z455,Z4354,Z455,Z455⟩,⟨Z1355,Z6130,Z1355,Z1355⟩,⟨Z2214,Z7047,Z2214,Z2214⟩,⟨(R u57 (R u27 Z3015 27) 57),Z7643,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨(R u80 Z708 80),Z5192,(R u80 Z708 80),(R u80 Z708 80)⟩,⟨Z1525,Z6394,Z1525,Z1525⟩,⟨Z2429,Z7144,Z2429,Z2429⟩,⟨Z3258,Z7756,Z3258,Z3258⟩⟩,⟨⟨(R u27 Z945 27),Z5515,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1734,Z6580,Z1734,Z1734⟩,⟨(R u116 Z2630 116),Z7281,(R u116 Z2630 116),(R u116 Z2630 116)⟩,Z3434⟩⟩,⟨⟨⟨(R (R (R (R u68 Z192 68) u72 72) u76 76) u100 100),Z3750,(R (R (R (R u68 Z192 68) u72 72) u76 76) u100 100),(R (R (R (R u68 Z192 68) u72 72) u76 76) u100 100)⟩,⟨(R Z1195 u85 85),Z6029,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u101 Z1996 101),Z6976,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨(R u116 Z2890 116),Z7543,(R u116 Z2890 116),(R u116 Z2890 116)⟩⟩,⟨⟨(R u27 Z518 27),(R Z4922 u76 76),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u91 Z1385 91),Z6169,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u37 Z2291 37),(R Z7082 u85 85),(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u57 Z3118 57),Z7665,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨(R Z747 u16 16),Z5294,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1551,Z6452,Z1551,Z1551⟩,⟨(R u108 Z2466 108),Z7174,(R u108 Z2466 108),(R u108 Z2466 108)⟩,⟨Z3275,Z7789,Z3275,Z3275⟩⟩,⟨⟨(R u116 Z1028 116),Z5589,(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨Z1817,Z6662,Z1817,Z1817⟩,⟨Z2700,Z7334,Z2700,Z2700⟩,Z3493⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3577,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1102,Z5659,Z1102,Z1102⟩,⟨(R u101 Z1896 101),Z6900,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2774,Z7365,Z2774,Z2774⟩⟩,⟨⟨(R u8 Z305 8),Z3830,(R u8 Z305 8),(R u8 Z305 8)⟩,⟨Z1232,Z6072,Z1232,Z1232⟩,⟨(R u121 Z2096 121),Z7001,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u121 Z2934 121),(R Z7588 u85 85),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z644,Z5086,Z644,Z644⟩,⟨Z1447,Z6245,Z1447,Z1447⟩,⟨Z2351,Z7108,Z2351,Z2351⟩,⟨Z3188,Z7700,Z3188,Z3188⟩⟩,⟨⟨(R u80 (R (R Z828 u72 72) u76 76) 80),Z5440,(R u80 (R (R Z828 u72 72) u76 76) 80),(R u80 (R (R Z828 u72 72) u76 76) 80)⟩,⟨Z1624,Z6489,Z1624,Z1624⟩,⟨Z2547,Z7230,Z2547,Z2547⟩,Z3323⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3632,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1133,Z5748,Z1133,Z1133⟩,⟨(R u37 Z1915 37),Z6921,(R u37 Z1915 37),(R u37 Z1915 37)⟩,⟨Z2805,(R Z7493 u85 85),Z2805,Z2805⟩⟩,⟨⟨(R u8 Z369 8),Z3881,(R u8 Z369 8),(R u8 Z369 8)⟩,⟨Z1307,Z6105,Z1307,Z1307⟩,⟨(R u108 Z2157 108),Z7029,(R u108 Z2157 108),(R u108 Z2157 108)⟩,⟨(R u57 Z2956 57),(R Z7618 u85 85),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z690,Z5144,Z690,Z690⟩,⟨Z1506,Z6353,Z1506,Z1506⟩,⟨Z2388,Z7128,Z2388,Z2388⟩,⟨Z3210,Z7730,Z3210,Z3210⟩⟩,⟨⟨Z920,Z5492,Z920,Z920⟩,⟨Z1654,Z6524,Z1654,Z1654⟩,⟨Z2584,Z7252,Z2584,Z2584⟩,Z3393⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3690,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1151,Z5848,Z1151,Z1151⟩,⟨(R u37 Z1962 37),Z6956,(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨Z2863,Z7519,Z2863,Z2863⟩⟩,⟨⟨Z475,Z4424,Z475,Z475⟩,⟨(R u27 Z1362 27),Z6138,(R u27 Z1362 27),(R u27 Z1362 27)⟩,⟨(R u108 Z2261 108),Z7052,(R u108 Z2261 108),(R u108 Z2261 108)⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7649,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R u80 Z712 80),(R Z5212 u100 100),(R u80 Z712 80),(R u80 Z712 80)⟩,⟨Z1530,(R Z6405 u85 85),Z1530,Z1530⟩,⟨Z2433,Z7150,Z2433,Z2433⟩,⟨Z3263,Z7766,Z3263,Z3263⟩⟩,⟨⟨(R u91 Z970 91),Z5538,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R Z1761 u100 100),Z6606,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u116 Z2677 116),Z7308,(R u116 Z2677 116),(R u116 Z2677 116)⟩,Z3441⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z3763,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨Z1199,Z6034,Z1199,Z1199⟩,⟨(R u101 Z2000 101),Z6981,(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨Z2894,Z7555,Z2894,Z2894⟩⟩,⟨⟨(R u91 Z555 91),(R Z4962 u76 76),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u91 Z1390 91),Z6178,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u101 Z2304 101),Z7086,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u121 Z3138 121),Z7676,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨(R u80 Z753 80),Z5419,(R u80 Z753 80),(R u80 Z753 80)⟩,⟨(R u27 Z1566 27),Z6458,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u80 Z2470 80),Z7179,(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨Z3280,Z7803,Z3280,Z3280⟩⟩,⟨⟨(R u68 Z1032 68),Z5601,(R u68 Z1032 68),(R u68 Z1032 68)⟩,⟨(R u37 Z1876 37),Z6704,(R u37 Z1876 37),(R u37 Z1876 37)⟩,⟨(R u37 Z2716 37),Z7340,(R u37 Z2716 37),(R u37 Z2716 37)⟩,Z3517⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3595,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1106,Z5689,Z1106,Z1106⟩,⟨(R u101 Z1903 101),Z6905,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨Z2778,Z7371,Z2778,Z2778⟩⟩,⟨⟨(R u8 Z310 8),Z3840,(R u8 Z310 8),(R u8 Z310 8)⟩,⟨(R Z1251 u72 72),Z6080,(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨Z2117,Z7007,Z2117,Z2117⟩,⟨(R u121 Z2939 121),(R Z7595 u85 85),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z668,Z5095,Z668,Z668⟩,⟨Z1469,Z6254,Z1469,Z1469⟩,⟨Z2358,Z7113,Z2358,Z2358⟩,⟨Z3196,Z7706,Z3196,Z3196⟩⟩,⟨⟨(R u65 Z859 65),Z5450,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u80 Z1635 80),Z6494,(R u80 Z1635 80),(R u80 Z1635 80)⟩,⟨Z2561,Z7236,Z2561,Z2561⟩,Z3331⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3639,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1137,Z5752,Z1137,Z1137⟩,⟨(R u101 Z1935 101),Z6926,(R u101 Z1935 101),(R u101 Z1935 101)⟩,⟨Z2829,Z7502,Z2829,Z2829⟩⟩,⟨⟨Z406,Z3888,Z406,Z406⟩,⟨Z1330,(R Z6117 u85 85),Z1330,Z1330⟩,⟨Z2168,Z7036,Z2168,Z2168⟩,⟨(R u121 Z2978 121),Z7633,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R u80 Z699 80),Z5163,(R u80 Z699 80),(R u80 Z699 80)⟩,⟨Z1511,Z6366,Z1511,Z1511⟩,⟨Z2398,Z7134,Z2398,Z2398⟩,⟨Z3234,Z7735,Z3234,Z3234⟩⟩,⟨⟨Z925,Z5501,Z925,Z925⟩,⟨(R u37 (R u1 Z1678 1) 37),Z6540,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨Z2594,Z7260,Z2594,Z2594⟩,Z3412⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3713,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1164,Z5870,Z1164,Z1164⟩,⟨(R u37 Z1972 37),(R Z6962 u85 85),(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z2873,Z7526,Z2873,Z2873⟩⟩,⟨⟨Z485,(R Z4573 u100 100),Z485,Z485⟩,⟨(R u27 Z1372 27),Z6146,(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨(R u108 (R (R Z2274 u76 76) u100 100) 108),Z7058,(R u108 (R (R Z2274 u76 76) u100 100) 108),(R u108 (R (R Z2274 u76 76) u100 100) 108)⟩,⟨(R u108 Z3090 108),Z7654,(R u108 Z3090 108),(R u108 Z3090 108)⟩⟩,⟨⟨Z716,Z5218,Z716,Z716⟩,⟨Z1538,(R Z6418 u85 85),Z1538,Z1538⟩,⟨Z2443,Z7161,Z2443,Z2443⟩,⟨Z3267,Z7773,Z3267,Z3267⟩⟩,⟨⟨Z1016,Z5555,Z1016,Z1016⟩,⟨Z1773,Z6618,Z1773,Z1773⟩,⟨(R u116 Z2688 116),Z7315,(R u116 Z2688 116),(R u116 Z2688 116)⟩,Z3447⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),Z3789,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨(R u8 Z1207 8),Z6046,(R u8 Z1207 8),(R u8 Z1207 8)⟩,⟨(R u8 Z2030 8),Z6986,(R u8 Z2030 8),(R u8 Z2030 8)⟩,⟨(R u116 Z2898 116),(R Z7568 u85 85),(R u116 Z2898 116),(R u116 Z2898 116)⟩⟩,⟨⟨(R (R (R Z587 u4 4) u16 16) u44 44),(R Z4975 u76 76),(R (R (R Z587 u4 4) u16 16) u44 44),(R (R (R Z587 u4 4) u16 16) u44 44)⟩,⟨(R u27 Z1397 27),Z6190,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u101 Z2313 101),Z7093,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u121 Z3150 121),Z7681,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨(R u80 Z758 80),Z5423,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u91 Z1580 91),Z6464,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u108 (R u80 Z2474 80) 108),Z7203,(R u108 (R u80 Z2474 80) 108),(R u108 (R u80 Z2474 80) 108)⟩,⟨Z3284,Z7809,Z3284,Z3284⟩⟩,⟨⟨Z1057,(R Z5613 u100 100),Z1057,Z1057⟩,⟨(R u37 Z1881 37),Z6885,(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨(R u101 Z2732 101),Z7345,(R u101 Z2732 101),(R u101 Z2732 101)⟩,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3546,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1095,Z5634,Z1095,Z1095⟩,⟨(R u101 Z1889 101),Z6891,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨Z2755,Z7353,Z2755,Z2755⟩⟩,⟨⟨Z293,Z3816,Z293,Z293⟩,⟨(R u8 Z1215 8),Z6056,(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨(R (R Z2060 u72 72) u100 100),Z6992,(R (R Z2060 u72 72) u100 100),(R (R Z2060 u72 72) u100 100)⟩,⟨(R u116 Z2904 116),(R Z7575 u85 85),(R u116 Z2904 116),(R u116 Z2904 116)⟩⟩,⟨⟨Z621,(R Z5052 u76 76),Z621,Z621⟩,⟨(R u91 Z1421 91),Z6204,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2329,(R Z7098 u85 85),Z2329,Z2329⟩,⟨Z3173,Z7689,Z3173,Z3173⟩⟩,⟨⟨(R u80 Z806 80),Z5430,(R u80 Z806 80),(R u80 Z806 80)⟩,⟨(R u91 Z1591 91),Z6476,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u108 (R u80 Z2480 80) 108),(R Z7218 u85 85),(R u108 (R u80 Z2480 80) 108),(R u108 (R u80 Z2480 80) 108)⟩,⟨Z3311,Z7817,Z3311,Z3311⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3602,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1111,(R Z5716 u100 100),Z1111,Z1111⟩,⟨(R u37 Z1908 37),Z6911,(R u37 Z1908 37),(R u37 Z1908 37)⟩,⟨Z2794,Z7383,Z2794,Z2794⟩⟩,⟨⟨(R Z348 u72 72),Z3861,(R Z348 u72 72),(R Z348 u72 72)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z6093,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u108 Z2144 108),Z7014,(R u108 Z2144 108),(R u108 Z2144 108)⟩,⟨(R u121 Z2944 121),(R Z7602 u85 85),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z677,Z5111,Z677,Z677⟩,⟨(R Z1495 u85 85),Z6273,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2377,Z7119,Z2377,Z2377⟩,⟨Z3201,Z7718,Z3201,Z3201⟩⟩,⟨⟨Z904,Z5463,Z904,Z904⟩,⟨(R u80 Z1644 80),Z6503,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨Z2573,Z7243,Z2573,Z2573⟩,Z3373⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3661,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1142 u85 85),(R Z5775 u100 100),(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R u101 Z1940 101),Z6947,(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨Z2853,Z7509,Z2853,Z2853⟩⟩,⟨⟨(R u65 Z443 65),Z4181,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1350,Z6124,Z1350,Z1350⟩,⟨(R u108 Z2201 108),Z7043,(R u108 Z2201 108),(R u108 Z2201 108)⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7640,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z704,Z5188,Z704,Z704⟩,⟨Z1521,Z6382,Z1521,Z1521⟩,⟨Z2407,Z7140,Z2407,Z2407⟩,⟨Z3251,Z7746,Z3251,Z3251⟩⟩,⟨⟨Z933,Z5507,Z933,Z933⟩,⟨Z1712,Z6570,Z1712,Z1712⟩,⟨(R u116 Z2624 116),Z7270,(R u116 Z2624 116),(R u116 Z2624 116)⟩,Z3420⟩⟩,⟨⟨⟨(R (R (R (R u68 Z189 68) u72 72) u76 76) u100 100),Z3746,(R (R (R (R u68 Z189 68) u72 72) u76 76) u100 100),(R (R (R (R u68 Z189 68) u72 72) u76 76) u100 100)⟩,⟨Z1184,Z5890,Z1184,Z1184⟩,⟨(R u101 Z1987 101),Z6972,(R u101 Z1987 101),(R u101 Z1987 101)⟩,⟨Z2887,Z7536,Z2887,Z2887⟩⟩,⟨⟨Z510,(R Z4906 u76 76),Z510,Z510⟩,⟨(R u91 Z1381 91),Z6165,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u37 Z2284 37),Z7065,(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨(R u116 (R u108 Z3098 108) 116),Z7661,(R u116 (R u108 Z3098 108) 116),(R u116 (R u108 Z3098 108) 116)⟩⟩,⟨⟨Z737,Z5245,Z737,Z737⟩,⟨Z1544,(R Z6442 u85 85),Z1544,Z1544⟩,⟨Z2463,Z7170,Z2463,Z2463⟩,⟨Z3272,Z7785,Z3272,Z3272⟩⟩,⟨⟨(R u116 (R u68 Z1025 68) 116),Z5582,(R u116 (R u68 Z1025 68) 116),(R u116 (R u68 Z1025 68) 116)⟩,⟨(R Z1813 u100 100),Z6625,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u116 (R Z2697 u100 100) 116),(R Z7327 u85 85),(R u116 (R Z2697 u100 100) 116),(R u116 (R Z2697 u100 100) 116)⟩,Z3488⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3570,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1099,Z5648,Z1099,Z1099⟩,⟨(R u101 Z1893 101),Z6896,(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨Z2764,Z7360,Z2764,Z2764⟩⟩,⟨⟨(R Z297 u72 72),Z3823,(R Z297 u72 72),(R Z297 u72 72)⟩,⟨(R u8 Z1221 8),Z6066,(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨(R u57 Z2070 57),Z6998,(R u57 Z2070 57),(R u57 Z2070 57)⟩,⟨(R u121 Z2931 121),(R Z7580 u85 85),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z640,Z5069,Z640,Z640⟩,⟨(R u91 Z1427 91),Z6224,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2345,(R Z7105 u85 85),Z2345,Z2345⟩,⟨Z3181,Z7696,Z3181,Z3181⟩⟩,⟨⟨(R u80 (R (R Z825 u72 72) u76 76) 80),Z5436,(R u80 (R (R Z825 u72 72) u76 76) 80),(R u80 (R (R Z825 u72 72) u76 76) 80)⟩,⟨(R u91 Z1598 91),Z6485,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u121 Z2532 121),Z7227,(R u121 Z2532 121),(R u121 Z2532 121)⟩,⟨Z3317,Z7846,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3616,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1115,Z5737,Z1115,Z1115⟩,⟨(R u37 Z1912 37),Z6916,(R u37 Z1912 37),(R u37 Z1912 37)⟩,⟨Z2802,Z7391,Z2802,Z2802⟩⟩,⟨⟨(R u8 Z356 8),Z3868,(R u8 Z356 8),(R u8 Z356 8)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z6100,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u108 Z2154 108),Z7025,(R u108 Z2154 108),(R u108 Z2154 108)⟩,⟨(R u57 Z2950 57),(R Z7609 u85 85),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z681,Z5125,Z681,Z681⟩,⟨Z1502,Z6282,Z1502,Z1502⟩,⟨Z2381,Z7125,Z2381,Z2381⟩,⟨Z3207,Z7724,Z3207,Z3207⟩⟩,⟨⟨Z909,(R Z5470 u100 100),Z909,Z909⟩,⟨(R u80 Z1649 80),Z6514,(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u116 Z2580 116),Z7248,(R u116 Z2580 116),(R u116 Z2580 116)⟩,Z3380⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3668,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z1146 u85 85),(R Z5787 u100 100),(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨(R u37 Z1959 37),Z6951,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨Z2859,Z7513,Z2859,Z2859⟩⟩,⟨⟨Z459,Z4355,Z459,Z459⟩,⟨Z1356,Z6132,Z1356,Z1356⟩,⟨Z2222,Z7048,Z2222,Z2222⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7644,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R u80 Z709 80),Z5208,(R u80 Z709 80),(R u80 Z709 80)⟩,⟨Z1526,(R Z6401 u85 85),Z1526,Z1526⟩,⟨Z2430,Z7146,Z2430,Z2430⟩,⟨Z3259,Z7757,Z3259,Z3259⟩⟩,⟨⟨(R u27 Z954 27),Z5519,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1735,Z6590,Z1735,Z1735⟩,⟨Z2632,Z7285,Z2632,Z2632⟩,Z3436⟩⟩,⟨⟨⟨(R (R (R (R u68 Z193 68) u72 72) u76 76) u100 100),Z3752,(R (R (R (R u68 Z193 68) u72 72) u76 76) u100 100),(R (R (R (R u68 Z193 68) u72 72) u76 76) u100 100)⟩,⟨(R Z1196 u85 85),Z6030,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u101 Z1997 101),Z6977,(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨(R u116 Z2891 116),Z7544,(R u116 Z2891 116),(R u116 Z2891 116)⟩⟩,⟨⟨(R u27 Z531 27),(R Z4952 u76 76),(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u91 Z1387 91),Z6170,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u37 Z2294 37),Z7083,(R u37 Z2294 37),(R u37 Z2294 37)⟩,⟨(R u121 Z3132 121),Z7666,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R Z749 u16 16),Z5308,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1553,Z6454,Z1553,Z1553⟩,⟨(R u108 Z2467 108),Z7176,(R u108 Z2467 108),(R u108 Z2467 108)⟩,⟨Z3276,Z7794,Z3276,Z3276⟩⟩,⟨⟨(R u68 Z1029 68),Z5591,(R u68 Z1029 68),(R u68 Z1029 68)⟩,⟨Z1819,Z6665,Z1819,Z1819⟩,⟨(R u37 Z2703 37),Z7335,(R u37 Z2703 37),(R u37 Z2703 37)⟩,Z3495⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3578,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1103,Z5661,Z1103,Z1103⟩,⟨(R u101 Z1897 101),Z6901,(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨Z2775,Z7367,Z2775,Z2775⟩⟩,⟨⟨(R u8 Z306 8),Z3833,(R u8 Z306 8),(R u8 Z306 8)⟩,⟨Z1234,Z6077,Z1234,Z1234⟩,⟨(R u121 Z2106 121),Z7003,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u121 Z2935 121),(R Z7589 u85 85),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z648,Z5089,Z648,Z648⟩,⟨Z1455,Z6246,Z1455,Z1455⟩,⟨Z2353,Z7109,Z2353,Z2353⟩,⟨Z3192,Z7702,Z3192,Z3192⟩⟩,⟨⟨(R u80 (R (R Z829 u72 72) u76 76) 80),Z5441,(R u80 (R (R Z829 u72 72) u76 76) 80),(R u80 (R (R Z829 u72 72) u76 76) 80)⟩,⟨(R Z1627 u16 16),Z6490,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨Z2551,Z7232,Z2551,Z2551⟩,Z3325⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3633,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1134,Z5749,Z1134,Z1134⟩,⟨(R u101 Z1932 101),Z6922,(R u101 Z1932 101),(R u101 Z1932 101)⟩,⟨Z2806,(R Z7498 u85 85),Z2806,Z2806⟩⟩,⟨⟨(R (R u8 (R Z374 u4 4) 8) u16 16),Z3883,(R (R u8 (R Z374 u4 4) 8) u16 16),(R (R u8 (R Z374 u4 4) 8) u16 16)⟩,⟨Z1321,Z6106,Z1321,Z1321⟩,⟨(R u108 Z2158 108),Z7030,(R u108 Z2158 108),(R u108 Z2158 108)⟩,⟨(R u121 Z2973 121),(R Z7621 u85 85),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z691,Z5146,Z691,Z691⟩,⟨Z1507,Z6354,Z1507,Z1507⟩,⟨Z2389,Z7129,Z2389,Z2389⟩,⟨Z3211,Z7731,Z3211,Z3211⟩⟩,⟨⟨Z921,Z5495,Z921,Z921⟩,⟨(R u37 (R u1 Z1666 1) 37),Z6525,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2585,Z7254,Z2585,Z2585⟩,Z3394⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3691,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1152,Z5849,Z1152,Z1152⟩,⟨(R u37 Z1969 37),Z6957,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨Z2867,Z7520,Z2867,Z2867⟩⟩,⟨⟨Z478,Z4436,Z478,Z478⟩,⟨(R u27 Z1365 27),Z6139,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u108 (R (R Z2271 u76 76) u100 100) 108),Z7054,(R u108 (R (R Z2271 u76 76) u100 100) 108),(R u108 (R (R Z2271 u76 76) u100 100) 108)⟩,⟨Z3052,Z7650,Z3052,Z3052⟩⟩,⟨⟨(R u80 Z713 80),Z5215,(R u80 Z713 80),(R u80 Z713 80)⟩,⟨Z1531,(R Z6406 u85 85),Z1531,Z1531⟩,⟨Z2435,Z7151,Z2435,Z2435⟩,⟨Z3264,Z7767,Z3264,Z3264⟩⟩,⟨⟨(R u91 Z980 91),Z5540,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R Z1762 u100 100),Z6609,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u116 Z2680 116),Z7310,(R u116 Z2680 116),(R u116 Z2680 116)⟩,Z3443⟩⟩,⟨⟨⟨(R u37 (R u1 Z213 1) 37),Z3764,(R u37 (R u1 Z213 1) 37),(R u37 (R u1 Z213 1) 37)⟩,⟨(R Z1200 u85 85),Z6036,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨Z2011,Z6982,Z2011,Z2011⟩,⟨Z2895,Z7558,Z2895,Z2895⟩⟩,⟨⟨(R u91 Z557 91),(R Z4963 u76 76),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u91 Z1391 91),(R Z6182 u85 85),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u101 Z2307 101),Z7087,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u121 Z3142 121),Z7677,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨(R u80 Z754 80),Z5420,(R u80 Z754 80),(R u80 Z754 80)⟩,⟨(R u27 Z1570 27),Z6460,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R u80 Z2471 80),Z7180,(R u80 Z2471 80),(R u80 Z2471 80)⟩,⟨Z3281,Z7805,Z3281,Z3281⟩⟩,⟨⟨(R u116 Z1033 116),Z5604,(R u116 Z1033 116),(R u116 Z1033 116)⟩,⟨(R u37 Z1878 37),Z6706,(R u37 Z1878 37),(R u37 Z1878 37)⟩,⟨(R u37 Z2719 37),Z7341,(R u37 Z2719 37),(R u37 Z2719 37)⟩,Z3519⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3596,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1107,Z5692,Z1107,Z1107⟩,⟨(R u101 Z1904 101),Z6906,(R u101 Z1904 101),(R u101 Z1904 101)⟩,⟨Z2779,Z7372,Z2779,Z2779⟩⟩,⟨⟨Z317,Z3841,Z317,Z317⟩,⟨(R Z1252 u72 72),Z6082,(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨Z2126,Z7008,Z2126,Z2126⟩,⟨(R u121 Z2940 121),(R Z7596 u85 85),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z669,Z5098,Z669,Z669⟩,⟨Z1470,Z6261,Z1470,Z1470⟩,⟨Z2367,Z7115,Z2367,Z2367⟩,⟨Z3197,Z7707,Z3197,Z3197⟩⟩,⟨⟨(R u65 Z866 65),Z5452,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1636,Z6498,Z1636,Z1636⟩,⟨(R Z2563 u52 52),Z7237,(R Z2563 u52 52),(R Z2563 u52 52)⟩,Z3337⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3641,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1138,(R Z5755 u100 100),Z1138,Z1138⟩,⟨(R u101 Z1936 101),Z6927,(R u101 Z1936 101),(R u101 Z1936 101)⟩,⟨Z2830,Z7503,Z2830,Z2830⟩⟩,⟨⟨(R u1 Z411 1),Z3891,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1331,(R Z6118 u85 85),Z1331,Z1331⟩,⟨Z2170,Z7037,Z2170,Z2170⟩,⟨(R u121 Z2979 121),Z7634,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u80 Z700 80),Z5168,(R u80 Z700 80),(R u80 Z700 80)⟩,⟨Z1513,Z6369,Z1513,Z1513⟩,⟨Z2401,Z7135,Z2401,Z2401⟩,⟨Z3240,Z7738,Z3240,Z3240⟩⟩,⟨⟨Z927,Z5502,Z927,Z927⟩,⟨(R u101 (R u65 Z1692 65) 101),Z6558,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨Z2606,Z7263,Z2606,Z2606⟩,Z3413⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3739,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1173,Z5871,Z1173,Z1173⟩,⟨(R u37 Z1973 37),(R Z6963 u85 85),(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨Z2874,Z7528,Z2874,Z2874⟩⟩,⟨⟨(R Z506 u76 76),(R Z4585 u100 100),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R u27 Z1377 27),Z6150,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u108 (R (R Z2275 u76 76) u100 100) 108),Z7059,(R u108 (R (R Z2275 u76 76) u100 100) 108),(R u108 (R (R Z2275 u76 76) u100 100) 108)⟩,⟨(R u116 (R u108 Z3092 108) 116),Z7655,(R u116 (R u108 Z3092 108) 116),(R u116 (R u108 Z3092 108) 116)⟩⟩,⟨⟨Z717,Z5220,Z717,Z717⟩,⟨Z1539,(R Z6420 u85 85),Z1539,Z1539⟩,⟨Z2449,Z7162,Z2449,Z2449⟩,⟨Z3268,Z7774,Z3268,Z3268⟩⟩,⟨⟨(R u68 Z1018 68),Z5568,(R u68 Z1018 68),(R u68 Z1018 68)⟩,⟨Z1787,Z6620,Z1787,Z1787⟩,⟨(R u116 Z2691 116),Z7318,(R u116 Z2691 116),(R u116 Z2691 116)⟩,Z3449⟩⟩,⟨⟨⟨Z247,Z3810,Z247,Z247⟩,⟨Z1208,Z6048,Z1208,Z1208⟩,⟨(R u8 Z2031 8),Z6987,(R u8 Z2031 8),(R u8 Z2031 8)⟩,⟨Z2899,(R Z7569 u85 85),Z2899,Z2899⟩⟩,⟨⟨(R (R Z589 u4 4) u44 44),(R Z4980 u76 76),(R (R Z589 u4 4) u44 44),(R (R Z589 u4 4) u44 44)⟩,⟨(R u27 Z1398 27),Z6194,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u101 Z2316 101),Z7094,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨Z3155,Z7685,Z3155,Z3155⟩⟩,⟨⟨(R u80 Z759 80),Z5425,(R u80 Z759 80),(R u80 Z759 80)⟩,⟨(R u91 Z1584 91),Z6469,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u80 Z2476 80),Z7206,(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨Z3286,Z7810,Z3286,Z3286⟩⟩,⟨⟨Z1063,(R Z5614 u100 100),Z1063,Z1063⟩,⟨(R u37 Z1882 37),Z6887,(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨(R u101 Z2734 101),Z7347,(R u101 Z2734 101),(R u101 Z2734 101)⟩,Z3525⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33182 ok33182)
