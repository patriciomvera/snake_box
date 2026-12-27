import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4_R1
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
private def s14705 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 127558113624084) (lf 155655) (lf 155655)) (node (lf 1827015) (lf 1071977672089649240) (lf 1827015) (lf 1827015)) (lf 3506485) (lf 129757942800488)) (node (node (lf 88521357615255) (lf 1062952876890357792) (lf 88521357615255) (lf 88521357615255)) (lf 141302345375905) (lf 116559910174766) (lf 15837986824)) (node (node (lf 61026184060971) (lf 129757271015460) (lf 61026184060971) (lf 61026184060971)) (lf 141303419347177) (lf 7822203205952626606120) (lf 129751901700110)) (node (node (lf 9224218816401005428890) (lf 999920075367235632) (lf 9224218816401005428890) (lf 9224218816401005428890)) (lf 70927023726687) (lf 9150611991234194735176) (lf 990910674807488526))) (node (node (node (lf 148437157003279) (lf 9445453626350655242266) (lf 148437157003279) (lf 148437157003279)) (lf 134155184308437) (lf 3318163) (lf 1044913185854963720)) (node (node (lf 10625756950164884652056) (lf 1062968270053376032) (lf 10625756950164884652056) (lf 10625756950164884652056)) (lf 61029942616135) (lf 126456722931776) (lf 120958090608648)) (node (node (lf 62126769446953) (lf 936852087995072554) (lf 62126769446953) (lf 62126769446953)) (lf 2007267) (lf 7896107275837910876200) (lf 9445453619753585475598)) (node (node (lf 12953575583) (lf 972891881338503228) (lf 12953575583) (lf 12953575583)) (lf 141304224751809) (lf 135805256138760) (lf 87963346403348))) (node (node (node (lf 14429708439) (lf 120960238960666) (lf 14429708439) (lf 14429708439)) (lf 66526963769369) (lf 3219847) (lf 720660604922314760)) (node (node (lf 26940786647049) (lf 120958090608676) (lf 26940786647049) (lf 26940786647049)) (lf 66527500509225) (lf 8412471985918548705304) (lf 120959567183880)) (node (node (lf 1515699) (lf 129757137420330) (lf 1515699) (lf 1515699)) (lf 16712114357) (lf 8855301942174068244526) (lf 8560054940210190172174)) (node (node (lf 7121298999747529801888) (lf 1071986466303623228) (lf 7121298999747529801888) (lf 7121298999747529801888)) (lf 3211535) (lf 129754385874976) (lf 140746078584852))) (node (node (node (lf 1270046982634954770) (lf 129753109790752) (lf 1270046982634954770) (lf 1270046982634954770)) (lf 1843297) (lf 109961766567966) (lf 114359946969096)) (node (node (lf 163831125229611) (lf 1153030364848504868) (lf 163831125229611) (lf 163831125229611)) (lf 69826438291503) (lf 900818886352863260) (lf 122060555403272)) (node (node (lf 12416622745) (lf 8560181059691454447664) (lf 12416622745) (lf 12416622745)) (lf 9445854497302006923448) (lf 9298059832039456702516) (lf 8560136005003482988558)) (node (node (lf 48933166964745) (lf 1153051260267528262) (lf 48933166964745) (lf 48933166964745)) (lf 3277089) (lf 129754386006064) (lf 129754989035540)))) (node (node (node (node (lf 1006706695) (lf 1071978764487606292) (lf 1006706695) (lf 1006706695)) (node (lf 1826959) (lf 9445804941206451241048) (lf 1826959) (lf 1826959)) (lf 3350935) (lf 140753327513728)) (node (node (lf 87421577519247) (lf 990900780410650656) (lf 87421577519247) (lf 87421577519247)) (lf 15504023779) (lf 136351119769646) (lf 846770192460890120)) (node (node (lf 96218744414351) (lf 1153049056546455588) (lf 96218744414351) (lf 96218744414351)) (lf 141303419347121) (lf 9150368779262130241576) (lf 936833394418073614)) (node (node (lf 33539064504349) (lf 1153042462698111024) (lf 33539064504349) (lf 33539064504349)) (lf 9445881518900173848766) (lf 8265105231896812109908) (lf 999920073085534222))) (node (node (node (lf 1812111379) (lf 1071941381091786778) (lf 1812111379) (lf 1812111379)) (lf 9076798002144061472918) (lf 3178857) (lf 87963077869576)) (node (node (lf 123158188531870) (lf 1071977668331552800) (lf 123158188531870) (lf 123158188531870)) (lf 9076843046387410583718) (lf 139651399532616) (lf 1071953475719790600)) (node (node (lf 1369155863667154990) (lf 936857585553293354) (lf 1369155863667154990) (lf 1369155863667154990)) (lf 2023603) (lf 9150485872852442087464) (lf 891790796242845710)) (node (node (lf 17114325179) (lf 129756332261436) (lf 17114325179) (lf 17114325179)) (lf 3227907) (lf 806237801317482510) (lf 999887084514967572))) (node (node (node (lf 48929945329673) (lf 8191327230915257237530) (lf 48929945329673) (lf 48929945329673)) (lf 136903762026697) (lf 10200776728) (lf 891797393312530440)) (node (node (lf 57727649128457) (lf 1153018270220419108) (lf 57727649128457) (lf 57727649128457)) (lf 9150666052579048063144) (lf 7896017195049270280216) (lf 118761215164424)) (node (node (lf 1564851) (lf 1062977066817617962) (lf 1564851) (lf 1564851)) (lf 16443547829) (lf 9150485876150976970798) (lf 7305703364793423233038)) (node (node (lf 9445602263833815416992) (lf 999913479773864006) (lf 9445602263833815416992) (lf 9445602263833815416992)) (lf 3326223) (lf 16577593380) (lf 129753780928532))) (node (node (node (lf 1523867) (lf 8560054950105794822176) (lf 1523867) (lf 1523867)) (lf 123710025212121) (lf 102265856147496) (lf 1044923081459761160)) (node (node (lf 12483674283) (lf 127557308317732) (lf 12483674283) (lf 12483674283)) (lf 1974385) (lf 1116998268757737500) (lf 1044957166320730120)) (node (node (lf 16711688377) (lf 120960239140912) (lf 16711688377) (lf 16711688377)) (lf 16980598971) (lf 9298059835337991585850) (lf 936857583674245134)) (node (node (lf 7047028745) (lf 129756869296216) (lf 7047028745) (lf 7047028745)) (lf 3260709) (lf 114362498310214) (lf 129755660206100)))) (node (node (node (node (lf 1188972293469052934) (lf 6493974574551758274586) (lf 1188972293469052934) (lf 1188972293469052934)) (node (lf 131956429430984) (lf 1071984269427851368) (lf 131956429430984) (lf 131956429430984)) (lf 3293509) (lf 765690004797243400)) (node (node (lf 8191075032088930599054) (lf 972891879459455008) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 7047258149) (lf 105565196386356) (lf 120957687906312)) (node (node (lf 8781442908838841073806) (lf 7305703380186586021930) (lf 8781442908838841073806) (lf 8781442908838841073806)) (lf 132506789224625) (lf 7379508369780556333096) (lf 720654008121032718)) (node (node (lf 68723570810909) (lf 1062977067220271152) (lf 68723570810909) (lf 68723570810909)) (lf 70927023841345) (lf 9150593984532266614870) (lf 1062977064938569742))) (node (node (node (lf 46732801122323) (lf 936845489851465754) (lf 46732801122323) (lf 46732801122323)) (lf 66526963769431) (lf 3244399) (lf 103358119706632)) (node (node (lf 55528894308389) (lf 1062977066146529312) (lf 55528894308389) (lf 55528894308389)) (lf 57731273498697) (lf 711652306021744664) (lf 972880879511109640)) (node (node (lf 1482931) (lf 120960239091754) (lf 1482931) (lf 1482931)) (lf 1859795) (lf 8486529186987256873000) (lf 1044913185855143950)) (node (node (lf 1581121) (lf 8781623059966734303292) (lf 1581121) (lf 1581121)) (lf 3326211) (lf 1071955127135223822) (lf 96760244764692))) (node (node (node (lf 101165808427158) (lf 8781650062872800903194) (lf 101165808427158) (lf 101165808427158)) (lf 15034196180) (lf 98966247473176) (lf 129752707055624)) (node (node (lf 1044936280432255142) (lf 1071960072789655588) (lf 1044936280432255142) (lf 1044936280432255142)) (lf 139104396091621) (lf 7896161310237346398232) (lf 15839395848)) (node (node (lf 1564823) (lf 7969840213335401267248) (lf 1564823) (lf 1564823)) (lf 2089207) (lf 9372026949020989390894) (lf 8191147080333092323342)) (node (node (lf 1468220762355195910) (lf 990910678565584966) (lf 1468220762355195910) (lf 1468220762355195910)) (lf 3277077) (lf 1071955129014272042) (lf 972874282441244692))) (node (node (node (lf 33537051025429) (lf 936845490254118944) (lf 33537051025429) (lf 33537051025429)) (lf 141302345474265) (lf 126455112319016) (lf 96760244764680)) (node (node (lf 15906349227) (lf 120960775290916) (lf 15906349227) (lf 15906349227)) (lf 132507192107241) (lf 1144024264971190300) (lf 130857722298376)) (node (node (lf 34638710399019) (lf 1071971072335527984) (lf 34638710399019) (lf 34638710399019)) (lf 141304224768221) (lf 8855446067257749012544) (lf 8781541969884674048014)) (node (node (lf 128107668971721) (lf 130856649359470) (lf 128107668971721) (lf 128107668971721)) (lf 3244331) (lf 15839395891) (lf 127557308317716)))) (node (node (node (node (lf 1188989886728962057) (lf 8191075029336124031002) (lf 1188989886728962057) (lf 1188989886728962057)) (node (lf 121510599237843) (lf 1071986468585324638) (lf 121510599237843) (lf 121510599237843)) (lf 3293511) (lf 114358738862088)) (node (node (lf 1318945) (lf 1071971071261786144) (lf 1318945) (lf 1318945)) (lf 134155989721314) (lf 131953878499386) (lf 846773490995822600)) (node (node (lf 1450033) (lf 8191147095726255112234) (lf 1450033) (lf 1450033)) (lf 9445818464107209818288) (lf 8265006128515753967656) (lf 936836692953006094)) (node (node (lf 16980091067) (lf 936857586761252924) (lf 16980091067) (lf 16980091067)) (lf 70926889525313) (lf 12012781576) (lf 720660604922314772))) (node (node (node (lf 10182981046451145187346) (lf 8781442897289941483546) (lf 10182981046451145187346) (lf 10182981046451145187346)) (lf 66526963769429) (lf 3391859) (lf 14764113928)) (node (node (lf 1315106070263562277) (lf 846773490995822628) (lf 1315106070263562277) (lf 1315106070263562277)) (lf 57731273269289) (lf 900803493189877784) (lf 1071960072789655560)) (node (node (lf 103366442524850) (lf 1153035865225691178) (lf 103366442524850) (lf 103366442524850)) (lf 8389566565) (lf 9372080988917983051816) (lf 6936741461720796839950)) (node (node (lf 70922862469153) (lf 8781650081564498575420) (lf 70922862469153) (lf 70922862469153)) (lf 3260681) (lf 15839158292) (lf 122052099211284))) (node (node (node (lf 118759605141657) (lf 114359947001888) (lf 118759605141657) (lf 118759605141657)) (lf 1826911) (lf 131951596797976) (lf 765699900402040840)) (node (node (lf 127555698294953) (lf 120959567183908) (lf 127555698294953) (lf 127555698294953)) (lf 138554573168868) (lf 900812289282998300) (lf 999917870841004040)) (node (node (lf 3825639449) (lf 9445579739234849751088) (lf 3825639449) (lf 3825639449)) (lf 141303956185305) (lf 9150449850652492824628) (lf 9445525677347623534606)) (node (node (lf 5973286983) (lf 1071977670881689670) (lf 5973286983) (lf 5973286983)) (lf 3244315) (lf 972875937614594096) (lf 1071953475719790612))) (node (node (node (lf 18144022454287) (lf 8560081971703559094304) (lf 18144022454287) (lf 18144022454287)) (lf 141302345474209) (lf 98967723868206) (lf 118753161674760)) (node (node (lf 1941693) (lf 127558113624100) (lf 1941693) (lf 1941693)) (lf 141303419363561) (lf 6641611585233067819048) (lf 792711602964168718)) (node (node (lf 138001260044443) (lf 8560262124484747264048) (lf 138001260044443) (lf 138001260044443)) (lf 141304224522429) (lf 9372081002112122585152) (lf 1044949472289554446)) (node (node (lf 1712327) (lf 130857723101294) (lf 1712327) (lf 1712327)) (lf 3211569) (lf 130855843815534) (lf 120960775290900))))) (node (node (node (node (node (lf 286727) (lf 15839494164) (lf 286727) (lf 286727)) (node (lf 1958087) (lf 8781650096957661364312) (lf 1958087) (lf 1958087)) (lf 3408183) (lf 1071984266676387944)) (node (node (lf 88521357615247) (lf 9445579730438756728864) (lf 88521357615247) (lf 88521357615247)) (lf 9445746397716005126304) (lf 117659421818926) (lf 130849265975304)) (node (node (lf 61026184060943) (lf 1071978764487606308) (lf 61026184060943) (lf 61026184060943)) (lf 132507057856721) (lf 8264925063722461151272) (lf 1071934784021889038)) (node (node (lf 1548349) (lf 1044956071641022512) (lf 1548349) (lf 1548349)) (lf 9445881521099734106334) (lf 9150620998433449492552) (lf 8191327224318187470862))) (node (node (node (lf 1215997190170861574) (lf 114359544348698) (lf 1215997190170861574) (lf 1215997190170861574)) (lf 52232775721031) (lf 3342687) (lf 129751901650952)) (node (node (lf 10625756967207516225564) (lf 8781623044573571514400) (lf 10625756967207516225564) (lf 10625756967207516225564)) (lf 108203214782563847118798886) (lf 131954281152576) (lf 999895880608120840)) (node (node (lf 1369129474381430824) (lf 8191201138921783656490) (lf 1369129474381430824) (lf 1369129474381430824)) (lf 2007251) (lf 8412616109902717845544) (lf 765690004797423630)) (node (node (lf 17114341567) (lf 120960239239228) (lf 17114341567) (lf 17114341567)) (lf 141303956250817) (lf 15839158280) (lf 792721498568917012))) (node (node (node (lf 1253401) (lf 129756331982874) (lf 1253401) (lf 1253401)) (lf 123709622493385) (lf 3416479) (lf 84664811470856)) (node (node (lf 57727649128485) (lf 999895880608120868) (lf 57727649128485) (lf 57727649128485)) (lf 108807456308923179341512744) (lf 7084333434206809341976) (lf 1044943972181000200)) (node (node (lf 1564857) (lf 1071977669002641450) (lf 1564857) (lf 1564857)) (lf 16980549845) (lf 7822320302841473335342) (lf 1062942980077600782)) (node (node (lf 9445602264933595545776) (lf 1153051259596439612) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 3244303) (lf 135805525032992) (lf 114360618139668))) (node (node (node (lf 1270046982769172498) (lf 6494019613846566944800) (lf 1270046982769172498) (lf 1270046982769172498)) (lf 70925010329689) (lf 123155906297886) (lf 972865486348091400)) (node (node (lf 163831125205026) (lf 118761215164452) (lf 163831125205026) (lf 163831125205026)) (lf 1648386740367253606) (lf 900822184887795740) (lf 127558113624072)) (node (node (lf 16711622837) (lf 1062958375522320432) (lf 16711622837) (lf 16711622837)) (lf 2056315) (lf 8855401024664405458996) (lf 1062952875682398222)) (node (node (lf 57729259986953) (lf 120960776274008) (lf 57729259986953) (lf 57729259986953)) (lf 3178789) (lf 1071955129416925232) (lf 1153024867290284052)))) (node (node (node (node (lf 4764803079) (lf 129757942186004) (lf 4764803079) (lf 4764803079)) (node (lf 1958031) (lf 129757272047710) (lf 1958031) (lf 1958031)) (lf 3178821) (lf 78066667864072)) (node (node (lf 105014032031887) (lf 8560181050895361425440) (lf 105014032031887) (lf 105014032031887)) (lf 15436906723) (lf 138550143057966) (lf 891806189405683720)) (node (node (lf 105015105904783) (lf 130857722298404) (lf 105015105904783) (lf 105015105904783)) (lf 132507057660081) (lf 9297942731852075089960) (lf 7969687072256372719630)) (node (node (lf 68723570860085) (lf 8560289146082511536176) (lf 68723570860085) (lf 68723570860085)) (lf 9408965512754617893054) (lf 9150548947436481200212) (lf 1044956069359321102))) (node (node (node (lf 5570207763) (lf 936842191316533274) (lf 5570207763) (lf 5570207763)) (lf 9076798001593970114710) (lf 3211625) (lf 2416082952)) (node (node (lf 123158188531864) (lf 8560289137286418513952) (lf 123158188531864) (lf 123158188531864)) (lf 9076870067985174806694) (lf 139653010145376) (lf 1153018270220419080)) (node (node (lf 1369155863667154984) (lf 8560181056392919564330) (lf 1369155863667154984) (lf 1369155863667154984)) (lf 2056419) (lf 9298059825442386935848) (lf 114358739042318)) (node (node (lf 12819226783) (lf 1071971073140834364) (lf 12819226783) (lf 12819226783)) (lf 3260675) (lf 806241099852414990) (lf 1044923081459761172))) (node (node (node (lf 48930482233353) (lf 1062968269650722842) (lf 48930482233353) (lf 48930482233353)) (lf 119311307448473) (lf 86871619387416) (lf 114359544266760)) (node (node (lf 128104984289447) (lf 114361826246692) (lf 128104984289447) (lf 128104984289447)) (lf 8855486620552901755048) (lf 9298023787849274884120) (lf 14765654024)) (node (node (lf 1466535) (lf 1071986465095663658) (lf 1466535) (lf 1466535)) (lf 16443416757) (lf 8486529190285791756334) (lf 936845489046159374)) (node (node (lf 827477) (lf 1044949476047650886) (lf 827477) (lf 827477)) (lf 3178773) (lf 15839158308) (lf 1071950177184858132))) (node (node (node (lf 12483543195) (lf 1062942981285560352) (lf 12483543195) (lf 12483543195)) (lf 123710025212113) (lf 105564391079976) (lf 129753109757960)) (node (node (lf 1450155) (lf 15839395876) (lf 1450155) (lf 1450155)) (lf 70926084202601) (lf 1135012667535654940) (lf 129757271015432)) (node (node (lf 12416524441) (lf 999913478297468976) (lf 12416524441) (lf 12416524441)) (lf 17114816699) (lf 9371846811632964010042) (lf 7969885230639977381902)) (node (node (lf 57730333745161) (lf 1071975472529522776) (lf 57730333745161) (lf 57730333745161)) (lf 3309861) (lf 1044943977214443590) (lf 118761215164436)))) (node (node (node (node (lf 1188989885655097350) (lf 7305631313796454940698) (lf 1188989885655097350) (lf 1188989885655097350)) (node (lf 5839167571) (lf 130857723199598) (lf 5839167571) (lf 5839167571)) (lf 3162439) (lf 792711602964119560)) (node (node (lf 8191210140627843104910) (lf 120960239009824) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 7852564517) (lf 131953475846196) (lf 1044928579017981960)) (node (node (lf 8781505959783715651726) (lf 936845490925207594) (lf 8781505959783715651726) (lf 8781505959783715651726)) (lf 141303419117745) (lf 8412526037910170271784) (lf 6272613639069771235342)) (node (node (lf 11658630518499585720348) (lf 9445777897618454413360) (lf 11658630518499585720348) (lf 11658630518499585720348)) (lf 70927023808609) (lf 9372063005305799114848) (lf 8781695092272004923406))) (node (node (node (lf 29139004497941) (lf 7969786158045244817434) (lf 29139004497941) (lf 29139004497941)) (lf 53332287348761) (lf 3285391) (lf 108856348934152)) (node (node (lf 1315079681179164706) (lf 1071986464424575008) (lf 1315079681179164706) (lf 1315079681179164706)) (lf 57731273498665) (lf 783709901133414424) (lf 999902477677985800)) (node (node (lf 1532083) (lf 999913477894815786) (lf 1532083) (lf 1532083)) (lf 1859763) (lf 9150611973642008690728) (lf 129751901831182)) (node (node (lf 35738221944865) (lf 129757137567804) (lf 35738221944865) (lf 35738221944865)) (lf 3178761) (lf 1153019920428040206) (lf 13958938644))) (node (node (node (lf 118757994471574) (lf 1062977065743876122) (lf 118757994471574) (lf 118757994471574)) (lf 16913268957) (lf 105563317338136) (lf 1071941381091704840)) (node (node (lf 127555161366694) (lf 1153024867290284068) (lf 127555161366694) (lf 127555161366694)) (lf 16175177957) (lf 8412670144302153367576) (lf 130855843250184)) (node (node (lf 1368215) (lf 8191201142220318539824) (lf 1368215) (lf 1368215)) (lf 2023655) (lf 7379535397975390371892) (lf 8560081961807954444302)) (node (node (lf 1468229558448218118) (lf 8560262136579375169606) (lf 1468229558448218118) (lf 1468229558448218118)) (lf 3293461) (lf 846775148047990832) (lf 120958090608660))) (node (node (node (lf 33537319477269) (lf 7969786161343779700768) (lf 33537319477269) (lf 33537319477269)) (lf 123709890961569) (lf 131952670539816) (lf 103358119837704)) (node (node (lf 1941675) (lf 999917870841004068) (lf 1941675) (lf 1941675)) (lf 141303419363565) (lf 1144046255204073500) (lf 140753327095816)) (node (node (lf 33539064422427) (lf 1153035865628344368) (lf 33539064422427) (lf 33539064422427)) (lf 139105067180253) (lf 9371954901322555981888) (lf 972891878251495438)) (node (node (lf 118761216090310) (lf 129757271949406) (lf 118761216090310) (lf 118761216090310)) (lf 3309867) (lf 15839396019) (lf 15839395860)))) (node (node (node (node (lf 1171471) (lf 8560009910810986151962) (lf 1171471) (lf 1171471)) (node (lf 134705007239381) (lf 9445804944504986124382) (lf 134705007239381) (lf 134705007239381)) (lf 3342663) (lf 972855590743293960)) (node (node (lf 53328528793629) (lf 1153035864554602528) (lf 53328528793629) (lf 53328528793629)) (lf 134156258156770) (lf 138550948364346) (lf 891809487940616200)) (node (node (lf 35737416622121) (lf 8560081977201117233194) (lf 35737416622121) (lf 35737416622121)) (lf 111830139851395718072385586) (lf 9150449844055423057960) (lf 7969714093854136991758)) (node (node (lf 16980123837) (lf 990900782289698876) (lf 16980123837) (lf 16980123837)) (lf 70926889394241) (lf 98418102239240) (lf 792718200033984532))) (node (node (node (lf 10182981059645553156114) (lf 9445525683944693301274) (lf 10182981059645553156114) (lf 10182981059645553156114)) (lf 53332287332377) (lf 3252619) (lf 122052099080200)) (node (node (lf 6912548903) (lf 891809487940616228) (lf 6912548903) (lf 6912548903)) (lf 66527500738633) (lf 6420223625954293252120) (lf 1153024867290284040)) (node (node (lf 1098981675520925874) (lf 8560262121186212380714) (lf 1098981675520925874) (lf 1098981675520925874)) (lf 8389566549) (lf 7896017207143898185774) (lf 7305676343195658960910)) (node (node (lf 106115691323553) (lf 9445732868219250393148) (lf 106115691323553) (lf 106115691323553)) (lf 3293449) (lf 16577822740) (lf 127550328438804))) (node (node (node (lf 1269787) (lf 972865486348124192) (lf 1269787) (lf 1269787)) (lf 69825498701911) (lf 10603446300) (lf 792721498568917000)) (node (node (lf 1400875) (lf 999907975236206628) (lf 1400875) (lf 1400875)) (lf 1957999) (lf 1026913080728420380) (lf 1044953867785797640)) (node (node (lf 4362543129) (lf 936857585955946544) (lf 4362543129) (lf 4362543129)) (lf 9445854497302812360888) (lf 9298023803242437673012) (lf 7305757407988951777294)) (node (node (lf 7047028807) (lf 1062971571138445382) (lf 7047028807) (lf 7047028807)) (lf 3293467) (lf 120958292983856) (lf 1153018270220419092))) (node (node (node (lf 52229017165851) (lf 1062946279820492832) (lf 52229017165851) (lf 52229017165851)) (lf 141302345441489) (lf 102266258800686) (lf 14764245000)) (node (node (lf 129754989985962) (lf 15839494180) (lf 129754989985962) (lf 129754989985962)) (lf 132507192074449) (lf 6862972514117985091624) (lf 114358738911246)) (node (node (lf 7010609527555859234970) (lf 1062968271127117872) (lf 7010609527555859234970) (lf 7010609527555859234970)) (lf 139104664527069) (lf 8412724213885960978504) (lf 129756331884558)) (node (node (lf 1827025) (lf 140753327751296) (lf 1827025) (lf 1827025)) (lf 3244337) (lf 140751448465536) (lf 129756868313108))))) (node (node (node (node (node (lf 286739) (lf 130856648556564) (lf 286739) (lf 286739)) (node (lf 1630351) (lf 1062977069904625752) (lf 1630351) (lf 1630351)) (lf 3178813) (lf 130857722863726)) (node (node (lf 105014166282395) (lf 936857584882204704) (lf 105014166282395) (lf 105014166282395)) (lf 9445746397715736690848) (lf 123156980039726) (lf 140746078584840)) (node (node (lf 61026049810471) (lf 129757942186020) (lf 61026049810471) (lf 61026049810471)) (lf 132507057856689) (lf 8412499016312405999656) (lf 5903651735997144842254)) (node (node (lf 35738222026805) (lf 129757137469488) (lf 35738222026805) (lf 35738222026805)) (lf 9445881521099734106302) (lf 9372026963314640552008) (lf 8560262105793049591822))) (node (node (node (lf 11678236815) (lf 972862187813240858) (lf 11678236815) (lf 11678236815)) (lf 119311441649815) (lf 3514795) (lf 1071934784021839880)) (node (node (lf 10625756967207516225560) (lf 1044956070567280672) (lf 10625756967207516225560) (lf 10625756967207516225560)) (lf 128108608643271) (lf 138551351017536) (lf 1044931877552914440)) (node (node (lf 11216124835161333678120) (lf 8781496949281563050026) (lf 11216124835161333678120) (lf 11216124835161333678120)) (lf 2007219) (lf 8486403086197690269736) (lf 792711602964299790)) (node (node (lf 12819325103) (lf 999913479102775356) (lf 12819325103) (lf 12819325103)) (lf 9482761497348356702400) (lf 130853897093128) (lf 891800691847462932))) (node (node (node (lf 18143619751945) (lf 1071971070859132954) (lf 18143619751945) (lf 18143619751945)) (lf 136904298930389) (lf 3441021) (lf 792718200033984520)) (node (node (lf 31338833158153) (lf 1044931877552914468) (lf 31338833158153) (lf 31338833158153)) (lf 136904835899593) (lf 7379508360984463310872) (lf 129755660206088)) (node (node (lf 1515687) (lf 1062971569259397162) (lf 1515687) (lf 1515687)) (lf 16980549813) (lf 8412616113201252728878) (lf 8781415869095107444750)) (node (node (lf 9445602264933595480224) (lf 972891882009591878) (lf 9445602264933595480224) (lf 9445602264933595480224)) (lf 3260687) (lf 98418102239268) (lf 972870983906312212))) (node (node (node (lf 1294491) (lf 936842191719186464) (lf 1294491) (lf 1294491)) (lf 53332690018337) (lf 95668786282536) (lf 120957016735752)) (node (node (lf 1342104577880973346) (lf 14765654052) (lf 1342104577880973346) (lf 1342104577880973346)) (lf 1648379043718676526) (lf 900825483422728220) (lf 15839494152)) (node (node (lf 12953526441) (lf 9445624775231123537968) (lf 12953526441) (lf 12953526441)) (lf 8389615675) (lf 9371909858729212428340) (lf 8781496933888400261134)) (node (node (lf 7047159881) (lf 999917878491463768) (lf 7047159881) (lf 7047159881)) (lf 3195173) (lf 114361827221564) (lf 114362497417236)))) (node (node (node (node (lf 4764852231) (lf 130857722298388) (lf 4764852231) (lf 4764852231)) (node (lf 1071978771065127054) (lf 1071978771869712478) (lf 1071978771065127054) (lf 1071978771065127054)) (lf 3195205) (lf 720654007852449800)) (node (node (lf 122606218076303) (lf 1062958374448578592) (lf 122606218076303) (lf 122606218076303)) (lf 1876069) (lf 139649654702126) (lf 114360618139656)) (node (node (lf 7010555477762724118670) (lf 140753327095844) (lf 7010555477762724118670) (lf 7010555477762724118670)) (lf 141303419314385) (lf 9371729708147047514152) (lf 8559982882616152113166)) (node (node (lf 68723570860061) (lf 1062971569662050352) (lf 68723570860061) (lf 68723570860061)) (lf 2105473) (lf 9150593983432754987092) (lf 129757137190926))) (node (node (node (lf 29138736029715) (lf 1062942980882907162) (lf 29138736029715) (lf 29138736029715)) (lf 1777753) (lf 3309929) (lf 93461307097096)) (node (node (lf 2885984291) (lf 1062971568588308512) (lf 2885984291) (lf 2885984291)) (lf 1908841) (lf 138554572243056) (lf 891816085010481160)) (node (node (lf 16174817457) (lf 1062958375119667242) (lf 16174817457) (lf 16174817457)) (lf 2056403) (lf 9371846801737359360040) (lf 972855590743474190)) (node (node (lf 17114325167) (lf 1153035866433650748) (lf 17114325167) (lf 17114325167)) (lf 3293443) (lf 1044933529370951694) (lf 129753109757972))) (node (node (node (lf 119307817394327) (lf 8781623041275036631066) (lf 119307817394327) (lf 119307817394327)) (lf 136903761928345) (lf 92369177608216) (lf 972862187813158920)) (node (node (lf 128105521225897) (lf 999902477677985828) (lf 128105521225897) (lf 128105521225897)) (lf 9150666052579047833768) (lf 7822320290746845429784) (lf 122059750096904)) (node (node (lf 1466519) (lf 7305757426680649449520) (lf 1466519) (lf 1466519)) (lf 974951) (lf 9150611976940543574062) (lf 7969786151448175050766)) (node (node (lf 178127595274312) (lf 129756332343366) (lf 178127595274312) (lf 178127595274312)) (lf 3195157) (lf 806241101731463210) (lf 846773490995822612))) (node (node (node (lf 18143888236565) (lf 6936768493214165762080) (lf 18143888236565) (lf 18143888236565)) (lf 123710025212065) (lf 109962437656616) (lf 1071944679626637320)) (node (node (lf 15906250923) (lf 130855843250212) (lf 15906250923) (lf 15906250923)) (lf 62129856913457) (lf 1144019866924613660) (lf 1071978764487606280)) (node (node (lf 16711622809) (lf 1044949474571255856) (lf 16711622809) (lf 16711622809)) (lf 2072701) (lf 9298059838636526469184) (lf 990900779202691086)) (node (node (lf 119311039013063) (lf 122060556337246) (lf 119311039013063) (lf 119311039013063)) (lf 3162411) (lf 129755661099078) (lf 14765654036)))) (node (node (node (node (lf 1188989886728839174) (lf 936836693758312474) (lf 1188989886728839174) (lf 1188989886728839174)) (node (lf 1744981) (lf 140753327849600) (lf 1744981) (lf 1744981)) (lf 3211591) (lf 846754799297871880)) (node (node (lf 8191210140627843072142) (lf 999913477223727136) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 1099008067021611234) (lf 138550545711156) (lf 129753780928520)) (node (node (lf 8781505959783715618958) (lf 7969786166841337839658) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 9445818464107210014928) (lf 7084387486198430908456) (lf 6493974567954688507918)) (node (node (lf 11658900736126696718364) (lf 1071986465498316848) (lf 11658900736126696718364) (lf 11658900736126696718364)) (lf 70926889590849) (lf 9150621013826612281444) (lf 1071986463216615438))) (node (node (node (lf 46732801155093) (lf 8191147086930162090010) (lf 46732801155093) (lf 46732801155093)) (lf 66526426882073) (lf 3309935) (lf 13958807560)) (node (node (lf 1315106069458231330) (lf 114360618139684) (lf 1315106069458231330) (lf 1315106069458231330)) (lf 66527500755017) (lf 810731499300290584) (lf 1044938474622779400)) (node (node (lf 33538661720085) (lf 129756332113962) (lf 33538661720085) (lf 33538661720085)) (lf 1728691) (lf 9150620980841263448104) (lf 1071934784022020110)) (node (node (lf 70922862567473) (lf 1153042463503417404) (lf 70922862567473) (lf 70922862567473)) (lf 3211529) (lf 98418102239252) (lf 118753161674772))) (node (node (node (lf 972878685320454294) (lf 1071986464021921818) (lf 972878685320454294) (lf 972878685320454294)) (lf 16913244372) (lf 116558433779736) (lf 1153006175592333320)) (node (node (lf 127555698237606) (lf 114362497417252) (lf 127555698237606) (lf 127555698237606)) (lf 16980517101) (lf 864777994168942620) (lf 140751448047624)) (node (node (lf 9076653869361316282518) (lf 8560136023695180660784) (lf 9076653869361316282518) (lf 9076653869361316282518)) (lf 2023639) (lf 7379562419573154644020) (lf 1062946278612533262)) (node (node (lf 126458200129735) (lf 1044956073117417542) (lf 126458200129735) (lf 126458200129735)) (lf 3162395) (lf 891811144321777712) (lf 999895880608120852))) (node (node (node (lf 10478020867438799962132) (lf 990888685782564896) (lf 10478020867438799962132) (lf 10478020867438799962132)) (lf 141302345474257) (lf 136350717116456) (lf 108856349065224)) (node (node (lf 1548465) (lf 129756868313124) (lf 1548465) (lf 1548465)) (lf 132507192107217) (lf 7084306415907579953182) (lf 1153052355081388040)) (node (node (lf 67624059232299) (lf 990910677089189936) (lf 67624059232299) (lf 67624059232299)) (lf 141304224719069) (lf 9298239982621621616704) (lf 120960238862350)) (node (node (lf 127557845983430) (lf 1071978771064406110) (lf 127557845983430) (lf 127557845983430)) (lf 3326251) (lf 15839395959) (lf 130855843250196)))) (node (node (node (node (lf 148436083138566) (lf 1062937483324686362) (lf 148436083138566) (lf 148436083138566)) (node (lf 120960776315090) (lf 1153051262549229672) (lf 120960776315090) (lf 120960776315090)) (lf 3211615) (lf 120955808628744)) (node (node (lf 53328528777241) (lf 8191327234213792120864) (lf 53328528777241) (lf 53328528777241)) (lf 134156258181349) (lf 117660629778496) (lf 114361020841992)) (node (node (lf 62125695688745) (lf 1062946280491581482) (lf 62125695688745) (lf 62125695688745)) (lf 2023669) (lf 9298023796645367906344) (lf 8191075022739054264334)) (node (node (lf 12953575611) (lf 1062958376327626812) (lf 12953575611) (lf 12953575611)) (lf 116061638510497148122693696) (lf 13960110088) (lf 114359544266772))) (node (node (node (lf 10182981059645553180693) (lf 936852086921330714) (lf 10182981059645553180693) (lf 10182981059645553180693)) (lf 48933972287513) (lf 3449251) (lf 15837855752)) (node (node (lf 11745435815) (lf 114361020842020) (lf 11745435815) (lf 11745435815)) (lf 66527500738601) (lf 6641584554839210524696) (lf 114362497417224)) (node (node (lf 134153036538034) (lf 8781623050071129653290) (lf 134153036538034) (lf 134153036538034)) (lf 8389566517) (lf 8264952088618760306734) (lf 936842190511226894)) (node (node (lf 141300197728417) (lf 1062977068025577532) (lf 141300197728417) (lf 141300197728417)) (lf 3326217) (lf 1044933530176258074) (lf 15837986836))) (node (node (node (lf 32437673631771) (lf 120957016768544) (lf 32437673631771) (lf 32437673631771)) (lf 1576312652513853470) (lf 12080021532) (lf 846764694902669320)) (node (node (lf 1342104577880973346) (lf 1044943972181000228) (lf 1342104577880973346) (lf 1342104577880973346)) (lf 62129856897071) (lf 810743593928343580) (lf 129756868313096)) (node (node (lf 12953526453) (lf 7969885249331675054128) (lf 12953526453) (lf 12953526453)) (lf 9445854497302812229816) (lf 9371810779537410097204) (lf 936852086116024334)) (node (node (lf 4899528713) (lf 1062977068696666182) (lf 4899528713) (lf 4899528713)) (lf 3326235) (lf 999897535378866224) (lf 114361826246676))) (node (node (node (lf 52229017165839) (lf 9445525687243228184608) (lf 52229017165839) (lf 52229017165839)) (lf 123709622460577) (lf 105564793733166) (lf 122052099211272)) (node (node (lf 1433647) (lf 130856648556580) (lf 1433647) (lf 1433647)) (lf 141303419363537) (lf 7084333443002902364200) (lf 120955808677902)) (node (node (lf 9224227824150620029098) (lf 8781623053369664536624) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 139104127525053) (lf 9371954905720602493000) (lf 1071971070053826574)) (node (node (lf 1958097) (lf 1044956074325377112) (lf 1958097) (lf 1958097)) (lf 3309873) (lf 129756869058648) (lf 1071975465952673812))))) (node (node (node (node (node (lf 141839281831942) (lf 129757271015444) (lf 141839281831942) (lf 141839281831942)) (node (lf 1958111) (lf 1071986468182671448) (lf 1958111) (lf 1958111)) (lf 3309885) (lf 135805659873390)) (node (node (lf 122608365609119) (lf 7969885240535582031904) (lf 122608365609119) (lf 122608365609119)) (lf 6913040483) (lf 131953073193006) (lf 792726996127137800)) (node (node (lf 61026049810447) (lf 1071984262045827108) (lf 61026049810447) (lf 61026049810447)) (lf 141303419347153) (lf 8486285992607378423848) (lf 6493947546356924235790)) (node (node (lf 68723839311931) (lf 1071977669405294640) (lf 68723839311931) (lf 68723839311931)) (lf 9445881521099733975230) (lf 9372081006510169096264) (lf 1062968268845416462))) (node (node (node (lf 1543675923) (lf 129752707137562) (lf 1543675923) (lf 1543675923)) (lf 9076770979996205891734) (lf 3408231) (lf 84664140333064)) (node (node (lf 123156108132504) (lf 129757137338400) (lf 123156108132504) (lf 123156108132504)) (lf 9076870068535266394278) (lf 139650862661696) (lf 129754183630856)) (node (node (lf 1369155862660497448) (lf 9445579735936314867754) (lf 1369155862660497448) (lf 1369155862660497448)) (lf 2023635) (lf 8855337967672552390696) (lf 846754799298052110)) (node (node (lf 12819325087) (lf 1044949475376562236) (lf 12819325087) (lf 12819325087)) (lf 3195139) (lf 140749501890568) (lf 114359946969108))) (node (node (node (lf 48930482233365) (lf 1153035864151949338) (lf 48930482233365) (lf 48930482233365)) (lf 123709622493337) (lf 3309953) (lf 846761396367736840)) (node (node (lf 57727112224777) (lf 129754183630884) (lf 57727112224777) (lf 57727112224777)) (lf 9150666052579048063176) (lf 7822230218754297856024) (lf 1071965570347876360)) (node (node (lf 1515671) (lf 8781650071668893925418) (lf 1515671) (lf 1515671)) (lf 16443547861) (lf 8486403089496225153070) (lf 6936768483318561112078)) (node (node (lf 9445602264933327044768) (lf 120960239321158) (lf 9445602264933327044768) (lf 9445602264933327044768)) (lf 3293455) (lf 13960110116) (lf 120957687906324))) (node (node (node (lf 12483543195) (lf 990885387247632416) (lf 12483543195) (lf 12483543195)) (lf 70925010329633) (lf 98967321215016) (lf 999887084514967560)) (node (node (lf 12550791339) (lf 122059750096932) (lf 12550791339) (lf 12550791339)) (lf 1648386740367253550) (lf 1080969471201902620) (lf 130856648556552)) (node (node (lf 12953526425) (lf 972891880533196848) (lf 12953526425) (lf 12953526425)) (lf 17114833147) (lf 8855301948771138011194) (lf 9445579720543152078862)) (node (node (lf 5973286921) (lf 1044953874765250648) (lf 5973286921) (lf 5973286921)) (lf 3227941) (lf 135803646214204) (lf 120959567183892)))) (node (node (node (node (lf 22541666164743) (lf 720660605190799386) (lf 22541666164743) (lf 22541666164743)) (node (lf 132506252353737) (lf 129757943136360) (lf 132506252353737) (lf 132506252353737)) (lf 3260741) (lf 78067741605896)) (node (node (lf 7010483411371519295630) (lf 8781541979780278698016) (lf 7010483411371519295630) (lf 7010483411371519295630)) (lf 6778806309) (lf 102266661453876) (lf 972870983906312200)) (node (node (lf 8781505959783715651750) (lf 6936768498711723900970) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 141303419314353) (lf 7084360464600666636328) (lf 1062934183984447502)) (node (node (lf 68723839311925) (lf 8781650074967428808752) (lf 68723839311925) (lf 68723839311925)) (lf 70927023841401) (lf 9150611997831264501844) (lf 1062971567380348942))) (node (node (node (lf 29139004465171) (lf 8781415875692177211418) (lf 29139004465171) (lf 29139004465171)) (lf 48934106603545) (lf 3211631) (lf 96760244633608)) (node (node (lf 29139809902627) (lf 8781650066171335786528) (lf 29139809902627) (lf 29139809902627)) (lf 66527500755045) (lf 139654083887216) (lf 114361826246664)) (node (node (lf 434227) (lf 972891880130543658) (lf 434227) (lf 434227)) (lf 2056371) (lf 9298167911833444024360) (lf 999877188910350350)) (node (node (lf 17114325151) (lf 1062968271932424252) (lf 17114325151) (lf 17114325151)) (lf 3318163) (lf 129754385727502) (lf 1071944679626637332))) (node (node (node (lf 119309428072601) (lf 1062971568185655322) (lf 119309428072601) (lf 119309428072601)) (lf 138553499295956) (lf 95667712540696) (lf 999883785980035080)) (node (node (lf 101166882300070) (lf 129754989035556) (lf 101166882300070) (lf 101166882300070)) (lf 9150666052578913616040) (lf 8412616101106624823320) (lf 127557308317704)) (node (node (lf 1564839) (lf 936852088397725744) (lf 1564839) (lf 1564839)) (lf 2040055) (lf 9150620984139798331438) (lf 990888684574605326)) (node (node (lf 1630279) (lf 1153035867104739398) (lf 1630279) (lf 1630279)) (lf 3227925) (lf 114361223168042) (lf 114361020842004))) (node (node (node (lf 33537319477275) (lf 7305703374689027883040) (lf 33537319477275) (lf 33537319477275)) (lf 123709890961617) (lf 125355600674856) (lf 93461307228168)) (node (node (lf 1548459) (lf 140751448047652) (lf 1548459) (lf 1548459)) (lf 70926084202545) (lf 1135017065582231580) (lf 129757942185992)) (node (node (lf 1531963) (lf 129756332163120) (lf 1531963) (lf 1531963)) (lf 14020102025499227619388) (lf 9371846814931498893376) (lf 1062958373240619022)) (node (node (lf 128107132035271) (lf 15839494352) (lf 128107132035271) (lf 128107132035271)) (lf 3195179) (lf 127557308932200) (lf 122059750096916)))) (node (node (node (node (lf 9740205152083657170950) (lf 7969714100451206758426) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 5973385237) (lf 1062977070307278942) (lf 5973385237) (lf 5973385237)) (lf 3227975) (lf 891790796242665480)) (node (node (lf 8191210140077751713934) (lf 129756332032032) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 129757943210210) (lf 105565599039546) (lf 1071950177184858120)) (node (node (lf 8781505959233624260750) (lf 990888686453653546) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 8892402629997261095088) (lf 8412553059507934543912) (lf 7305631307199385174030)) (node (node (lf 12953559227) (lf 1153051258791133232) (lf 12953559227) (lf 12953559227)) (lf 70926889525345) (lf 98415820259336) (lf 1153051256509431822))) (node (node (node (lf 10182836931263069331474) (lf 1062946279417839642) (lf 10182836931263069331474) (lf 10182836931263069331474)) (lf 53332287332425) (lf 3342703) (lf 118753161543688)) (node (node (lf 1315106070263537698) (lf 129753780928548) (lf 1315106070263537698) (lf 1315106070263537698)) (lf 66527500754985) (lf 864774695634042904) (lf 129754989035528)) (node (node (lf 93091568025198314593337364) (lf 1071971071932874794) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 9224480056518695862450) (lf 9298275998224501112872) (lf 6494019603950962294798)) (node (node (lf 70922862567457) (lf 1062971570467356732) (lf 70922862567457) (lf 70922862567457)) (lf 3227913) (lf 127555362160660) (lf 14764245012))) (node (node (node (lf 118759605084310) (lf 792721498568949792) (lf 118759605084310) (lf 118759605084310)) (lf 138553499295956) (lf 125354526933016) (lf 87963346403336)) (node (node (lf 1044936280432255142) (lf 972886377069330468) (lf 1044936280432255142) (lf 1044936280432255142)) (lf 16980484325) (lf 810740295393411100) (lf 120960775290888)) (node (node (lf 1515577) (lf 8781496952580097933360) (lf 1515577) (lf 1515577)) (lf 70926621024345) (lf 8855301945472603127860) (lf 8781442890692871716878)) (node (node (lf 1646665) (lf 129757137649734) (lf 1646665) (lf 1646665)) (lf 3195163) (lf 114361223217200) (lf 129754183630868))) (node (node (node (lf 1302559) (lf 8191147090228696973344) (lf 1302559) (lf 1302559)) (lf 123709890896033) (lf 138549740404776) (lf 13958938632)) (node (node (lf 1941681) (lf 1071975465952673828) (lf 1941681) (lf 1941681)) (lf 132507192107185) (lf 8265006123018195828766) (lf 720654007852498958)) (node (node (lf 103916399583387) (lf 8191327243009885143088) (lf 103916399583387) (lf 103916399583387)) (lf 141304224653533) (lf 9372026958916594040896) (lf 999913476015767566)) (node (node (lf 127557846040777) (lf 129757943038056) (lf 127557846040777) (lf 127557846040777)) (lf 3178801) (lf 16577822928) (lf 140751448047636)))) (node (node (node (node (lf 148437156880390) (lf 8781370839695903424538) (lf 148437156880390) (lf 148437156880390)) (node (lf 134154915848402) (lf 1153052362329292910) (lf 134154915848402) (lf 134154915848402)) (lf 3244383) (lf 999877188910170120)) (node (node (lf 10625612834976808796184) (lf 8560262115688654241824) (lf 10625612834976808796184) (lf 10625612834976808796184)) (lf 1892455) (lf 125357211287616) (lf 972874282441244680)) (node (node (lf 62126769446959) (lf 9445525692740786323498) (lf 62126769446959) (lf 62126769446959)) (lf 2056437) (lf 9371810772940340330536) (lf 1062937482519379982)) (node (node (lf 12953575599) (lf 9445624781828193304636) (lf 12953575599) (lf 12953575599)) (lf 141304359002305) (lf 127555362160648) (lf 129752707055636))) (node (node (node (lf 10671562903) (lf 972891879056801818) (lf 10671562903) (lf 10671562903)) (lf 66526426865689) (lf 3187075) (lf 130849265844232)) (node (node (lf 1384489) (lf 972874282441244708) (lf 1384489) (lf 1384489)) (lf 57731139051561) (lf 7379454317788934766616) (lf 972886377069330440)) (node (node (lf 93696104730989123072213014) (lf 1044956071238369322) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (lf 16980582645) (lf 9371756733043346669614) (lf 990885386039672846)) (node (node (lf 141300197630113) (lf 9445777904215524180028) (lf 141300197630113) (lf 141300197630113)) (lf 3162383) (lf 806241101060374560) (lf 130849265975316))) (node (node (node (lf 1270031589472165906) (lf 1044923081459793952) (lf 1270031589472165906) (lf 1270031589472165906)) (lf 1576329145255452702) (lf 12885426204) (lf 891800691847462920)) (node (node (lf 163830319898658) (lf 129755660206116) (lf 163830319898658) (lf 163830319898658)) (lf 69826572574767) (lf 864790088797028380) (lf 1071975465952673800)) (node (node (lf 12416622761) (lf 990900781484392496) (lf 12416622761) (lf 12416622761)) (lf 9187586568371679461560) (lf 7896107282434980642868) (lf 8191201123528620867598)) (node (node (lf 57730333745223) (lf 1071986466974711878) (lf 57730333745223) (lf 57730333745223)) (lf 3490077) (lf 1044933531652653104) (lf 972880879511109652))) (node (node (node (lf 52228882915343) (lf 936852087323983904) (lf 52228882915343) (lf 52228882915343)) (lf 141302345441441) (lf 109962840309806) (lf 127550328438792)) (node (node (lf 26941189349391) (lf 1044957166320730148) (lf 26941189349391) (lf 26941189349391)) (lf 132507191877809) (lf 7379481348182792060968) (lf 1044913185855012878)) (node (node (lf 9224227824150620029082) (lf 9445705840024416354352) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 9445872513900345131196) (lf 8486529204579442917448) (lf 1153035863346642958)) (node (node (lf 1712271) (lf 129757137797208) (lf 1712271) (lf 1712271)) (lf 3424565) (lf 129757271711838) (lf 122060555403284))))))
set_option maxRecDepth 524288 in
private def p14705 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x26644d3806500d2232c0d38201134a025453f8147007e0f0c09c851900221144057802f074d269e004838910fe0f0453f8a9c8bcf02841c4887f00da20f4022875d0012077454d801286930d2409d45e583c210ca130c3d707de098402f43b9879229fa1b5c04b15110da6081802084c3001406f41d587820f5c02f40a183aa0282085c029021507560ea86af03ba26aa050c1d5014226aa085ca7d0796288c02f40a1934607541c4887f0fba1abc022800b08060ee41f0810b107a019403b808d01422694130826704a60da44d6410b8d5e002c08587dc86d30ddc4d4422580522a3a0d4c36b03520d7a0eac6af13461d74550899900120e2443f87dd008a17942f38a9f107a01940348077034e101c1e183c50a320f845458013014226840eb81e904c208044d3825104a6025410c821b06d2089419b82a503a92a86004838910fe1f740ee801d080620f454dc3b3144a2a6c0324a9f871221fc3ee802900f2101c1e083d7087a2a7610089a4953701dc2034a99820e110254bc0770041007600484030766289400e4a9580f2101a549c0e302de01a2544c00915112a461d483d8821700a41c4887f076a0ecc1eb8a25151e00744d282090eb9010602082288213042408544338a6e002c1118432951f01ec02f4a8d87ce0082545c1e714952a2603e826514fe2a1e0508a8587c20f12541c3b3144a29fa53ec21714f9007603c801c950300a401c4a7f80fa007253ec047007129ee083802094f3031c517494f8012004a201c04500250e261c489a901ee232c4a786af0182100c00481dd13321f7453c83c107860f7c28c8011005a03cc4904a5f81fe007a1c4c75d071226ae1028998871326a446580f3124202b43ee86af01ee253c00581dd0712082c03289ab107a297c51643899352232c0798921015a1f7407b894f018201dc041883d00520e241d3835107d60ed41ec80b3002e00cc02f402d815a02cc0168350880726a407b894f0d5e002446580c114f600544cc83b3144a100a53dc6af001229e41df801494f326a407b894f0d5e109410189aa94ef0f3c1ec4403801a289c00e810300ee01944d58403107929d603f802094e709e41294a7180ee0192537c22303a11086056842094db05e40344a6b884a29a61df801094cf01fc00e4a65944a296a1e9c3f307a503f603b80fc94c7000c0e94a6186ee0b621d2c35904fe0e9252fc3f100520d4252ec1a906d60e1252dc0ff144d28e60838a3894b30c1414c4a578826102a51dc41307651346512801c888f00a402f4443810a01a40be83f5065a0c7c129825504e6087a220ca3b004510ee05680de88670ecc20981d081fb03f40124425801228d2210c10701bd01860148060882f0a840e9440985ca10d420c440780120072201c07f040e2692120ca25003d02ee1a680ba8463090411843f5826610ca1c5c40907150f9620483f487bb10241ee43c988120f221d3c441074d0f7e22083e4876310941ef431b88860c6a1d6c421088d0eae210840686a310ec1a843a98876105a09fc403027d001e1d58006874f0e9c003438b8762001a1c4c3ad000d0d461d48006869f0d3c268411386a2044a11cc34f047106060998180870b0d441c5435f86a20e120bec13302f90d761a7835e86b70d3c1ad435586a20e221a9c34f06b90aa61a982a885570d4c155422b86aa08aa114c35504510a9e19482a6886b108421a4a5587020b9a529c3b50782004c00e804300ee029a528c04900250ef620483bc8a6f002c29b4a4f87e60f6a1ebc44107ad05960b281c08a730b3c1668289055514de02581e10025033609980cc8a5f14dc29783930a71042e0858154887f068421f8094949b059c1fd80509497012c009443f828e0702113c355044d10e61f0809e87ab0f5401c843f07950c6e21c831a908f211c0b989389493288c2024a47876a0f3622083cc876f10ec1db801887f705440e0412b82560edc21d83fa879f10ec1e74a45805200da219c36902f90f8621983e087db0fb421f83f687fb0d0c1bf42a782960ccc15342a388420ff205dc0bb05450ebe1a881a9075d0e1e1a88386948706641b4837e8a3f007400983bf877e10fc1d94097828e050c04b451b84da094a28cc43b076d0cfe1a7833e89a305b419f443d80fe017a216c151038d1036220840c811f054c047440f882e10ec1e143ff887a0ffa01ac035026d0e0e17789f886cf086419b4137825e04da09ec35106ce0e0a049c13102790246048815101250f4640d81db10250ebe1b58386827704c409d411386ce0e12088c111029e044a1b0c0390643103c14ec43307a104e60988138852f04cc1b4818082f704cc0bd41c9852e0c8414e4059842e1bf2029c059028e014a0e2c1c902860712191c51f0a320e4c28d4221875e10b210ec14f0385036610e83230441034e069814501b108e60b68360846308c411c84d0945f078c5174a41887e0fb251fc00d00390fce1d783f2947b059406743eb88420faa51dc3e701bd0fbe22083ee9473002400f4a37801a28d6081801e9467007c1f3c3e707dd28c606081dd145f002c00a4a2d8202037a19fc33f06b928ae06182910169104e21f8412945300541f284410769289e006801e944b10fc1df4a23887e0f52510c3d707cf11041e0417f88760f9a066c1a906d605fa065c0cd01960552151c2870545) (q (ReplayFast.packedGroup 6 0x1cc09a8036883f01c40b980ad1346018220ec135016d0976132822300f60974037841d083e0f5c1d48aab00bd05562dd85b902a92ae61388ab786ee094a303c21705220732302c6050c0e055255ac3fd04a20cb418f821e8b8706fc13c80aa8b8317042e1815486fb0df412943fd84a20ff41294ab38012100a558c21710052abe1d483f0955b054c0a28054955700045374aa783e20842007c0b30002003c01b4117828a045a54bc107152d0d3e0c784e082d30d3c0b480aa822f050c08b49ab815a26aa04ec26b04a1026e04d809d0a3d097e03f825e832b0c4c0ca4525944e0b742924a93818e0282546c1f10639273e4e781dd0da9274609980e8925724ac0f481db0d1524ae34981dd1255111e22381e703ba27424eac9d503ca076c4e849d593fa07644ea49d393a62a340f281db0d7d2a364e986db03b21b0a4e9c1e903ce07744e9428b854a0a2a2d0c5a10b3e0552441c27704a5147e004851e8b1707c4441403f815600fc054428186260a0410842cd87860ea40e84289859e0b34144829a888f1b5c0ec86c0863b0c340cac27b0421042606489a4809b099c0dc80a4804b013401289e9040a07644e6404f8b1607940f486c8809b0824012896f13d21b4447587f313e603040248205139a002c4d38a6e808705cc0ad4025863a17cc2fb804300ee00944f7827304a6029c054804f009a066c08480fa80870c7404188430fe600a447586d112de27bc139820b13f2010c01780ef126a0404056843b07e20d440058aa6808700a4038813500be06541ec804315190eae0388446832b01c401480a7015601dc0d8805f07b60f641d583cf032a00ec1b6821504ad0e7e1cf8112863b0c74549896e948b01bc022813514892a4e5498896955306d444d4aa7840a2732549c6d104122a4a094ca2d07da04a2549c9f311d62a4c3f94aa584062732549c0c1008a00641da83cd07ae0f7c1f7822510862a4c49a80ef005e04d403980b3000a00da549c0ad15252a8e02580450fd526fe10b89be9543068c1aa442781de24721bac1350165093e1ba824e873b06e41c0839c8253040409440bb8636109c05d4a8d879e00da18ec20506e10ace18e82b30d790dc64e681dd0da10d9e546827106e20dd41b38250953f00fc0324a9d84d209421eac045044a01b401483d484bb01ec12e4a998da6079c4f54a8d84e2094a051c1b70145020e04180649507002c4d64a81826601a21fac3f500d10d1e1a3821e90930df428d44af870212ba2c6c1071091042e036810a863b079c2c642b383b20c72118c043046102ee15980ba935b076c20b48d3833e0452441c27d042106ee04281bb01511d9e1368250800f0a7400340e387c6290407146bb8ece1aea3f1c17f07e11d9e3f1888311a61d9c0ff89ac94cb0a442374a538012294a4cfc00914fd1f8e4cf87e2945300245418a8a9377085c22a499f935a07fc3b3800903f207ec4cf89bb03ba29fc1df8402844b01b411249c3808a26fe0368a8091a7234c4d649b58182002400a89598766249e5128a5e91a71aec00488d3138603dc0798959124e03040568a29137e26d40eb81ef002a267c53283b2945303040f48a29145526d64da827704220c0c4e143a1815a2a6219fc19901ce06941fa410d834a04320b4c3a102d20cfa0d6c1ad06a9038652080e090932a34210434186f2094a0b1c07d109104ee0b183410275227605680b28f07227438d807b0f05227603f807911392a6e0f68210881f28dc006840f082d288603f843d1442160a547c08d02512a260568a2c94e70124539417782ee019a53ec0ad01c529ce0f58018948f10940818a2e813f01c403c81b3008a027a517c08d024d027e04f8a85080d1026150810108112716036844682c3058409c49ab82e6038a254c00d082d10661c084a885c7106421a82e2881310240e9443785ca0f961f284369353005c5238036934f28ec00b49a58016078c5178a3b082d268e1ed83f301c50206040806482bf057c09c49a183ee07e40fa499980fa10ca1dcc1d1001a0ee420d41d38016074a490c9e903ce1b4225ac1350969232e0058a6e90ff04d414880c70a2520f603281a7834e05f23eec02908791d7603f84068d5f06bc1aa45918e660a443c84433801210cc00a458d83ba27122c5c6cf03ce279a2c4c0c3026a02e22c1c00d004515a60c881890ad1160606480c30d0115fe00680090d3514a60048014847f08fc0ef81e30d9108fe4e281eb0d7908ee0148071046b29d4119ca21087908be11a8233045e163211ac58b04761642118c23f046208d42c44525801a074a262c069098a019212fc38104bd0746111800d03a1110e22180648a47002c0e8433b808a01b40148039064f0f2c5128a94863b0774364415b8202038201ac33b02b6063c01a42bd863a0c9c10f42b7856e14a429282af0a450ade2c082bd056e15fa2c0c583056616021c5c38b0835088616182210831179e0d7838489a301a412a84c5834e0fd2219c4d107650e261bb8a72816b02b41d340a1815a02d2046ca2507ed00be35785e7040a0e2443f80a10fba01b441e85e700ca02344d2808b00d226640ee800b008a100c21983b5134200bc07989a8805f232c05087dd134624840be83f5015a0c7c12a8253074e024c1218247005e13122f3c75d00120e2443f80a10fba01b4022883d0bce) (ReplayFast.packedGroup 6 0xab4068814b0292035c08a8035065e0c940a082930b5e165c18389d101920d7c1ad85b3049214341268509041e0e4c2814293824e03440a5814901ae045414980c913a20924232429382ea049c156814b0292035c08a8035065e0c940a085a50b46040c183835f06b6169c120c24d041e12142448393091905d601a80d702960ccc0fc82aa824f00d409385ad060616ba093c14901ae052c08a812713a205d2093c035024e167c18185a2824f00d417482930606090409380c10b950a4e00480d705d2180c17d81c28483002412083f6849305d42f182930b5503460a0814b04920342126c24d052a152416982af0a890a5615882b505a61532126c5470a9e0b4c15d854a84930ba401a830301ae052c0a081f9029202fc0a685e10c0a16bc12485ec806b00d40a58141019d00d62eb80350b3a03042e340358bae00d42f94249801a070e08183ec806b035c2fc81c3060217bc01a80f30b9d00d606b8301054e0e34192814b02920504099813101b6040408784f909f6141c16a82d30a16141419c818b06ca0ac4157836f09fe142422283a306ba093412483ff09fa12ec01a85008387035c197814906be0c642fc85d70bf6070c2e782950b8d070e2fd85d702920504099813101e2070c01782d5036a143c28a818b0a390a5606b82e90296052406d81011512043c2868a4105aa0fdc28583910249035e199832502960504178829505ee0bd417980f3092a035c2eb835b0b9e17bc17d85c704060aa42f48a79076a0f7c549828d08dd0a5617885f30c020bfc17e85e1052a17b40fc85f2852b0ccc0a581cf05520504192835b01ae0a5417d846e852b0c94199829488df11d423882af08dd12562ce82f50b450bee18e814b029205040a685a101861662178c2f105f617ca23dca27036a2a3a0c2c495030a126a167c311154d0b0652c829a857f28941e542b9823a11ea065c0cb059d0ade15b82b905620afc15d853485730b0415a82b90a650b0629882c10b291326264886d0d6e1cc2264c02f0d3213244a681dd0e151cc6264894c877307641dc470b83f61074385807d0a3e01143e646b7805e1a640f686b7117210541f780f303fa243c4ab84210e1707fc3a346b783f6107425e895103fa255c54184d112a91ad603e83688d670c1c54d41638f06205c0b1870a8d57213c03e870e8cff041c03f84408beb02c400b45d18ba222c22f8c1f913a5174614888608b9b053c0a180ce863703fc18d8a5e88130bb420443a7874e1f6a2afc1a103850e9e4c486ab12e60e9c0f381dd03d225fc4b2899304de157c54d45b19506104652b81cc874f25cc4c486ab0b621d640048411107600a400e887d04ee232452983a7015a265c079891e882325cc4c486ab0822264c2e68049008a25fc43e826f04a2220c2c583430606290c03445cd94e21aac2d8851f0eb100e60148071007116c60ff89728b5307640e8455f8606265a268c3030b15104620880c71191104646487db03d2104407c899688230a4435d813501720fac2088997131207340798065042a1342231c1e10446157a1c5c00b071612f2118c231063b0304064813684631ad40618672837703d40dd422f846208ba0f6c02f03fe118c017831d03da267435b81f1137a233c21881fd13810c763b184c9133a1adc2d4841d03ba0c74440807d0a3e01143f0431d936600bc231827d03fa270410882e903ba16a420e8253119e00ac4de831d0d7604f420c45a983f600ba264c1f9005d12f60f088ca83bf077c20744af80f2147a231c02f03f2118c35b410b80f2042a231c99d005e118c255c1fb083911ce02283b088c726bc1a687e08877030400a441d883a00ba147c2ed051d10e60dc86ba883b1acc20e81fd1371107646681ff0ebe10744a980f7136d107621283c107de10844db80f3124510160f480c90865100621c83c487eb085c3f343ed945e007a1f3c0ff011a297a09bc13711fe23a40fe890707ce217c47c8883120a03dc16a8377118a242409e82ef095d0f9e3dd88e9026e23fc0ff873103f223740068a7f0cfe0f0c28c81dd08050ec603e851e869b078400588cb069328ec52842d984ce0e0423186af09550a1e1a482d881cb0f9c072413783f623a2070c17301c210140c94075826e01d41d8840081770d3414380ba86a3076c20741bb84e6094c0dd80eb07e9047e239846b023e119218dc3e70875000e0018a2a85c7031c061859a8527041c2e6400f8006003a147ca2d020208861f6812683970114226417582ea040408185a8811b023409141758b6203fc2e841718012297a0abc491092e062c252413f815a1072082c2a115060bac1c082e2804f02b4013400781ee23ac2fb8006818b0d6416340b780821322045c0f713dd001e003808981ee225a013c02902e60d441f88a7c800f03dc07a802f0112002c07585f10be617d43f98935008a01cc09a80ad085e001c4fb80291086009c03480b702de0f8c5208a7c811303dc368402b83ba0a4415080c704422a0a013c13505260a3c0e5802707a600f2013c13514fa10ec0b7817102ea04140134007800e16e2013c02b004e01ac18d8089011604fc0658157018a04e402884bc8863031c4d2442f83c6002c06389a7082d0b961a2809281bf0b94217843107de0ea453180de8b77293c030442385aa094a1eec3dd084510de21b843a8b73))) (q (ReplayFast.packedGroup 6 0xc261f583cf001d038e26481350df1028605680a102e6038a182c13505fb01cc26f42fb828a0702109c0f70425028e13380a28427084c17d425d83b20972109c21305fa081c105874b0e560c441828ab901f21c6417981c5005e0c2437d431381260d2c1bd825485fb084c17e820b0e550c4630c87770ee6002c25e81e108360ef421d42fd81e6084c10586190e121cf400580f9005e009c37d42138426081c4b582fd0d3a0c444b3834d0f9d0c4655c80f9005e1f3c182887105e60714184c07308bd0bf610988bd001a20c407c802f01e6244c01387ce84270bf4109820706121b3447389e50182078453884328613003407983090622238a184c31314b60f0c1d484bd06110c4e346834d0f850c46364892f005a1faa184c5a90d910b16196883d00d1084e17e8207058a1b3447389e503c2084a162c2fd01e60b14183c0f9005d0b1600682c514ce0f0c1d48005125e12f434642fd85fa081c00d8ab9060a03e401782f3038a03cc032845f098a052c252813903221242182c27306fa0bfe12980f309890bf610382fd0d9a239c0ee821381e6084a17ec0f9005e03cc00682c514ce0f0c28c82fd000a22d217eca31055e1a32162c00d0c96208c162882a835f01f40d741e383c2078c4f3402d8182297c4ac802d07850bee4b487ed11ca1b2c0608a31076a0f7c17d402d805a004217dc0f3126203e40568375005d0bde07b896885eb0a442c4423184621322179c2f5005d0bc617882f30d9d0bd615d8aa910e10bce178869d018619da178c31d12da031c45e42e3805201c401d42e18052018a0dec379037a0e92042c0eb01ea06ec0328069098a02140a6817c85b31314129406b82f201aa165c0f5024d018e0068062858b2564518422587ae0892160ca890c590aee11983a7036e132215bc7410ea62a243c942b582022a241f28a5480d728fc03b806a8563057409c42af801a0c6a110c221076508ce0d9843881bb01c401a40638466299a002c0ff02e601fc53a83c107ae0fbc031800501b9023e0d5808f02290ab61808a6081ab01c406a40d1820203040684247848e014a12cc25900fa0b620d4c1a9040e0eba154c31d1316032406388c2854f039c0884147828e0fea14cc8a1008a1fea109c9b5126502ee170821301750a564e481dd0d990a4e1488990849b093408181010e7909363a58107122502f605e85cd022909260f184088483011c4df422f824e25420d1c1a3073d00b60bf802c844f2a041b341af80fe00d2087c19f021d044e0d78112843b051410e4221944a104c292420f8a322a2a0eac34b0125073e06480b8838f051c21641c384d60df20d8c00d1359068610b87ec824306c41748121023d01d6019833d032201d200bc00b0092005a094c1b50251062613c834082eb025c02b4165860608420aac34915050536196831f043e09520a5c147028602520a4c5cd02c9050606080b881430a44050413383420252098c3110b15049e07b81ec81af08cc3ae40d58eba01fc01481d4815f049c2944035902a04cc06b870501aa204c09880af103600d42078810826320540578130826707f440f413183f20f42096c2a1020210da06fc10101bd02be40780af103e07f440a4127877e007a057c035102202bc060864081af07fc40a40d583f22052068c221151102be3208815015e07e440940b9801214a41df8a34815f002c40a80351022077405782ef10422a340fd8817103212f420d83bd002e01243cc40af902a002c01a8811038607fc382403581ee2072009c0130172004c01a8325029605240a08335029a04c407a8057043e02bc2e585fd02aa07b410b8049026a131a05cc0f70b4502c60ee81d2806b00d405785f2806b02c401a80b90b16004c1998325029605240a0814d026203d414c80d501ee18042e5815510fe07b205cc013029605240a0814d017203dc2e040b9826607ec0a6814903fe025403581f9017202c406885ad0bd616f40ee801d0b6d03460ff81fb0162004c0f480f70bfe172c2d780c7133102e60ff81f10162004c0a58149028205340fd81f9012a03dc2f685af0b8217fc0ee807d08c102c62d180af81ee004a018c28d0171004e2e285d701a2177c0a58141019e166c00980310bc207e4197814903f607f41c285e30bba00d4199814b02820ca42ea82ab0a720774165835905ae0e9c1c085870b0a0e641cb856f0afa09f40e34031806207e42ea4031829a0cd40e782270bb2166c0f0801302960504067813103f6177425e846304461054290840d015e02c41c581cd006216d2009c0d10bbe07c400982c5064a05041a980350bb629842f04013829a0cd406885df03de07c411385d503ae004c2cd85d90bb609dc13585bf0bca1772009c59b00161764192833503f6177425e841b077a087c117801281a30ccc19282ad05320a442f082e30296050406781310a2604cc28b80f90ba6062426d4035806a034418283110be5034601a8333064a0b0407b814b0282090406a8325024e0d6c0a4832f01ae0d7c1538035062a180415b820f025a03d40ba860906fe031c0684241806a172c18585c682eb167418585a2824f00d418983090be50346191852f07220e541cd8592806b03440ff803481a303442f080d101ae052c0a48115006a0cbc192814106060c1c4e882a70bbe0d7c1d3835b04920902068c175024e) (q (ReplayFast.packedGroup 6 0x1b4407b820110920e2434e86bd005e1b5408181bd85de11ea0d1c2cd146d055620d83bd002d044e13b88830226068c054414b8092085c01cc02900e200e453b843c81db052c11280ed114a19940aa843110b905560fc888881db03b4112814b03f22752076c22502960b6c0aa878b100227f437180490012253c1d98a25146a007c4c181bd01da283a0aac1f903ea0554360876d039e257a0aac239081e1bf43c081550c3908e63e9897502aa1a820fac1f5050203dc11c422582960a1c112828f113e079c334428f83d20794331422583f20894445889f0cd21eac1a6828e844b0c6418b8119044a0c9419a43198e2e1c6c37b81550c190c5e18b865f039e21ba18bc40f10e6196c0aa87a2851f07ec4554287829617c414380d3051e0c5c0fc831886371bbc0a0879086330d240fa846d063a1bba18bc28703f20d241998960851f0a1c069828f03f20d240fa858108d90a3e14381f906920cbc19a428781ee07e418c41e380120a1c2124155801605520a5c31b029625b43f8877913ce1b3c2128009078614640278a5082970c6c178814b0c321dcc37d872b03d629cc1da840d0c0d052e027831b05e2078c18b828f01721f3c4b38201009225ac28f807700ca052a147c69d0cee0a3c1a7c0f30d190c5e17880d303ee0c5a0f1c1e3069e18643b4877908621caa1a7c2f1069e25b43678141026d0d3e1a789a50172256a1a7c69d081e1af218bc2db062e149c176896e8637046418d423981b2072440189ff042e1b9402488fb142a0a441ab84d30472163a18dc31b01ee03e407987cf0e9625b445e84c905fa244a18dc96f0ef603d4075802f126a27dc3f982fd11d5089611280f712b60d24437422581ee08944b6834910f1089607b81db044a0d243d1871510e6215c10b831b09510d2613b81f50673108c10842258f9e259c45e82250d390c6e20a829106350cd64b1831911190cce1998991063222c2199c32510f60cbe13b81f504220ba4353802b118d0c960ed83190ba2228438f87ad0952085c208431b881a073218cc1f504ee03d41408ab4860b2abc21042fd852204fa17cc13505c5093e10d824e827f10843f1813e851f030c14742c78c2a040c35c428f815a0a3a055c03f015205d405542a5854a012c02487ae854b1ff402288a2847b071417e40e5820e29ec05680e4814701cc05140a190a60a44413403b818e028201bc029026a01c421e83d9079e00ec11e803685331ccc43087bd003a209a13fca4507a626aa12fc079150e2a52113c0790d550896024842e837b24fc0838a10835700a403881351351033e067809500921e8a0d0c29900960c12073c38d05f2039a0cbc07100fe00a412f83dd00bd06260d089e282a709fc55b414b8e9601fc418410d88360f242c140e7806225ba067c04b012b21cc34f80450fa100c64f98031012a210c44b80250ef61b444cf83c1044a1fca04ac025012900c64f980250ef627ec4f786d10062210c03f875d080a0f041e189f707ae1464421877b0da20024475843b124206f401783ab0fe500c601289ef0ef623ac4fd8189005e1b442fb80c114e2101c21983c103ae0dc449081e907be089c4fb87f3054a0d6409a8031058d02560348065029602540a980cf01ce03bc0cb810d0235039e07d843f01ce046a04ac095026617340d5811a860b01243d6423f91ca04d43f641e3847e1b3c0f189ca850f0efc528428380e612d2109c04715461b220c9c38d005a064c10980f713ea22544b582ef037203e420e81c509ce01cc3f7421383260e340168319050603dc07c802f038a0aec18982870702084c45e83050f9d0a1e47683050fe9084e1c682ef04250a0e18c826703260e34016828301f203dc143831b13e10c8e03e899f150a028a18dc2ef12d10c660c9838d005a22641c080f710e20bbc07c802f038a0bcc109c57706aa29741094287838a0aec2b84193832603dc01689f512d60bbc07988e70d9a03444994193850e03e40c9428781060c620c9c38d03260e0418d82ef005e06d4016832301e600b441587c300e213cc55084e6842704f40a1828704250c8e08c8101064606b42bb821d0232036c080810f0aa10c6e18c80f9005e03dc04180f310621f3c45e891306121a720c9c319005a0c6c07c802f036a23b404180f3108a1fd449b8071026a05cc0308a4903250c6e18c802d12e203b449b86d301f200bc476802d010621143fa8309826a009c0b9807100c20f6c18483d8863300b407b831913ea1ddc4b582ef11ce0c44366431981ee0e34016831907020c6c17780f9005e06d41928323065303cc126432581e60442191c5511542150218dc31901ee1d2c45e869d001203cc3a5824d122602b4220807700fe0194418431981ee00b44b8877d11da03e4369802f001203040da83e7062b03cc49b411f823e2a22188c0c1148d0b9e0048026824302b433f411f87ca0b9a08dc11f02360484188411b8946046c243427b893212b40c58492802f078400b415984f61aca096c2ed025904a6177812880eb056403a4311823a11f2109c1b50ace155c0c58574831b13b4275838f09d1061e0c385690aa606342b0418f89de0d3c272418789de138c0c584e0830b029c2af80aa82af055c0c28187031e123a016c0f30426080c10580f712b6080c10989290d7a1da446a8009005a1f92057c009015d) (ReplayFast.packedGroup 6 0x12c023863c82eb012c023862a823f011c14140fb836601e4037803c819f07a40e740b9813201e4085862f019e147a02cc6350f3a2a8c257404f821620da01ec40106d1006616d817500b200f409b87530c421e14060804b03ce006418d83b507de03cc15b403d809e00f430d872d086207e43b5403d81a602e401e80c30132014c226804b008e182a01ec0b90132034c309804b018e07ac14880530df2130401e81c901f2132205cc04f0c1e1c9408481f90e51000e161842b08520f7c2098003082d01660ba804f00b204dc05c86db12f2109450283c107de2a24079893a817302e407d811f032e03cc3494197855e1634361807d04021ba208fc11f0ddd02e60fc819680b3013c02c80b903a2066c0fc86bf13a6103a0e8c69f03d210c4063899912ba08044bb40b98cf222fc18e81e90171066e0f4814080b3013c0cd81d103c6077c02c80f903ca0a440fa803d03f218ca0fac1f90d59078e14881e503c600245148a8b076a10340e6821703df07ec3ea41e383c618bc10b810b039a191420580ef00ca289454b868683c7132401e862e83a3069c0ef8059037f07e433a41a78ce228a40fd88c28337034c0e4819b034e030c53241a78336069c353801f020e109a0d3c1e50522132401e87d68337231c340805980960c7421281eb00b1013e06982f103ee013c236403d808e01cc09a8217039a0c8401e408d8206030421281b30119065e35289610bca07ec4c5417581ee065c3c3859101ea06640cd86210ec21c3437f804b03ce05d20cdc1c90b2202640298623009607ac4d084ce82eb01bc0ba41978332065c50287fb10961b740f4801c832f066404c80530336065a0ccc0f500ca03ac0cc419b8392066c377880b10a6068e0f3801c8337066c025829108ad066e328810b0c79065e07a80eb032e01940ccc4c500d205340d34197826e02640cb81eb0531065e321810b0c5505e63f9810b1085007e004801e82d309d41a0415584ea2ada045c0090116109207dc009084a012c0608a6881db079c28f40ab8012041c00fc01f0117083c1e1402180f2090415f802080b30edc1e1401781da004c00b808b01561e043a782db01b201643c680f30e7e04440808480815702ac07d89750dae05040fc844681f702ac07d87d3023e18e207dc0ab03f6055406c82db02d203ec0fc80f3022205e40818217088e150a0bcc95f0d4207740bc40fb930a03ec0f386e482d307ec0aa81d703de05a4079817903c61b04348800d14de2abc544417992be15fc48b830514dd05a63728141130905564c086e1023f079c0a040fb83c61b92055c8c10f6e23c4055867a8117004c00b81f903f6022c3b686fd0f0218741a687888117022c07b89fe811703dc04540b7882a106c1e6840d077a00f42fa81cc811707ec0fc89d711f6282c2d48089882a0fbc21080eb1281005e4f18775011625a436580ab0fd9004e009801703f20222055c1e703c5022604488910cc2079c055408983f2022200bc11f016e1c5407d87170e36183437b81fb0e3a12f420d83bd002e030438840b781f607ec05b866310e6221c0ee8168816f055405b4175842e00a41b081cc82d3050442d40b780a605a40ba80b70f4605043d040b781f2085c0f1804910de21dc26488570072088c09a803500ca0c4c05b417582d203e432f86290cce196c32e8657042e07440818135082a106c1e683c905c6160c538803482d319ac0b487a30f4a068c3d4416983c621ea08fc0fb023e03dc38f415583b2079c32f411f83f603dc44688a110c222b42d4841507de1084086c0eb10d503ee4488885011219840f080ab90e21c6433081e30f4d004e076801303ae03ec13b81fb04220944441830d06060d0c5218ab500d2066c05540fb924203ec15980f7021a047c21283c107de079c4718a8901e624ba08fc1e712cd043607b869d0cee0e2410081030daa047c36640fb8c32079c3b9404194661082009c0ed05b6004c13b81f903f6010418180f7071203e4079844301970944441834305ae05a410f8331015608741558a3d059102a631986490d16107c356404183f607e401f80410c461d5439980c10e021e3c3b7878702aa12f2020c0a90082050447a81e30f790106054810305b607ec01f81f904ee1a04065806500d2094c1288041054e06641a180930c7a1bac36e86c503da088c09a853a81971bac36e86510d8a074403f810c815307ec01f81f904ee15fc35388c7015203ec06580e180d2066412940cb923a26340908836815307e416d81fb118e09dc07784c901520194034825304a205e40208a5d054e0d0c049837f061a25ec3eb8963131a04d411185630a760b7c2b240a98fae263441b814b12f500fe13b80f5010a00fc55a4087815a04a436a401380261bec395877b01ee0e2407c80f30e961dfc017824d0e7a110c0da81350e12015e03880e0802707d4004801301ee021c4b387cf14a20ecc5128329003d010e3ce80430f85004e0fa80870026015c4b780f5010a00bc0548279007d02a64f489fb0fe627cc4218263032d00fe0df85c3015200fc0ba40578ece146c15e834312de087c196833100ad021e0a087b303c6238a02bc7670a360d0c14d826d01ea0dfc10081bf061e170c0f980a9007e015c043816d019507d60fa86cd0da203dc1c4869d0cee1b54081811f85de0e0408f834e83eb)))) (q (q (ReplayFast.packedGroup 6 0x840fe808b040e27ca045c22d1242022c01786d10fe601240a580d71085022e47586d101ea03bc4b789b51269012e13b80e0808f0074023804b113207ec0258047003a22bc44c87af0cda0d340fc888e809707f4023802d112d011e00e808b00960294023822d00a6006c0fd8132814b00743fa810b1089012e045801d045a014c023804b01b22012025c01d0116011c05281fb003a022c116804b008e066407280ed03ce03cc05540ed803a1bb41dc86c681cb0074045804703f20292055c009003a0ec4525898f12b2251a052c01d045a1b4c54c80d681170084025c0e503f602ac025801d022e006c048822d008e014c225404b81ca07ec04580ab01da046400e822d0036011c02980a50366058c0398809009618fa0b1c4b7087e0192052c08b03d9012e025826500fa267c54280a4823f1b9c47e81151285022e055811f0115036611680d91375047e07281fb023e08b4029801d0156011c00d81338122045c225411f81ca07ec072816901da046400d811f038e04cc032411f81da007405580e5008e03bc0b4822d00a6046400d8111003a047c26181b9143628a437a411f803a03fc34b8a29128d045e03c807d10a1045600480c112b20042076c01d01da26540fe896f01db025c11680ab03320074406810b10a902ae05581fb01cb05e411681a30da2248406bca710a3d02ae0fe86d1145227ca04bc01d142607f44f7408b803a284a023c22d054a011c31f401d845a006c00e801680ab0bcc06b401d8116040c055809705b608b400d801d01b2039407680550f8e07e43f382af0f6d03b611680d900aa1fb2045c08b0156007435040e581e6039400ec22d00360072073c1fb0dd5039604586e480ab08b4023821709021154556811502a2050c02a40d7838a11f2045c0d7015608b400d808b1452039400e81fb130102e65078a8313ad02ae05580d701ce012c04b822d00a602e4185845901da006c00e80d908aa07e41fa40ed83c2088429b40e78156035c072c04b012e006c116801d03ce28a44f6820100a603640c481f30999035e00d822d002d02e60558097045a014c0d0801b045a007406c8ab108a902ae116801b003a03dc372409d8206023a04bc01b045a026400b4095812e0612018c2e9070600c2047c31d08c9013e1c6804e811b00b4073403d84ce00f202cc271049d00c608c8030809f0b6c12c403d85de0e7201cc00d001218ca010c1fd0059007e00b801d0072066401e801f01de013c010842501f60f040228058804300840cc803d003e03bc027868f055e07e435f404f8156245200fc2db03a2013c081801f0182109407d83c7008a0a8c3ef806d8366048a00fc04f01321ac400f8636809f026402980950fa20a0c117403d8cf200840cc88bf084a0f0c28c87b5156607740fc88d68073008401c803d01ea013c31b87d1084a1fec1e080f300b30fbc54487c4809f013c05c81030c9a00a4036823500b1013e34f8833005201b419d80d7042a02744bb403d807a013c31b87df011a1f42027c04f011e02e602280fa811f013c08186b10c9a08ec02cc1fb0db1013e34f8833045e0c9c522403d8132014c0fc812703f6058c048844b007a03dc3fd403d808a01cc32686bf05c21b6201cc8250f6a19e4014833b00da035c10a809d11e50086010883f11c6026402981a30fd600dc07780ab125d00de01781d1050500863648079152a0f041eb89c50fd5007e03981350366137c01b84dc803b005c00e8059033202640298039009e012c07d8021007a03bc514801f020e24740e18918809f01640cc809900a600e4047804e815729c42c6408f94e203bc2c680f90d29013e04c805303a2013c538858d01da18f2027c11f009e01f4255404f83da16340798688807b074408f84c8807303940ba82db0ce218ac081803901de0444081844e807319c404c8673036601cc25b84b3006f234c0cf82fa804328a40f7401d80b202640298039003a008401b804b01f600f451482170676013c0e18834806f02640298037011e189c03c83690c7a0f041f780f30581023e08182db008e023c07c8650811f026403c806d0962023c25940378132014c322862f017201e4036804703b212c434d82010121008607286710c56190c0818020803b016404c8053007202ac01b804b01f6007426440fb80120304535401d803a00f63cd81e701710076039836b003a07ec41a401d809600740e7833a806f0b6c01b84c90c62191c1638020806f045c0238073006e03ec0d9803d00fa07ec32740378c8a02e401b81fb0d45045e317862700f2065c2c680ed81e618b2055c1750156039604581a6815719cc33880fb0c8500e60fc81fb01ea026404880f70072012c113844a807302ac02381ed042e194401c86ea8157189c318863304ba18ea02cc05901320b6c02981a301560194224807700d2066c1538073089e00bc077824c8157068c05580ef00ca01a403b816f022e0394076868c822f03b433b40ab8132014c017811701d6074408f863501561f0a0e8c093068a0d2c12a419b81da18d208bc02f0346026402986770f6628a40f3807311ce12e410081f280b3026416d81d100a6066c0d1805902f203e4017813508a204e40798117049a113a0e8c0f702f1016602c8634839f08dc12f41a39546084c31a405983ce01620cdc6771046068c3d9419781f6) (q (ReplayFast.packedGroup 6 0x3bc34a4077813619ac03b80e7006101de024803100aa1bcc1a88a8d0ddd01763628009808e00e4026800912c6277c06780fb13ba013c44680450fd1013e0248031009a162c1748310801301340048049006209bc0238039009e26540ee8041131a1f5c239887b04a2085402e8991052616c202ec049006209bc128821b110600e43eb8047132a01340f88a8d074e044c521838100d215ac278883700e2017426480ef07422472027c031009a07ec057804d0182011c50c81dd086601dc03f806510a9012600e801b009100e600e801b007201264ff8047003e281a01cc03103f6011c018804d009207e4098803914261b9404480b8807300c402480f503da04c40fc8047009a03ac0dd804f0072026c406885505ce252a01cc04d00f200e43e481210f3d01e603c892d129220b40d8807115221f7203cc04d083e028409f404f809a28644038a1705fa2512024c047006201245058a19115a201c13781f9059e276c50b81b103b6106c1de8ab30dd501260188049114e200c03e86e508e6267c0eb83c5032a0f8450a80a301ea07b2024c031009a09bc07a81ed059e012404d863d0dde0bf40758694809300c402781d704de0b3c07a81ed008e013402488b30f5a22c417e810c809311cc4cc80491015013e01881f904de011c0ca8079111a277c02789e080f300c4137821105d2065402682cf0392011c06b807901b20a442bd8267116600ac33540d98dde22c4065880a81af287c50e802b0de502be0ee8140813f07e4018406f85d600aa02ac06f0d6901060fd8031809a00c4023804113e203cc49880f712d22a2405786ca808303cc18380f7008e01044b886d3126e002406080ad0fea04d4059892707c5010607b801b0652015434e89130012010202ac055013e021c0608425148e0f0417783ef151224e2043c0870d19027e00d8153003d010e1e683ef1512010c17c882a80ab015407b8047003a03e444c889110e2219401780ad02522ae444d405581ee011c00e809901f200bc0e8805513d625c43fa8ab9036604d411e40558036026407c80470222007c1948ab900a900c6023804d13f200c449a809f07820fbc210409f8da2011c4fc8031147224d2018c0eb12de011c4fc804d0da2109418883c3006214641008a311399021600e88a30dbe26c43fe884d013e25f2037c3c7086a0bbc0818a54809b01340fd804d11d6011c00e88e30036239410088d504d20df401788ed01ee22f41948ab9037a23ba026c01d0036013402388ed0b8e23ac47185c911ca01bc13980f7117a19dc12882531572086c10c837311de083419b80cf032604dc168828a80df239400e88e311ce011c476885900fa03dc45e86b5078a0f843d9885901f22ae401780a311dd013600e8085009a23d44638901008e242c08181f90d02033c46f813703ba07c4546847f121a06b420c404d808e013433d88fd1182040c06b801b019e04dc0f880f303f20444037847e809b011c02689030d0603e446880d70f7e09bc06a82ff1051013602380d7009a036442b88c30ce207e426888bb026e0e2408283a681b3011c06b826f03f202ac09b82ed019e19d407981db0542037c33740ab83e20592026c04d0cfa230c21283c303f2146446d81dd15661ee2026c099008e035c137804d04a602ac1bb813d0f621f0411981c50702099c2b9404d808e035c13780d9037e07e445d804d04a60ddc47040d980fa032c51f8671078e0eb4129836d06ee00f434240d7803a006c478801f11ed021600e801b010a23c400f804711ed021607b87bd120207e446f808510c21a04065c1dd08e5021647d81f911be03d409387bd008e242c09880eb010a04dc03c88b7104e12a4083807f00e2098420a406d818201b2064c2ef036a1502057c3f3078e1092055c26f06f9029602386b88137011c378409793f2001c4e6408d8da6001c35e408b81ee00944b389eb11c6022c44880f3125e1b245448a4107ee0404060812303660c1a045c0f9010603cc017883f0fd6107c497407983ba076c377406f91b2077433d406b80fa135404d84f680af034c00d809100ae0aec03c84d509ea01bc11840578036024432786450caa06bc13381b909ed011e01080468093031c3de404783fa081c3f9804700ae01244fb81e900d625bc0648529015e0ed407f83df126a03bc01782f511d5012655289ef008e07743f989f300ae01ac4b78049108601fc21980c111d5012602387f300ae00744f4827303ba01ac046896f01160ecc512840702e201dc49a81770091022e02387f300ae01ac4b78009087623aa035c00913de0b2c0758085126a210c01388ea80af27cc44b847304060dc2026c04500fa267c542804c809301ac1fe404783fa1b4201fc07301b900760528057007e025c0458047045a006c00e82770156012418180f901e60b640fd8155019501260558097007e011c1168348803b00fc045801d100a261c02480f3023d02ae0fc809680af022c00e86e7014a022c00e863f003a022c3548683012e011c13b803f01f203cc1c482d90d721a5c37a8653026a03fc0da8056814b03dc01f4097803a022c3fa801d01161b4c024803f01ee25c44768115062900fe04b808b003a00fc37889950012079c406890b009203044da8433129601dc077806503da06ac42a403f808e022c00e822d003627e40fd803e8117) (ReplayFast.packedGroup 6 0x292002c0f301f20054067810d000a03bc04f8011007603ec08a82d904de0062002c015021a033c07c801103f201fc0ee800b020a01140398005151a008c0858523042e02da002c10d019e0414022800505760714229805302c207c42aa402383f62a3404782230215005616d80f3022203e40088015017e030c060806f00ee0c0c0fc810101ca046c0e2814703f62a340428229009a088c241401581e600440118101013601dc00a81f90129005651881dd0766005420982dd0161008e16d80f3022203e4008846501a60524181847d019206cc06a8a8d002d0006000889c802300e407b804700720104011806d0092026400b8ab900620bbc0688010809301240504015801606cc095801480570bb4015403780a21ecc1ea803680c300bc02887ed108224c413f88e480b32114080882a80a301440208025060e006e00d8676806f0824473401b8d96006c0c180990346014c01b863480a30104105804101320814046401b8c6a04d4039801b08ba18d4039818302760b9409c809302ba07540a1831f04ae09a413886d5070e06dc0c64049815e012403980e68093011c0368041015e011402480e3005e00dc0e8813500a62a7c028816702da05ac26f84d7036e06cc0638031004601e41388ab900b20c3c128824b051101260238041015e03c403083d9079e270c120821500922a74044809100f6116a030c0af00c2039e01780e381f200e2030c061007205cc008c0f301cd000602283e907d60a741dd85b900020042002c00501c504a60028622824f00143124123800a1e32090c0050edd047e0028754822f001438f4115800a1d3a086c0050c25042e002874c820f00143804105800a1be2081c0050ee103fe002876481f7001438340f1800a1c22077c0050ea503b6002873881cf001439e40e5800a185a070c0050e49037e002861481bb001439140db800a1c9a06cc0050c1d035e002872c81ab001439040cf800a1c52065c0050e1d02e600286fe816b001438140af800a1bea055c0050ead02a60028744814f00143be40a5800a1d6a051c0050ec102860028718813f001439b409d800a1d0204dc0050e250256002873a811f00143a84089800a1dda042c0050c3d0206002878e80ff00143a4407d800a1e5203cc0050ef101de002861080df0014310406d800a1caa035c0050e6901a6002873280cb00143884063800a1ca202ec0050f0d015e002879680ab00143a1404f800a1e42026c0050c35012e002872e809300143b94047800a1dd2020c0050c3100e6002877a806300143bf4023800a1d2a00fc2ef0569007620f88308037001436581ff0c3900360cc826f01ea03ac16c400984de0b3a002c005001a0024018801d003603e4023802304de09d4135801f13621ff45018a0900e60c8c36f4023808e003400480f9000a026400d80f701e60b64011801f0109008e0188009001a0ce40eb80f901e60b6407b80050132006c05580d300460ddc15d81c503f6015c048806b055211aa011c2530019001600680090062006c002801f04de008c06d803901ee03e40fd82d907120104128824b04220b544414041812a029a01cc03900460034018801b009a001400f826f001203e405580f710f2132417e87a280730014011804d00622a241f983c7084a07e4157865e80470034018801b000a007c1378009015603cc011865910d2033c07b88628047003400480f90062006c0268005003e09bc05580f305b207e416d80f70222034c1c48023074e246c343806f1221008e04e80a906a21a4a002c00d001200c40028023008e09bc07c80f30d2e249416c87cb03f620bc06a89468047011c0028009003a03cc49e4005801a0024018801d01b6008c07c8047114626c407b827712fa0b640fd884d000a280a011c00d006209bc02380db0012013400d80f903f202ac16c80f703f6044402080390046202400287d88073034c264803901490106069801b01b6044441c8653007303fc047402380e200a417386c700c61bb2006c0390092011c006800900620134373866501e613440fc80230d221b8c09686c08073011c0068009009a1b9c01c86a100821b8435a83c107de2a2407986908093003400e86d6801b011c006804d003a012402587f9008a00e407d89748097012c006804f001200c402a803903f2032c4af405581ee1f4a025c00d009e267c1e382a307820fbc02480090062013408180fb02820154544806d008a012c35d81dd02b2266a027c049001a00c4026804f01f601140fd87fe809f00c40fd800901ee2602025c0f10f8d0126006804d006200e44c380c103f607e450689d903ba2662006c0090062007400d800d009203cc0238a0101ee250c2688111130e03fc069808e8093011c454400d801203cc00d8017001a008c43a803981ee0022011c0090062013413e80f701f21f4c055891709920bf44c1400d8036005c0048031009a050421283c107de2a24006886704fa07e4055892a801b03cc004c031009a00e40238009130a284c37280fb084a0f0c1d4800d114e07e402780b8801b01144014009813e00e400486a700120124018826f008e013402e807703f6026c31e86eb02060034328804b04a60944032808100d2110c53681ed03a208642f3822b067e04d429d853f04b614f2006c00d009a01fc014802314420f0403880b503da))) (q (q (ReplayFast.packedGroup 5 0x44000882302e601c401688ed01ee22f42dd815a802f03cc00b8931002a00440798001002e20ac0168937000a082407b868d1226030400c8389127100660148071026a064c0da82ef05aa0064171804307960fe4511812501fa017a00cc02d042a085c12b82730115005e00a8011026a03cc000802d002e03dc00e8019108a0c243694019815a28b41f8817f016603041c48086802f0054016801105ee04d436580c1113a0f8c5208a8913e1005600387a70f661fb407987c3005a1fd407b87cf000a08241c487ef003e1fda003c011000203cc00380f7003622f4489883104fe1f3a003c011003606cc0c1800702be0ac40b0846b08a6030402287b2800f004400080f3030601840d98005000e005414b837705aa125c1048193108d005600881b300360004079818300c2001c248812f023200b40028157094a0604066817b034a0cf41028209065a0cac1b184a702a2053c2e6811b08fa08ac155846b05a6016424e84a10182127c05d8036800f046404c802d030605240e28a4d06ee005c0bd81c1002a05140878006802f02640c18119149a07140a4819d033e0054003c00708ce047423c401580360464016827b002e0c0417881ca800f001c0c58477023a122a003c2b908d100060028083002a224c008801b01e6001c00a80050106004400088e5018225a2000c8930fda2394498823f0001001e00a8005010600b41028006802b03dc008818301e6131400280830022060c01080f30626095412982c500320d1c00a40218412001200cc247005a060c55c8243048a0bcc0e28205003206a435780668033006401085550ab615742ac838f139d00860c8856d0af2132c4e7829500660e043fa4019831e06344e74015800a020c12a8253048e00440c180f30626016c1428205030607cc1598187029a05f42e68015055a0bc200bc7cf0f661f0c06887f4802b136429584bf0a22068c03a400793e2001c4e34011860e07fc002c021000a004407c80fe8023001400880f70155004600280f30152001403581270182005409a8011113a0fac1dd81f91462040a00ac021000a02d2008c02d014d001607b8015021a00540708011000a03cc07c801703f201fa00bc105013e1324005802701f6110c08a40158022001404c80f301f2005c26881f9002a00640118077013a00ac04a4023815a2a241f8817f145601bc05c80c1026a227200cc0dd01b204dc1248062802b036c07680a3025a0292002c2db01e6044407c8011000a019407080db01ba03640d9810108fa05240e2846503f60c7402581f9151a018c2f280d6800b03cc07c8011000a132406f80ed15120fc428c81f91462) (ReplayFast.packedGroup 3 0x1400785e503f20482005c00500b9002600c81fd000a008c0088045003a0024034842f02410026002800b00320024027402383f20062005c005003207e401080110036007400c826f001e048408f800b03ba0424201804f076a0eec1d981f1081a0eb420981d3053e0944129821506da073401e828d00ae0c34062402183fa006200ec00500f9000e17682910542076c0014011802200540ff86d0802b0054002401b83f6082400cc0050071005e0028122802b07fc0034011800a04a2007c0050101001e07980010022001c00a8017006a2164432803f135604d401383f1079e05fc0078660802f00540798017116a)) (q (ReplayFast.packedGroup 2 0x82c1028097000500160ff8003802e0014001801901ea0034083812900d207b406580eb06120152001c005023e0024002801b0032045c0408277002201a4060802100fa004c0fc812103ba000c0278a8d03e2015c1c0801f04a2220c08980550436290c29680bd01d1002600281070036006400480110016) (ReplayFast.packedGroup 1 0xa00540018025000607fc00380f501d600040178843126a23ac20f87f28003000c04180050002)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok14705 : (runProg 6 (evenMask 217) (s14705,get4 s14705 0) p14705).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z885 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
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
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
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
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1897 := (m.upC 36 1 [38, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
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
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [24] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [24] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 51] [24] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 51] [24] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [24] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [24] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 39] [24] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 54] [24] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [24] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 51] [24] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6502 := (m.poolC false [29, 39] [24] 1 0 (by decide))
  have Z6504 := (m.poolC false [29, 39] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 51] [24] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6617 := (m.poolC false [39, 53] [24] 0 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6619 := (m.poolC false [39, 53] [58] 0 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6642 := (m.poolC false [43, 53] [24] 1 0 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6694 := (m.poolC false [51, 54] [24] 1 0 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 45] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 43, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 20, 45] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 29, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 45, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 46, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 43, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 46, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 45, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h34 h38 h70 h72 h78 h98 h103
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u1 := Z1
  have u65 := Z2
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u39 := (R u38 (R u37 Z1873 37) 38)
  have u33 := (R u38 (R u37 Z1874 37) 38)
  have u45 := (R u38 (R u37 Z1875 37) 38)
  have u53 := (R u38 (R u37 Z1876 37) 38)
  have u5 := (R u38 (R u37 Z1877 37) 38)
  have u102 := (R u103 (R u101 Z1889 101) 103)
  have u97 := (R u103 (R u101 Z1894 101) 103)
  have u109 := (R u103 (R u101 Z1895 101) 103)
  have u117 := (R u103 (R u101 Z1896 101) 103)
  have u69 := (R u103 (R u101 Z1897 101) 103)
  have u40 := (R u38 (R u37 (R u34 Z1906 34) 37) 38)
  have u46 := (R u38 (R u37 (R u34 Z1910 34) 37) 38)
  have u54 := (R u38 (R u37 (R u34 Z1911 34) 37) 38)
  have u57 := Z2912
  have u121 := Z2913
  have u66 := (R (R (R (R u70 (R Z295 u69 69) 70) u72 72) u78 78) u102 102)
  have u86 := (R (R (R (R u70 (R Z297 u69 69) 70) u72 72) u78 78) u102 102)
  have u22 := (R u86 Z1095 86)
  have u67 := (R u66 (R u65 Z19 65) 66)
  have u73 := (R u66 (R u65 Z21 65) 66)
  have u81 := (R u66 (R u65 Z22 65) 66)
  have u2 := (R u66 Z35 66)
  have u68 := (R u70 (R u66 (R u65 Z62 65) 66) 70)
  have u74 := (R u70 (R u66 (R u65 Z66 65) 66) 70)
  have u82 := (R u70 (R u66 (R u65 Z67 65) 66) 70)
  have good : Claims4 f s14705 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z7279 u46 46) u74 74),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u103 (R u101 Z1995 101) 103),(R Z7821 u46 46),(R u103 (R u101 Z1995 101) 103),(R u103 (R u101 Z1995 101) 103)⟩,Z3569,(R Z6690 u54 54)⟩,⟨⟨Z751,(R Z7441 u54 54),Z751,Z751⟩,Z2481,(R (R Z4817 u8 8) u72 72),(R (R (R Z6803 u54 54) u68 68) u82 82)⟩,⟨⟨Z1152,(R (R Z7558 u54 54) u82 82),Z1152,Z1152⟩,Z2896,Z5331,(R (R Z7050 u54 54) u74 74)⟩,⟨⟨Z1498,(R Z7673 u46 46),Z1498,Z1498⟩,Z3219,Z5776,(R Z7152 u46 46)⟩⟩,⟨⟨⟨(R (R (R Z324 u5 5) u8 8) u39 39),Z7306,(R (R (R Z324 u5 5) u8 8) u39 39),(R (R (R Z324 u5 5) u8 8) u39 39)⟩,(R (R Z2169 u74 74) u98 98),Z3756,(R Z6744 u68 68)⟩,⟨⟨(R Z799 u8 8),(R Z7471 u54 54),(R Z799 u8 8),(R Z799 u8 8)⟩,Z2600,(R (R Z4854 u8 8) u72 72),(R (R Z6823 u46 46) u68 68)⟩,⟨⟨Z1219,(R Z7580 u40 40),Z1219,Z1219⟩,(R u121 Z2932 121),Z5374,Z7081⟩,⟨⟨(R u91 Z1585 91),(R Z7705 u40 40),(R u91 Z1585 91),(R u91 Z1585 91)⟩,Z3303,(R Z6016 u68 68),(R (R Z7188 u74 74) u82 82)⟩⟩,⟨⟨⟨(R u91 Z557 91),(R (R Z7371 u40 40) u46 46),(R u91 Z557 91),(R u91 Z557 91)⟩,Z2242,Z3868,(R Z6764 u68 68)⟩,⟨⟨Z1001,(R (R Z7506 u46 46) u82 82),Z1001,Z1001⟩,Z2667,Z4946,(R (R Z6850 u46 46) u68 68)⟩,⟨⟨(R u91 Z1378 91),(R (R Z7620 u46 46) u54 54),(R u91 Z1378 91),(R u91 Z1378 91)⟩,(R u121 Z2976 121),Z5538,Z7103⟩,⟨⟨Z1653,(R Z7730 u54 54),Z1653,Z1653⟩,Z3384,(R Z6338 u54 54),(R (R Z7214 u74 74) u82 82)⟩⟩,⟨⟨⟨(R (R Z643 u5 5) u45 45),(R (R Z7408 u54 54) u82 82),(R (R Z643 u5 5) u45 45),(R (R Z643 u5 5) u45 45)⟩,Z2435,(R (R Z4774 u8 8) u72 72),(R (R Z6785 u40 40) u68 68)⟩,⟨⟨(R (R (R Z1066 u5 5) u22 22) u53 53),(R Z7538 u82 82),(R (R (R Z1066 u5 5) u22 22) u53 53),(R (R (R Z1066 u5 5) u22 22) u53 53)⟩,Z2824,(R Z5117 u78 78),(R (R Z6869 u46 46) u68 68)⟩,⟨⟨(R u91 Z1423 91),Z7656,(R u91 Z1423 91),(R u91 Z1423 91)⟩,Z3103,Z5615,Z7124⟩,⟨⟨Z1827,(R Z7795 u54 54),Z1827,Z1827⟩,Z3472,(R Z6482 u54 54),(R (R Z7245 u54 54) u74 74)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),(R Z7285 u74 74),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u103 (R u101 Z1999 101) 103),Z7832,(R u103 (R u101 Z1999 101) 103),(R u103 (R u101 Z1999 101) 103)⟩,Z3613,(R Z6706 u54 54)⟩,⟨⟨Z761,(R Z7455 u46 46),Z761,Z761⟩,(R u121 Z2516 121),(R (R Z4823 u8 8) u72 72),(R Z6807 u68 68)⟩,⟨⟨Z1186,(R Z7563 u82 82),Z1186,Z1186⟩,Z2900,Z5337,(R Z7060 u40 40)⟩,⟨⟨Z1506,(R Z7677 u46 46),Z1506,Z1506⟩,Z3262,Z5789,(R Z7158 u46 46)⟩⟩,⟨⟨⟨(R u1 Z411 1),(R Z7318 u82 82),(R u1 Z411 1),(R u1 Z411 1)⟩,Z2221,Z3793,(R (R Z6749 u68 68) u74 74)⟩,⟨⟨(R (R Z827 u72 72) u78 78),(R Z7477 u46 46),(R (R Z827 u72 72) u78 78),(R (R Z827 u72 72) u78 78)⟩,Z2644,(R (R Z4867 u8 8) u72 72),(R Z6827 u68 68)⟩,⟨⟨(R (R Z1225 u8 8) u22 22),(R Z7597 u40 40),(R (R Z1225 u8 8) u22 22),(R (R Z1225 u8 8) u22 22)⟩,(R u121 Z2938 121),Z5379,(R Z7086 u82 82)⟩,⟨⟨(R u91 Z1592 91),(R (R Z7709 u40 40) u54 54),(R u91 Z1592 91),(R u91 Z1592 91)⟩,Z3321,Z6118,(R Z7197 u74 74)⟩⟩,⟨⟨⟨Z580,Z7378,Z580,Z580⟩,Z2263,(R (R (R Z4733 u8 8) u72 72) u78 78),(R Z6770 u68 68)⟩,⟨⟨Z1008,(R Z7511 u82 82),Z1008,Z1008⟩,Z2695,Z4983,(R (R Z6856 u40 40) u68 68)⟩,⟨⟨(R u91 Z1383 91),(R Z7627 u54 54),(R u91 Z1383 91),(R u91 Z1383 91)⟩,(R u121 Z2981 121),Z5548,Z7109⟩,⟨⟨Z1658,(R Z7771 u40 40),Z1658,Z1658⟩,Z3390,(R (R Z6372 u40 40) u82 82),(R (R Z7224 u54 54) u74 74)⟩⟩,⟨⟨⟨(R (R (R (R Z669 u69 69) u73 73) u78 78) u109 109),Z7419,(R (R (R (R Z669 u69 69) u73 73) u78 78) u109 109),(R (R (R (R Z669 u69 69) u73 73) u78 78) u109 109)⟩,Z2462,(R (R Z4787 u8 8) u72 72),(R Z6789 u68 68)⟩,⟨⟨(R (R (R Z1094 u69 69) u81 81) u117 117),(R (R Z7542 u40 40) u82 82),(R (R (R Z1094 u69 69) u81 81) u117 117),(R (R (R Z1094 u69 69) u81 81) u117 117)⟩,Z2859,(R Z5145 u78 78),(R Z6874 u68 68)⟩,⟨⟨(R u91 Z1427 91),(R (R Z7661 u40 40) u46 46),(R u91 Z1427 91),(R u91 Z1427 91)⟩,(R u121 Z3138 121),Z5670,(R Z7137 u40 40)⟩,⟨⟨(R u34 Z1834 34),(R (R Z7800 u40 40) u54 54),(R u34 Z1834 34),(R u34 Z1834 34)⟩,Z3493,(R Z6570 u40 40),(R (R Z7262 u54 54) u74 74)⟩⟩⟩,⟨⟨⟨⟨(R (R Z162 u2 2) u8 8),Z7295,(R (R Z162 u2 2) u8 8),(R (R Z162 u2 2) u8 8)⟩,⟨(R (R Z2063 u72 72) u102 102),(R Z7838 u46 46),(R (R Z2063 u72 72) u102 102),(R (R Z2063 u72 72) u102 102)⟩,Z3639,(R Z6735 u68 68)⟩,⟨⟨Z772,(R Z7461 u40 40),Z772,Z772⟩,(R u34 Z2557 34),(R (R Z4827 u8 8) u72 72),(R (R Z6812 u46 46) u68 68)⟩,⟨⟨Z1197,Z7569,Z1197,Z1197⟩,Z2904,Z5342,(R Z7068 u82 82)⟩,⟨⟨Z1519,(R Z7682 u54 54),Z1519,Z1519⟩,Z3268,Z5820,(R Z7167 u54 54)⟩⟩,⟨⟨⟨Z469,(R Z7335 u40 40),Z469,Z469⟩,Z2229,Z3821,(R (R Z6753 u68 68) u74 74)⟩,⟨⟨Z898,(R Z7483 u54 54),Z898,Z898⟩,Z2650,(R Z4904 u78 78),(R Z6832 u68 68)⟩,⟨⟨(R u121 (R u91 Z1284 91) 121),(R (R Z7606 u40 40) u46 46),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,(R u121 Z2942 121),Z5403,(R Z7091 u82 82)⟩,⟨⟨Z1606,Z7716,Z1606,Z1606⟩,Z3327,Z6162,(R (R Z7203 u74 74) u82 82)⟩⟩,⟨⟨⟨(R (R Z612 u68 68) u74 74),Z7390,(R (R Z612 u68 68) u74 74),(R (R Z612 u68 68) u74 74)⟩,(R (R (R Z2377 u78 78) u102 102) u109 109),(R (R Z4738 u8 8) u72 72),(R (R Z6776 u54 54) u68 68)⟩,⟨⟨(R Z1037 u82 82),(R Z7520 u82 82),(R Z1037 u82 82),(R Z1037 u82 82)⟩,Z2790,Z5021,(R (R (R Z6860 u40 40) u54 54) u68 68)⟩,⟨⟨(R u91 Z1388 91),Z7636,(R u91 Z1388 91),(R u91 Z1388 91)⟩,(R u121 (R u91 Z3038 91) 121),Z5583,Z7113⟩,⟨⟨(R (R Z1787 u33 33) u39 39),(R Z7776 u46 46),(R (R Z1787 u33 33) u39 39),(R (R Z1787 u33 33) u39 39)⟩,Z3417,Z6442,(R Z7231 u74 74)⟩⟩,⟨⟨⟨Z677,(R Z7426 u40 40),Z677,Z677⟩,Z2473,(R (R Z4794 u8 8) u72 72),(R (R Z6794 u68 68) u82 82)⟩,⟨⟨(R u86 Z1130 86),(R (R Z7546 u46 46) u82 82),(R u86 Z1130 86),(R u86 Z1130 86)⟩,Z2886,(R Z5156 u78 78),(R (R Z6881 u54 54) u68 68)⟩,⟨⟨Z1449,(R Z7665 u40 40),Z1449,Z1449⟩,Z3187,Z5734,Z7143⟩,⟨⟨Z1861,(R (R Z7806 u40 40) u46 46),Z1861,Z1861⟩,Z3521,(R (R Z6617 u40 40) u54 54),(R (R Z7268 u40 40) u74 74)⟩⟩⟩,⟨⟨⟨⟨(R (R Z167 u2 2) u8 8),Z7302,(R (R Z167 u2 2) u8 8),(R (R Z167 u2 2) u8 8)⟩,⟨Z2144,(R Z7846 u54 54),Z2144,Z2144⟩,Z3649,(R (R Z6740 u40 40) u68 68)⟩,⟨⟨Z777,(R Z7466 u40 40),Z777,Z777⟩,(R (R Z2591 u82 82) u98 98),(R (R Z4845 u8 8) u72 72),(R Z6818 u68 68)⟩,⟨⟨Z1201,Z7573,Z1201,Z1201⟩,Z2909,Z5366,(R Z7074 u40 40)⟩,⟨⟨(R u86 Z1535 86),(R Z7697 u40 40),(R u86 Z1535 86),(R u86 Z1535 86)⟩,Z3279,(R (R Z5974 u68 68) u82 82),(R Z7173 u74 74)⟩⟩,⟨⟨⟨(R Z481 u2 2),Z7341,(R Z481 u2 2),(R Z481 u2 2)⟩,Z2235,Z3835,(R (R (R Z6758 u46 46) u68 68) u74 74)⟩,⟨⟨(R (R Z909 u2 2) u22 22),(R Z7501 u82 82),(R (R Z909 u2 2) u22 22),(R (R Z909 u2 2) u22 22)⟩,Z2657,(R Z4911 u78 78),(R Z6837 u68 68)⟩,⟨⟨(R (R Z1354 u74 74) u82 82),(R Z7611 u40 40),(R (R Z1354 u74 74) u82 82),(R (R Z1354 u74 74) u82 82)⟩,(R u57 Z2951 57),Z5417,Z7096⟩,⟨⟨Z1626,Z7725,Z1626,Z1626⟩,Z3355,(R (R Z6222 u54 54) u74 74),(R (R Z7210 u74 74) u82 82)⟩⟩,⟨⟨⟨(R (R Z617 u68 68) u74 74),(R (R Z7403 u40 40) u82 82),(R (R Z617 u68 68) u74 74),(R (R Z617 u68 68) u74 74)⟩,Z2382,(R (R Z4747 u8 8) u72 72),(R Z6780 u68 68)⟩,⟨⟨(R (R Z1041 u68 68) u82 82),(R (R Z7533 u46 46) u82 82),(R (R Z1041 u68 68) u82 82),(R (R Z1041 u68 68) u82 82)⟩,(R (R Z2800 u102 102) u117 117),(R Z5078 u78 78),(R Z6864 u68 68)⟩,⟨⟨(R u27 Z1397 27),Z7642,(R u27 Z1397 27),(R u27 Z1397 27)⟩,Z3095,Z5605,Z7117⟩,⟨⟨(R u34 Z1820 34),(R Z7785 u46 46),(R u34 Z1820 34),(R u34 Z1820 34)⟩,Z3445,Z6466,(R Z7236 u74 74)⟩⟩,⟨⟨⟨Z726,Z7430,Z726,Z726⟩,Z2477,(R (R Z4813 u8 8) u72 72),(R (R Z6799 u68 68) u82 82)⟩,⟨⟨(R u86 (R u70 Z1141 70) 86),(R (R Z7553 u46 46) u82 82),(R u86 (R u70 Z1141 70) 86),(R u86 (R u70 Z1141 70) 86)⟩,Z2890,Z5327,(R Z7041 u74 74)⟩,⟨⟨Z1493,Z7669,Z1493,Z1493⟩,Z3200,Z5752,(R Z7148 u40 40)⟩,⟨⟨(R u103 (R u101 Z1985 101) 103),(R (R Z7815 u40 40) u54 54),(R u103 (R u101 Z1985 101) 103),(R u103 (R u101 Z1985 101) 103)⟩,Z3546,(R Z6622 u40 40),(R (R Z7272 u46 46) u74 74)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R (R (R Z7280 u46 46) u54 54) u74 74),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u103 (R u101 Z1996 101) 103),Z7825,(R u103 (R u101 Z1996 101) 103),(R u103 (R u101 Z1996 101) 103)⟩,Z3574,Z6694⟩,⟨⟨Z752,Z7443,Z752,Z752⟩,Z2485,(R (R Z4818 u8 8) u72 72),(R (R Z6804 u68 68) u82 82)⟩,⟨⟨Z1158,(R Z7559 u82 82),Z1158,Z1158⟩,Z2897,Z5333,(R Z7051 u74 74)⟩,⟨⟨Z1500,(R Z7674 u46 46),Z1500,Z1500⟩,Z3258,Z5780,Z7153⟩⟩,⟨⟨⟨(R (R Z326 u5 5) u39 39),(R (R Z7312 u40 40) u82 82),(R (R Z326 u5 5) u39 39),(R (R Z326 u5 5) u39 39)⟩,Z2175,Z3757,(R (R Z6745 u54 54) u68 68)⟩,⟨⟨(R Z801 u8 8),Z7472,(R Z801 u8 8),(R Z801 u8 8)⟩,Z2616,(R (R Z4855 u8 8) u72 72),(R Z6824 u68 68)⟩,⟨⟨(R (R Z1222 u8 8) u22 22),Z7583,(R (R Z1222 u8 8) u22 22),(R (R Z1222 u8 8) u22 22)⟩,(R u121 Z2933 121),Z5376,(R Z7082 u82 82)⟩,⟨⟨(R u91 Z1586 91),(R (R Z7706 u40 40) u46 46),(R u91 Z1586 91),(R u91 Z1586 91)⟩,Z3308,(R (R Z6018 u54 54) u68 68),(R Z7190 u74 74)⟩⟩,⟨⟨⟨Z565,(R (R Z7374 u40 40) u54 54),Z565,Z565⟩,Z2260,Z3875,(R (R Z6765 u68 68) u82 82)⟩,⟨⟨Z1002,(R Z7507 u82 82),Z1002,Z1002⟩,Z2670,Z4968,(R Z6852 u68 68)⟩,⟨⟨(R u91 Z1379 91),(R Z7621 u46 46),(R u91 Z1379 91),(R u91 Z1379 91)⟩,(R u121 Z2978 121),Z5542,(R Z7104 u54 54)⟩,⟨⟨Z1654,(R Z7731 u54 54),Z1654,Z1654⟩,Z3385,(R Z6340 u54 54),(R (R Z7219 u40 40) u74 74)⟩⟩,⟨⟨⟨(R (R Z644 u5 5) u45 45),Z7411,(R (R Z644 u5 5) u45 45),(R (R Z644 u5 5) u45 45)⟩,Z2441,(R (R Z4777 u8 8) u72 72),(R Z6786 u68 68)⟩,⟨⟨(R (R (R Z1067 u5 5) u22 22) u53 53),(R (R Z7539 u40 40) u82 82),(R (R (R Z1067 u5 5) u22 22) u53 53),(R (R (R Z1067 u5 5) u22 22) u53 53)⟩,(R (R Z2827 u39 39) u53 53),(R Z5128 u78 78),(R (R Z6870 u46 46) u68 68)⟩,⟨⟨(R u91 Z1424 91),(R Z7657 u54 54),(R u91 Z1424 91),(R u91 Z1424 91)⟩,Z3105,Z5628,(R Z7125 u54 54)⟩,⟨⟨Z1828,(R (R Z7797 u40 40) u46 46),Z1828,Z1828⟩,Z3488,Z6486,(R Z7247 u74 74)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),(R (R Z7287 u54 54) u74 74),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u103 (R u101 Z2000 101) 103),(R (R Z7834 u46 46) u54 54),(R u103 (R u101 Z2000 101) 103),(R u103 (R u101 Z2000 101) 103)⟩,Z3632,(R (R Z6731 u68 68) u74 74)⟩,⟨⟨Z764,Z7457,Z764,Z764⟩,(R (R (R Z2537 u81 81) u97 97) u117 117),(R (R Z4824 u8 8) u72 72),(R Z6809 u68 68)⟩,⟨⟨Z1188,(R (R Z7564 u54 54) u82 82),Z1188,Z1188⟩,Z2901,Z5338,Z7061⟩,⟨⟨Z1507,Z7678,Z1507,Z1507⟩,Z3263,Z5793,(R Z7159 u46 46)⟩⟩,⟨⟨⟨(R u1 Z415 1),(R Z7324 u40 40),(R u1 Z415 1),(R u1 Z415 1)⟩,Z2222,Z3794,(R (R (R Z6750 u68 68) u74 74) u82 82)⟩,⟨⟨(R (R Z829 u72 72) u78 78),Z7479,(R (R Z829 u72 72) u78 78),(R (R Z829 u72 72) u78 78)⟩,Z2646,(R (R Z4888 u8 8) u72 72),(R Z6828 u68 68)⟩,⟨⟨(R (R Z1227 u8 8) u22 22),Z7601,(R (R Z1227 u8 8) u22 22),(R (R Z1227 u8 8) u22 22)⟩,(R u121 Z2939 121),Z5380,(R (R Z7087 u40 40) u82 82)⟩,⟨⟨(R u91 Z1596 91),(R Z7710 u40 40),(R u91 Z1596 91),(R u91 Z1596 91)⟩,Z3323,Z6122,(R Z7198 u74 74)⟩⟩,⟨⟨⟨Z583,(R Z7380 u54 54),Z583,Z583⟩,Z2264,(R (R Z4734 u8 8) u72 72),(R (R Z6771 u40 40) u68 68)⟩,⟨⟨Z1022,(R (R Z7514 u40 40) u82 82),Z1022,Z1022⟩,Z2696,Z5010,(R (R (R Z6857 u40 40) u46 46) u68 68)⟩,⟨⟨(R u91 Z1384 91),(R Z7630 u54 54),(R u91 Z1384 91),(R u91 Z1384 91)⟩,(R u121 Z2982 121),Z5572,(R Z7110 u40 40)⟩,⟨⟨(R u38 (R u34 Z1729 34) 38),(R Z7772 u40 40),(R u38 (R u34 Z1729 34) 38),(R u38 (R u34 Z1729 34) 38)⟩,Z3412,(R (R Z6390 u54 54) u82 82),(R Z7225 u74 74)⟩⟩,⟨⟨⟨(R (R (R Z670 u69 69) u73 73) u109 109),(R Z7420 u54 54),(R (R (R Z670 u69 69) u73 73) u109 109),(R (R (R Z670 u69 69) u73 73) u109 109)⟩,Z2463,(R (R Z4788 u8 8) u72 72),(R (R Z6790 u54 54) u68 68)⟩,⟨⟨(R u86 (R u70 Z1124 70) 86),(R (R (R Z7543 u40 40) u54 54) u82 82),(R u86 (R u70 Z1124 70) 86),(R u86 (R u70 Z1124 70) 86)⟩,Z2864,(R Z5146 u78 78),(R (R Z6875 u54 54) u68 68)⟩,⟨⟨(R u91 Z1428 91),(R Z7662 u40 40),(R u91 Z1428 91),(R u91 Z1428 91)⟩,(R u121 Z3144 121),Z5671,Z7138⟩,⟨⟨Z1838,(R Z7801 u40 40),Z1838,Z1838⟩,Z3495,Z6586,(R (R Z7265 u40 40) u74 74)⟩⟩⟩,⟨⟨⟨⟨(R (R Z163 u2 2) u8 8),Z7298,(R (R Z163 u2 2) u8 8),(R (R Z163 u2 2) u8 8)⟩,⟨(R u57 Z2067 57),(R (R Z7840 u46 46) u54 54),(R u57 Z2067 57),(R u57 Z2067 57)⟩,Z3642,(R Z6736 u68 68)⟩,⟨⟨Z774,(R (R Z7462 u40 40) u46 46),Z774,Z774⟩,(R u34 Z2561 34),(R (R Z4834 u8 8) u72 72),(R Z6814 u68 68)⟩,⟨⟨Z1198,(R Z7570 u40 40),Z1198,Z1198⟩,Z2905,Z5346,Z7069⟩,⟨⟨(R Z1521 u22 22),Z7684,(R Z1521 u22 22),(R Z1521 u22 22)⟩,Z3270,Z5851,Z7168⟩⟩,⟨⟨⟨Z471,Z7336,Z471,Z471⟩,Z2230,Z3823,(R (R Z6755 u68 68) u74 74)⟩,⟨⟨(R (R Z904 u2 2) u22 22),(R Z7486 u54 54),(R (R Z904 u2 2) u22 22),(R (R Z904 u2 2) u22 22)⟩,Z2651,(R Z4907 u78 78),(R Z6834 u68 68)⟩,⟨⟨(R u121 (R u91 Z1293 91) 121),(R Z7607 u40 40),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,(R u121 Z2943 121),Z5405,(R (R Z7092 u54 54) u82 82)⟩,⟨⟨Z1620,(R (R Z7720 u46 46) u54 54),Z1620,Z1620⟩,Z3351,Z6166,(R (R (R Z7207 u40 40) u74 74) u82 82)⟩⟩,⟨⟨⟨(R (R Z613 u68 68) u74 74),(R Z7392 u54 54),(R (R Z613 u68 68) u74 74),(R (R Z613 u68 68) u74 74)⟩,(R (R (R Z2379 u78 78) u102 102) u109 109),(R (R Z4740 u8 8) u72 72),(R Z6777 u68 68)⟩,⟨⟨(R (R Z1038 u68 68) u82 82),(R Z7521 u82 82),(R (R Z1038 u68 68) u82 82),(R (R Z1038 u68 68) u82 82)⟩,(R u86 Z2792 86),Z5023,(R (R Z6861 u40 40) u68 68)⟩,⟨⟨(R u91 Z1390 91),Z7638,(R u91 Z1390 91),(R u91 Z1390 91)⟩,(R u121 (R u91 Z3040 91) 121),Z5588,Z7114⟩,⟨⟨(R (R Z1788 u33 33) u39 39),Z7778,(R (R Z1788 u33 33) u39 39),(R (R Z1788 u33 33) u39 39)⟩,Z3418,Z6450,(R (R Z7232 u46 46) u74 74)⟩⟩,⟨⟨⟨Z683,Z7427,Z683,Z683⟩,Z2474,(R (R Z4795 u8 8) u72 72),(R (R Z6795 u68 68) u82 82)⟩,⟨⟨(R u86 (R u70 Z1131 70) 86),(R Z7547 u82 82),(R u86 (R u70 Z1131 70) 86),(R u86 (R u70 Z1131 70) 86)⟩,Z2887,(R Z5189 u78 78),(R (R Z6882 u54 54) u68 68)⟩,⟨⟨Z1455,(R Z7666 u40 40),Z1455,Z1455⟩,Z3192,Z5737,(R Z7145 u40 40)⟩,⟨⟨(R (R Z1866 u68 68) u98 98),(R (R Z7809 u40 40) u54 54),(R (R Z1866 u68 68) u98 98),(R (R Z1866 u68 68) u98 98)⟩,Z3524,(R (R Z6618 u40 40) u54 54),(R (R (R Z7269 u40 40) u54 54) u74 74)⟩⟩⟩,⟨⟨⟨⟨Z300,Z7303,Z300,Z300⟩,⟨Z2155,Z7848,Z2155,Z2155⟩,Z3651,(R Z6741 u68 68)⟩,⟨⟨Z781,(R Z7467 u40 40),Z781,Z781⟩,(R (R Z2592 u82 82) u98 98),(R (R Z4847 u8 8) u72 72),(R Z6820 u68 68)⟩,⟨⟨Z1206,Z7574,Z1206,Z1206⟩,(R u57 Z2929 57),Z5370,Z7075⟩,⟨⟨(R u86 Z1541 86),(R Z7699 u46 46),(R u86 Z1541 86),(R u86 Z1541 86)⟩,Z3280,(R Z5982 u68 68),(R Z7176 u74 74)⟩⟩,⟨⟨⟨(R Z484 u2 2),Z7342,(R Z484 u2 2),(R Z484 u2 2)⟩,Z2236,Z3854,(R (R Z6759 u68 68) u74 74)⟩,⟨⟨(R u27 Z945 27),(R Z7503 u82 82),(R u27 Z945 27),(R u27 Z945 27)⟩,Z2661,Z4938,(R Z6838 u68 68)⟩,⟨⟨(R Z1355 u82 82),Z7614,(R Z1355 u82 82),(R Z1355 u82 82)⟩,(R u57 Z2952 57),Z5513,Z7098⟩,⟨⟨Z1640,Z7726,Z1640,Z1640⟩,Z3357,(R (R Z6224 u54 54) u74 74),(R (R Z7211 u74 74) u82 82)⟩⟩,⟨⟨⟨Z618,(R Z7404 u82 82),Z618,Z618⟩,Z2388,(R (R (R Z4751 u8 8) u72 72) u78 78),(R Z6781 u68 68)⟩,⟨⟨Z1042,(R Z7534 u82 82),Z1042,Z1042⟩,Z2806,(R Z5082 u78 78),(R Z6865 u68 68)⟩,⟨⟨(R u27 Z1400 27),(R Z7652 u40 40),(R u27 Z1400 27),(R u27 Z1400 27)⟩,Z3100,Z5606,Z7119⟩,⟨⟨(R u34 Z1821 34),(R Z7788 u54 54),(R u34 Z1821 34),(R u34 Z1821 34)⟩,Z3447,(R Z6470 u46 46),(R Z7237 u74 74)⟩⟩,⟨⟨⟨Z728,(R Z7431 u54 54),Z728,Z728⟩,Z2478,(R (R Z4814 u8 8) u72 72),(R (R (R Z6800 u46 46) u68 68) u82 82)⟩,⟨⟨(R u86 (R Z1143 u82 82) 86),(R (R (R Z7554 u46 46) u54 54) u82 82),(R u86 (R Z1143 u82 82) 86),(R u86 (R Z1143 u82 82) 86)⟩,Z2891,Z5328,(R (R Z7045 u40 40) u74 74)⟩,⟨⟨Z1494,(R Z7670 u54 54),Z1494,Z1494⟩,Z3201,Z5768,(R (R Z7149 u40 40) u54 54)⟩,⟨⟨(R u103 (R u101 Z1986 101) 103),(R (R Z7816 u40 40) u54 54),(R u103 (R u101 Z1986 101) 103),(R u103 (R u101 Z1986 101) 103)⟩,Z3547,(R Z6626 u40 40),(R (R Z7275 u54 54) u74 74)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R Z7281 u46 46) u74 74),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u103 (R u101 Z1997 101) 103),(R Z7827 u54 54),(R u103 (R u101 Z1997 101) 103),(R u103 (R u101 Z1997 101) 103)⟩,Z3598,(R Z6702 u54 54)⟩,⟨⟨Z753,(R Z7453 u40 40),Z753,Z753⟩,Z2486,(R (R Z4819 u8 8) u72 72),(R (R Z6805 u68 68) u82 82)⟩,⟨⟨Z1161,(R (R Z7561 u54 54) u82 82),Z1161,Z1161⟩,Z2898,Z5334,Z7053⟩,⟨⟨Z1501,(R (R Z7675 u46 46) u54 54),Z1501,Z1501⟩,Z3259,Z5785,Z7154⟩⟩,⟨⟨⟨(R (R (R Z347 u67 67) u69 69) u72 72),(R Z7313 u82 82),(R (R (R Z347 u67 67) u69 69) u72 72),(R (R (R Z347 u67 67) u69 69) u72 72)⟩,Z2205,Z3763,(R Z6746 u68 68)⟩,⟨⟨(R Z802 u8 8),(R Z7475 u46 46),(R Z802 u8 8),(R Z802 u8 8)⟩,Z2623,(R (R Z4857 u8 8) u72 72),(R Z6825 u68 68)⟩,⟨⟨(R Z1223 u22 22),Z7586,(R Z1223 u22 22),(R Z1223 u22 22)⟩,(R u121 Z2934 121),Z5377,(R Z7083 u82 82)⟩,⟨⟨(R u91 Z1590 91),(R Z7707 u40 40),(R u91 Z1590 91),(R u91 Z1590 91)⟩,Z3316,(R Z6022 u68 68),(R Z7193 u74 74)⟩⟩,⟨⟨⟨Z576,(R Z7375 u40 40),Z576,Z576⟩,Z2261,Z3876,(R Z6767 u68 68)⟩,⟨⟨Z1003,(R Z7508 u82 82),Z1003,Z1003⟩,Z2687,Z4981,(R (R Z6853 u54 54) u68 68)⟩,⟨⟨(R u91 Z1380 91),(R Z7624 u54 54),(R u91 Z1380 91),(R u91 Z1380 91)⟩,(R u121 Z2979 121),Z5545,Z7105⟩,⟨⟨Z1656,(R Z7769 u40 40),Z1656,Z1656⟩,Z3386,(R Z6354 u82 82),(R Z7220 u74 74)⟩⟩,⟨⟨⟨(R (R (R (R Z666 u69 69) u73 73) u78 78) u109 109),(R Z7415 u40 40),(R (R (R (R Z666 u69 69) u73 73) u78 78) u109 109),(R (R (R (R Z666 u69 69) u73 73) u78 78) u109 109)⟩,Z2442,(R (R Z4785 u8 8) u72 72),(R (R Z6787 u46 46) u68 68)⟩,⟨⟨(R (R Z1068 u5 5) u53 53),(R (R (R Z7540 u40 40) u46 46) u82 82),(R (R Z1068 u5 5) u53 53),(R (R Z1068 u5 5) u53 53)⟩,(R (R Z2829 u39 39) u53 53),(R Z5138 u78 78),(R (R (R Z6871 u46 46) u54 54) u68 68)⟩,⟨⟨(R u91 Z1425 91),Z7659,(R u91 Z1425 91),(R u91 Z1425 91)⟩,(R u57 Z3112 57),Z5631,Z7126⟩,⟨⟨(R u34 Z1832 34),(R Z7798 u40 40),(R u34 Z1832 34),(R u34 Z1832 34)⟩,Z3489,(R Z6502 u40 40),(R (R Z7257 u40 40) u74 74)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),(R (R Z7290 u54 54) u74 74),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u103 Z2009 103),(R Z7835 u46 46),(R u103 Z2009 103),(R u103 Z2009 103)⟩,Z3633,(R Z6733 u68 68)⟩,⟨⟨Z765,(R Z7458 u54 54),Z765,Z765⟩,Z2541,(R (R Z4825 u8 8) u72 72),(R (R Z6810 u40 40) u68 68)⟩,⟨⟨Z1195,(R (R Z7565 u54 54) u82 82),Z1195,Z1195⟩,Z2902,Z5339,Z7064⟩,⟨⟨Z1510,(R Z7679 u54 54),Z1510,Z1510⟩,Z3264,Z5799,(R (R Z7160 u46 46) u54 54)⟩⟩,⟨⟨⟨Z462,(R Z7329 u54 54),Z462,Z462⟩,Z2223,Z3799,(R (R Z6751 u68 68) u74 74)⟩,⟨⟨(R u1 Z836 1),(R Z7480 u54 54),(R u1 Z836 1),(R u1 Z836 1)⟩,Z2647,(R (R Z4899 u8 8) u72 72),(R Z6830 u68 68)⟩,⟨⟨(R u86 Z1242 86),(R Z7602 u54 54),(R u86 Z1242 86),(R u86 Z1242 86)⟩,(R u121 Z2940 121),Z5381,(R Z7088 u82 82)⟩,⟨⟨(R u91 Z1597 91),(R Z7711 u40 40),(R u91 Z1597 91),(R u91 Z1597 91)⟩,Z3325,Z6154,(R (R Z7199 u54 54) u74 74)⟩⟩,⟨⟨⟨Z598,Z7381,Z598,Z598⟩,Z2269,(R (R Z4735 u8 8) u72 72),(R Z6772 u68 68)⟩,⟨⟨Z1033,(R Z7517 u82 82),Z1033,Z1033⟩,Z2698,Z5012,(R (R Z6858 u40 40) u68 68)⟩,⟨⟨(R u91 Z1385 91),Z7634,(R u91 Z1385 91),(R u91 Z1385 91)⟩,(R u57 (R u27 Z3014 27) 57),Z5574,Z7111⟩,⟨⟨(R u34 (R (R Z1736 u2 2) u33 33) 34),(R (R Z7773 u40 40) u54 54),(R u34 (R (R Z1736 u2 2) u33 33) 34),(R u34 (R (R Z1736 u2 2) u33 33) 34)⟩,Z3413,Z6402,(R Z7227 u74 74)⟩⟩,⟨⟨⟨Z672,Z7423,Z672,Z672⟩,Z2465,(R (R Z4789 u8 8) u72 72),(R Z6791 u68 68)⟩,⟨⟨(R u86 Z1125 86),(R (R Z7544 u40 40) u82 82),(R u86 Z1125 86),(R u86 Z1125 86)⟩,Z2866,(R Z5147 u78 78),(R Z6876 u68 68)⟩,⟨⟨(R u91 Z1430 91),(R Z7663 u40 40),(R u91 Z1430 91),(R u91 Z1430 91)⟩,Z3158,Z5715,(R Z7139 u46 46)⟩,⟨⟨Z1849,(R (R Z7803 u40 40) u46 46),Z1849,Z1849⟩,Z3517,(R Z6590 u54 54),(R (R (R Z7266 u40 40) u46 46) u74 74)⟩⟩⟩,⟨⟨⟨⟨(R (R Z164 u2 2) u8 8),(R Z7299 u40 40),(R (R Z164 u2 2) u8 8),(R (R Z164 u2 2) u8 8)⟩,⟨Z2117,(R (R Z7841 u46 46) u54 54),Z2117,Z2117⟩,Z3644,(R Z6737 u68 68)⟩,⟨⟨Z775,(R Z7463 u40 40),Z775,Z775⟩,(R Z2588 u98 98),(R (R Z4836 u8 8) u72 72),(R (R Z6815 u54 54) u68 68)⟩,⟨⟨Z1199,Z7571,Z1199,Z1199⟩,Z2906,Z5352,Z7070⟩,⟨⟨(R Z1526 u22 22),(R Z7685 u54 54),(R Z1526 u22 22),(R Z1526 u22 22)⟩,Z3277,Z5854,(R Z7170 u54 54)⟩⟩,⟨⟨⟨Z475,Z7338,Z475,Z475⟩,Z2233,Z3824,(R (R (R Z6756 u40 40) u68 68) u74 74)⟩,⟨⟨(R (R Z906 u2 2) u22 22),(R (R Z7493 u40 40) u82 82),(R (R Z906 u2 2) u22 22),(R (R Z906 u2 2) u22 22)⟩,Z2655,(R Z4908 u78 78),(R Z6835 u68 68)⟩,⟨⟨Z1324,(R (R Z7609 u40 40) u54 54),Z1324,Z1324⟩,(R u121 Z2944 121),Z5409,(R Z7093 u82 82)⟩,⟨⟨Z1621,(R Z7722 u46 46),Z1621,Z1621⟩,Z3352,(R Z6186 u74 74),(R (R Z7208 u74 74) u82 82)⟩⟩,⟨⟨⟨(R Z614 u74 74),(R Z7395 u54 54),(R Z614 u74 74),(R Z614 u74 74)⟩,(R (R (R Z2380 u78 78) u102 102) u109 109),(R (R Z4742 u8 8) u72 72),(R Z6778 u68 68)⟩,⟨⟨(R (R Z1039 u68 68) u82 82),(R (R Z7531 u40 40) u82 82),(R (R Z1039 u68 68) u82 82),(R (R Z1039 u68 68) u82 82)⟩,(R u86 Z2794 86),(R Z5062 u78 78),(R (R Z6862 u40 40) u68 68)⟩,⟨⟨(R u91 Z1393 91),Z7639,(R u91 Z1393 91),(R u91 Z1393 91)⟩,(R u121 (R u91 Z3041 91) 121),Z5598,(R Z7115 u54 54)⟩,⟨⟨(R (R Z1815 u67 67) u97 97),(R Z7783 u46 46),(R (R Z1815 u67 67) u97 97),(R (R Z1815 u67 67) u97 97)⟩,Z3441,Z6458,(R Z7233 u74 74)⟩⟩,⟨⟨⟨(R Z694 u46 46),(R Z7428 u46 46),(R Z694 u46 46),(R Z694 u46 46)⟩,Z2475,(R (R Z4796 u8 8) u72 72),(R (R Z6797 u68 68) u82 82)⟩,⟨⟨(R u86 (R u70 Z1135 70) 86),(R (R Z7549 u54 54) u82 82),(R u86 (R u70 Z1135 70) 86),(R u86 (R u70 Z1135 70) 86)⟩,Z2888,Z5197,(R Z6883 u68 68)⟩,⟨⟨Z1456,(R Z7667 u46 46),Z1456,Z1456⟩,Z3196,Z5748,(R (R Z7146 u40 40) u46 46)⟩,⟨⟨(R (R Z1868 u68 68) u98 98),(R Z7810 u40 40),(R (R Z1868 u68 68) u98 98),(R (R Z1868 u68 68) u98 98)⟩,Z3525,(R (R Z6619 u40 40) u54 54),(R (R Z7270 u40 40) u74 74)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z322 u5 5) u8 8) u39 39),(R Z7304 u54 54),(R (R (R Z322 u5 5) u8 8) u39 39),(R (R (R Z322 u5 5) u8 8) u39 39)⟩,⟨(R (R Z2165 u74 74) u98 98),(R Z7850 u54 54),(R (R Z2165 u74 74) u98 98),(R (R Z2165 u74 74) u98 98)⟩,Z3752,(R (R Z6742 u46 46) u68 68)⟩,⟨⟨Z790,Z7469,Z790,Z790⟩,(R (R Z2593 u82 82) u98 98),(R (R Z4851 u8 8) u72 72),(R (R Z6821 u40 40) u68 68)⟩,⟨⟨Z1208,(R Z7575 u54 54),Z1208,Z1208⟩,(R u121 Z2930 121),Z5371,Z7077⟩,⟨⟨(R u91 Z1580 91),(R Z7702 u54 54),(R u91 Z1580 91),(R u91 Z1580 91)⟩,Z3288,(R (R Z5998 u40 40) u68 68),(R (R Z7180 u40 40) u74 74)⟩⟩,⟨⟨⟨(R Z485 u2 2),(R Z7345 u40 40),(R Z485 u2 2),(R Z485 u2 2)⟩,Z2238,Z3861,(R (R (R Z6761 u54 54) u68 68) u74 74)⟩,⟨⟨(R u91 Z967 91),(R (R Z7504 u40 40) u82 82),(R u91 Z967 91),(R u91 Z967 91)⟩,Z2662,Z4939,(R (R Z6848 u40 40) u68 68)⟩,⟨⟨(R (R Z1358 u74 74) u82 82),Z7616,(R (R Z1358 u74 74) u82 82),(R (R Z1358 u74 74) u82 82)⟩,(R u57 Z2953 57),Z5514,(R Z7099 u40 40)⟩,⟨⟨Z1648,(R Z7727 u54 54),Z1648,Z1648⟩,Z3359,Z6278,(R (R (R Z7212 u54 54) u74 74) u82 82)⟩⟩,⟨⟨⟨Z621,(R (R Z7405 u46 46) u82 82),Z621,Z621⟩,(R (R Z2404 u39 39) u45 45),(R (R (R Z4755 u8 8) u72 72) u78 78),(R Z6782 u68 68)⟩,⟨⟨(R (R Z1063 u5 5) u22 22),(R Z7535 u82 82),(R (R Z1063 u5 5) u22 22),(R (R Z1063 u5 5) u22 22)⟩,Z2813,(R Z5102 u78 78),(R (R Z6866 u54 54) u68 68)⟩,⟨⟨(R u91 Z1421 91),Z7653,(R u91 Z1421 91),(R u91 Z1421 91)⟩,Z3101,Z5607,(R Z7120 u40 40)⟩,⟨⟨(R u34 Z1822 34),(R Z7791 u54 54),(R u34 Z1822 34),(R u34 Z1822 34)⟩,Z3449,Z6474,(R (R Z7240 u40 40) u74 74)⟩⟩,⟨⟨⟨Z733,Z7433,Z733,Z733⟩,Z2479,(R (R Z4815 u8 8) u72 72),(R (R Z6801 u68 68) u82 82)⟩,⟨⟨Z1148,(R (R Z7555 u46 46) u82 82),Z1148,Z1148⟩,Z2893,Z5329,(R (R Z7047 u46 46) u74 74)⟩,⟨⟨Z1495,Z7671,Z1495,Z1495⟩,Z3204,Z5773,(R Z7150 u40 40)⟩,⟨⟨(R u103 (R u101 Z1987 101) 103),(R Z7819 u46 46),(R u103 (R u101 Z1987 101) 103),(R u103 (R u101 Z1987 101) 103)⟩,Z3550,(R Z6642 u54 54),(R Z7276 u74 74)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u5 5) u33 33),(R (R Z7284 u54 54) u74 74),(R (R (R (R u1 Z18 1) u2 2) u5 5) u33 33),(R (R (R (R u1 Z18 1) u2 2) u5 5) u33 33)⟩,⟨(R u103 (R u101 Z1998 101) 103),(R Z7830 u54 54),(R u103 (R u101 Z1998 101) 103),(R u103 (R u101 Z1998 101) 103)⟩,Z3603,(R Z6704 u54 54)⟩,⟨⟨Z760,Z7454,Z760,Z760⟩,(R u57 Z2490 57),(R (R Z4822 u8 8) u72 72),(R Z6806 u68 68)⟩,⟨⟨Z1164,(R Z7562 u82 82),Z1164,Z1164⟩,Z2899,Z5335,Z7056⟩,⟨⟨Z1504,(R Z7676 u46 46),Z1504,Z1504⟩,Z3260,Z5788,(R Z7155 u54 54)⟩⟩,⟨⟨⟨(R u1 Z408 1),(R (R Z7317 u54 54) u82 82),(R u1 Z408 1),(R u1 Z408 1)⟩,Z2220,Z3786,(R (R Z6748 u68 68) u74 74)⟩,⟨⟨(R (R Z825 u72 72) u78 78),(R (R Z7476 u46 46) u54 54),(R (R Z825 u72 72) u78 78),(R (R Z825 u72 72) u78 78)⟩,Z2642,(R (R Z4858 u8 8) u72 72),(R (R Z6826 u54 54) u68 68)⟩,⟨⟨(R (R Z1224 u8 8) u22 22),Z7587,(R (R Z1224 u8 8) u22 22),(R (R Z1224 u8 8) u22 22)⟩,(R u121 Z2937 121),Z5378,(R Z7084 u82 82)⟩,⟨⟨(R u91 Z1591 91),(R Z7708 u40 40),(R u91 Z1591 91),(R u91 Z1591 91)⟩,Z3319,(R Z6026 u68 68),(R (R Z7194 u40 40) u74 74)⟩⟩,⟨⟨⟨Z578,(R Z7376 u40 40),Z578,Z578⟩,Z2262,Z3891,(R Z6768 u68 68)⟩,⟨⟨Z1005,(R (R Z7509 u54 54) u82 82),Z1005,Z1005⟩,Z2694,Z4982,(R Z6854 u68 68)⟩,⟨⟨(R u91 Z1381 91),Z7625,(R u91 Z1381 91),(R u91 Z1381 91)⟩,(R u121 Z2980 121),Z5546,Z7107⟩,⟨⟨Z1657,(R (R Z7770 u40 40) u46 46),Z1657,Z1657⟩,Z3388,(R (R Z6370 u40 40) u82 82),(R (R Z7221 u46 46) u74 74)⟩⟩,⟨⟨⟨(R (R (R Z668 u69 69) u78 78) u109 109),(R Z7417 u46 46),(R (R (R Z668 u69 69) u78 78) u109 109),(R (R (R Z668 u69 69) u78 78) u109 109)⟩,Z2445,(R (R Z4786 u8 8) u72 72),(R Z6788 u68 68)⟩,⟨⟨(R u86 Z1070 86),(R (R Z7541 u40 40) u82 82),(R u86 Z1070 86),(R u86 Z1070 86)⟩,(R (R Z2830 u39 39) u53 53),(R Z5144 u78 78),(R (R Z6872 u46 46) u68 68)⟩,⟨⟨(R u91 Z1426 91),(R Z7660 u40 40),(R u91 Z1426 91),(R u91 Z1426 91)⟩,(R u121 Z3132 121),Z5659,Z7127⟩,⟨⟨(R u34 Z1833 34),(R Z7799 u40 40),(R u34 Z1833 34),(R u34 Z1833 34)⟩,Z3491,(R Z6504 u40 40),(R (R Z7259 u46 46) u74 74)⟩⟩⟩,⟨⟨⟨⟨Z149,(R Z7293 u82 82),Z149,Z149⟩,⟨Z2054,(R (R Z7837 u46 46) u54 54),Z2054,Z2054⟩,Z3637,(R (R Z6734 u68 68) u82 82)⟩,⟨⟨Z771,Z7459,Z771,Z771⟩,(R u34 Z2551 34),(R (R Z4826 u8 8) u72 72),(R Z6811 u68 68)⟩,⟨⟨Z1196,Z7567,Z1196,Z1196⟩,Z2903,Z5341,(R Z7065 u54 54)⟩,⟨⟨Z1513,Z7680,Z1513,Z1513⟩,Z3265,Z5804,(R Z7164 u54 54)⟩⟩,⟨⟨⟨Z465,Z7330,Z465,Z465⟩,Z2227,Z3820,(R (R Z6752 u68 68) u74 74)⟩,⟨⟨Z885,Z7481,Z885,Z885⟩,Z2649,(R (R Z4900 u8 8) u72 72),(R (R Z6831 u40 40) u68 68)⟩,⟨⟨(R u57 (R u27 Z1258 27) 57),(R Z7605 u40 40),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,(R u121 Z2941 121),Z5401,(R Z7090 u82 82)⟩,⟨⟨(R u91 Z1598 91),(R Z7715 u54 54),(R u91 Z1598 91),(R u91 Z1598 91)⟩,Z3326,(R Z6158 u54 54),(R Z7200 u74 74)⟩⟩,⟨⟨⟨Z610,(R Z7389 u54 54),Z610,Z610⟩,(R (R Z2376 u102 102) u109 109),(R (R Z4737 u8 8) u72 72),(R Z6774 u68 68)⟩,⟨⟨(R (R Z1036 u68 68) u82 82),(R (R Z7519 u54 54) u82 82),(R (R Z1036 u68 68) u82 82),(R (R Z1036 u68 68) u82 82)⟩,Z2699,Z5015,(R (R Z6859 u40 40) u68 68)⟩,⟨⟨(R u91 Z1387 91),(R Z7635 u40 40),(R u91 Z1387 91),(R u91 Z1387 91)⟩,(R u121 (R u91 Z3029 91) 121),Z5578,(R Z7112 u46 46)⟩,⟨⟨Z1765,(R Z7775 u40 40),Z1765,Z1765⟩,Z3415,(R Z6418 u40 40),(R (R Z7230 u40 40) u74 74)⟩⟩,⟨⟨⟨Z674,Z7425,Z674,Z674⟩,Z2472,(R (R Z4793 u8 8) u72 72),(R (R Z6793 u68 68) u82 82)⟩,⟨⟨(R u86 (R u70 Z1129 70) 86),(R (R Z7545 u40 40) u82 82),(R u86 (R u70 Z1129 70) 86),(R u86 (R u70 Z1129 70) 86)⟩,Z2868,(R Z5155 u78 78),(R (R Z6878 u54 54) u68 68)⟩,⟨⟨Z1447,(R (R Z7664 u40 40) u54 54),Z1447,Z1447⟩,(R Z3180 u54 54),Z5716,(R Z7142 u54 54)⟩,⟨⟨Z1850,(R (R (R Z7805 u40 40) u46 46) u54 54),Z1850,Z1850⟩,Z3519,(R Z6614 u40 40),(R (R Z7267 u40 40) u74 74)⟩⟩⟩,⟨⟨⟨⟨(R Z165 u2 2),Z7300,(R Z165 u2 2),(R Z165 u2 2)⟩,⟨(R u34 Z2132 34),(R Z7843 u54 54),(R u34 Z2132 34),(R u34 Z2132 34)⟩,Z3645,(R Z6739 u68 68)⟩,⟨⟨Z776,(R (R Z7465 u40 40) u54 54),Z776,Z776⟩,(R (R Z2590 u82 82) u98 98),(R (R Z4838 u8 8) u72 72),(R Z6816 u68 68)⟩,⟨⟨Z1200,(R Z7572 u46 46),Z1200,Z1200⟩,Z2908,Z5357,Z7073⟩,⟨⟨(R u86 Z1528 86),(R Z7686 u54 54),(R u86 Z1528 86),(R u86 Z1528 86)⟩,Z3278,(R Z5958 u68 68),(R Z7171 u54 54)⟩⟩,⟨⟨⟨(R Z480 u2 2),(R Z7340 u54 54),(R Z480 u2 2),(R Z480 u2 2)⟩,Z2234,Z3825,(R (R Z6757 u68 68) u74 74)⟩,⟨⟨(R (R Z908 u2 2) u22 22),(R (R Z7498 u54 54) u82 82),(R (R Z908 u2 2) u22 22),(R (R Z908 u2 2) u22 22)⟩,Z2656,(R Z4910 u78 78),(R (R Z6836 u54 54) u68 68)⟩,⟨⟨Z1330,(R Z7610 u40 40),Z1330,Z1330⟩,(R u121 Z2945 121),Z5415,Z7095⟩,⟨⟨Z1622,(R Z7724 u54 54),Z1622,Z1622⟩,Z3353,(R Z6218 u74 74),(R (R (R Z7209 u46 46) u74 74) u82 82)⟩⟩,⟨⟨⟨(R (R Z615 u68 68) u74 74),(R Z7399 u82 82),(R (R Z615 u68 68) u74 74),(R (R Z615 u68 68) u74 74)⟩,(R (R Z2381 u78 78) u102 102),(R (R Z4745 u8 8) u72 72),(R (R Z6779 u68 68) u82 82)⟩,⟨⟨(R Z1040 u68 68),(R Z7532 u82 82),(R Z1040 u68 68),(R Z1040 u68 68)⟩,(R u86 Z2797 86),(R Z5075 u78 78),(R (R Z6863 u46 46) u68 68)⟩,⟨⟨Z1394,Z7641,Z1394,Z1394⟩,Z3069,Z5604,Z7116⟩,⟨⟨Z1818,(R (R Z7784 u46 46) u54 54),Z1818,Z1818⟩,Z3443,(R Z6462 u40 40),(R (R Z7235 u54 54) u74 74)⟩⟩,⟨⟨⟨Z724,Z7429,Z724,Z724⟩,Z2476,(R (R Z4797 u8 8) u72 72),(R (R (R Z6798 u40 40) u68 68) u82 82)⟩,⟨⟨(R u86 (R u70 Z1137 70) 86),(R Z7550 u82 82),(R u86 (R u70 Z1137 70) 86),(R u86 (R u70 Z1137 70) 86)⟩,Z2889,Z5261,(R Z7038 u74 74)⟩,⟨⟨Z1481,Z7668,Z1481,Z1481⟩,Z3198,Z5749,(R Z7147 u40 40)⟩,⟨⟨(R (R Z1870 u68 68) u98 98),(R (R Z7812 u40 40) u54 54),(R (R Z1870 u68 68) u98 98),(R (R Z1870 u68 68) u98 98)⟩,Z3545,(R (R Z6620 u40 40) u54 54),(R (R Z7271 u40 40) u74 74)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z323 u5 5) u8 8) u39 39),Z7305,(R (R (R Z323 u5 5) u8 8) u39 39),(R (R (R Z323 u5 5) u8 8) u39 39)⟩,⟨(R (R Z2167 u74 74) u98 98),(R Z7852 u54 54),(R (R Z2167 u74 74) u98 98),(R (R Z2167 u74 74) u98 98)⟩,Z3753,(R Z6743 u68 68)⟩,⟨⟨(R Z798 u8 8),Z7470,(R Z798 u8 8),(R Z798 u8 8)⟩,Z2594,(R (R Z4853 u8 8) u72 72),(R Z6822 u68 68)⟩,⟨⟨Z1210,Z7577,Z1210,Z1210⟩,(R u121 Z2931 121),Z5372,(R Z7079 u54 54)⟩,⟨⟨(R u91 Z1584 91),Z7704,(R u91 Z1584 91),(R u91 Z1584 91)⟩,Z3294,(R Z6014 u68 68),(R (R Z7185 u54 54) u74 74)⟩⟩,⟨⟨⟨(R u91 Z544 91),(R Z7370 u40 40),(R u91 Z544 91),(R u91 Z544 91)⟩,Z2239,Z3866,(R (R Z6762 u68 68) u74 74)⟩,⟨⟨Z989,(R Z7505 u82 82),Z989,Z989⟩,Z2663,Z4942,(R Z6849 u68 68)⟩,⟨⟨(R u27 Z1377 27),(R Z7619 u46 46),(R u27 Z1377 27),(R u27 Z1377 27)⟩,(R u121 Z2973 121),Z5520,(R Z7101 u46 46)⟩,⟨⟨Z1652,Z7729,Z1652,Z1652⟩,Z3382,Z6302,(R (R Z7213 u74 74) u82 82)⟩⟩,⟨⟨⟨(R (R Z640 u5 5) u45 45),(R Z7407 u82 82),(R (R Z640 u5 5) u45 45),(R (R Z640 u5 5) u45 45)⟩,(R (R Z2406 u39 39) u45 45),(R (R (R Z4757 u8 8) u72 72) u78 78),(R Z6784 u68 68)⟩,⟨⟨(R (R (R Z1065 u5 5) u22 22) u53 53),(R (R Z7536 u54 54) u82 82),(R (R (R Z1065 u5 5) u22 22) u53 53),(R (R (R Z1065 u5 5) u22 22) u53 53)⟩,Z2815,(R Z5116 u78 78),(R Z6867 u68 68)⟩,⟨⟨(R u91 Z1422 91),(R Z7654 u46 46),(R u91 Z1422 91),(R u91 Z1422 91)⟩,Z3102,Z5609,Z7123⟩,⟨⟨Z1826,(R Z7794 u54 54),Z1826,Z1826⟩,Z3456,Z6478,(R Z7241 u74 74)⟩⟩,⟨⟨⟨Z739,(R Z7436 u40 40),Z739,Z739⟩,Z2480,(R (R Z4816 u8 8) u72 72),(R (R Z6802 u68 68) u82 82)⟩,⟨⟨Z1151,(R Z7557 u82 82),Z1151,Z1151⟩,Z2895,Z5330,(R Z7049 u74 74)⟩,⟨⟨Z1496,Z7672,Z1496,Z1496⟩,Z3206,Z5774,(R Z7151 u40 40)⟩,⟨⟨(R u103 (R u101 Z1988 101) 103),(R (R Z7820 u46 46) u54 54),(R u103 (R u101 Z1988 101) 103),(R u103 (R u101 Z1988 101) 103)⟩,Z3566,(R Z6678 u54 54),(R (R Z7278 u46 46) u74 74)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p14705 ok14705)
