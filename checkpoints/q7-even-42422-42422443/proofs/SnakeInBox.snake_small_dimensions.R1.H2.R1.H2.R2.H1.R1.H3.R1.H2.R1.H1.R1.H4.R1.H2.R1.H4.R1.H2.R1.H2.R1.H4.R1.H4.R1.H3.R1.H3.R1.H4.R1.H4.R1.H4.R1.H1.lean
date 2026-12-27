import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H4_R1_H4_R1_H4_R1
import Mathlib
namespace Q7.Orbit112466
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
def fstPort (b : Bool) : Nat := if b then 0 else 52
def sndPort (b : Bool) : Nat := if b then 3 else 56
def common (b : Bool) : List Nat := if b then [1,2] else [48,60]
def exclL (b : Bool) : List Nat := if b then [4,8,16,32] else [20,36,53,54]
def exclR (b : Bool) : List Nat := if b then [7,11,19,35] else [24,40,57,58]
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
    (degree : ∀ p ∈ [0,3,52,56], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit112466
namespace Q7.Orbit112466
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

end Q7.Orbit112466
namespace Cert112466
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
end Cert112466
namespace Cert112466
open Q7.Orbit112466
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,3,52,56]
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
  if b then [13,14,21,22,25,26,28,31,37,38,41,42,44,47,49,50,55,59,61,62]
  else [5,6,9,10,12,15,17,18,23,27,29,30,33,34,39,43,45,46,51,63]
def which (s t x : Nat) := if x = 1 ∨ x = 48 then s else t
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
end Cert112466
namespace Q7.Orbit112466
open Cert112466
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
end Q7.Orbit112466
namespace Q7.Orbit112466
open Cert112466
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
end Q7.Orbit112466
namespace Q7.Orbit112466
open Cert112466
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 3 52 56 = [1,1,2,4,6,6] := by decide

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
end Q7.Orbit112466
namespace Q7.Orbit112466
open Cert112466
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,3,52,56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit112466
open Q7.Orbit112466 Cert112466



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
private def s40222 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 7986798679) (lf 8191183113528157863958) (lf 90117)) (node (lf 122608365592731) (lf 94566926172204) (lf 122608365592731) (lf 122608365592731)) (node (lf 31339772813337) (lf 113262180548666) (lf 31339772813337) (lf 31339772813337)) (node (lf 6107603027) (lf 1022438074040942648) (lf 6107603027) (lf 6107603027))) (node (node (lf 92368641507460) (lf 3178773) (lf 6936714450018637217824) (lf 92368641507460)) (node (lf 12282306727) (lf 981897977524863054) (lf 12282306727) (lf 12282306727)) (node (lf 11732417495893935570974) (lf 981897974504931406) (lf 11732417495893935570974) (lf 11732417495893935570974)) (node (lf 14967070879) (lf 5903651734897633214476) (lf 14967070879) (lf 14967070879))) (node (node (lf 7674638256168252850316) (lf 3359035) (lf 8117414159328276348964) (lf 7674638256168252850316)) (node (lf 130304812884133) (lf 6715389548831227346974) (lf 130304812884133) (lf 130304812884133)) (node (lf 8338874188302428700867) (lf 1022431474018287628) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 108807456308923179341512744) (lf 7305604285601620901902) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 120409073901723) (lf 3506533) (lf 8191210156016643063868) (lf 120409073901723)) (node (lf 12550824083) (lf 112161729380396) (lf 12550824083) (lf 12550824083)) (node (lf 112713566560397) (lf 1022431474957811738) (lf 112713566560397) (lf 112713566560397)) (node (lf 17114718439) (lf 8191075026037589147668) (lf 17114718439) (lf 17114718439)))) (node (node (node (lf 1204359) (lf 2056315) (lf 8117459187627968741398) (lf 1204359)) (node (lf 1297071879269629976) (lf 12080021509) (lf 1297071879269629976) (lf 1297071879269629976)) (node (lf 12416622761) (lf 9372026955618059157562) (lf 12416622761) (lf 12416622761)) (node (lf 52232641470535) (lf 999902478013808700) (lf 52232641470535) (lf 52232641470535))) (node (node (lf 9887652990688889487364) (lf 3473695) (lf 7231916398394055458848) (lf 9887652990688889487364)) (node (lf 7046832169) (lf 688133) (lf 7046832169) (lf 7046832169)) (node (lf 12819292319) (lf 14630469716) (lf 12819292319) (lf 12819292319)) (node (lf 1712289) (lf 7674584201973245181964) (lf 1712289) (lf 1712289))) (node (node (lf 46732801122323) (lf 3260741) (lf 8560118003799113007142) (lf 46732801122323)) (node (lf 11476983951) (lf 8855274911780210950174) (lf 11476983951) (lf 11476983951)) (node (lf 47834058006599) (lf 1022425976594284558) (lf 47834058006599) (lf 47834058006599)) (node (lf 1007727) (lf 8191093037137563779086) (lf 1007727) (lf 1007727))) (node (node (lf 14832378005) (lf 3506539) (lf 8191345265104976052286) (lf 14832378005)) (node (lf 103916265447589) (lf 864790090139303988) (lf 103916265447589) (lf 103916265447589)) (node (lf 52232104534087) (lf 1022431475360464928) (lf 52232104534087) (lf 52232104534087)) (node (lf 132507192074417) (lf 7010609506107596963860) (lf 132507192074417) (lf 132507192074417)))) (node (node (node (lf 1220741) (lf 1148555359906676926) (lf 8117288053041151606810) (lf 1220741)) (node (lf 12013854883) (lf 12482723845) (lf 12013854883) (lf 12013854883)) (node (lf 9224227824150620029098) (lf 12885606464) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 122610379350227) (lf 1022431477910601798) (lf 122610379350227) (lf 122610379350227))) (node (node (lf 81605370651179753903570950) (lf 3162407) (lf 8117414157129253093408) (lf 81605370651179753903570950)) (node (lf 11611234467) (lf 139647037456470) (lf 11611234467) (lf 11611234467)) (node (lf 35738222010417) (lf 1144046255204073558) (lf 35738222010417) (lf 35738222010417)) (node (lf 107598678076773038304280612) (lf 8191237151226128269324) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 819742003734659206) (lf 3457359) (lf 8117414165925346115632) (lf 819742003734659206)) (node (lf 11216124835161333628944) (lf 8486430102297896402974) (lf 11216124835161333628944) (lf 11216124835161333628944)) (node (lf 5436416069) (lf 1022431474555158548) (lf 5436416069) (lf 5436416069)) (node (lf 1958059) (lf 8191201123528620867598) (lf 1958059) (lf 1958059))) (node (node (lf 18144022454287) (lf 3187075) (lf 8560289163674697580624) (lf 18144022454287)) (node (lf 34638441930775) (lf 126455917625396) (lf 34638441930775) (lf 34638441930775)) (node (lf 122609439662223) (lf 1022439172210409508) (lf 122609439662223) (lf 122609439662223)) (node (lf 974947) (lf 8117261029244364079126) (lf 974947) (lf 974947)))) (node (node (node (lf 598023) (lf 3227913) (lf 7231979445490303877146) (lf 598023)) (node (lf 99517413531813) (lf 112159246417996) (lf 99517413531813) (lf 99517413531813)) (node (lf 12685107373) (lf 9371873843126332932172) (lf 12685107373) (lf 12685107373)) (node (lf 14832853197) (lf 6493893502061884063756) (lf 14832853197) (lf 14832853197))) (node (node (lf 2214731789) (lf 3375413) (lf 8191246169420499304480) (lf 2214731789)) (node (lf 90673421238059478307651596) (lf 1144039658604183652) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 106115557171361) (lf 139653412798566) (lf 106115557171361) (lf 106115557171361)) (node (lf 108203214782563847118798918) (lf 5903633721598635327502) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 10404368998033136959498) (lf 3539287) (lf 7674692312553558081592) (lf 10404368998033136959498)) (node (lf 132504104607913) (lf 125354929586206) (lf 132504104607913) (lf 132504104607913)) (node (lf 14698504331) (lf 1022431474689376278) (lf 14698504331) (lf 14698504331)) (node (lf 16175177901) (lf 6124994653782087483412) (lf 16175177901) (lf 16175177901))) (node (node (lf 52228882882575) (lf 1089543) (lf 52228882882575) (lf 52228882882575)) (node (lf 135802102669463) (lf 119858981978166) (lf 135802102669463) (lf 135802102669463)) (node (lf 12396576851988690042896) (lf 1022420481317765168) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 2056371) (lf 6494001593950499291158) (lf 2056371) (lf 2056371))))) (node (node (node (node (lf 286727) (lf 2023655) (lf 8117414151631694954518) (lf 286727)) (node (lf 122608365592719) (lf 11543814188) (lf 122608365592719) (lf 122608365592719)) (node (lf 11511056563710617616424) (lf 1080966172667183162) (lf 11511056563710617616424) (lf 11511056563710617616424)) (node (lf 119860928987282) (lf 1044959920468590648) (lf 119860928987282) (lf 119860928987282))) (node (node (lf 1812062219) (lf 3293461) (lf 8117306070738196004896) (lf 1812062219)) (node (lf 15503515811) (lf 1080977169327194190) (lf 15503515811) (lf 15503515811)) (node (lf 140200686117051) (lf 1144027563506188366) (lf 140200686117051) (lf 140200686117051)) (node (lf 140202699612367) (lf 6125039685380314759180) (lf 140202699612367) (lf 140202699612367))) (node (node (lf 1812127763) (lf 3506491) (lf 8560145024297365651492) (lf 1812127763)) (node (lf 8707709976289488486564) (lf 9371720695450234617886) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 55531042086981) (lf 1022398488803180558) (lf 55531042086981) (lf 55531042086981)) (node (lf 132506789404901) (lf 6125039686479826386958) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 10805797013) (lf 3424615) (lf 8560181066288524214332) (lf 10805797013)) (node (lf 33538930286613) (lf 11543429164) (lf 33538930286613) (lf 33538930286613)) (node (lf 121509793800333) (lf 1044959918455324698) (lf 121509793800333) (lf 121509793800333)) (node (lf 2089199) (lf 7231862348601457147924) (lf 2089199) (lf 2089199)))) (node (node (node (lf 1335435) (lf 2089211) (lf 8191291199919214952470) (lf 1335435)) (node (lf 10805829777) (lf 1144013270459334708) (lf 10805829777) (lf 10805829777)) (node (lf 34638710399003) (lf 112163071557696) (lf 34638710399003) (lf 34638710399003)) (node (lf 12618104422856248672278) (lf 1130531062436134972) (lf 12618104422856248672278) (lf 12618104422856248672278))) (node (node (lf 9731940491) (lf 3211553) (lf 8560081971703559094304) (lf 9731940491)) (node (lf 12416524455) (lf 119855693643862) (lf 12416524455) (lf 12416524455)) (node (lf 9371810785588751548574) (lf 16107044948) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 843875) (lf 8117360102938608271372) (lf 843875) (lf 843875))) (node (node (lf 10182981059645284720644) (lf 3211591) (lf 8117504232420335550502) (lf 10182981059645284720644)) (node (lf 16040583311) (lf 864777995511398430) (lf 16040583311) (lf 16040583311)) (node (lf 98530627489893313900199942) (lf 1130525561790906382) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 811051) (lf 8560036925811680657422) (lf 811051) (lf 811051))) (node (node (lf 12684796045) (lf 3408241) (lf 8560181070686570725444) (lf 12684796045)) (node (lf 134702591025317) (lf 112162266251316) (lf 134702591025317) (lf 134702591025317)) (node (lf 100949364644899552838074382) (lf 1130525562998865952) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 132507057660081) (lf 8560181044298291658772) (lf 132507057660081) (lf 132507057660081)))) (node (node (node (lf 122887) (lf 211114689167424) (lf 6789194537325686030362) (lf 122887)) (node (lf 55528894275619) (lf 918839886160166976) (lf 55528894275619) (lf 55528894275619)) (node (lf 9224227823600260169882) (lf 9371927879724791709760) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 120410684874907) (lf 1044959921408114758) (lf 120410684874907) (lf 120410684874907))) (node (node (lf 10671497359) (lf 3309863) (lf 7305766425083811184672) (lf 10671497359)) (node (lf 1532075) (lf 1080983766262743130) (lf 1532075) (lf 1532075)) (node (lf 4362575921) (lf 126458467762266) (lf 4362575921) (lf 4362575921)) (node (lf 130307766132901) (lf 8191291194421656813580) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 819742003734659206) (lf 3260753) (lf 8191210149419573297200) (lf 819742003734659206)) (node (lf 11879686289) (lf 981871586225848350) (lf 11879686289) (lf 11879686289)) (node (lf 5302231115) (lf 1022401787874983958) (lf 5302231115) (lf 5302231115)) (node (lf 2056363) (lf 8191210130727875624974) (lf 2056363) (lf 2056363))) (node (node (lf 34636831121431) (lf 3383707) (lf 34636831121431) (lf 34636831121431)) (node (lf 34638307680295) (lf 102266795671606) (lf 34638307680295) (lf 34638307680295)) (node (lf 8191291231262545068174) (lf 846767996055027750) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 111830139851395718072385586) (lf 6789122477532624715798) (lf 111830139851395718072385586) (lf 111830139851395718072385586)))) (node (node (node (lf 335889) (lf 3178765) (lf 8560145018799807512602) (lf 335889)) (node (lf 6641602578041397330052) (lf 1026932874152804428) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 864795044787683500) (lf 13690896460) (lf 864795044787683500) (lf 864795044787683500)) (node (lf 69825364451415) (lf 5903624713299868942348) (lf 69825364451415) (lf 69825364451415))) (node (node (lf 5436088337) (lf 3522869) (lf 8560226086891635212320) (lf 5436088337)) (node (lf 103915728511147) (lf 15436144742) (lf 103915728511147) (lf 103915728511147)) (node (lf 869299194305052832) (lf 1022398488668962828) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 9076870068535266394310) (lf 7010438366023221690382) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 10671579275) (lf 3473755) (lf 7674701319752812838968) (lf 10671579275)) (node (lf 3691421747) (lf 9372026940224896368670) (lf 3691421747) (lf 3691421747)) (node (lf 51132727140421) (lf 1044959918186889238) (lf 51132727140421) (lf 51132727140421)) (node (lf 1080994217999302828) (lf 8191029990041315360788) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 86441664369572614550798350) (lf 1080950781048127518) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 135802505322663) (lf 131953610063926) (lf 135802505322663) (lf 135802505322663)) (node (lf 132505178595533) (lf 1022431476434206768) (lf 132505178595533) (lf 132505178595533)) (node (lf 9224480056518695862450) (lf 8191102048734865047574) (lf 9224480056518695862450) (lf 9224480056518695862450))))) (node (node (node (node (lf 548875) (lf 16577781943) (lf 8117423158830949711894) (lf 548875)) (node (lf 8191210140627843104910) (lf 864790093561856052) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 106115288719541) (lf 12482953274) (lf 106115288719541) (lf 106115288719541)) (node (lf 64327672045637) (lf 1022424880169648188) (lf 64327672045637) (lf 64327672045637))) (node (node (lf 11476770955) (lf 3227927) (lf 6789149504627947126816) (lf 11476770955)) (node (lf 2751782949) (lf 1144027563976278094) (lf 2751782949) (lf 2751782949)) (node (lf 12953575583) (lf 8486529207877977800782) (lf 12953575583) (lf 12953575583)) (node (lf 1827037) (lf 7231844329804901122060) (lf 1827037) (lf 1827037))) (node (node (lf 14161191059) (lf 3350935) (lf 8117504231320823922724) (lf 14161191059)) (node (lf 8707709976289488437388) (lf 6863008537417445982238) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 97926681115943860034904068) (lf 1022405085873045518) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 15638257833) (lf 7010483402019495477262) (lf 15638257833) (lf 15638257833))) (node (node (lf 10403094669) (lf 3211625) (lf 8560280145480326545468) (lf 10403094669)) (node (lf 93091568025198314593337364) (lf 125355869110316) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 8707800064226900869260) (lf 1130500274231050272) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7584194665) (lf 7674638249566820237332) (lf 7584194665) (lf 7584194665)))) (node (node (node (lf 1597603) (lf 8523800671) (lf 8560289131788860375062) (lf 1597603)) (node (lf 1319057) (lf 1080963975187660854) (lf 1319057) (lf 1319057)) (node (lf 94905178124558541550665770) (lf 8412643144694621651008) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 52233044189211) (lf 1022439173955239998) (lf 52233044189211) (lf 52233044189211))) (node (node (lf 13758505101) (lf 3326241) (lf 7305739403486046912544) (lf 13758505101)) (node (lf 15637749925) (lf 126452763508822) (lf 15637749925) (lf 15637749925)) (node (lf 35738356260897) (lf 14630469718) (lf 35738356260897) (lf 35738356260897)) (node (lf 1892579) (lf 7674674273965792755724) (lf 1892579) (lf 1892579))) (node (node (lf 47830836387863) (lf 3342663) (lf 7010591507102250238000) (lf 47830836387863)) (node (lf 1071961176731369614) (lf 105563719991326) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 127007486173379) (lf 1022407285298987028) (lf 127007486173379) (lf 127007486173379)) (node (lf 1958125) (lf 8191147080333092323342) (lf 1958125) (lf 1958125))) (node (node (lf 846764701211852940) (lf 3359091) (lf 8191345268403510935620) (lf 846764701211852940)) (node (lf 9002857885867424759972) (lf 1080962874132299828) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 114912858267791) (lf 1022418281489170468) (lf 114912858267791) (lf 114912858267791)) (node (lf 8892402629997261095088) (lf 5903651740395191353366) (lf 8892402629997261095088) (lf 8892402629997261095088)))) (node (node (node (lf 1171591) (lf 3260675) (lf 8191147086930162090010) (lf 1171591)) (node (lf 88255274378863047984037892) (lf 12885426181) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 33539064504365) (lf 9371972915721065496640) (lf 33539064504365) (lf 33539064504365)) (node (lf 9224362949183415074970) (lf 1130531063778312272) (lf 9224362949183415074970) (lf 9224362949183415074970))) (node (node (lf 13892706443) (lf 3457325) (lf 8560145022098342395936) (lf 13892706443)) (node (lf 1417261) (lf 1144034161046044762) (lf 1417261) (lf 1417261)) (node (lf 4362543137) (lf 8855473108646722584676) (lf 4362543137) (lf 4362543137)) (node (lf 9003074085041039229092) (lf 5682263785514463297550) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 2214797333) (lf 3424597) (lf 8117504237917893689392) (lf 2214797333)) (node (lf 12953460881) (lf 1080950779504410654) (lf 12953460881) (lf 12953460881)) (node (lf 13893214411) (lf 1022413882503069718) (lf 13893214411) (lf 13893214411)) (node (lf 7584194661) (lf 8117459183229922230286) (lf 7584194661) (lf 7584194661))) (node (node (lf 52231030448159) (lf 3506559) (lf 52231030448159) (lf 52231030448159)) (node (lf 93696104730989123407855654) (lf 9371810780636921724982) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 8781650092016033906830) (lf 1022424878693253158) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 2007251) (lf 7305631311597431685142) (lf 2007251) (lf 2007251)))) (node (node (node (lf 598057) (lf 3293453) (lf 8117504225823265783834) (lf 598057)) (node (lf 8412526040113757855876) (lf 13691297868) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 69823350956091) (lf 119860458373196) (lf 69823350956091) (lf 69823350956091)) (node (lf 69825364451359) (lf 5682272791614206427148) (lf 69825364451359) (lf 69825364451359))) (node (node (lf 11879456911) (lf 3473719) (lf 7010555471708161441828) (lf 11879456911)) (node (lf 103915460059277) (lf 16107233392) (lf 103915460059277) (lf 103915460059277)) (node (lf 4765294659) (lf 1022407284762116108) (lf 4765294659) (lf 4765294659)) (node (lf 1908841) (lf 8117243010447808053262) (lf 1908841) (lf 1908841))) (node (node (lf 14698111123) (lf 3342685) (lf 8117450199120411656248) (lf 14698111123)) (node (lf 12282405043) (lf 8043591158634331406380) (lf 12282405043) (lf 12282405043)) (node (lf 51132458639373) (lf 1022408385213284378) (lf 51132458639373) (lf 51132458639373)) (node (lf 7584211023) (lf 6125039689778361270292) (lf 7584211023) (lf 7584211023))) (node (node (lf 88521357582479) (lf 1144001175697211422) (lf 88521357582479) (lf 88521357582479)) (node (lf 9076653869361651925158) (lf 864793388808405050) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 132505178595473) (lf 1044959919931719728) (lf 132505178595473) (lf 132505178595473)) (node (lf 7852433461) (lf 7674638250666331865110) (lf 7852433461) (lf 7852433461))))) (node (node (node (node (lf 1204357) (lf 16443580601) (lf 7674728322658879438870) (lf 1204357)) (node (lf 35736342749209) (lf 98964972666932) (lf 35736342749209) (lf 35736342749209)) (node (lf 12953526455) (lf 8855464078357723643962) (lf 12953526455) (lf 12953526455)) (node (lf 12544200348022960848916) (lf 936852083230507068) (lf 12544200348022960848916) (lf 12544200348022960848916))) (node (node (lf 11476885643) (lf 3162395) (lf 8560036935707285307424) (lf 11476885643)) (node (lf 3288670245) (lf 119855693643860) (lf 3288670245) (lf 3288670245)) (node (lf 140200551866551) (lf 139651802185806) (lf 140200551866551) (lf 140200551866551)) (node (lf 14966988961) (lf 8560009903114404757516) (lf 14966988961) (lf 14966988961))) (node (node (lf 12013756563) (lf 3490115) (lf 6789194543922755797030) (lf 12013756563)) (node (lf 11879637135) (lf 100066161770526) (lf 11879637135) (lf 11879637135)) (node (lf 125357547602052) (lf 1022418280012775438) (lf 125357547602052) (lf 125357547602052)) (node (lf 1080992019110461608) (lf 8117288046444081840142) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 14832328845) (lf 3359083) (lf 7674737351848366751806) (lf 14832328845)) (node (lf 101716973740197) (lf 100067638165556) (lf 101716973740197) (lf 101716973740197)) (node (lf 1695823) (lf 1022420480244023328) (lf 1695823) (lf 1695823)) (node (lf 7584161841) (lf 7674674278363839266836) (lf 7584161841) (lf 7584161841)))) (node (node (node (lf 172037) (lf 140203773386943) (lf 7010483408616565243930) (lf 172037)) (node (lf 87650737709102135901454371) (lf 918836587491065914) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 94905178124557991190806554) (lf 12885590080) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 104576584825608357357961242) (lf 1022431477776384068) (lf 104576584825608357357961242) (lf 104576584825608357357961242))) (node (node (lf 1171471) (lf 3227941) (lf 8560118000500578123808) (lf 1171471)) (node (lf 8560118009301034123428) (lf 704517) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 4362592313) (lf 1144039658134208598) (lf 4362592313) (lf 4362592313)) (node (lf 59930430971941) (lf 8117414146134136815628) (lf 59930430971941) (lf 59930430971941))) (node (node (lf 84022336846697872777953286) (lf 3490125) (lf 8191183127821809025072) (lf 84022336846697872777953286)) (node (lf 62126769446957) (lf 112160789856286) (lf 62126769446957) (lf 62126769446957)) (node (lf 126457663250566) (lf 846758100450377748) (lf 126457663250566) (lf 126457663250566)) (node (lf 1941675) (lf 8191183109130111352846) (lf 1941675) (lf 1941675))) (node (node (lf 990895282450497676) (lf 3506547) (lf 8191345269503022563398) (lf 990895282450497676)) (node (lf 9002857885867424645268) (lf 119858847760436) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 122609439695047) (lf 1022424878559035428) (lf 122609439695047) (lf 122609439695047)) (node (lf 974965) (lf 7010456384819777716246) (lf 974965) (lf 974965)))) (node (node (node (lf 57349) (lf 3514795) (lf 7010609509406131847194) (lf 57349)) (node (lf 125905424130211) (lf 1144019867394883648) (lf 125905424130211) (lf 125905424130211)) (node (lf 106115557187757) (lf 139650862661696) (lf 106115557187757) (lf 106115557187757)) (node (lf 1567303803656110156) (lf 1044959923018727518) (lf 1567303803656110156) (lf 1567303803656110156))) (node (node (lf 1140973581) (lf 3244337) (lf 8191237162221244547104) (lf 1140973581)) (node (lf 33538393350157) (lf 1080989263955099748) (lf 33538393350157) (lf 33538393350157)) (node (lf 106115691421873) (lf 9372026978707803340900) (lf 106115691421873) (lf 106115691421873)) (node (lf 1892455) (lf 7010429358823966933006) (lf 1892455) (lf 1892455))) (node (node (lf 50031738740763) (lf 3408215) (lf 8560280138883256778800) (lf 50031738740763)) (node (lf 132503030833321) (lf 8855419026968287068190) (lf 132503030833321) (lf 132503030833321)) (node (lf 13893198019) (lf 855766399216762902) (lf 13893198019) (lf 13893198019)) (node (lf 7315693613) (lf 8191345238716696985614) (lf 7315693613) (lf 7315693613))) (node (node (lf 34636696870927) (lf 3309953) (lf 34636696870927) (lf 34636696870927)) (node (lf 101717107957911) (lf 12214501430) (lf 101717107957911) (lf 101717107957911)) (node (lf 62127843434569) (lf 1022439172344627238) (lf 62127843434569) (lf 62127843434569)) (node (lf 2023635) (lf 8560009908611962896406) (lf 2023635) (lf 2023635)))) (node (node (node (lf 1384583) (lf 3244303) (lf 8560280126788628873242) (lf 1384583)) (node (lf 88859811120682653817520134) (lf 113258623828046) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 34638576148511) (lf 131955086458956) (lf 34638576148511) (lf 34638576148511)) (node (lf 69825364353055) (lf 7674521151578461880332) (lf 69825364353055) (lf 69825364353055))) (node (node (lf 14026940557) (lf 3227961) (lf 8117396144929766834212) (lf 14026940557)) (node (lf 103915728511117) (lf 17046683653) (lf 103915728511117) (lf 103915728511117)) (node (lf 14161584323) (lf 1022420478901846028) (lf 14161584323) (lf 14161584323)) (node (lf 62129454243913) (lf 6493947546356924235790) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 102815008776339) (lf 3375461) (lf 8560280143281303289912) (lf 102815008776339)) (node (lf 12550856883) (lf 102266124582956) (lf 12550856883) (lf 12550856883)) (node (lf 100344827939109294114947084) (lf 1022420479841370138) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16175194343) (lf 7231844334202947633172) (lf 16175194343) (lf 16175194343))) (node (node (lf 105014032031895) (lf 864785695515344940) (lf 105014032031895) (lf 105014032031895)) (node (lf 9076653868811560468630) (lf 9371810782835944980538) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 16174948497) (lf 1022424879901212728) (lf 16174948497) (lf 16174948497)) (node (lf 2023543) (lf 6936804516513626652694) (lf 2023543) (lf 2023543)))))) (node (node (node (node (node (lf 286725) (lf 7986798647) (lf 8560117995003019984918) (lf 286725)) (node (lf 105014031999119) (lf 1026915279751708679) (lf 105014031999119) (lf 105014031999119)) (node (lf 35737953558553) (lf 102260353433658) (lf 35737953558553) (lf 35737953558553)) (node (lf 6107619411) (lf 1130524465097834552) (lf 6107619411) (lf 6107619411))) (node (node (lf 1138699) (lf 3195157) (lf 7010501426313609642016) (lf 1138699)) (node (lf 15503532199) (lf 1026933973664432206) (lf 15503532199) (lf 15503532199)) (node (lf 106115691405495) (lf 1026933971449725006) (lf 106115691405495) (lf 106115691405495)) (node (lf 17114587343) (lf 7010456379322219577356) (lf 17114587343) (lf 17114587343))) (node (node (lf 1204243) (lf 3391803) (lf 7231979450987862016036) (lf 1204243)) (node (lf 130303739076749) (lf 774706003098042398) (lf 130303739076749) (lf 130303739076749)) (node (lf 1613893) (lf 1022438071088152588) (lf 1613893) (lf 1613893)) (node (lf 13282128667113555558440) (lf 7674539167076483022862) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 120409073868947) (lf 3539301) (lf 8117450201319434911804) (lf 120409073868947)) (node (lf 6863008549520194945170) (lf 113261241024556) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 114912724033677) (lf 1022438072027676698) (lf 114912724033677) (lf 114912724033677)) (node (lf 16040911055) (lf 8560009907512451268628) (lf 16040911055) (lf 16040911055)))) (node (node (node (lf 1335431) (lf 1040507) (lf 8191246163922941165590) (lf 1335431)) (node (lf 1297071879269629968) (lf 12080685108) (lf 1297071879269629968) (lf 1297071879269629968)) (node (lf 12953526441) (lf 139650460008506) (lf 12953526441) (lf 12953526441)) (node (lf 65427317907527) (lf 1022439173821022268) (lf 65427317907527) (lf 65427317907527))) (node (node (lf 9887797105876965343236) (lf 3490079) (lf 7674638256163890004000) (lf 9887797105876965343236)) (node (lf 7046897705) (lf 1089620) (lf 7046897705) (lf 7046897705)) (node (lf 17114325175) (lf 1035953265466703956) (lf 17114325175) (lf 17114325175)) (node (lf 122060556337312) (lf 7010555458514021908492) (lf 122060556337312) (lf 122060556337312))) (node (node (lf 46732801155093) (lf 3293509) (lf 7674701309857208188966) (lf 46732801155093)) (node (lf 12819193999) (lf 102265185058846) (lf 12819193999) (lf 12819193999)) (node (lf 56630687899719) (lf 1022431474152505358) (lf 56630687899719) (lf 56630687899719)) (node (lf 909387) (lf 8560027918612425900046) (lf 909387) (lf 909387))) (node (node (lf 12684894349) (lf 3539307) (lf 8560289153779092930622) (lf 12684894349)) (node (lf 103916265447573) (lf 8412580087702768582708) (lf 103916265447573) (lf 103916265447573)) (node (lf 52232104501263) (lf 1022438072430329888) (lf 52232104501263) (lf 52232104501263)) (node (lf 132507191877809) (lf 8117414150532183326740) (lf 132507191877809) (lf 132507191877809)))) (node (node (node (lf 1351813) (lf 9408965512754617893054) (lf 8191075029336124031002) (lf 1351813)) (node (lf 8338730055520019054755) (lf 12483338298) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 9224227824150620029082) (lf 1144019866924793920) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 121510733439131) (lf 1022438074980466758) (lf 121510733439131) (lf 121510733439131))) (node (node (lf 9961593089371192508422) (lf 3211559) (lf 8191201133424225517600) (lf 9961593089371192508422)) (node (lf 12550774955) (lf 1026940570734198874) (lf 12550774955) (lf 12550774955)) (node (lf 35738222010401) (lf 17046683734) (lf 35738222010401) (lf 35738222010401)) (node (lf 107598382910851810972958756) (lf 8560172032700990390284) (lf 107598382910851810972958756) (lf 107598382910851810972958756))) (node (node (lf 86871553228934) (lf 3490127) (lf 8191201142220318539824) (lf 86871553228934)) (node (lf 91882494649641645356941328) (lf 113260301500446) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (node (lf 7047028805) (lf 1022438071625023508) (lf 7047028805) (lf 7047028805)) (node (lf 1859787) (lf 8560136005003482988558) (lf 1859787) (lf 1859787))) (node (node (lf 34636831121435) (lf 3219847) (lf 8560289170271767347292) (lf 34636831121435)) (node (lf 65425170178103) (lf 131953475846196) (lf 65425170178103) (lf 65425170178103)) (node (lf 131405532684431) (lf 1044959919126413348) (lf 131405532684431) (lf 131405532684431)) (node (lf 974899) (lf 8191048005539336503318) (lf 974899) (lf 974899)))) (node (node (node (lf 204805) (lf 3260681) (lf 7674701303260138422298) (lf 204805)) (node (lf 125905692598437) (lf 112159112216652) (lf 125905692598437) (lf 125905692598437)) (node (lf 12953559221) (lf 112155958083660) (lf 12953559221) (lf 12953559221)) (node (lf 1810637) (lf 7674485122781442850828) (lf 1810637) (lf 1810637))) (node (node (lf 3288473613) (lf 3391797) (lf 8560181050895361425440) (lf 3288473613)) (node (lf 90673421238057828838834188) (lf 1144039658738401380) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 106115288670369) (lf 139654083887216) (lf 106115288670369) (lf 106115288670369)) (node (lf 108203214782563847118798886) (lf 6493929531958414721038) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 10404369013426501148690) (lf 3359067) (lf 8117414170323392626744) (lf 10404369013426501148690)) (node (lf 132504104607889) (lf 9371972897029367824414) (lf 132504104607889) (lf 132504104607889)) (node (lf 8043708269824413548682) (lf 1022438071759241238) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 15906676941) (lf 6789077440436839301140) (lf 15906676941) (lf 15906676941))) (node (node (lf 52231030431767) (lf 927828393717252126) (lf 52231030431767) (lf 52231030431767)) (node (lf 105015642841255) (lf 8486529194683838267446) (lf 105015642841255) (lf 105015642841255)) (node (lf 12396716465226540187664) (lf 1022421580829409328) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 1859795) (lf 6789149499130388987926) (lf 1859795) (lf 1859795))))) (node (node (node (node (lf 548871) (lf 2023607) (lf 8191201127926667378710) (lf 548871)) (node (lf 7010483411371519295630) (lf 11543085063) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 11511025036863824265240) (lf 12482936890) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 51132995625029) (lf 855787289937690684) (lf 51132995625029) (lf 51132995625029))) (node (node (lf 2885902347) (lf 3326229) (lf 8191093047033168429088) (lf 2885902347)) (node (lf 15503646887) (lf 13825064965) (lf 15503646887) (lf 15503646887)) (node (lf 12953575607) (lf 8855419053356566134862) (lf 12953575607) (lf 12953575607)) (node (lf 122610245034143) (lf 6493974566855176880140) (lf 122610245034143) (lf 122610245034143))) (node (node (lf 10134659219) (lf 3522875) (lf 7674728330355460833316) (lf 10134659219)) (node (lf 8707655931444491223180) (lf 6715425577628246376478) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 97926090784102505085681668) (lf 1022399588314824718) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15638257893) (lf 6493974567954688507918) (lf 15638257893) (lf 15638257893))) (node (node (lf 10805797005) (lf 3457383) (lf 8117504244514963456060) (lf 10805797005)) (node (lf 31339638464533) (lf 1144008871808516140) (lf 31339638464533) (lf 31339638464533)) (node (lf 130305886822541) (lf 1022407286104293408) (lf 130305886822541) (lf 130305886822541)) (node (lf 1958095) (lf 8117306064141126238228) (lf 1958095) (lf 1958095)))) (node (node (node (lf 1597579) (lf 2056411) (lf 8560226081394077073430) (lf 1597579)) (node (lf 12953329823) (lf 918834388602028086) (lf 12953329823) (lf 12953329823)) (node (lf 33539064487979) (lf 9371864829330008408128) (lf 33539064487979) (lf 33539064487979)) (node (lf 12618104422856248573974) (lf 1022424880303865918) (lf 12618104422856248573974) (lf 12618104422856248573974))) (node (node (lf 11610988683) (lf 3244321) (lf 6936804522011184791584) (lf 11610988683)) (node (lf 15637749927) (lf 119855827861590) (lf 15637749927) (lf 15637749927)) (node (lf 1581121) (lf 17046683732) (lf 1581121) (lf 1581121)) (node (lf 811075) (lf 8191147079233580695564) (lf 811075) (lf 811075))) (node (node (lf 12147925139) (lf 3227975) (lf 8191345251910836518950) (lf 12147925139)) (node (lf 855780697633505422) (lf 864777995645616158) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 98531217785703672605851654) (lf 1044959917650018318) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1007659) (lf 7010555459613533536270) (lf 1007659) (lf 1007659))) (node (node (lf 14832279693) (lf 3441009) (lf 8117504248913009967172) (lf 14832279693)) (node (lf 134702591025301) (lf 9371864822732938641460) (lf 134702591025301) (lf 134702591025301)) (node (lf 122609573945547) (lf 1044959918857977888) (lf 122609573945547) (lf 122609573945547)) (node (lf 132506789224625) (lf 8117504222524730900500) (lf 132506789224625) (lf 132506789224625)))) (node (node (node (lf 188423) (lf 3162371) (lf 7231916395095520575514) (lf 188423)) (node (lf 55528357437477) (lf 105562042433600) (lf 55528357437477) (lf 55528357437477)) (node (lf 1548349) (lf 8486529200181396406336) (lf 1548349) (lf 1548349)) (node (lf 9224371956933029675210) (lf 1022438075651555408) (lf 9224371956933029675210) (lf 9224371956933029675210))) (node (node (lf 113810124972175) (lf 3326247) (lf 7674701306558673305632) (lf 113810124972175)) (node (lf 1400971) (lf 14630469637) (lf 1400971) (lf 1400971)) (node (lf 4362575905) (lf 131956025983066) (lf 4362575905) (lf 4362575905)) (node (lf 134705812644005) (lf 8560226075896518934540) (lf 134705812644005) (lf 134705812644005))) (node (node (lf 1677910037) (lf 3342673) (lf 7674728336952530599984) (lf 1677910037)) (node (lf 16174686381) (lf 10603888670) (lf 16174686381) (lf 16174686381)) (node (lf 6107537483) (lf 1022405086409916438) (lf 6107537483) (lf 6107537483)) (node (lf 1663147) (lf 7674728318260832927758) (lf 1663147) (lf 1663147))) (node (node (lf 52229017165847) (lf 3408255) (lf 52229017165847) (lf 52229017165847)) (node (lf 30239992635415) (lf 9371783759039157452854) (lf 30239992635415) (lf 30239992635415)) (node (lf 8781587041621250719886) (lf 1022420480646676518) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 2023669) (lf 6936696430122569564182) (lf 2023669) (lf 2023669)))) (node (node (node (lf 598033) (lf 3195149) (lf 8117450182627737239578) (lf 598033)) (node (lf 8412490009117514285188) (lf 1035940073541779532) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1564735) (lf 1035940071327055948) (lf 1564735) (lf 1564735)) (node (lf 52232909938719) (lf 6051198665889813790732) (lf 52232909938719) (lf 52232909938719))) (node (node (lf 5436219409) (lf 3359031) (lf 8191345248612301635616) (lf 5436219409)) (node (lf 97318390292621) (lf 1144040758115811430) (lf 97318390292621) (lf 97318390292621)) (node (lf 869299194036617376) (lf 1022399588180606988) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 9076870068535266394278) (lf 7231799294908138962958) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 12550660251) (lf 3490139) (lf 8117423177522647384120) (lf 12550660251)) (node (lf 3959857203) (lf 139648580960286) (lf 3959857203) (lf 3959857203)) (node (lf 44535388872717) (lf 1022405086678351898) (lf 44535388872717) (lf 44535388872717)) (node (lf 1957999) (lf 5903651739295679725588) (lf 1957999) (lf 1957999))) (node (node (lf 86441664369572064459407374) (lf 10603446277) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 135802505322647) (lf 9372026953419035902006) (lf 135802505322647) (lf 135802505322647)) (node (lf 114912858316945) (lf 1130517867491098672) (lf 114912858316945) (lf 114912858316945)) (node (lf 2007157) (lf 6789194535126662774806) (lf 2007157) (lf 2007157))))) (node (node (node (node (lf 286739) (lf 2023657) (lf 8191210135125922136086) (lf 286739)) (node (lf 8191210140627843072142) (lf 918833288956182580) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 101717107974313) (lf 8855419042361449857082) (lf 101717107974313) (lf 101717107974313)) (node (lf 51132995510293) (lf 891816086956720188) (lf 51132995510293) (lf 51132995510293))) (node (node (lf 13624254603) (lf 3277079) (lf 7231871362397781671968) (lf 13624254603)) (node (lf 3288670247) (lf 1144027564110495822) (lf 3288670247) (lf 3288670247)) (node (lf 17114341567) (lf 125358150811726) (lf 17114341567) (lf 17114341567)) (node (lf 14967087265) (lf 7674566187574735667212) (lf 14967087265) (lf 14967087265))) (node (node (lf 10403111059) (lf 3375425) (lf 8560226089090658467876) (lf 10403111059)) (node (lf 12819243179) (lf 7084369466302363254814) (lf 12819243179) (lf 12819243179)) (node (lf 125907840311491) (lf 1022407284896333838) (lf 125907840311491) (lf 125907840311491)) (node (lf 16175145189) (lf 7231844330904412749838) (lf 16175145189) (lf 16175145189))) (node (node (lf 12684845205) (lf 3228009) (lf 8117450202418946539582) (lf 12684845205)) (node (lf 93091568007182266614972436) (lf 126455380754476) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 8707854109071898132620) (lf 1022418281220735008) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7584194641) (lf 8117360107336654782484) (lf 7584194641) (lf 7584194641)))) (node (node (node (lf 7158066364012550996100) (lf 8523604031) (lf 6493974574551758274586) (lf 7158066364012550996100)) (node (lf 1581217) (lf 12214255621) (lf 1581217) (lf 1581217)) (node (lf 94905178124558541550665754) (lf 113262583201856) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 51133398212635) (lf 1130525565012131902) (lf 51133398212635) (lf 51133398212635))) (node (node (lf 112711552868493) (lf 3424547) (lf 7674674284960909033504) (lf 112711552868493)) (node (lf 12416589993) (lf 126452897726550) (lf 12416589993) (lf 12416589993)) (node (lf 4362592317) (lf 1144034160575987798) (lf 4362592317) (lf 4362592317)) (node (lf 1859779) (lf 8117396131735627300876) (lf 1859779) (lf 1859779))) (node (node (lf 47832447000599) (lf 3375437) (lf 7231952435987167510576) (lf 47832447000599)) (node (lf 1071961176731336846) (lf 9371810767442782191646) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 113263053914246) (lf 1022408384810631188) (lf 113263053914246) (lf 113263053914246)) (node (lf 1941731) (lf 8560081961807954444302) (lf 1941731) (lf 1941731))) (node (node (lf 990879889287708812) (lf 3391859) (lf 8560280149878373056580) (lf 990879889287708812)) (node (lf 9002857885867424759956) (lf 12080283700) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 131406606508239) (lf 846766896543399972) (lf 131406606508239) (lf 131406606508239)) (node (lf 1085498367919390896) (lf 6493947550754970746902) (lf 1085498367919390896) (lf 1085498367919390896)))) (node (node (node (lf 1237127) (lf 3293443) (lf 8560081968405024210970) (lf 1237127)) (node (lf 88255274414891845003001860) (lf 12885991488) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 35738221977645) (lf 126456722931776) (lf 35738221977645) (lf 35738221977645)) (node (lf 9224371956382669815962) (lf 999920070199853148) (lf 9224371956382669815962) (lf 9224371956382669815962))) (node (node (lf 13892837519) (lf 3506477) (lf 7305793446681575456800) (lf 13892837519)) (node (lf 24741897609229) (lf 1144034161180262490) (lf 24741897609229) (lf 24741897609229)) (node (lf 4362477601) (lf 126459138850916) (lf 4362477601) (lf 4362477601)) (node (lf 8707908163813707907236) (lf 5903624714399380570126) (lf 8707908163813707907236) (lf 8707908163813707907236))) (node (node (lf 3825410069) (lf 3473749) (lf 8191291214212866113584) (lf 3825410069)) (node (lf 16174817457) (lf 10603905054) (lf 16174817457) (lf 16174817457)) (node (lf 13758980291) (lf 1022418280549646358) (lf 13758980291) (lf 13758980291)) (node (lf 7584194637) (lf 8191246159524894654478) (lf 7584194637) (lf 7584194637))) (node (node (lf 17044242358287) (lf 3539327) (lf 17044242358287) (lf 17044242358287)) (node (lf 93696104730989123407855638) (lf 112162400469046) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1712209) (lf 1022425978204897318) (lf 1712209) (lf 1712209)) (node (lf 2007219) (lf 7674566193072293806102) (lf 2007219) (lf 2007219)))) (node (node (node (lf 79791760605869320014184452) (lf 3326221) (lf 8191291202118238208026) (lf 79791760605869320014184452)) (node (lf 1368103) (lf 13691314252) (lf 1368103) (lf 1368103)) (node (lf 35738356211743) (lf 125358016593996) (lf 35738356211743) (lf 35738356211743)) (node (lf 69825364418639) (lf 5903633720499123699724) (lf 69825364418639) (lf 69825364418639))) (node (node (lf 14026940559) (lf 3506487) (lf 8117360116132747804708) (lf 14026940559)) (node (lf 103915728511141) (lf 1144046255673950320) (lf 103915728511141) (lf 103915728511141)) (node (lf 97322144410151951708749891) (lf 1022408384273760268) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 62129454243941) (lf 8191029986742780477454) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 12550627467) (lf 3318163) (lf 8117504242315940200504) (lf 12550627467)) (node (lf 12550840499) (lf 98967589650476) (lf 12550840499) (lf 12550840499)) (node (lf 59929625468941) (lf 1022413882771505178) (lf 59929625468941) (lf 59929625468941)) (node (lf 8523735143) (lf 6493974571253223391252) (lf 8523735143) (lf 8523735143))) (node (node (lf 105014166282391) (lf 1144001175831429150) (lf 105014166282391) (lf 105014166282391)) (node (lf 9076653869361651925142) (lf 8043645209526441345082) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 16174948557) (lf 846777891659677752) (lf 16174948557) (lf 16174948557)) (node (lf 2007269) (lf 8117360108436166410262) (lf 2007269) (lf 2007269))))) (node (node (node (node (lf 1335429) (lf 2007225) (lf 8117450180428713984022) (lf 1335429)) (node (lf 35736342749201) (lf 98964972683316) (lf 35736342749201) (lf 35736342749201)) (node (lf 12416639145) (lf 125356808634426) (lf 12416639145) (lf 12416639145)) (node (lf 12544308434414017740820) (lf 1022431477239513148) (lf 12544308434414017740820) (lf 12544308434414017740820))) (node (node (lf 13624369291) (lf 3244315) (lf 6789194540624220913696) (lf 13624369291)) (node (lf 3825541157) (lf 125353386082388) (lf 3825541157) (lf 3825541157)) (node (lf 12819325087) (lf 119852807929940) (lf 12819325087) (lf 12819325087)) (node (lf 1810641) (lf 6936714439023520940044) (lf 1810641) (lf 1810641))) (node (node (lf 14161240211) (lf 3178821) (lf 7674638259462424887334) (lf 14161240211)) (node (lf 12819243151) (lf 9371765731446508404766) (lf 12819243151) (lf 12819243151)) (node (lf 1026932878448541828) (lf 846754801915494414) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 893003) (lf 8191075022739054264334) (lf 893003) (lf 893003))) (node (node (lf 14832607387) (lf 3391851) (lf 8191246185913173721150) (lf 14832607387)) (node (lf 101716973740181) (lf 837768492375031860) (lf 101716973740181) (lf 101716973740181)) (node (lf 52232238784583) (lf 1022421579755667488) (lf 52232238784583) (lf 52232238784583)) (node (lf 62129454063665) (lf 8117396136133673811988) (lf 62129454063665) (lf 62129454063665)))) (node (node (node (lf 303109) (lf 1148555360443678942) (lf 7231844337501482516506) (lf 303109)) (node (lf 11208532131) (lf 102263507550266) (lf 11208532131) (lf 11208532131)) (node (lf 105016045559963) (lf 1144019866924777536) (lf 105016045559963) (lf 105016045559963)) (node (lf 104576584825608357357895706) (lf 1022438074846249028) (lf 104576584825608357357895706) (lf 104576584825608357357895706))) (node (node (lf 43432789811215) (lf 3260709) (lf 7010609512704666730528) (lf 43432789811215)) (node (lf 1400875) (lf 1089622) (lf 1400875) (lf 1400875)) (node (lf 35738356162593) (lf 1080990361923141718) (lf 35738356162593) (lf 35738356162593)) (node (lf 57731139018789) (lf 8117423153333391573004) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 84023517438318590189256710) (lf 3359055) (lf 8560118009296671146032) (lf 84023517438318590189256710)) (node (lf 11215908654132547092496) (lf 927828390294700062) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 4899528773) (lf 1022420479438716948) (lf 4899528773) (lf 4899528773)) (node (lf 1958115) (lf 7010609502809062080526) (lf 1958115) (lf 1958115))) (node (node (lf 990895282853150860) (lf 3539315) (lf 8560280150977884684358) (lf 990895282853150860)) (node (lf 1499191) (lf 8855464075059188760628) (lf 1499191) (lf 1499191)) (node (lf 113813078204559) (lf 1022425978070679588) (lf 113813078204559) (lf 113813078204559)) (node (lf 958563) (lf 7231817313704694988822) (lf 958563) (lf 958563)))) (node (node (node (lf 139271) (lf 3383707) (lf 7674692296060883664922) (lf 139271)) (node (lf 99517413499043) (lf 1144019867529101376) (lf 99517413499043) (lf 99517413499043)) (node (lf 12953559227) (lf 927853679062138956) (lf 12953559227) (lf 12953559227)) (node (lf 191321265094732) (lf 5534662810227242549260) (lf 191321265094732) (lf 191321265094732))) (node (node (lf 2214731791) (lf 3260721) (lf 8560172043696106668064) (lf 2214731791)) (node (lf 33538124849165) (lf 15301640197) (lf 33538124849165) (lf 33538124849165)) (node (lf 106115691389105) (lf 139653278580836) (lf 106115691389105) (lf 106115691389105)) (node (lf 65427989127239) (lf 7674512145478718750734) (lf 65427989127239) (lf 65427989127239))) (node (node (lf 50031738707987) (lf 3424599) (lf 8560289146082511536176) (lf 50031738707987)) (node (lf 106114751766673) (lf 119857371365406) (lf 106114751766673) (lf 106114751766673)) (node (lf 14698537163) (lf 1022421579084578838) (lf 14698537163) (lf 14698537163)) (node (lf 7315497005) (lf 8560289127390813863950) (lf 7315497005) (lf 7315497005))) (node (node (lf 52228882915343) (lf 3342721) (lf 52228882915343) (lf 52228882915343)) (node (lf 105015777091751) (lf 981884780365398070) (lf 105015777091751) (lf 105015777091751)) (node (lf 62127843434513) (lf 1044959919260631078) (lf 62127843434513) (lf 62127843434513)) (node (lf 2023603) (lf 6125057705276382412822) (lf 2023603) (lf 2023603)))) (node (node (node (lf 1187973) (lf 3260687) (lf 8560289133987883630618) (lf 1187973)) (node (lf 10847144912192706764806) (lf 113258623844430) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 69823216705591) (lf 9372026965513663807564) (lf 69823216705591) (lf 69823216705591)) (node (lf 12913148743045081579550) (lf 8117243009348296425484) (lf 12913148743045081579550) (lf 12913148743045081579550))) (node (node (lf 11879587985) (lf 3277113) (lf 7010609514903689986084) (lf 11879587985)) (node (lf 130304812916909) (lf 17046741118) (lf 130304812916909) (lf 130304812916909)) (node (lf 13624729795) (lf 1022421578413490188) (lf 13624729795) (lf 13624729795)) (node (lf 62129454243881) (lf 6789095451536813932558) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 120407194820755) (lf 3391845) (lf 7231979464182001549372) (lf 120407194820755)) (node (lf 12282388643) (lf 7527136367765052981292) (lf 12282388643) (lf 12282388643)) (node (lf 100344827939107644646129676) (lf 1130507970409906202) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 17114734831) (lf 7305631310497920057364) (lf 17114734831) (lf 17114734831))) (node (node (lf 122606218076311) (lf 918828890909671468) (lf 122606218076311) (lf 122606218076311)) (node (lf 1515577) (lf 112162668904506) (lf 1515577) (lf 1515577)) (node (lf 1080978823360118928) (lf 1022425979412856888) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 8523800679) (lf 7010591492808599076886) (lf 8523800679) (lf 8523800679)))))) (node (node (node (node (node (lf 90119) (lf 7986667575) (lf 7010609507207108591638) (lf 90119)) (node (lf 122606218043535) (lf 1080958476085460999) (lf 122606218043535) (lf 122606218043535)) (node (lf 35737953542169) (lf 981886979388637242) (lf 35737953542169) (lf 35737953542169)) (node (lf 14698569923) (lf 1022439173552586808) (lf 14698569923) (lf 14698569923))) (node (node (lf 1006739467) (lf 3227925) (lf 7231862355198526914592) (lf 1006739467)) (node (lf 127005875314855) (lf 1035941172919189582) (lf 127005875314855) (lf 127005875314855)) (node (lf 12953575611) (lf 1080977167783477326) (lf 12953575611) (lf 12953575611)) (node (lf 14966972575) (lf 8117261023746805940236) (lf 14966972575) (lf 14966972575))) (node (node (lf 1543675923) (lf 3440955) (lf 8117423166527531106340) (lf 1543675923)) (node (lf 130304812884109) (lf 8043555122140730982430) (lf 130304812884109) (lf 130304812884109)) (node (lf 55531042021443) (lf 1022439170599796748) (lf 55531042021443) (lf 55531042021443)) (node (lf 13282160193960348811304) (lf 8117261024846317568014) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 120409073868939) (lf 3359079) (lf 8191237177614407335996) (lf 120409073868939)) (node (lf 1482805) (lf 11543412780) (lf 1482805) (lf 1482805)) (node (lf 121510062301325) (lf 1022439171539320858) (lf 121510062301325) (lf 121510062301325)) (node (lf 1958119) (lf 6936714443421567451156) (lf 1958119) (lf 1958119)))) (node (node (node (lf 1597575) (lf 1007707) (lf 8560181045397803286550) (lf 1597575)) (node (lf 10625612834976808763408) (lf 12080701492) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 864792845495992488) (lf 8486421113790339317824) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 52232641372183) (lf 1044938474623098940) (lf 52232641372183) (lf 52232641372183))) (node (node (lf 81000834017446539126980612) (lf 3522847) (lf 8117360113933724549152) (lf 81000834017446539126980612)) (node (lf 11342766245) (lf 1106004) (lf 11342766245) (lf 11342766245)) (node (lf 140200551833759) (lf 15301640276) (lf 140200551833759) (lf 140200551833759)) (node (lf 1859683) (lf 7231916387398939181068) (lf 1859683) (lf 1859683))) (node (node (lf 10182836929063844724740) (lf 3342661) (lf 8191210143922015158310) (lf 10182836929063844724740)) (node (lf 12819161231) (lf 9371783745845017919518) (lf 12819161231) (lf 12819161231)) (node (lf 47834057990211) (lf 1022438071222370318) (lf 47834057990211) (lf 47834057990211)) (node (lf 909355) (lf 7305658328797149446158) (lf 909355) (lf 909355))) (node (node (lf 14832377997) (lf 3285391) (lf 7674737355146901635140) (lf 14832377997)) (node (lf 134702859493557) (lf 105565196386356) (lf 134702859493557) (lf 134702859493557)) (node (lf 100949364644900102929465414) (lf 1130524463487221792) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 132507057856721) (lf 8191201126827155750932) (lf 132507057856721) (lf 132507057856721)))) (node (node (node (lf 1613957) (lf 8523751489) (lf 8560009910810986151962) (lf 1613957)) (node (lf 1351717) (lf 12483354682) (lf 1351717) (lf 1351717)) (node (lf 9224227824150619963546) (lf 8412697187890150195264) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 122610245066907) (lf 1022439174492110918) (lf 122610245066907) (lf 122610245066907))) (node (node (lf 9961593097067841052678) (lf 3227943) (lf 8560136014899087638560) (lf 9961593097067841052678)) (node (lf 11611234443) (lf 1035947769988956250) (lf 11611234443) (lf 11611234443)) (node (lf 4362575929) (lf 8486529214475047567450) (lf 4362575929) (lf 4362575929)) (node (lf 107598678076771388835266596) (lf 8117459182130410602508) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 100065692762246) (lf 3211601) (lf 8560136023695180660784) (lf 100065692762246)) (node (lf 11879686313) (lf 9371873817837565493278) (lf 11879686313) (lf 11879686313)) (node (lf 7047094345) (lf 1022439171136667668) (lf 7047094345) (lf 7047094345)) (node (lf 1859755) (lf 7674701296663068655630) (lf 1859755) (lf 1859755))) (node (node (lf 52229017165851) (lf 3416479) (lf 52229017165851) (lf 52229017165851)) (node (lf 31339772698647) (lf 139650057355316) (lf 31339772698647) (lf 31339772698647)) (node (lf 131406606491791) (lf 1022413883576811558) (lf 131406606491791) (lf 131406606491791)) (node (lf 811059) (lf 8559982887014198624278) (lf 811059) (lf 811059)))) (node (node (node (lf 335877) (lf 3293449) (lf 8117423161029972967450) (lf 335877)) (node (lf 125906229469349) (lf 112159246434380) (lf 125906229469349) (lf 125906229469349)) (node (lf 12953559213) (lf 981896874993287244) (lf 12953559213) (lf 12953559213)) (node (lf 1826911) (lf 8117206980551277395980) (lf 1826911) (lf 1826911))) (node (node (lf 5435957261) (lf 3424565) (lf 8117504229121800667168) (lf 5435957261)) (node (lf 90673421238059478307602444) (lf 15435874309) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 7121298999747529801888) (lf 138001326563388) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 108203214782563297027211302) (lf 6789077437138304417806) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 10404369013426501148682) (lf 3391835) (lf 8191201146618365050936) (lf 10404369013426501148682)) (node (lf 8855301943827363070096) (lf 126454441230366) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 1679437) (lf 1022439171270885398) (lf 1679437) (lf 1679437)) (node (lf 15906676909) (lf 7010438369321756573716) (lf 15906676909) (lf 15906676909))) (node (node (lf 52231030431759) (lf 86870478995486) (lf 52231030431759) (lf 52231030431759)) (node (lf 100617327796375) (lf 125356540198966) (lf 100617327796375) (lf 100617327796375)) (node (lf 12396716465226405969936) (lf 1022424879364341808) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 1859763) (lf 7305658333195195957270) (lf 1859763) (lf 1859763))))) (node (node (node (node (lf 155659) (lf 17114783975) (lf 7231979443291280621590) (lf 155659)) (node (lf 8191075032088930599054) (lf 11543830572) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 11511056563710617518104) (lf 981886979388653626) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 51132995624981) (lf 1022421581634715708) (lf 51132995624981) (lf 51132995624981))) (node (node (lf 9597722763) (lf 3162391) (lf 8560027928508030550048) (lf 9597722763)) (node (lf 8486322021408760414342) (lf 13825515598) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 106115691372703) (lf 119860592590926) (lf 106115691372703) (lf 106115691372703)) (node (lf 140202699514015) (lf 6789122472035066576908) (lf 140202699514015) (lf 140202699514015))) (node (node (lf 10403094675) (lf 3195197) (lf 8117450188125295378468) (lf 10403094675)) (node (lf 8707709976289488486540) (lf 98966650126366) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 97926681079912863791333380) (lf 1022401787338113038) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16175145191) (lf 6789122473134578204686) (lf 16175145191) (lf 16175145191))) (node (node (lf 12684894363) (lf 3506535) (lf 8560226102284798001212) (lf 12684894363)) (node (lf 33538661720085) (lf 119858310889516) (lf 33538661720085) (lf 33538661720085)) (node (lf 8707854109071898132676) (lf 1022408385615937568) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1974385) (lf 6789194534027151147028) (lf 1974385) (lf 1974385)))) (node (node (node (lf 1335443) (lf 2056379) (lf 8191345243114743496726) (lf 1335443)) (node (lf 1319071) (lf 1035927978913873974) (lf 1319071) (lf 1319071)) (node (lf 34638576050203) (lf 927847082126590016) (lf 34638576050203) (lf 34638576050203)) (node (lf 103367511432038389123694614) (lf 1022431477373730878) (lf 103367511432038389123694614) (lf 103367511432038389123694614))) (node (node (lf 13758472331) (lf 3277089) (lf 7010591498306157215776) (lf 13758472331)) (node (lf 11879653541) (lf 125353251864662) (lf 11879653541) (lf 11879653541)) (node (lf 35738356260921) (lf 1035947767908483158) (lf 35738356260921) (lf 35738356260921)) (node (lf 811043) (lf 8560081960708442816524) (lf 811043) (lf 811043))) (node (node (lf 98966046916740) (lf 3260743) (lf 8560280133385698639910) (lf 98966046916740)) (node (lf 1071961176731369638) (lf 8043645194133278556190) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 98531217821732469624815622) (lf 1022399588717477908) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 614443) (lf 7674638246268285353998) (lf 614443) (lf 614443))) (node (node (lf 14832607381) (lf 3457393) (lf 8191291225207982391364) (lf 14832607381)) (node (lf 103915996881045) (lf 113261777895476) (lf 103915996881045) (lf 103915996881045)) (node (lf 114912858300559) (lf 1022408385884373028) (lf 114912858300559) (lf 114912858300559)) (node (lf 1085498367919587536) (lf 8560226080294565445652) (lf 1085498367919587536) (lf 1085498367919587536)))) (node (node (node (lf 319495) (lf 3195139) (lf 7674638252865355120666) (lf 319495)) (node (lf 55528894341157) (lf 105562176651328) (lf 55528894341157) (lf 55528894341157)) (node (lf 35738222026805) (lf 8855464081656258527296) (lf 35738222026805) (lf 35738222026805)) (node (lf 9224371956933029675162) (lf 1022439175163199568) (lf 9224371956933029675162) (lf 9224371956933029675162))) (node (node (lf 13892722831) (lf 3375405) (lf 8117423164328507850784) (lf 13892722831)) (node (lf 12550758563) (lf 14630821978) (lf 12550758563) (lf 12550758563)) (node (lf 35737953509409) (lf 9372026973210245202010) (lf 35737953509409) (lf 35737953509409)) (node (lf 128108474179749) (lf 8191345237617185357836) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 2214797335) (lf 3375445) (lf 8117450194722365145136) (lf 2214797335)) (node (lf 12953460905) (lf 981871586225864734) (lf 12953460905) (lf 12953460905)) (node (lf 6107553867) (lf 1022407285433204758) (lf 6107553867) (lf 6107553867)) (node (lf 9224444023323630321834) (lf 8117450176030667472910) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 34636831121423) (lf 3441023) (lf 34636831121423) (lf 34636831121423)) (node (lf 34638307581975) (lf 7527136373262611120182) (lf 34638307581975) (lf 34638307581975)) (node (lf 8781650092566125297806) (lf 1130506871703568422) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 2056437) (lf 7010483406417541988374) (lf 2056437) (lf 2056437)))) (node (node (node (lf 335897) (lf 3244301) (lf 7674737332057157451802) (lf 335897)) (node (lf 8412526037914533249156) (lf 1080976069815566412) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 35738356244535) (lf 1080976068271849548) (lf 35738356244535) (lf 35738356244535)) (node (lf 69825364451407) (lf 6936642381429482881036) (lf 69825364451407) (lf 69825364451407))) (node (node (lf 9731956877) (lf 3408183) (lf 8560280130087163756576) (lf 9731956877)) (node (lf 103915460059301) (lf 16107044869) (lf 103915460059301) (lf 103915460059301)) (node (lf 869298094524989600) (lf 1022401787203895308) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 9076843046387410583718) (lf 7305586271203111387150) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 14698143899) (lf 3539291) (lf 8191210153817619808312) (lf 14698143899)) (node (lf 3959873587) (lf 7527082324569524437036) (lf 3959873587) (lf 3959873587)) (node (lf 59929625501773) (lf 1130491477735243802) (lf 59929625501773) (lf 59929625501773)) (node (lf 7584211047) (lf 6493947549655459119124) (lf 7584211047) (lf 7584211047))) (node (node (lf 88521357615255) (lf 10604290078) (lf 88521357615255) (lf 88521357615255)) (node (lf 135801968320663) (lf 139650191573046) (lf 135801968320663) (lf 135801968320663)) (node (lf 16174948559) (lf 1022438073504071728) (lf 16174948559) (lf 16174948559)) (node (lf 7852564565) (lf 6936768487716607623190) (lf 7852564565) (lf 7852564565))))) (node (node (node (node (lf 77978150488493595035746308) (lf 2023609) (lf 8560145016600784257046) (lf 77978150488493595035746308)) (node (lf 8191210140077751713934) (lf 927840488210939956) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12416639157) (lf 119859250413626) (lf 12416639157) (lf 12416639157)) (node (lf 64327135043605) (lf 1022425979681292348) (lf 64327135043605) (lf 64327135043605))) (node (node (lf 10403045515) (lf 3293463) (lf 7674593220167616217120) (lf 10403045515)) (node (lf 3825541159) (lf 8926183508) (lf 3825541159) (lf 3825541159)) (node (lf 12819325111) (lf 126457662455886) (lf 12819325111) (lf 12819325111)) (node (lf 1827025) (lf 8117288045344570212364) (lf 1827025) (lf 1827025))) (node (node (lf 12013723795) (lf 3547567) (lf 8191345250811324891172) (lf 12013723795)) (node (lf 11879669903) (lf 8412535039611866890270) (lf 11879669903) (lf 11879669903)) (node (lf 112163408068740) (lf 1022408384407977998) (lf 112163408068740) (lf 112163408068740)) (node (lf 15638241449) (lf 7305631307199385174030) (lf 15638241449) (lf 15638241449))) (node (node (lf 14832328853) (lf 3309929) (lf 8191237178713918963774) (lf 14832328853)) (node (lf 93091568025196665124454420) (lf 131952938975276) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 8707854107422429315212) (lf 1130504672277626912) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7584194609) (lf 8560081965106489327636) (lf 7584194609) (lf 7584194609)))) (node (node (node (lf 1089541) (lf 115457101795695841518534718) (lf 6789122479731647971354) (lf 1089541)) (node (lf 12953329809) (lf 12214902838) (lf 12953329809) (lf 12953329809)) (node (lf 94905178124558541550600218) (lf 9371873836529263165504) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 50033349713947) (lf 1044959920871243838) (lf 50033349713947) (lf 50033349713947))) (node (node (lf 13758734477) (lf 3178789) (lf 8117396142730743578656) (lf 13758734477)) (node (lf 15637815465) (lf 131950321729622) (lf 15637815465) (lf 15637815465)) (node (lf 35738356228145) (lf 1035953265466703958) (lf 35738356228145) (lf 35738356228145)) (node (lf 1859747) (lf 7010609501709550452748) (lf 1859747) (lf 1859747))) (node (node (lf 47830836371475) (lf 3440973) (lf 7674674293757002055728) (lf 47830836371475)) (node (lf 1071961176328683662) (lf 7600977379558972555294) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 1035941177349128326) (lf 1022413882368851988) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 2056429) (lf 6936804512115580141582) (lf 2056429) (lf 2056429))) (node (node (lf 990895282853200020) (lf 3424627) (lf 8117504250012521594950) (lf 990895282853200020)) (node (lf 9002839869819446395028) (lf 1144013269855010868) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 122609573945487) (lf 1022420480512458788) (lf 122609573945487) (lf 122609573945487)) (node (lf 1085498367650955440) (lf 6789095455934860443670) (lf 1085498367650955440) (lf 1085498367650955440)))) (node (node (node (lf 1368199) (lf 3326211) (lf 8117396139432208695322) (lf 1368199)) (node (lf 95119098552483) (lf 12885426183) (lf 95119098552483) (lf 95119098552483)) (node (lf 1423172670715281452) (lf 9371981922920320254016) (lf 1423172670715281452) (lf 1423172670715281452)) (node (lf 1810525) (lf 1022439175968505948) (lf 1810525) (lf 1810525))) (node (node (lf 7600770206283894702214) (lf 3178801) (lf 7674728328156437577760) (lf 7600770206283894702214)) (node (lf 33538393350181) (lf 1035953267547095140) (lf 33538393350181) (lf 33538393350181)) (node (lf 96716463925156082222497824) (lf 9371981942711529554020) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 9003056068993060733092) (lf 6493920524759159963662) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 3825475609) (lf 3490133) (lf 8560226095687728234544) (lf 3825475609)) (node (lf 16174686353) (lf 1144001175227121694) (lf 16174686353) (lf 16174686353)) (node (lf 14698520779) (lf 846759199962005526) (lf 14698520779) (lf 14698520779)) (node (lf 7584194605) (lf 8117504219226196017166) (lf 7584194605) (lf 7584194605))) (node (node (lf 34636696870935) (lf 3178881) (lf 34636696870935) (lf 34636696870935)) (node (lf 93696104730989123407757334) (lf 113261912113206) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 62127843434573) (lf 1022431475763118118) (lf 62127843434573) (lf 62127843434573)) (node (lf 2056439) (lf 8117288050842128351254) (lf 2056439) (lf 2056439)))) (node (node (node (lf 1106053) (lf 3162383) (lf 8560226083593100328986) (lf 1106053)) (node (lf 10846928731713944436742) (lf 1144026464464650316) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 69823350956087) (lf 8855473095452583051340) (lf 69823350956087) (lf 69823350956087)) (node (lf 52232641437727) (lf 6493929530858903093260) (lf 52232641437727) (lf 52232641437727))) (node (node (lf 10805715085) (lf 3522871) (lf 6936804524210208047140) (lf 10805715085)) (node (lf 97318390243469) (lf 1144046255204073479) (lf 97318390243469) (lf 97318390243469)) (node (lf 13356277955) (lf 1022413881831981068) (lf 13356277955) (lf 13356277955)) (node (lf 57731273498697) (lf 8559964868217642598414) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 14698111115) (lf 3342687) (lf 8560226100085774745656) (lf 14698111115)) (node (lf 12148170915) (lf 100067101294636) (lf 12148170915) (lf 12148170915)) (node (lf 100344827939109294114947140) (lf 1022418280818081818) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7449927759) (lf 6789122476433113088020) (lf 7449927759) (lf 7449927759))) (node (node (lf 122606352326807) (lf 810742499852582956) (lf 122606352326807) (lf 122606352326807)) (node (lf 9076626847213796245654) (lf 8412580091001303466042) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 14027432081) (lf 1022420481854636088) (lf 14027432081) (lf 14027432081)) (node (lf 2007221) (lf 8191147084731138834454) (lf 2007221) (lf 2007221))))) (node (node (node (node (lf 1597573) (lf 1908921) (lf 8191237156723686408214) (lf 1597573)) (node (lf 10625612834976808763408) (lf 98965106901044) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 106115288703145) (lf 126456320278586) (lf 106115288703145) (lf 106115288703145)) (node (lf 102762974726246480931749908) (lf 990895278759051324) (lf 102762974726246480931749908) (lf 102762974726246480931749908))) (node (node (lf 7453250302387237781643) (lf 3277083) (lf 6936768493214165762080) (lf 7453250302387237781643)) (node (lf 7046766629) (lf 131950321729620) (lf 7046766629) (lf 7046766629)) (node (lf 17114325179) (lf 704596) (lf 17114325179) (lf 17114325179)) (node (lf 1810593) (lf 7010501415318493364236) (lf 1810593) (lf 1810593))) (node (node (lf 7748434236364146507923) (lf 3195205) (lf 8560081975002093977638) (lf 7748434236364146507923)) (node (lf 16040583345) (lf 7084387480700872769566) (lf 16040583345) (lf 16040583345)) (node (lf 125358017388676) (lf 1022420479036063758) (lf 125358017388676) (lf 125358017388676)) (node (lf 892971) (lf 8560009904213916385294) (lf 892971) (lf 892971))) (node (node (lf 10805747853) (lf 3441003) (lf 8117504245614475083838) (lf 10805747853)) (node (lf 103915996995733) (lf 102266661453876) (lf 103915996995733) (lf 103915996995733)) (node (lf 44535523106831) (lf 1022424878290599968) (lf 44535523106831) (lf 44535523106831)) (node (lf 7583965233) (lf 8191183112428646236180) (lf 7583965233) (lf 7583965233)))) (node (node (node (lf 565253) (lf 1148555360443678910) (lf 7305631313796454940698) (lf 565253)) (node (lf 11476967587) (lf 102263507566650) (lf 11476967587) (lf 11476967587)) (node (lf 105015911276699) (lf 981890277923536960) (lf 105015911276699) (lf 105015911276699)) (node (lf 104576584816600607743361050) (lf 1022439174357893188) (lf 104576584816600607743361050) (lf 104576584816600607743361050))) (node (node (lf 43432789794827) (lf 3309861) (lf 7231970441589584003104) (lf 43432789794827)) (node (lf 3959791659) (lf 1106006) (lf 3959791659) (lf 3959791659)) (node (lf 4362592305) (lf 15435874390) (lf 4362592305) (lf 4362592305)) (node (lf 64328208785445) (lf 8191210129628363997196) (lf 64328208785445) (lf 64328208785445))) (node (node (lf 84023517546404981246148614) (lf 3408207) (lf 7010609521500759752752) (lf 84023517546404981246148614)) (node (lf 11216124826914660876304) (lf 927828390428917790) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 5436416071) (lf 1022424877485293588) (lf 5436416071) (lf 5436416071)) (node (lf 2056431) (lf 7674692289463813898254) (lf 2056431) (lf 2056431))) (node (node (lf 1302559) (lf 3252619) (lf 8191345275000580702288) (lf 1302559)) (node (lf 31339772796951) (lf 125356405981236) (lf 31339772796951) (lf 31339772796951)) (node (lf 122609439694991) (lf 1022431475628900388) (lf 122609439694991) (lf 122609439694991)) (node (lf 958547) (lf 7305604289999667413014) (lf 958547) (lf 958547)))) (node (node (node (lf 204807) (lf 3178761) (lf 8117414153830718210074) (lf 204807)) (node (lf 125905692565667) (lf 927853682350473292) (lf 125905692565667) (lf 125905692565667)) (node (lf 103916399665325) (lf 8855365009061525962828) (lf 103916399665325) (lf 103916399665325)) (node (lf 14832853197) (lf 5682236762817187397644) (lf 14832853197) (lf 14832853197))) (node (node (lf 3288473615) (lf 3309873) (lf 7674737335355692335136) (lf 3288473615)) (node (lf 90671650296583557193433100) (lf 15301910628) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 106115691389089) (lf 131956831289446) (lf 106115691389089) (lf 106115691389089)) (node (lf 65427989127207) (lf 8191020979543525720078) (lf 65427989127207) (lf 65427989127207))) (node (node (lf 50031738707979) (lf 3473751) (lf 7010609525898806263864) (lf 50031738707979)) (node (lf 132504104607917) (lf 9371927861033094037534) (lf 132504104607917) (lf 132504104607917)) (node (lf 13893197963) (lf 1022424877619511318) (lf 13893197963) (lf 13893197963)) (node (lf 16175177957) (lf 5682272796012252938260) (lf 16175177957) (lf 16175177957))) (node (node (lf 52231030431771) (lf 125353251864583) (lf 52231030431771) (lf 52231030431771)) (node (lf 105015777091735) (lf 1035927976699150390) (lf 105015777091735) (lf 105015777091735)) (node (lf 62127843418185) (lf 1022418282294476848) (lf 62127843418185) (lf 62127843418185)) (node (lf 2056419) (lf 8117306065240637866006) (lf 2056419) (lf 2056419)))) (node (node (node (lf 1384581) (lf 3293455) (lf 6493992592248802672672) (lf 1384581)) (node (lf 11342766243) (lf 113258758062158) (lf 11342766243) (lf 11342766243)) (node (lf 69823216705567) (lf 139651667968076) (lf 69823216705567) (lf 69823216705567)) (node (lf 14967070927) (lf 8191029985643268849676) (lf 14967070927) (lf 14967070927))) (node (node (lf 14027071633) (lf 3309881) (lf 7231970443788607258660) (lf 14027071633)) (node (lf 130304007577741) (lf 17046683655) (lf 130304007577741) (lf 130304007577741)) (node (lf 14161600707) (lf 1022424876948422668) (lf 14161600707) (lf 14161600707)) (node (lf 62129454227529) (lf 7010456380421731205134) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 102815008776331) (lf 3424613) (lf 7674701321951836094524) (lf 102815008776331)) (node (lf 12282388627) (lf 864785692092792876) (lf 12282388627) (lf 12282388627)) (node (lf 114912724082885) (lf 1022424877887946778) (lf 114912724082885) (lf 114912724082885)) (node (lf 16175194319) (lf 7674566191972782178324) (lf 16175194319) (lf 16175194319))) (node (node (lf 105014032031887) (lf 927836090164428844) (lf 105014032031887) (lf 105014032031887)) (node (lf 35737953558581) (lf 927843783457488954) (lf 35737953558581) (lf 35737953558581)) (node (lf 1728595) (lf 936849884207251512) (lf 1728595) (lf 1728595)) (node (lf 8523800663) (lf 7674674279463350894614) (lf 8523800663) (lf 8523800663)))))) (node (node (node (node (node (lf 155655) (lf 2089207) (lf 7674692293861860409366) (lf 155655)) (node (lf 122608365592727) (lf 11543085061) (lf 122608365592727) (lf 122608365592727)) (node (lf 94298575369917379513745432) (lf 1026922976333430842) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (node (lf 14698569875) (lf 1130525564609478712) (lf 14698569875) (lf 14698569875))) (node (node (lf 1812045835) (lf 3277077) (lf 7674584212968361459744) (lf 1812045835)) (node (lf 12282290339) (lf 1080977169192976462) (lf 12282290339) (lf 12282290339)) (node (lf 106115691405471) (lf 13825130574) (lf 106115691405471) (lf 106115691405471)) (node (lf 17114587295) (lf 8191048000041778364428) (lf 17114587295) (lf 17114587295))) (node (node (lf 1812111379) (lf 3473723) (lf 8191210142822503530532) (lf 1812111379)) (node (lf 6936768500368374268044) (lf 94568603549726) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 46734412161093) (lf 1044959917515800588) (lf 46734412161093) (lf 46734412161093)) (node (lf 13282160193960214593576) (lf 8191048001141289992206) (lf 13282160193960214593576) (lf 13282160193960214593576))) (node (node (lf 8043618172539877081226) (lf 3408231) (lf 8191246184813662093372) (lf 8043618172539877081226)) (node (lf 33538930286629) (lf 981879282807259180) (lf 33538930286629) (lf 33538930286629)) (node (lf 130306155323533) (lf 1130525562596212762) (lf 130306155323533) (lf 130306155323533)) (node (lf 17114718415) (lf 7010501419716539875348) (lf 17114718415) (lf 17114718415)))) (node (node (node (lf 1204363) (lf 1007675) (lf 8117504223624242528278) (lf 1204363)) (node (lf 1297071879269580816) (lf 1144013270325116980) (lf 1297071879269580816) (lf 1297071879269580816)) (node (lf 1531963) (lf 8855355995265201438784) (lf 1531963) (lf 1531963)) (node (lf 12618104422856248672326) (lf 1044959920737026108) (lf 12618104422856248672326) (lf 12618104422856248672326))) (node (node (lf 9887797121270329483268) (lf 3178785) (lf 8191147090228696973344) (lf 9887797121270329483268)) (node (lf 11879653543) (lf 139646903238740) (lf 11879653543) (lf 11879653543)) (node (lf 17114325151) (lf 15435874388) (lf 17114325151) (lf 17114325151)) (node (lf 827491) (lf 7674638245168773726220) (lf 827491) (lf 827491))) (node (node (lf 10182981044251920580612) (lf 3162439) (lf 8117450189224807006246) (lf 10182981044251920580612)) (node (lf 16040386703) (lf 7527136360068471586846) (lf 16040386703) (lf 16040386703)) (node (lf 56630687948871) (lf 1022439170734014478) (lf 56630687948871) (lf 56630687948871)) (node (lf 811083) (lf 7674593210272011567118) (lf 811083) (lf 811083))) (node (node (lf 14832607393) (lf 3375473) (lf 8117459212916736180292) (lf 14832607393)) (node (lf 101716973625493) (lf 9371810779537410097204) (lf 101716973625493) (lf 101716973625493)) (node (lf 100949364644900102929465358) (lf 1022439171941974048) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 132507057856689) (lf 8191210134026410508308) (lf 132507057856689) (lf 132507057856689)))) (node (node (node (lf 1105927) (lf 25770836032) (lf 6493992588950267789338) (lf 1105927)) (node (lf 29140078338083) (lf 1144016568860000314) (lf 29140078338083) (lf 29140078338083)) (node (lf 9224218816401005428890) (lf 119859653066816) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 122610245001371) (lf 1130525565549002822) (lf 122610245001371) (lf 122610245001371))) (node (node (lf 9731956875) (lf 3260711) (lf 7231979448788838760480) (lf 9731956875)) (node (lf 1400995) (lf 1035947770123173978) (lf 1400995) (lf 1400995)) (node (lf 35738221944865) (lf 125358956118106) (lf 35738221944865) (lf 35738221944865)) (node (lf 130307766132933) (lf 8117504218126684389388) (lf 130307766132933) (lf 130307766132933))) (node (node (lf 100066162565254) (lf 3244369) (lf 8117423173124600873008) (lf 100066162565254)) (node (lf 12953460909) (lf 86867190644766) (lf 12953460909) (lf 12953460909)) (node (lf 1663051) (lf 1044959918052671508) (lf 1663051) (lf 1663051)) (node (lf 2056395) (lf 8117423154432903200782) (lf 2056395) (lf 2056395))) (node (node (lf 18144022421519) (lf 3359103) (lf 18144022421519) (lf 18144022421519)) (node (lf 65424767508503) (lf 7084387493895012302902) (lf 65424767508503) (lf 65424767508503)) (node (lf 8781650092566125297862) (lf 1022418281623388198) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 679987) (lf 6493974572352735019030) (lf 679987) (lf 679987)))) (node (node (node (lf 204817) (lf 3326217) (lf 8191210137324945391642) (lf 204817)) (node (lf 125906229502117) (lf 981896877879017548) (lf 125906229502117) (lf 125906229502117)) (node (lf 12685058221) (lf 1035940071327039564) (lf 12685058221) (lf 12685058221)) (node (lf 52232909938767) (lf 8190993956846249820172) (lf 52232909938767) (lf 52232909938767))) (node (node (lf 3288604689) (lf 3473717) (lf 8191291205416773091360) (lf 3288604689)) (node (lf 97318390292645) (lf 15436128358) (lf 97318390292645) (lf 97318390292645)) (node (lf 869299194305118368) (lf 1022395190134030348) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 128108608413863) (lf 6936651389728249266190) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 10671579283) (lf 3440987) (lf 8560136028093227171896) (lf 10671579283)) (node (lf 1466419) (lf 131951999451166) (lf 1466419) (lf 1466419)) (node (lf 51132458688525) (lf 1130525562327777302) (lf 51132458688525) (lf 51132458688525)) (node (lf 15906480301) (lf 8117243013746342936596) (lf 15906480301) (lf 15906480301))) (node (node (lf 86441664369572614550798358) (lf 981871589245796382) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 105015642742935) (lf 126456051843126) (lf 105015642742935) (lf 105015642742935)) (node (lf 14027448525) (lf 1022425978875985968) (lf 14027448525) (lf 14027448525)) (node (lf 1728691) (lf 7674593214670058078230) (lf 1728691) (lf 1728691))))) (node (node (node (node (lf 286731) (lf 17114783927) (lf 7674701301061115166742) (lf 286731)) (node (lf 8191210140627843104918) (lf 819754097288069172) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 11511056563710483300376) (lf 1080966172667199546) (lf 11511056563710483300376) (lf 11511056563710483300376)) (node (lf 46734814781461) (lf 882808887701962812) (lf 46734814781461) (lf 46734814781461))) (node (node (lf 10403029131) (lf 3211543) (lf 6494001599448057430048) (lf 10403029131)) (node (lf 1384489) (lf 13825531982) (lf 1384489) (lf 1384489)) (node (lf 140200686117047) (lf 9371927887421373104206) (lf 140200686117047) (lf 140200686117047)) (node (lf 1144036915530023070) (lf 6936696424625011425292) (lf 1144036915530023070) (lf 1144036915530023070))) (node (node (lf 12013707411) (lf 3309887) (lf 8191237164420267802660) (lf 12013707411)) (node (lf 8707709974640019669132) (lf 9371756724247253647390) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 97926681115941660810297348) (lf 1130488178395004942) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 132506789404841) (lf 6936696425724523053070) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 14832378011) (lf 3178857) (lf 8191345264005464424508) (lf 14832378011)) (node (lf 93091568025198314593337380) (lf 9371927868729675431980) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 8117504253868195217548) (lf 1022413883174158368) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 62129856913489) (lf 6936768486617095995412) (lf 62129856913489) (lf 62129856913489)))) (node (node (node (lf 1597587) (lf 2089087) (lf 8560280124589605617686) (lf 1597587)) (node (lf 12953329823) (lf 1080963973643681799) (lf 12953329823) (lf 12953329823)) (node (lf 32439015923739) (lf 8043708263219759530048) (lf 32439015923739) (lf 32439015923739)) (node (lf 1794139) (lf 1130524465500487742) (lf 1794139) (lf 1794139))) (node (node (lf 11611021453) (lf 3293473) (lf 7231952427191074488352) (lf 11611021453)) (node (lf 12416524453) (lf 125353386082390) (lf 12416524453) (lf 12416524453)) (node (lf 35738356260913) (lf 1080983764853276758) (lf 35738356260913) (lf 35738356260913)) (node (lf 1876195) (lf 7231952416195958210572) (lf 1876195) (lf 1876195))) (node (node (lf 1237015) (lf 3293511) (lf 6936804530807277813808) (lf 1237015)) (node (lf 1071953479747289230) (lf 8486367051903113101342) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 98531217821735768226848774) (lf 1022405086275698708) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 109412288176133264657432618) (lf 8117360104038119899150) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 14832607373) (lf 3482023) (lf 8560226106682844512324) (lf 14832607373)) (node (lf 6936804533563976614036) (lf 1026919677798547508) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 122609573945543) (lf 1022413883442593828) (lf 122609573945543) (lf 122609573945543)) (node (lf 1085498367919587504) (lf 8191345242015231868948) (lf 1085498367919587504) (lf 1085498367919587504)))) (node (node (node (lf 581639) (lf 3227907) (lf 8117360110635189665818) (lf 581639)) (node (lf 88253503491431971867082756) (lf 1026926277217255488) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 35738222026797) (lf 125357211287616) (lf 35738222026797) (lf 35738222026797)) (node (lf 9224371956933029609626) (lf 1044959922079203408) (lf 9224371956933029609626) (lf 9224371956933029609626))) (node (node (lf 10671480971) (lf 3440941) (lf 8191210140623480274976) (lf 10671480971)) (node (lf 12550758539) (lf 14630838362) (lf 12550758539) (lf 12550758539)) (node (lf 4362543153) (lf 139652607492186) (lf 4362543153) (lf 4362543153)) (node (lf 9003074085041039229124) (lf 5534689832924518449166) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 3825410071) (lf 3391829) (lf 8560172052492199690288) (lf 3825410071)) (node (lf 16174686377) (lf 1026907583170658334) (lf 16174686377) (lf 16174686377)) (node (lf 6107521035) (lf 1022408384944848918) (lf 6107521035) (lf 6107521035)) (node (lf 1941613) (lf 8191237152325639897102) (lf 1941613) (lf 1941613))) (node (node (lf 52229017165839) (lf 3473791) (lf 52229017165839) (lf 52229017165839)) (node (lf 65424633159703) (lf 105565330604086) (lf 65424633159703) (lf 65424633159703)) (node (lf 8781650092566125265038) (lf 1022421580158320678) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 2007267) (lf 7231844335302459260950) (lf 2007267) (lf 2007267)))) (node (node (node (lf 598041) (lf 3260685) (lf 8191246166121964421146) (lf 598041)) (node (lf 8412526040113556504708) (lf 13690830853) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 35738356244511) (lf 13690912844) (lf 35738356244511) (lf 35738356244511)) (node (lf 52232909873183) (lf 7231790286609372577804) (lf 52232909873183) (lf 52232909873183))) (node (node (lf 10805715087) (lf 3424567) (lf 8560289137286418513952) (lf 10805715087)) (node (lf 95119232770189) (lf 16107217008) (lf 95119232770189) (lf 95119232770189)) (node (lf 1597507) (lf 1022405085738827788) (lf 1597507) (lf 1597507)) (node (lf 9076870067985174806694) (lf 7674521152677973508110) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 12550627475) (lf 3244381) (lf 7674728341350577111096) (lf 12550627475)) (node (lf 3959840803) (lf 810742496564248620) (lf 3959840803) (lf 3959840803)) (node (lf 51132727140365) (lf 1022407285701640218) (lf 51132727140365) (lf 51132727140365)) (node (lf 8523751535) (lf 6051252713483388846100) (lf 8523751535) (lf 8523751535))) (node (node (lf 88521357615247) (lf 10604306462) (lf 88521357615247) (lf 88521357615247)) (node (lf 7010591510958326464662) (lf 7600923351756606799930) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 14027448465) (lf 1022439173015715888) (lf 14027448465) (lf 14027448465)) (node (lf 7852564533) (lf 7231916392896497319958) (lf 7852564533) (lf 7852564533))))) (node (node (node (node (lf 1138821) (lf 2007273) (lf 7305793441184017317910) (lf 1138821)) (node (lf 1318945) (lf 927840488345157684) (lf 1318945) (lf 1318945)) (node (lf 106115288719529) (lf 8486529196882861523002) (lf 106115288719529) (lf 106115288719529)) (node (lf 12544308438262509879364) (lf 1130512370738184252) (lf 12544308438262509879364) (lf 12544308438262509879364))) (node (node (lf 13624270987) (lf 3326231) (lf 8117315077937450762272) (lf 13624270987)) (node (lf 7046766631) (lf 9060401236) (lf 7046766631) (lf 7046766631)) (node (lf 105015911309471) (lf 131955220676686) (lf 105015911309471) (lf 105015911309471)) (node (lf 1826977) (lf 8191075021639542636556) (lf 1826977) (lf 1826977))) (node (node (lf 14161207443) (lf 3359043) (lf 8560280132286187012132) (lf 14161207443)) (node (lf 12819243175) (lf 8486322015906839314462) (lf 12819243175) (lf 12819243175)) (node (lf 1026932878448541828) (lf 1022413881966198798) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 16175145129) (lf 7674566188674247294990) (lf 16175145129) (lf 16175145129))) (node (node (lf 12684845197) (lf 3342697) (lf 8560172060188781084734) (lf 12684845197)) (node (lf 103916265447603) (lf 139649520484396) (lf 103916265447603) (lf 103916265447603)) (node (lf 8707854109071898083468) (lf 846764697520144416) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 7584161873) (lf 7010591491709087449108) (lf 7584161873) (lf 7584161873)))) (node (node (node (lf 106501) (lf 140204310257855) (lf 6936696432321592819738) (lf 106501)) (node (lf 2617548835) (lf 12214919222) (lf 2617548835) (lf 2617548835)) (node (lf 94905178115550791936065562) (lf 1080969471202066496) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 104576584825608357357961290) (lf 1022425980218163268) (lf 104576584825608357357961290) (lf 104576584825608357357961290))) (node (node (lf 7527046280383705464964) (lf 3195173) (lf 8191183119025716002848) (lf 7527046280383705464964)) (node (lf 15637881001) (lf 131950455947350) (lf 15637881001) (lf 15637881001)) (node (lf 35738356228129) (lf 15301640278) (lf 35738356228129) (lf 35738356228129)) (node (lf 1876069) (lf 7674692288364302270476) (lf 1876069) (lf 1876069))) (node (node (lf 47832447049751) (lf 3457357) (lf 8117396151526836600880) (lf 47832447049751)) (node (lf 1450033) (lf 918821191039942686) (lf 1450033) (lf 1450033)) (node (lf 126457193447558) (lf 1022418280415428628) (lf 126457193447558) (lf 126457193447558)) (node (lf 1941707) (lf 7674674275065304383502) (lf 1941707) (lf 1941707))) (node (node (lf 990895282853200012) (lf 3473779) (lf 8560226107782356140102) (lf 990895282853200012)) (node (lf 9002857884217955877012) (lf 12080300084) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 131405666967695) (lf 1022421580024102948) (lf 131405666967695) (lf 131405666967695)) (node (lf 1085497268139327664) (lf 6936669408524805292054) (lf 1085497268139327664) (lf 1085497268139327664)))) (node (node (node (lf 1630343) (lf 3416479) (lf 8191183115727181119514) (lf 1630343)) (node (lf 99517145063587) (lf 12886007872) (lf 99517145063587) (lf 99517145063587)) (node (lf 106115557187765) (lf 131954281152576) (lf 106115557187765) (lf 106115557187765)) (node (lf 51133398294605) (lf 1044959922884509788) (lf 51133398294605) (lf 51133398294605))) (node (node (lf 1187857) (lf 3211569) (lf 8117450185926272122912) (lf 1187857)) (node (lf 26941055082509) (lf 1035953267681312868) (lf 26941055082509) (lf 26941055082509)) (node (lf 106115691421881) (lf 131956697071716) (lf 106115691421881) (lf 106115691421881)) (node (lf 9003074083391570215076) (lf 6789068429939049660430) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 1269787) (lf 3359063) (lf 8191345257408394657840) (lf 1269787)) (node (lf 106114751766697) (lf 8412697169198452523038) (lf 106114751766697) (lf 106114751766697)) (node (lf 13758980235) (lf 1022420479572934678) (lf 13758980235) (lf 13758980235)) (node (lf 7315693645) (lf 8560226076996030562318) (lf 7315693645) (lf 7315693645))) (node (node (lf 52228882915351) (lf 3244417) (lf 52228882915351) (lf 52228882915351)) (node (lf 93696104730988573316399126) (lf 981884780365381686) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 44535523155985) (lf 1022438072832983078) (lf 44535523155985) (lf 44535523155985)) (node (lf 2023651) (lf 8191075027137100775446) (lf 2023651) (lf 2023651)))) (node (node (node (lf 1187975) (lf 3211535) (lf 8191345245313766752282) (lf 1187975)) (node (lf 10847144904496058220550) (lf 1144026464598868044) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 69823350956063) (lf 126457528238156) (lf 69823350956063) (lf 69823350956063)) (node (lf 69825364418591) (lf 7231799293808627335180) (lf 69825364418591) (lf 69825364418591))) (node (node (lf 11879456909) (lf 3178809) (lf 7010591500505180471332) (lf 11879456909)) (node (lf 130304007577765) (lf 1144046255808168048) (lf 130304007577765) (lf 130304007577765)) (node (lf 13624713411) (lf 846753702403866636) (lf 13624713411) (lf 13624713411)) (node (lf 57731273498665) (lf 5903651735997144842254) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 14698373275) (lf 3514795) (lf 8191345261806441168952) (lf 14698373275)) (node (lf 12148170899) (lf 837764094328520748) (lf 12148170899) (lf 12148170899)) (node (lf 100344827885064449117683724) (lf 846761398985261082) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 8523735119) (lf 6936696429023057936404) (lf 8523735119) (lf 8523735119))) (node (node (lf 87421577519247) (lf 810742499986800684) (lf 87421577519247) (lf 87421577519247)) (node (lf 9076653869361651826838) (lf 105565599039546) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 132505178579089) (lf 1022421581366280248) (lf 132505178579089) (lf 132505178579089)) (node (lf 16443547829) (lf 8560081966206000955414) (lf 16443547829) (lf 16443547829))))) (node (node (node (node (lf 1138823) (lf 135256306679992) (lf 7674737329858134196246) (lf 1138823)) (node (lf 1297054836638023696) (lf 1035926879402246196) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 12953526453) (lf 131953878499386) (lf 12953526453) (lf 12953526453)) (node (lf 12544308438262509764628) (lf 1022438074309378108) (lf 12544308438262509764628) (lf 12544308438262509764628))) (node (node (lf 1155085) (lf 3408159) (lf 7010555469509138186272) (lf 1155085)) (node (lf 3825606697) (lf 131950455947348) (lf 3825606697) (lf 3825606697)) (node (lf 140200551866527) (lf 139646433149012) (lf 140200551866527) (lf 140200551866527)) (node (lf 14832771233) (lf 7231862344203410636812) (lf 14832771233) (lf 14832771233))) (node (node (lf 1220629) (lf 3227973) (lf 7674674288259443916838) (lf 1220629)) (node (lf 16040468623) (lf 837756397747126302) (lf 16040468623) (lf 16040468623)) (node (lf 1630279) (lf 1022424877082640398) (lf 1630279) (lf 1630279)) (node (lf 909411) (lf 7674584203072756809742) (lf 909411) (lf 909411))) (node (node (lf 12684894357) (lf 3457387) (lf 8191291221909447508030) (lf 12684894357)) (node (lf 99517816152213) (lf 7527136372163099492404) (lf 99517816152213) (lf 99517816152213)) (node (lf 52232238784527) (lf 1022425977802244128) (lf 52232238784527) (lf 52232238784527)) (node (lf 111225344864161882050265136) (lf 8560117993903508357140) (lf 111225344864161882050265136) (lf 111225344864161882050265136)))) (node (node (node (lf 1155205) (lf 1148555360443547838) (lf 7674566195271317061658) (lf 1155205)) (node (lf 12013838499) (lf 1080966174210916410) (lf 12013838499) (lf 12013838499)) (node (lf 105015911211163) (lf 1026926274868330560) (lf 105015911211163) (lf 105015911211163)) (node (lf 104576584825607806998102042) (lf 1044959921273897028) (lf 104576584825607806998102042) (lf 104576584825607806998102042))) (node (node (lf 9961376916589078724614) (lf 3326245) (lf 7674692299359418548256) (lf 9961376916589078724614)) (node (lf 1417387) (lf 139646903238742) (lf 1417387) (lf 1417387)) (node (lf 4362592289) (lf 16107044950) (lf 4362592289) (lf 4362592289)) (node (lf 107598678076773038304280644) (lf 7305793435686459179020) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 100615985488019) (lf 3440975) (lf 7674692308155511570480) (lf 100615985488019)) (node (lf 11216124835161333661712) (lf 8043708244528061857822) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 7047028807) (lf 1022425976996937748) (lf 7047028807) (lf 7047028807)) (node (lf 1958091) (lf 8117414147233648443406) (lf 1958091) (lf 1958091))) (node (node (lf 18144022454295) (lf 3449251) (lf 8560280156475442823248) (lf 18144022454295)) (node (lf 34638441930791) (lf 9371972909123995729972) (lf 34638441930791) (lf 34638441930791)) (node (lf 131406606491847) (lf 1022438072698765348) (lf 131406606491847) (lf 131406606491847)) (node (lf 1007735) (lf 7674539171474529533974) (lf 1007735) (lf 1007735)))) (node (node (node (lf 335879) (lf 3211529) (lf 8191201130125690634266) (lf 335879)) (node (lf 125906229436579) (lf 927853682484691020) (lf 125906229436579) (lf 125906229436579)) (node (lf 12685107381) (lf 113263388508236) (lf 12685107381) (lf 12685107381)) (node (lf 1810651) (lf 5903597691702104670220) (lf 1810651) (lf 1810651))) (node (node (lf 5435957263) (lf 3326257) (lf 8117459193125526880288) (lf 5435957263)) (node (lf 90673421238059478307651620) (lf 15301927012) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 106115557171377) (lf 9372026979807314968678) (lf 106115557171377) (lf 106115557171377)) (node (lf 57731273252903) (lf 5682272792713718054926) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 10404224882845061103626) (lf 3490135) (lf 7305757431078695960632) (lf 10404224882845061103626)) (node (lf 132503030833297) (lf 8486529181489698734110) (lf 132503030833297) (lf 132503030833297)) (node (lf 14698504387) (lf 1022425977131155478) (lf 14698504387) (lf 14698504387)) (node (lf 16175177933) (lf 5903633724897170210836) (lf 16175177933) (lf 16175177933))) (node (node (lf 34636696838159) (lf 1105925) (lf 34636696838159) (lf 34636696838159)) (node (lf 101717107859607) (lf 12214517814) (lf 101717107859607) (lf 101717107859607)) (node (lf 62127843418129) (lf 846773493613166640) (lf 62127843418129) (lf 62127843418129)) (node (lf 2056403) (lf 8191093041535610290198) (lf 2056403) (lf 2056403)))) (node (node (node (lf 1384593) (lf 3326223) (lf 6789140497428692369440) (lf 1384593)) (node (lf 100616656707747) (lf 981897977390645326) (lf 100616656707747) (lf 100616656707747)) (node (lf 69823216672799) (lf 13825114190) (lf 69823216672799) (lf 69823216672799)) (node (lf 17114587355) (lf 8559964867118130970636) (lf 17114587355) (lf 17114587355))) (node (node (lf 14027202705) (lf 3326265) (lf 7674692301558441803812) (lf 14027202705)) (node (lf 103915460010125) (lf 17046757502) (lf 103915460010125) (lf 103915460010125)) (node (lf 14161633475) (lf 1022425976460066828) (lf 14161633475) (lf 14161633475)) (node (lf 62129454227497) (lf 7231817309306648477710) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 120407194820747) (lf 3457381) (lf 8117423179721670639676) (lf 120407194820747)) (node (lf 12550824099) (lf 105564659515436) (lf 12550824099) (lf 12550824099)) (node (lf 114912724082829) (lf 1022425977399590938) (lf 114912724082829) (lf 114912724082829)) (node (lf 1974511) (lf 8117288049742616723476) (lf 1974511) (lf 1974511))) (node (node (lf 122606218076303) (lf 94566926155820) (lf 122606218076303) (lf 122606218076303)) (node (lf 31339772813353) (lf 8855364999165921312826) (lf 31339772813353) (lf 31339772813353)) (node (lf 5839167571) (lf 1022431476971077688) (lf 5839167571) (lf 5839167571)) (node (lf 8523800631) (lf 8117396137233185439766) (lf 8523800631) (lf 8523800631)))))))
set_option maxRecDepth 524288 in
private def p40222 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xd8c6618cab01ee03c462c8da50d221734703866719313696414882b199e1d1c2c98da5259b195c63e4e178f9a20743d5870d0e2e1bc46e686a710561d1c39e92cd25a64b743fe88210e8e1cf4416805100aa015c5228ae91c2e172c3b9883525ae2a3a723c9451c07270c4354da59c0613446d24e078e8e1cf47038da90b9a1344619853918a6149c72352d3957a4b72966c665259a19a43368abd190e020407885cca59b19945678cb1010219cc07885cd191938a607d80809c2f1f843ea846b08e211ec1f88353179d1f366e6882b10521f5439e87cd0f5e1eb440f82b301fe38a40408517959e2bfc01286b70be61a542f6869b14e6145c5478e17154938a64158829008a2b3457d85f30d2a17b434d8a71151a2a8c70bc5090cda195c8d84dcd8fba1f5439e87cd259a4b4c38987af0f5a1b3c40f86d1056603fc0228081243a008c714873d0fba1f543758057105a2ba45228a571c2e3732714c2b3083e0d741344e17889e11345068267144937367148dcd0dbe385a974c0fd01014b9e2fc87b2990719a43368c82a59b4b3496952e5916e217a971c0f306614b8648188eca5bf0d7c04052db80a20cd245cc9bd11712b8e5708ae301014b363ee87d50e7a20b43e68713259a1ebc40f86d109be0bcc23452d981e60202969c73d104220a466d882b198e20b460d92d30faa1f3496c881f0de21c5c3868cd325b61ecc56f8add25bb0d5404052dba5b61fec3b986a90cda20d44e789af13164a6c65b52d995be2b7439e92d90f661ebc15b92d4a5b717b464952d995be2b7415992d50e7a20743d652d7939e4abc94d52d58bf20202969c46b08f611c423e8be5189e2d8420c822b25a30d4c27552cf8cda321a966c7dd0faa1fd4389881f07421b421b1c36306c20202965c34b25931dfc19852c7829e18a2962c435257618fa961c4fd0a654b061fc811302854aae415864f0c9a1cfc95552bf82d6476623091d8a57b0e041bf925ca4db20a43c4926ca577242c48a896ca53b201494e52b9937e256a4cdc7710baa1cbc4cd85a4a56f25dc4a152b585664ace07f8080a563245448552af935e262a924c72f2492241a923c82708f6491a956c22f04254aae3ec8842a553209c2369246a54f11bc8e852a588b605dc4b5493b939224ea927c6a9249d4a8e145832ea54303c406a529f8e861f8c328529d826e0f5a94dc5270dc14a662f485caa4c315442c651cd905a472c22391cd06fe0e0493048999382226294bc8ad10c7218c03951cb905a1d2c16682cf23954a5645588f9937a23e293ac45b24e9266e4cd89c5127923f64b988fca527180c314485b90b62332948c75f0f594a3e3bf87b2a51b267c397528b8ef620ea939c7610ab649ca944c77f0659497e41687e706fe0e0492f8652a50f18140195283905a4a0c3265285905a197c0bb864f0c9a1d2c941c7e7089125ae41682c912d54a06164874ca4ff034c2e6527582d649d2938d27112b549f641682c9093a1e2422087db108549e63b39278a4f70b0c2309279816a0c3293bc9c912c505260898148a4eb20b41bc8497088549ce3be874ca4e326fc4e6526f8aba156401946e58d521b92936c49d107949ae251883ca4d30aac15286d0a4cf216c4cc872e92d71214222485990b225aa932c0b5061d498e4e28964a4c3158492fc55f006549762ab85530065215e42b8964a4b71bcc3715259a4a2273292bc6b30d6a00ca49bc9af126d495630086570c6d494e416816b089149464df8988a3ab4754397524f8a4e1b92926c98b135e2572925c72f12d249264d7899ea48f0db421849338bfe189a2bcc6370af2258c4e48932a2b71e743cb915aa48b1e141465243821604b2920c40d00e623ec431c9a510c548fe02182a5047609b21dcc3dd08490ebe1d787d3077148f60a88107024a088491dc88302cb270c454416382ca00340b1523981c2087291bc111021e1fa291ac373088148ce1b883f2a38f20448e352318d321eca916c10d09fa48b2917c11b245b1914304522b80820202909c6e7242548a611d826aa44f1fd41d9522380ae13ec2a88532a1b7488c86d854121d1434e869853d0a764352869d0dd0a82434a912cd9f0a7a36822dcc5b909f614ca911c5450a864352910c82d05861d3290fc5510e99484615f92108003004400086130a15484e02a9212a43b01541548080a4371e242544f778322065c7bb5219857e1d9c90bc5550e9948564e188d6a4270a340188536a4231e14197520f80ae0202906c7990f3a43a2905c4df05f20d92904c425240f1fd41db520589ae0e842125203833a068c1db48b7938622da00dc05500354806152805504760a3200dc28d00360202493c9c1124d47fe414880723fb1e24249883ca3f7108c04051f98832122c27351f790461ffc23f8834a3eb26d44df8904a3c320ac33e91e0a3e71e2c2e851f182f605fc01951ef9392240242bc857139547268e48652a3db034c19851db8d4e1fbc3ac91daa3d70dcc1db51e98d5e1b3a8eec47123b9479e20f83b2a3cb056421c51e3826e079a8f0c55b0c95477e4e58903938a240a8eec36b0861476e12686c4a3b30b0c22251d78e5e272c8eac9c51335474e27a87f30a31474641281590869271e4e489c6a39f21644e851cd8ca21f9c22351cb8ca2472630286070065471e358878505161bba8e2c80f1085) (q (ReplayFast.packedGroup 6 0x262c4da89d326260ed43ed93310f662a8c3f69332a6272074061524987061fa2841c7f50ded267e11589ec8b430634224407581861c3457386f1008a1b3c56e86a70efe4ca4504875900ea0d4c8ff8afb0ff61dcc2d08a230fde0934360897912fe27244d78901130a239c3718273103213a4275832d08960fec20c82c9071e4bc452148198916121451a8a43057a114492345a18082010c9894075808a1b3c56e932914121d6406186f10086145c52985a100ea28d487a8a2310324cb452182bd089e11b499590831202272426988cd05bd206602286cf15ba030c37893291412294c2d08075146a01ec03e870d00361d643bf86a70a2e20643d9899f14864cac48089c912f21b043f68aa2903301143678add01861bc49948a0914a6168403a8a3521ea288c40c87590efe1c3457386a70a2e49248999331100e12a2899c04100860dcc22f83b6a1eb1d6435387ef08a60da41fe86c121430e3c4b1c97f135e239a40cc7590d4e1fac3fa86c1144625fc229836907fa26bc473838e80eb1684994877f01861c3457380450d9e2b7403d801700ea007428b86bd066e1ecc40c837905921254224874d066216b406a85f30302158a40cca531412010c521844f10321bdc23484d3210120663fa881908d2420426690f48d7b202c5298a090eb21bc435386bd0dee288c3f784530d8225e44be89c9137e258c46782df05761cac39682bd0e9a290c1bc926d092a11243f48afb02ae19240b585fd159a27b4338863e8d7b202c3ac86f10d4e1f4c3f587f510321b04511897912fa114c4e489bf130a233c16f8725057a290c936849515f60fc43fd82730dc51686529932914121dfc061870d15ce1bc402286cf15ba01040218517049a288c3fa86f7146a200c2d087b3103a0ed41b387db06e64cbc52188272656241c482890b135e26fc48a898b136a274c899824d14461fd437b8a35100600fc02293330d7a428416b8e90a6671a9c3e4862126662bea899c6a7008a4ccc57d862109a2134c3e486bd22654cce34a928a8c431dcc98488350c422aea4cfc07b002e01d4164849b065e1d342d680d48b43030c3868ae7008a1b3c56e93291412093451187f50dee28d44018a530eb21dfc37886a70082010c28b87ab103a0ed43ed8373265e290c41382bd2656241c48589af122a262c4cf89d3266220f457d8773106a4c2439786650a3e151c2d085c715194cc69948a0914a628d4521932b120e26bc4cf82bd104e1dfc18992490e9a12a42a3928b0e5e1dd43418a8ca65f11ac23a883d15f54cb6164845f24694926189849b094e1d345218afb0a8e209c15e932b0ee64922995c2bd089e4aa2994c03f00860d2c15f830aa637288c989c41f08c60eba8fac97d137e233a4adc36907fa0f42441c7410f6521d68fa87c88def01040218371082a0ed2061c95b0e761eb4350895b0f9e1f5c40f86b115ce01143678add13c2010401f8035008601f40618dc31b1633c46988db90dee1bd4070815100e6217c4e188831312294c25f88751b6e04a40938385020a0ee46a640c392b61f3c3eb881f0e761ebc3588ae7008a1b3c56e89e100f601f44c4834b14a62824126824b1446105400d93292636030c551887592b61cec3d680450d9e4c4c56e40c38d62010401f803500ea00740228cfd1b3a34f471f8dd1010a054437a86df00e638dc42e85351382166443a80c2a6534ca435d8dab1a5612fc18d8e34a653367468f84bf264f0c6c71553258522376a97fd2ff00e54c8e18a831b08914c8603992ff014d4c7e3bf82c9092a0cd298ec5f30f594c6e01f804501b6036474886bb1d314c663bd883ca62f106424683f0a62b106424684eaa62717cc2848a70a61f1de4375495b8a2e256c57d880725161dec34a87ac9b9b47bc489495b92b62a344ccc77d0bda1eb24adc95b0ce62aea4c4c77f06a61eba4adc77f0eee1eb42e985f314e215244c485a5127e26fc4ad8abb15461ff449949898a3e26643748988933320244c4cae70a4e2aea410c4191016207a367c6af0d9d1f364c489bf127d1b3e3f987130d9d145e3a488291b9a1f34378870d0a2e010c01f8afb15ce1fec3b9930f105a290c4158acd007e011435388210e8e164453887570a962a8c3f686010a12195c35f89791392258c4cc89b10c7a1cbc21787c8a61f1eac18585f3261d4c4620f83b4a61f1c34353882b105220844168a710eae2b3457d8a4315ce28242a582bd0ee61cbc4cf89af12d217b45468aa30cda4952986c9af12fd2f1e23f8bc6a617012406153098ee61b82983c68f0d4521864de886100e54c164a5821f122222c2972c07325ca093a446c9c1111926ce4e289b30f914c0e10f92d7a5ae2242980c0e7044d48564e1888290d721ac90a8342a5ff380c42f52fd9156089a97dc05100aa0cba6d2c1050275145e3e687171b9a20ac414873d1b4a1ecc28b92d482cb059443552f98a6e174297bcb650a4e2d0a97acbed08da3162979c7fb10062fb2978c36b06da2e62477c9bf11dd4bbe3f792ed937e26d43e448e3938a238a975c8a725bb270443a52d7937a22aa967d2d7259e32c296bc6690ce63232969d2d317ee11ec5e752d388e211d45e44e178ff61dcc2e685cb0cca147c41a92590dc1381e4008627249a1b826d2c7cd0e2e20a470b8aff1c5220ac667881d0f561c343a3873d0102) (ReplayFast.packedGroup 6 0x26bc946497d935e26b211cc9bf047123964df88e492a326fc4a84975937e25f2488c91112e925c64888970924b244449249979222265a4a5c9111295265648889da92632444498497392e62652487c973121d23764b988dc919325cc46448bd92e622f24d0c97313b121364e1884c923b270c48e490d93862432425c9c1109523064e088c08f9326ec3e4499d93721f2248cc9b70f91245e4d887c88e5f268c39748b393421cba433c99d0e5d13ce48c84f290cb245c2794239916608e2039c86700e5217e432807290bb217c039485590ba01ca00ac85500292146428801490a7214c00a484f909e0052426c84d00294da628487570fda15ec04f830f048a1b12485c90b122a4d9e4e98834a4b71db4354925a8f8f19c423e815908661f1c41184350e5a1f0c392883512cb272c4e289650c7d10c641384308873209c21c4433904e10ca21bc827086d20d641188348c77209431d463f904a18fa31bc8250c6d18e641286388c7b209431e46c18d4e1b02361c6a70d851b1635386c4812f014404b53178ec24c5a87ac82921e94a8602892a0a61f1ac498753398bd24ce298cc75f263149ee3b3927aa587015c96151d9905a476295fc82d257d4b2e15f92caa51720a4945524580aa4912934c6af24d1490e02092428293014c0a45235905a48d22dcc0570b7148a61529228a4270aac90951fd905247f2146c055051914de02b85368a6b015c29a453380ae14ca29cc0570a7120fe414883e907b20a441e48419052210241dc8291075210e4148842a38b20a48e2426b808609aa327c82b0c9d1936415864c889320b422446539056194a325c82b0c951946415865084871ad412145018d661402377c6b10ddd050e0298142828b014c0a2414780a6051a06ac05101a902de01f80b6825b0104096414180a60502368c6af0da11b5635786d48ddb1ac437646eb8d621baa374c6b10dd109a6021826884e3010c138426d808609b2137c04304dd145602285148a37011428d4519808a146228ec0450a3911064168440888720b42214445905a1112223c82d088d1b4e35786d28daf1abc36b535780a24d5a998c04326611b3e3ae86cea6531d84994529f90564a7a8e9c04523a54d8e41493629097212c00a53659052201c9b1c68310754d8629b86b309fa1fa29afc7e9023a4d763a28743013a495a897d12f2156133c84e512f89a2134c897535b805e009c2b15359837606d404780b6a39f1dcc371494390461ddc2d38835239e250a9abc0f30b5a025e04b80d4a6ab0b2424a83308def1ac414586f6a6a720944138c14a6a31fcc35786d1103e0abc99d534fa69e19cc33c8b52a69f2d0c9a6c677190d10fe21f874ca6971d6412682dea69320944118ccea68f1ad43a2826d06154d1635386a919a54d0e26890a4a62f0d7c98b5341899e134c85b533f8ff61ff465e533da386445435d91b0a5f300ac2ae92f8a677109440f53398efa15442e653378836020299acc530a4e3102999c80b0e2e106c40f4f7b9efa3b4c2ce8f7aa66301e4011826ca65f3d248cf859d233543268648f110b3a432a996c05300aa0fe281dcf131f9e074c81d531ba0823f540e98f18a6331df42f487b2a62f1df42f887b2875f107c1d7531186a64c42989c9c712f14c4620c848b046613aa935c80b262d47ae11784ea9203054c920485b90b624028eec6a712f22384360838f0de20fec40f51338d621bda87ac807263126d6403926c91cf239c468c9af11a1267e02080431a7636d41c58df49317117c02080430fea47aa4bfc77d0bda173a4a0c89902bd20667e48f0d03a640d237bc70d10124c3a174c2e90e991af63be85ed0f65168638687790f5d030e30186690c7101d64d78940803701143678add0d4e030c378870d15ce006c3e787e50e8a1cec03a85a114461fbc994835323fe282457d8759049a1fec3b986c112f22724480898510321b8c139832c8b430104021931080eb006c3f287cf01861bc402286cf15ba0104021851714a64ca45048075146a1684511881d0769168612690f480eb282452987d70e761d143f287cf008649ac37b8afb144609342298db508d212546db844908ee05ac4f6401b81861c3457386f1008a1b3c56e8041008601d43bf93291412006c1a991ff15f6168498d87730ff6208c3ac86a70fde1b044bc89c91202261440c86e304e60cb415d82c914860dac22884310c4311f44cf45a18082010c126931a803701143678add265228243ac877f00ea030c3868ae700f600fc021807d0a2e294c31086bd14461fd489986f7146a006c2d08a43057a11b4995844f22063a7487d89011392069c466910505be15c419b8a71065a1d2c2ca46bd94a628243ac86f10d4e1fbc87a84530d8228d44bc897f101649ac35e89c9135e2bec19b8901130a239c41187fb0ee61b8c139898b065a0aec16491dd1485262e24a8a43099e0dac1c7462194a64ca4504877f00ea030c3868ae70de201143678add0d4e01040218517049a288c3fa86f7146a200c89985a11486209c1b6846d2656241c482890b135e26fc48a898b136a274c40e83b50fb620f457d8aa30c421fb43e445a185920dcc2d09234a267030c3868ae70fea1bdc51a880314a601143678add265228243ac877f0de21a9c02080430a2e11ac8998a43104e0db49958907120a242c4d789bf122a))) (q (ReplayFast.packedGroup 6 0x525e267840ea92b041c09354938b5e14caa48c88f291f4854093548d84f2522e46088b4a91322f44445487878a08dc13c548589ea473c3858518a9030214a4054839c0621daa24c125289204ea985c08526155206060948110ed226e08481610276224444d54819c06028aa3fc08d01da0352a3ec7e50fae0fd2a3dc2ad04d951e6157826aa8ef0da41fe838ea8eb202c1f854738d9a1472a38cba516fe11445fb546f973a113c5b9546d88a611345bc546b811a02daa34c66327753e3e06984a89cdb3e3c7c282d71cd9519e30487e8a8cb180c2ff8ca0a8c7042409c546181ba036c851545f81120302a2ec0e901be3c2a7c4c039007a00ec7c4545b87ba051a383c85f12e61c1aa2cc911112d515e08e8032a8ab08dc127545385ea09aaa28cd47071a370aa27c5ff136551362ce862ca8870de4a21544b824a512690a888ea88f074c788543d88e650f2a06c2c9281950b614e886289131274164926d0fb61122221c48908b6110a24cc379093250b4a174443888611143ed8741107950463ab9410a88b0dac2268432a8871254a20c2c9089150fe2a5857aa87b04dc4029436a8070de424a9402a8770a2c1fc54398226050aa1bc3fd06d20f4aa01c2c9280550d620a9424a8670b0c2308440a86304dc1e9542f901e126441e542d8e821122a14c3790fd12ec63f89429176150ae12687ef0d8150a63f68bbaa84f1cb421c47c38f8620d2a12c371244d4e061bc84832701508e1b884150761508615f830ca83f0afc198541d857e1d32a0dc80f09461e2441e541981c2029aa0bc159086d5056126838ea827180431c54118a121b12a07c45f06e64f12a06c45f24694fbe22f93eea81723d43e453858fee4e12a04c34709d9501e3fb91e8a80b1c9c31b54038892066c2205401811a00ca9ebc78927ad4ffe40486eea7fb1dcc9f889cd23ed4ea63f993a8a7f70d1c27453c1890a4f029fcc0e9044d4fde09b85270c594fd613386d0a7e71ffc4b3885925da274438f91f6a7e31aa440192eca7df0dcc22153c185924f029f6c0b50ece4fae15f834706194a5e94b821ca7d3218443c53e786da4a729f2d3a30c51479e3fa91e6a7c71d2c18653e1826e201494953df86da10ca9eec8e90f914f6e396863ea7b30dcc1d9539788c24e5a180c3010e994f5e2498842a7ab099c3b286d6a7a71d8c28c53d1857a0dac21b53cf889e0af421a53cd8f161d329e5c43b09514f262aa86610ca14f1e1b987e8a78b0b2422353c3858648d2984c55526114ece40493b2a783115c91a53bf89f214529dec48527154eee3b380b50b254ee63f892eca4e349c4314496b88b625aa9dbc6e9276b147c31353b38e164ec28e6c17723994ec63c286e8a75f08fc13453ad82ee116c8e653ab8aaa19740bb8650a7532024385881f0846189c28f86e90dda1cc4922823b0da14e9e27a8532a74b142430b8575126e254a9d1c95f13394e863e289bea73f142c4928072a73b208c23e836b106a26cc4e5539b90b22672946c50925194e6615b8718a72f0b0c223539588be111a9c9c2b3084926362a68603130e263493192b712be18fc2d481d30c594e4642f88c904e94e3e1988333058e0a329c6c8dd10bd4e2e1648440a71311f448587c69eef09347bb53878e6247a292ac75724a94a3632b928d13594e1613383b0a707272c93189aca7030b2422d8440a6ff0a8c14a89bca6fb213443b537b812a4a829bcc09501a94dde2f385510b8d4dd63c49373900e20ea9b8c351069a02028eed1dd12cd4dbe3c48840a6db0dac21c536b8d7e4d9630b936392aa26029a3c07512d14c8e15a8080a643152c31b53098cba192a97cc78726c5490614f9240a58b0ab413852c1856a1c6294dc60106b7153431b435786b60d5c040528d8c2e25444b3526590be23741a152558a121afa905c787107548163c39364a3cb24fc8eed2b90c4d172639f85c8a39f13d429b41358d2220ea098c131026a47264258854935b152c4d64f778fde477270bc8231c2d381e01b93209b4b209c962499b8a92266a2bcc8250af1276e357934693b3007c97c49c98d52381a4e2d32d2581270e41591c89383200494d49bf904e47924dec6a9239d26ee41693229373012c6d249b78d524c224d8c2b31c51030e41180c2935f1d9c93249ad904a49524d2c18b1eed264e1579204930b03dc9054435904e10d235fc6a70d7d049601c81248dc31aa4370425180760942129c03b04a5093e01d824e8a1b00f4286450b807a142a287c03d0a1d029601b80a4814300dc05040a3806e028a053c037014d04f6025813c8277012c09d4139809604e205fc049017d030602480c0818b01240624277809a09da13cc04d04f109d60268274825300e40944511807a144213dc04d04f5049e01c81268a57013c295452d809e14b2294c04f0a5114be027852e8dc71aa4371494f938a253a4bdc9c512f5245e4e4891690cb27244324977939226124abc9c912ad23ae4e488ea90a326944284921934a2482463c9a5118d22ee4d288ba90df269443748db934a236a43dc9a510f525264d28948925b2694496484f937a213a495c9bd1325247e4de891e918b26f44624891937a2242442c9bd110924564de892a91eb245447a48e9922a23a2452c915114913ce4bb84f292bf25dc4af495592ee255249cc9771271228e4bb88a29347) (q (ReplayFast.packedGroup 6 0x1fd4365562581ca15ac0515623810e028a981c14d037e4c0c09d559f856e0202a48c14b2922567ab10c2a90849587e0f69438ac3b0214b0dc0d901815866389875d0f5d585e10e929508195856082923aac2707dca1c56118c4a14a2b07c10b0406050ab06c49b28fd582e158920eac13561c45349f393e627c404048418f0e2102a4dc019004202024b8c23f07050ea600b801f01010e661d483990fd11966443888b242a21bc4b888a90146196410f80830c5e526ab03c53d0b361782a4ece03293958162b880a2ac07012c0df9296a9bf537c0a1560189ee146aaffc9b3130e1b92afec5890a2957ee4048536abf3013c278939e87570e64136439b825a0e6c1d587e8abef072cabb55f58bde0202af9c7830dd5529e27a94a6a8e7160ca3955f182a25252af7c09101261d32af6c039044e22a4455921510c2001c09355eb8b3e073c060553b854a54eaaf4c59d0181579e03f80b700561452a47c039291d579627886df0a55578e042856b014955b63b0956cabc300fc07a80808b5b16b42dbc5b70e99577e2a895dd8f16171aaedc4f90a354b369668cce8b8716ec2e1874cabb30c5418f874cabaf041caeac613299d574e0fd94388aff03e42bf8093016d0b96083838b02490b7616e871d05c91b2e365923eaba31464ae7c02f025957360a68109037e4c0c09c55cb822e050aae4c291046e094aae3c2b7055e1b422e0c5c126f157160739296a477087c91d8126ab8717049d355c1811202faadfc97b130d56f625d84b11bc156eeadd8de1099a37d2addc4c3098e3772adcc09524ad569e3a295a6ab6f1054abe55b580a60154a3e55b3863251d2ad8c0cf013956be23c8b32ab5b014c089925702d20502ad5d5931b6237d41c68d36ab53036c69155a7861e51ec18655a5924e14aa524ca490a12293aad1c38902a60492ad0c14b2b3f041409c5591ab1a38fc2a08e4ea64b56449928dc2a8ab0e34a2a559d808600fc187559b81c2566604380a0a8f71abc35a947aab2f03ac06e8d22ab2b0e345d75593ab2634ec1c38d30ab270e241c58db4ab230a7414b8dacab1f00f401d8db8ab1b15142a18e38a5cb08dc972558b81c203a4680549da42a5272ac4c039007a34f26edc3a72af90cf63cd833c9b8b37146f882931bb5371615082971b89560e3d593989747038404395829743268c4838436973f2e845d18509173d561e96e80beab0b038404381bf2b070284ac0c165043d55fe453888d027155f635786b52aa955ee8f788e0aaf31aec6ce5577829a04eaabac04f0096357aab9c0cb0b9955c635786b5056209b29b5c7570a124daaab7c5b528fd55b61af87b2aad71abc359851893b701ec03f80f901fe276aab4c6af0d624e649609550aacf25cc42f55658d621acc29b556381f21ecaab0c359056e1ebaaafc3c51a95552e020954aaabb272c4818432aab71abc35880790e314e369c6833aaab3393c3ce8df0aaaf48fc1965555855e09b2aa9cd931b160e2c6975551aaa2364c2678d8eaaa313442698ddcaa9f0d2c3d7554d856e1092aa5c10d011e495aaa4c17502e200ca9fac7f727e9551e3988739066155161208382aa871d948f4554189ea1462a9fc8a9242a0492a9ec2a9051954ee11d8268aa731b5c15891e8aa6f1d8c28986d6aa6b1d9c187553381ee03fc2c847a38f521e8c3a6421580a6014410a552f8302497ca9755318aaa1974327552f83020b3c224525f8fce497a167c74b059a0b3c4e1552d8c0618faa95c2af04e154a6016826caa4f1de438687acaa4b202c1f95523849a4f72a90c6950f6f0d8c3dac7b70e621ed298ec75f2639270635489c08c831f9c320864523961122a8fc7970b4954761b48805122d497e329856124bd4bf643092fca853202ca14551b8eca0c32a8cc5490b4950a64169428aa2f156c2e3551581c60cec0508e0311ad544e19c82deaa231ca421789b2aa1f1c243bc87acaa1b268c48c53dda8ee0da49ee550ba61a25a2a84c6bf0aea541e49c8980aa0b19fc41d5503856209c2a80c0750b4953fe0ac94448f731ee43de92b90c5153f629389c8a9f720a440794f986e21fa2a7bc2bd086149862f39260a9eb11fc8f154f384ce1d9418454f186ee04ac1d954ad8ec616342ca91e901f252b2a77c6f30d7d48ce405841524654fd63b293f4a9db53a40a154eb8e2e006c04054e9822a045ca7354a7a94e1452a73c81710261fa2a72c38b049d538e40e881b102a1bac1ef94e1828a537e08b81150fd150762a8878b28395376498887ea9b70b1c14494d98f0a0cb2a6bd3ff0e31165e2cb87370b1d4c1607493050bc1535609294d3880e534647e8888a99f14ec2788127296a142aa66c6df04ed532e00280a2a43f146428a8763243d53264608274a98f00dc0728854a91f523c42e54c58e721d2c2c954c3874e04b2a60c7f70dad173e49888968b9317242e754bf809e012c81154bd8f02210a19ec85f11ba0cf2a5dc139002609d2a5cc789094e2102a5bc7310e7e164aa0ec767283952d6492888aa9670dc4a3a54b1901e20faa57c8110f0a0a2c37545878e6e1d2c18443f78afe161c3a643ef87ee1f6c1f754ad8e2a0202a55d2af123151ae076946aa95313d428a54a78bce14caa52c6cd0a31528e08c87e8a9430414093549f847e09b2a4ec125001a0282a4dc1bd030d52661f083d90fd1) (ReplayFast.packedGroup 6 0xc1a789cf1303c23f3a787cf0f1f960784861572b82265962b94cf191faa07848755727ae4e402c0e78ee6ae4f072c0e38f40a5c34b8485b8fc903c23c32970d2e12002073c77257258cc602d40dd5723a06a42dc0eb8fc89f033d7c7c081e11da54f0e74b8e5f03c239ca22ec45d278519be300866f0a9a18fab90c1cf1dc5497e1648444859f0b3c92f8446ae3f1f6432945818b02162c3a6571d8c025c729b4d30d126e4da2b8ec54b0c794e6e48b8978a24f154493f43cb8c021fb435385090cae0f2a27bc4f70e990f3e398873f0b190f2e2a5901b224e18f41e783cb27355c6e385971990121baab8bc1bb01ee4d62b8acf3f2182071c804571384be00cab31c4952cc55c4627b8514a46b126c91a570f80e6252c2f0570d837e4292b85c7f30e164ecc36886d509ea1d8c28a55678a8a559ab84d229065a0cd415696f8ae0f1bcc67054d985165362a1dc81128755b3eb67864aae0b014c0288212ae0703fc1b244ff89fe1822941d2830e96193ab80c32d25420cd2b7fc75505c15bf62cb8593008a4972372c7750a4e263437256fb80561822b7cc0f106c957fe40286a90a4e57fc4ce83cd12be18b2b7bc68501a60842a9cc6d72a7209a29c3d3870dd15bd695786e4ade70de4a2181850c0a27141438032ade30de424b8448a4ff1e2c93f56ef8592126c22456ed8ec21ecab75c37104b65b8291ac2c924695ba606585c8adcf042c0a156e5816a5b8e11681b6adc30b1c14382428b73471c96185b90ca15b7e34096dd8cbe5b6eb6a95492db3193432786072daf158401956d58c0a157c32556d38aaa02d43b38594ada3096c12156cf8fc61d32b66c16b2d970dcc9cb56c98bea0202b62d6c52d8f1f9c32556c58c9e192c3e886050762096caa456c38ec25b0616183089743209c5d056bd889a1d44b5e885b29ed5afe403883cad7b093415e9512ad770afc3b0874cad7314cc8e356b78bce1544a3456b58cbe4732b59c379088d5ac635087b4ad5308bc24884e8a9ef0dac22894f68263012c09855ff8d5257faaf6c1512bd9580e0a69602a95b1fcca564e178d52385ab3dc7472d5158fe0a8967aac2b0534b0a55f98a7657e291dc151247553560a994d4a9c71ac4a71498d8cde26329f9c82327e54ff641193fca6c3015c9b0499b8ea6266a2bcc54b0af10b1623382c4a6070424981563381be58fa8f3c67723cd54460a69632a9eb19dca7a472b8e5654429c4c67127114a363f6928ca47b00e491e56ab86da5aaa974c05325d10b960a982e4ac87037cb2155e981be57a2af5c0df2bd557962a195e4abc7037caf1545585225152ac2c14d2b0955863b09560ad5f0544093548181b25202a66c2972999539614d94e490cb1aac43242398d5a08e2279c6ab09e55a4e07b969287570abc1d549db8e66276aad3c7332b4d17060ff85c0a9671054a5949c18eea2702a87c75d2a1d4c2e06c930aa8a70ab4a29546181be5182a2ec0eb28b94dfe3fd937ea7db11949f649bd8ff626f24dcc14b137126de3fd89b6a45f13e4917498585662612ac3c0dd0682561c46a54bd901a52f29eac7f727a9145e39a8516a453010c91456ad8f16034c19a56ab857a11ec21856a9a946026c0c352e1838e072c79c437786ee4b82b53d25d257a05bc22356a59212216431e56a386965082b50c80725155a7e1148080858b1fdc13389af2a6e0b14160803306ee04ac1db569da57610dab4dc85710695a6640886eead2f06240c88100ad2b0acc0405693855a0bd41b25691855a09a2b25c5152c961462b47c78b28fd501e134940704d55a3614b86bb2d1708dc12856898fe61b42b43c0f30b6a5a160ff9378ad071cdc2e656818f16172ab3fc7610f61002e01e891f10c2002c285567d8e821d2c2e8567b8c2648eab3cc491065559de0128518aceb134c113567383825702b38c227115a236c19d566f8e621d04184566d917a22bab35c8db1159594e07c9652acd30ad49595667813602643a656098aca52a29e3c2c700654ce62c194a8a5c30dd40195221806209aa4e1d609043d060e4e1818300650f5e1b683d725c210c2647c82d278d3226396872500ea4abc2d287970dc12d763c484a710792d569cb9221168b05cc0b792568f7f1d7c2a895d926710cce1998b55168a199c5ae4333866632243378cb2866719d43358c8e86570ccc3a0832a8e5f1f043df872eaccb33845f68cdb2cbb1c2ca5751e7acba53d222bc37308ae479ab2ec8a513a647da9e9d3d30b25163e2c785930ec65502241c37909065972b31c379271553be3a894eeacc303bc9bc565f86a64b22b2ec41907e552460829490acb71504278859b2c2152860a594a0acb30f740a052238b92473ca5492230f061732b2bc515295213dc2e356559c06588ab29c583016d59461c5840b299223daab3d5670e0557ce29995f30a6d528e08d94a2ac9f15bcb26c08501b2028ab25c7630da15926318867aac8f08dc13a5645807a15044315581ab02028ab21c0892bd1590640a881b246d58fe0ec95e8aadf0814ab7563d8b6214cab1dc8632c7322b410f45b7a8fe4d5c2db56378b6a03cc06a5635837a087ab19c1bf043d58c60439624ac5f229c10f562d857e0c22a68d4d1081d0c461c5840e860f0c1c39c8310ac57173c296553faa7e087ab14d2d70449589e134954304d955feabf821c8d97)))) (q (q (ReplayFast.packedGroup 6 0x61663548276b0af1ddc3368834b0ab1ddc3398834b0a719f43515851857e0cbac27c7370e7e1ebac26c81d0f69612e11984ec85ef1d7c94742e785ce0bdc3a65849868e5aa2c23c2b125a9611633185f30d455dbe35385092edd610e248820eb08302b42ab8592a4bb1d2419845138ec649742898032aa371244b7b54c18586546a289c5130b191fde3fb94c0b07f1dfc3d6583da95246c2b8fc02102591a26344855b2e3e482ac1dc7610f5d60c63359830b0731cfc19750bd8282052485e46398ce218e29f9c75b249518e69f98638b06f014c028820aaac3141c97e53b1a3d252a49d84223855e59bcab042218442019c11149898eba2622affc7752bfd60d62f49290adeb5bd44ae5833904e0af4b98c5492e6160c623c836d104e18040ac974f0c7e26fe396872710ea26faba7c47906da0564ba748b38eb222cac17d22907e960b68fa934ab0570cdc1fd84eaa6274c4c362557b86d60af412684372af60e52c14c47d29ed4a3e1a9928eb04f11f4c1394f70e3e21d2c13c47d0cee5f6c4e58834b04b4bb4c11c9670c6d6086069878b24fe607e3a58330aa1b208c35487732a19607605c8334b03747bc4bc581986e210441f8581786a60caac0ac0d30425604e3b2923eb0231d04186580f8ec20c2ac06c28707e1602e3f397650abe194ab6bd6d52dae192ac04c1750ac2194ac03c76106195da63549768b00b118c20884e6b007490c0d856d38cc25b4ac00c2bf068e5362bffc75113455ff60da81bb011e061abfdc0ef01a95fe63e786af24520ec2bb2c37b2ec95fdea3f832ea8b31d2c2af85612b3a00ca33dd4590cf55fd62ad868b0c9d5fce1e988f512c15306b8994c0afe3240c3e291d4afdf47bca7b57ed819a0caabf5c66d253550169319404afd3147c8e357db904e240cbed53c7a53e4f1c32857e790224c3abf2c85706b55f8e3ac950ca5031dfc94057e182ce0472b5dc77f2d751efe3df9318afbf20a43c49280aec7240cbb157dd90521e2490c520b8d12482abedc7c5136553fe23794feafb311bc21857d782d6510abeac5550cc24f2494f93c78c0a181c9e3874ca7170dcc22f938aafa73d1c80881c721995f462f485510b215a9e1a59279857e49e25aac46706e60b0c5aa89af04b65a9aa25c1050296512abe7c12f0c514e2e24e938a8dd31e0437456a5857a113c23796a4aa6b1804a9a5713808a010c36b54c1ae265302be6c789094e210abe5c1d707a54a36300928caf9301dc01950bd8c0e4f22747ce8f217e15ac85e56e184ba5b82be3c2bf283e5c04a3f823b0615460e2aa85929d73460c2b58eb8af8b05dca0754698aaa51a2be1c6a90eea15344d157c189425362bdfc16b27dd5ef607382a12c755ec628c8594af571d0c3f4575782da197c340864d0fce54c411697ab2e0a083cbab96df248606cc0da82ff2dc25ec2b72c66308ce5b92893c685224d5eee08f81b2a70b119c9c257b986ee1fa2bdbc7f506e2105491996e707695ed62ff93088b735ae42dc96d48f8b1ca43e28430af67212c43457b18d025b7c0b6822d005a051410757afa4520ed2bd6c6bb0a195eae01f804103655ea63f99538a89b04dc402944d03d55e9e0df9580a72b0dcc9ca5431900a50c2bd2c1812de15e8e2a285e0a24f179c893444589361112bd0c3732ddd5e7e40486e8af3b126cb7b579b8ec65a22bccc1d31eb15e5e1fe8390af2b1bc4a57579382ae5112bc8c05500ae1bbabc7c74b0615231e13a88c711252e8e0a88ba29c8f391c2f0578d88c25ad2bc5d71d038a26b2bc4c7650da55e1e0609785a5d6087aac0c08701c25602bc1c76323d1512ea258138aa7f041c0a8953eaf03056433753098d524c22bbfc37b2dc15df62ad867d0c9d4926017803124914f1e16593c6aef7156c93f5779904e0db4995880510e91e3e14394b28aeb14243f686a70a96195c3a9930d126e268c92a878f0ae9508e3fa9422a8771284a1d4eb18aaa3ac2bbbd2af13815dd60648100aee7119c05a94c524f14f7e23693deaee308440648080aa0f541ca1f576f8c2e26764aa899caedb158c3a6576b82da1a0432657698eea499aa1fc657287d5d9e01885132a715d961be8032aec7055c21b56cf8f16156c33e96db058e5b3ab36d66d043d5d863c5855b0e995d7e14583f0a18b130426690c49d63179c33e95dc9d5f3ac42b48eaeaebb1284b7b575b8d0205b4a98569dad3a5c72babc22d0d0205b4bab575985520caababc20f0422490cba1d46b036554d6ba7971ca613200497652ab82da4aaa943c663016a54d2429c6632dc905fe45e885282f71a1cba1930902fe05ec94356d186ea5b42baac781101a1baaba9c10d02595d460918390ae9f209c4b3896d25da4ac43948438ae3b195cb8e498d8a4e26344e044f7858a13da925c6570a96492aa9ac7670e8252dca9a959d04c25b22ba6d0ef1e3a07847ec56d185825b42955c67f0cbe4aaa27bc6af0eca4f5427b9740ae9705642a68da4ae935bec0c35747808600fc1835745830e04340dd51c58f12128c8e256a58c02056432b854b2d4a4742ba1c67f2a61530628a94c0ae8314549ea573f8bce5cf62a88592ae7700bc0c35739a946061ab9bcb23089e2c1a759d1730ad63aca90bc75f242d5cd607b80b6a497492cb8e5733a14e40cc0eb8fc6ae631d6c4d1572f84b60c3ab96c191074e) (q (ReplayFast.packedGroup 6 0x547c4e058f18fea010c02083b4a72b05ac9ca47f78ac215543fb58978aa2625ac77c2990676236445c88610012093a2d6c04d0b594a463bd9290b1db180c0ac863eb1d718fc4b688a503d5601633185e730095a8e3b096a2b1d316340d78590b1931554c6458e78e961632c72c6971e3159862aa875f0be663228cbc1ef2cc1326e4199196968f326c5a48669168d326e33886771935638e28f98e18efa171ac6fc2e301c60b7ac6ec2bb2729636ea578bde89cb124427258d983321632c6bc77f0696626a8f5c48d23d51a4e32986930ca163561a987b485a71cb416958d3857a11f421a45bb8e9616ec19a58d1a5765e02c18c8053061633e3ff8834b19b180428486570c39632e34285c8b19319842c658c78bda1a2a3e1c8230eee15244d18907139e1f0c21858c588be48d2b7ac12f04e65bd431658c390460db443a9246b097197cc02c2330d455dde37989c0a7cb209c1b68137100a4f924c6c80113195d7e37991aead3703fc2fd55f98cbe4782a5dd77712d152c611786850bce198c35152178efe485a5aac76716a91f2e3e987cb2ebd52861159804a65f118cc254b55a50e2d52972c463256b08cc27351a38ebe4a0241fc86311f6101a061c6692d36030a24fc49f0d0e20fa252c6870949467e6f7879d1c99466e3bd9107900e54122bdc7130f690b4e169857a9f4f26b4a8594109d7b14dc2e349dd86ba601a4e1c75d0e2658643d692b5103d2246b3397388f5302540c346d38ab66232252c4a5296116de1b487f1136516b614892e487b3224446294ba874b021405f431589a612fc26584d1042e12ac8a4916d23020c540de83a501ae03dc0788ebd1e92084404281931f4e05444e143a5874a085cb8282b307b248ac7d343d9a33e03a410b9705037a0acc01c8151043e229c45692dd07b216b4c6391950a8202040218319220e4494148804d10c516b6b8281bd1e9203149978081003a14ca1ecc8a725ba06f4159859901a63d240608085010200fc75e43a5842e5c140de82b31c6638c41d2898506ca3af415f82d105f603849158fa702a2087c4548e030142506404285651e9216b42fd43a5842e5c140de87ab23461ea41599695245601140218035007e3e9c8ca86d3220e3af40a886bb0a86277414e80e12c750c5625f84ab09a245b4265918109a6452415998c31f4e054401c83d9070a119c1d09107074a051c809804b020a04944408887242a230445d88a9062a087c0e38f4900a203c41b28319224a08dc14895c904ee218c37a808123461e9c00d43159c6638c406b80e901c2036c1b2919f1d7a3d2418a87a90b6d0e9625f84cb230213448b684ab09a645241ec83a1074a117c23382b331863e9c0a8821729423af407095f920ce066c8cd97030d4557e61dd8e331c62573480983e129bd466ec228ebd220e3e9c01c81b323421a8c07f85ed0f561ea4a4d83a9234652bc3688187053a5b5428d8535232a466c30985712bf15286159803f130a03dc0d798450d4602dc00f92d487b30accc61842507b23af496bc2f9032e1966a21846887b3202c1dd8fa702a238cc71880e1318a066c8d083d92026206ca5192d7038e3d24c638319232a0fe4309857106f21964a5052d782a2087c96b95a0b18f011402880f12d290f6640583d907be2712c62c0e110160eec7198e3120ce5734809881b29bd630e0c983a320ce10941dd81a91d7a0384ae696e7202563060e380db2a224bacae058bf88c21112c5ec1d71ffd62ee07b8364b17305acb775507a4aa1424a8358b78d524f72a91c4532a4517a62f4858cb16b04b40d84445859205ac22258b38ebe5bbc3f292bd250162c60bb977ca79b0b249e6435b8c06199c1ad58afa5fe566ac4dc75f3135523e082948ea9e7119ca7958558a96268a111c35904455fe63f297f8a50320b494057ad8a865eb290cc82b24315d9e3b19766aec320acbb052179056485ab19c0892c655dae32f976ab0031ff4c2a57d189166002a08c7ed28215dee3af97d0a4ab1fb492a468b8d165deaa15c75928550eae11f83aab15b483c04080510b9119660708658b1571194a04562d868e58b2272c22b09c942863ac942b049a4282c54c75f0f5d629e9f88866b14b1a1c94548df932a237a9fdc46527f55f1e1a597c6a39315242ea87710b4e169405d80bd2391628e23298488dd3203437458a18be6627e2c985970aa61462c4ec77f2639626e2f987b2b133259c4b692ed25621ca421b58978bd2171ac4ac6872971624e2288b96a43720ec90d883eb12311e421c588f8c0217fc659588d81a647cac45d2b1086d62260b6820cb08f1d84b5d82bf26520d2c97d87af0f66611c2c35449820a5122c43c44d071d621627a851aa84f240c9319426aa9f1d843bf954eb107032c08058818efa172ac3fc0c701395cc63bb9730b0fb20ac3588785243105fe01d817f2b91509ea13863eb0f7209c15e8755134561e62f698778d0a1a8ac3ad357259561ce10081b4a7074e0c41a57e5b0ae19b4bf25871826e2e22c37d46b2e6a15742e6586d8bda614ac32d865174961ae33b8cb0aa3708bca8d51c98a424722c34c49123d5619e95889d3121221643018669106a1c8c31f42f78be60bdac32c46716fd618e09b8b42b0c31dfc197585f89220cb2c29c65f30a561762f6867d2efa0634351585b8ce630f2c1ac77d3069) (ReplayFast.packedGroup 6 0x341c71f87430e661644727856b18f9658e62c881d32e6658c67159738d5e37c4ca88cdaaaf355e46d5596389a61e743cc8e4f0d4236aa063c81d13b61f5c3a287e50e661f3c22580c7076e4cec03c807d05660c24cae9962b2df13242658d8e82fb05e40be9256818f1ccc2258745018e0acc18480790082657421099638896658a063c9db0d621ad4146842532de04ac225804100ee65743a297c90152276c39d80c726ba65c60b484a9066965be020996d95fe0202cafc4d7065965763a287e532bd654e1a394eab23f1abc5e28c23068e647aca5c4cb1c19652639d87450e660d54cae832eab071abc3589582acb3526cb2c5943a856606ca7b59278d5e1ad4c93591da8a21aec2b48dbca8a333f42b78e38a5cf363c16a8d9893b75144c8e8a5914b665244ed873b0e664aac1aa92e6b23b1064ca955638e761ccc26f87aea9d764745e2545195fe650c4ed873b0e665144a7580f72ac55146ca98415178a56dcca184ab3296276c39d873332de5144cb68e26b2df654c20a8bc515fe650cca5954b03521d143f28e27088e1134611596da5ae1ebacb3ccf91c2215ac70d5943b2ce12acca995b7082a65b44ed99532b6e1d143999943172d65b6168846932c5659e3eb87e5092a4cb4cb3595d81e61ecacaaccef1b1e0b5c6c557c98d6a1acc03d97c8b2a76574ca9955132a965a66a28e0507163702686cd491a1a071c6b559598fc61d143f287330d6a1acc18581a90156065ca2b5955b2b23162ca9d95d32b2654c62c99551b2613146cc595589966552ca9c9db06966564ca995b50fca1f3ccb4846931e20ed40c9812b035264ac9ae596b9c0a13446d35969ab6a659ea218afb168965963f287cf08d2067c1da59638d5e31645cb8bc51846113cc8e8db4b2bb276ccae95b5069e03ec57d8080b2c32e5c611844f18b1657e5a28446b2bb56d4cae89dab2b308cccac595d8e761ccc3d987af01fa53aacadc29b053e36bacacc9db32af122c968595589a237d2ca9d95313b61f5c3e7881f008656d439d86af0d6a1c5cc7c956d0101654e4ed80432b6a1f3c99992d486870a7c0738342b2a336bc35d8de4a5bf1abc35a8043055a4b7c1354dad9b5a1aec6e8594f968a1122ca6c73b0e661eb407f9336b2971bc4ca4c9db0e761ccc3e78aff15f61eb43d793332565651e3eb87e507e60c5ca3e5579aaf2362aca2c19d03124d72ca1c34b06156506b838cdab23f64745cb84511b69647666d824d172d276e4ed841913b6647c4ed87d70fca646cc8e593f87165352371c8010dc564f601d829b25f963f63a1873331f964b635a86b3325964ee1028142a33f1f5c3f2848b07e5276e8cf881d13b52ed67208e370ad633fa5d5cceb1ac215ac6ae49db98b2467c67186af08361054adb8cdb2ad61d0c399993d1b8638fc4ed82d1067209346f88bb506ca54cc2848baa93b755ac71f87430e662bfc57d8cab172e020428489db327631f2c9ec6b12e0d64eea999558b27306942c6519f99c61f5c3f299173262646c1f883f50d621acc29b993b233e1a74c9c519f8e761d0c3f18c592aa21a5c0f9864b0b8e0ccc8cf593b8d4264e6ab48c58b26f1abc358993580fe1c62c99c6b10d6614d2c98c6b10d5e64be9609916b25b552494f4c558d5e1ac462886f318a964ae3eb87e506360c641f855bbab7636646c984c11b1d64a635786b505e6649e156826ab24b0ac438c592386d61fbc15e824d2696239c1c758af9b3a33f46be80e102a262bac90d4f10156495ac8fc7cf104156e608995b8b23b122c1f8591b8d5e1ac4c8cc2ab0e31645e3eb87cf103d64066fb8de3099a366a880c38907164402bfac48b09d55df639c87410f5d5bc60a8821ca6ab1dfc9aa56d981965ba407e8212ad071cc4b41560b82d65bc29bec7650e165a22955c71701014a668de8f590b3a46e2406c77d00ae01442a892988ddb202438586ec8f031e0440697908b571df439b85ab0f5947c629b988c98435b548f896d8981f1c34bcf4bff8086582a4adc145005e14ca344c7ff08ea256a2b9c5730d12338c65f86770ce62d9c64b81811513197cbfa4a4d95122a1c01948418cbe5df23c3d37d01811a2632f857318421a245ff8673181d1a262b98c212efa303c33b816d164115ce2b984a710822c843448bff0cea303a344c7870d126404afc4841893a15ce2b98665250915ce9558b21181e199433a884117fd159e2b985671345292e5258a4d01015e1e0429786b22b0f1413c591382160502c88c17723b1643e0fc8148b03b09ccc0e49019396240c4e688e5139e23449868759057a0dac22894f70fde0934a15924705be0e3cc6f839508e21b142a182a11201475e35391d6b0cf1ff4c33590db1ea273aa82c7892a094f9e23c93e6b21719fcb6e54b983823d22346c68d29716426334860330ce509c21c89cb0e4a20d2c83c7fd0cee20d2c82c6f11381493e400924eaf731fd441587430ac25ee2bd5c82b2f56194ac81c7fb106964063ec864510751fde30286070e6e1fdac7fd4f723bf477cc0053b98c024ee2bffc6a72ffd63f605685948e5f1cbcc2b58fba52a089a459c6a7104e0af445944fb89f614cac7cc2b104d53fe61bf82cd08913cd679a81c71ff1493e3ba924eb1ef05ac4b558f5a61a5042c79c08f0065547e23e8679106947563ba85270d52219c8ea9251127a))) (q (ReplayFast.packedGroup 6 0x51aaacec1510249356e2358d5aab27649c16880a0ab0f021435886b32c3616642d19706a8af014c9ae5253852a0f1413a4d7582d2495a6adc84318f720cc0634b0f81b6039c68b4a59808265124f8c41932c5276e3eb87cf3236207a4cfcd5b037e0704685417d9aa2042c69a40c7ab0e276c63d817d08d635d492994570e8a1f940638a59166611e4ca78bf8818f05f4235873b0e8a35d419a9253133e515c06387e508e62c944f88b0f08920ff4adc8d53079a371a929c73b0e8a38360288055066935d662c817d28ae35d42368c229aeb05f423587450fca494a4cfc17d08d6031c4ed873b0e8a1f9435887cf1aea564c1969201076a276c39d817d08d61d14196840128ae031c4cf84eb1c1208bc1e08e0cab2735d40be846b018e0d1c23195929aeb05f423589db0e761d14358959d24020cb4c93834b1ae956764ed8c7b018e1f943e783b531e2515c0be846b0e761d14196833500a22d8c4dd812b24ae033c59295af17f12c96239846d1649564e39d87450fca1f3cbfc83b1324e0cb2ac3d58706a635d4ac3c17d08d6276c39d874518f60cb2aafcdf5099e37820bec17d28af276c5f64e0db22635a20bec17d1c1a35d296dc7430e6663a2706c0c70fae1f3c40f82b50e66006c4ed8c55329265b26bac0c73261315635886b5054e0a32513ca2700aa315266fd55f1b25315639d874509364b6c513c7e519bd05f6513817d178a118c62a4d5b9a96074c6884c7b8802648262aca27178a2bec3a2873b25f605f44ed87e30fca1ac435a86b308be315490083ad065e0cb425480cf040607f4a2b4c5582fa289c5e2845f08ce316457d87450e764bec06389db0fca1f3c1da99650352064c095990126ba495c06784a8944f05f406386af0d6a0e145138c5519b63164611846104de647c5cb4c5582fa116c6114b6380821ad43598095021a00ca514c0872a29289e2138385144e05f423480c70fae1d1439987cf103e55c418581a32aa23162513c99f0d5e05f42328cdb32862e5a4cfc0c70fae1f3c378881e88031ac435a83cb85560a320bed979079638340638df5145210040be899f32b905f64ed80c702fa37d45148a2732b905f63f28745088e37d451486b10f9e63c41d883b302fa4804ca94401818e37d451489db0fca1f3c5b18d5718aa1004c7883b33226042c0de81f30406495c6cc8d1d010605545d3c0db14b602fa200c40116c6355c62a89db174e12440a34c55818e37d44ed84ab095207cc2688d9896c7031c6fa89db0fae1ac435a87cf078a372c14682ab103d10060638df51452276c35886b507fa0ffc2008d5b1b960a34192831724020aac68e8de11b6a56ac7138c7b1aae2d8c6bc954b19f20b5c042951496c71abc04481d32b0e3154379849116c531ee0858c7a9ab7031c6fa840107fa276c1e28d5718f60e140638df50216564cab88e270dbe559470a4c7b828206f40fc81f3040635e46cc8d1d01b6570452dd2dd114e0872514c05300aa31ea1e5c0c70d5e296c1e58021266228a409695aa8797296ccbc89db0e761d143f287330d621ad43598d5b31265674ad393bd068e0c249009571065e617c04680330e661d14ace86af0d6602d428d83cb13b61abc66d8c2316d656b4c898d75195556b64ed87e30fca051c08e43cb93b61abc35a86b302ae0664ad695492692336c63e8ccf079632aac49c7e5277a56c661198931789356e62c8afb178a1134cae8c2294b7031c3f287cf0762356c52d95b118b164be6a78d690dbe357ac2fc73b0e8a617aad8c0c70f9e1f941d886b50d5e56c4c7c99209aeb031c6ba8159199e1abc359851b325a55940d0997518fa06fc2848d5cb243031cc8b55b1818e1d1439983472b620c326bacd711a920f146ba55b18fca63c43e7992094b7276c35892010e761d1435786b500f2014452d826b068e0cba6adc9db0d621f3c06387e50762480439d87450d5e1ad46ad807900a209ac197834b325d356e3f2874532e2111c6119971089e031c3f298f10f9e53c492b89db0d620ec490083b30e861d143998b9701564d7418695b10636644c6fb8dcf078a356aaafd55f1b1965c606387e531e21f3c1d9810d24ae12ac4ed86b10762480404a89db0e761d145a29970b2f31ac46705953b22631eac8fc3fd049a36c263dcd57078a372a063c0c7103a1abc63d991f32f251ecca98dc2b2f3107c063591f818e107c40e8c7b32f21ccc3a286af2afa370c18494ea98f7031c63d841f0fca65e43a280c709b61104a3d991e98f71ccc40e873b0f5e31eacbcc9db32c6031ccafc73b0e8a137ccaf40c7aad6031acbad9751b3d65de72786df1ba965d66c686df1b5565ce6dc95c91ba1658e35886b52a795c1e29a8e36ae0738dc35d8dba99bf05f4b7740c7818e2bfc40e87330e761ebc3d680ff00365a5266ac7d70f9e4cea063c0c72afa0e9c1d0881d18f638fc7138d471956184c72b869d1b56132c62c4c7b99c61abc358994095ef0accb8140c7b2c60acc66a80c70d5e336457b8af30d62337c4ed86b5051a1f5c3a187e50fba1ccc3e78dad0dbe020407f80f72a664d845da8c7a99ab1f5c3f287cf32c61f74358936113b61ad4159828d0d5e031c3cb97071baa36f47208e390dbe1aec66a57078d5e1ac407f970715c5031e40e89db0f9e658c15987d72676031c713898532e603fc2338364b2e7) (q (ReplayFast.packedGroup 6 0x22dc43d8a0f1b720a44c49804d0a4636740a888611156380c67e89911c22137c51582d1315e506491cd4511683066c71d4a2b9b720a4407882b306360d94715939121ea031c23f84752471283e02882b3027a380c35786b5008655f41359453070a0b4467e949d2b32052c6be95b91ab9148e09e88b703e637446dc852319fa235e46b8e1113230b6ca2a48d799fa04f445b81f31ba221ec701818d034e35f471d94512c45148e0d195ad0a46384243dce390d5e1ad407580df01ca03a46f28d1f19fa36740d194532b5a38446dc852385a251520f9d8931c7207cc07580df1bca0c6468f41f383e6658c1ef8d5d02960f6c71593230072218443188d911264fa4c2f8de483e7658c1ed8e2b07be35740f9889310f6148c6f283191a3e077c06285990b3a64cc71b4523b2c60a64adb8db883e7658c1ed8e2b07be35741dd873b0e8a4fa4ad08de50662072414c8d9d1b7203bc021921c827b00e439d8745111e04f4cb183df07b64fa41dd93231aba17047158de52b420cc40a581e303aa38f46be96871c7203ac42e82a12b5d04f66e881f31aba052cae08039009a170442e8a2b023e148c67e88d7027a38e246bc7e50d5e1ad407580e91bca367415994530346138c904413d9ba207cc6ae814b2b8200e4026888f0b82217409e958f0d2a38f209ec105029626e409e83cd1c5656246f280e70d4236722e0c6b10d66207471f853f2b19148e6e881f31aba052cae0804d0072148c43b80d710ba624c07980fd1a3e36740e383a48a4737440f98d5d02965704082804d00721cec3a289911bca0cb45078d1f01c6217444787d70fca1f7435887cf0b8204ecac793611c7a38dc104853d0a46148471c85b51681170607188d70b8238f40eb81cb1afa36740c68e1105b2132419d4a0f81c621dc1d281e10b8238f24c8c1f31aba21dc4c88d1f01b20e940ef95891c5526469938dd103e635740a595c1009a230c4478039079a09d4ad0823703aa078c6dc8d7d1c7a010c9299687141e21720f9c877132238acc748de526160acc0299659010206f40f98203007e367468f8cfd2ca20e92985c6b10d6603c407f80f71a3e38e467e930b0b321674b8358e9932238ac515873b0e8a0cdc1978203028d624e40e9590b0bf03ac25e879d068126464c8873b0e8a11ac1964991945637444c8985f1c72559440e8e371c7e564436f82970f2e1c12c2fc2b301fe526c0a24a2b94563742bfcc0e9043d28ae51595c1852e56be40e8e3e94570eec46195b72c8e36e22e0c5c10d2e347c0e38d9c8b831a5c6ce80e7037e21746be96871c721704515558f8d621acc312958d8a6e38daac4d7f9038e07846ce86971c794fa615986b10d6a0a3418b83df06320eec7158d5d1a3e077cad05399809a0a5c42e5323809a012c6e883df1ab9494e35a86af055e09ac39d86b114b238fcac193992ada38e45ff8a2a94b3563429f80ff24a5283e0728e3888070a5402686af0d6a100c0209589264629649f48d9d01f656bc507840b11ee23ec4608275000608dc4318db9055a514c67e80d91a3e014496c53e988064c8c52c9589052a013435786b509a2103447b88fb118209d4001823710c636e4070945319f929660aa814f1b3a357408580530fae1cec34b8e3d1076031c4198e2b063629629c8c04d1b72563c11b9390a64756242018041052a01343a187450d5e1ad41dd83c5077e357471580530216644c92b9893037a080c0fc809d1b3a347c6be945302aa5944ae0958f27d1283e71c83fb0fca1abc35a87cf141e0e1499180e901ca367467e945303460ec2ac4c3fb0fae1f3c40f86af0d625622adac53d0959100e35786b1080651f471f9589a5821eacab28e39145714f471b440387f6515c51583bf1c56100c6ce96512b6a34f46dc838b02a6562414a804d10c623ec207565181b65fe2adac40309a23672a3ec53f095b559471b440387f6515c5158d3d1b720e2c11b81532b120a54139804d312600640108103024a22044438889118222ec47e827732e6103c256840310c659a437a8e3ea8af1f943e79929076651ea515cd3d02a60a546dc82372ca1283e14a947b1b7208dc13a88c111ee56d46ce95af141e34f40a9840a941f51ec6dc95b51b3a56bc14a823704ea230447b8a0f2dce35740a7840a941f51ecada8d9d07f606f4507810b03e228aa507d47b1b7256d46ce95af052a08dc13a88c9112a230447b83fb04e63574a3e814f0272283c203810928ae2d8c6be55b582aa36e411b829504ea230447b84d10819515ead79457080556be1c2947b1b720e2cc2f440381f612b42019322945738e43a18733033a068452c8cfd0b2638ecada856f1455515e0a9814f1a7a3574020819d0312042ca2b53239c720a54026840b11ee23ec4608275000608dc4318db90a7a010c1569253a41e38da201c0fb052a01341e284033126357400c80210206042c69e9589024a221c43193232b2112b614a95af1b7208dc2678de509a212b46ce88c124a609d46ae83bb077e38ac0f98146895b13446ce84ad1a3e036467e84c52c35624e1dd83c5077e357471581f30281617e1c38d3d033e3842256c4d11b3a23dcad78db900ce0a5418d8e2b077e12b42058e110716067c69e57f98636347aad7d5af1bca039c07184c11b3a33f4b0dc1a31c2156bec9484c51c2156b63a187333272) (ReplayFast.packedGroup 6 0x22dc19e8db907160b940928d7d0206004c12783b319fa593416d9451168238421d9c6b50d6600fcc79433d83e638e420180392b6a04f46fc815303ee347c024885d1c0613744438053023e1f9435a86b30f9e010c19e8385076604940818107006635f40478cfd2472593219ec13d023e515c6f280491bf2054c01c86af0d6a55c41378e3f05a20cf20fbc1f31c72100c26e88872b6a014c09e8df902a600e435786b503ee37942718db9008656e46be8107024a0e141c4923f2ae209bc7088dd11c7e0b4417f939919fa380c32c44e389ba221c0fb8de503e638e420195b500a604f46fc815300720e2c17281251afa001c00995b910ba00fc45b8cfd05ae093a0fbc13d1bf2054c08f94571b720e2c17281251afa040c0fb992b0281100e09e8df901d6037c6f28d1f0806138a26ec1f31c7222ec26e80eb01be21ec6f28d1f09c70c646e844dd807207cc71c95b5027a37e40a98863009e12b20f9c13d1bf2054c08f87e50f9e138c26e8d7d020e07cc1c283b5024a515c4448de511fa525a0f9c1f31b3a04f46fc84d1027a13746be81071bf2054c2e08125111223f4271840e83e704f46fc89f50806374418b81f31c5527d66f284dd1afa041c09e8df902a61704092888911fa138c09e8df902a6525a32cc08701c602822e0c4dd1afa04f46fc84e302a6047c01c86af0d6a0e2c1c48db91c22515cab8826f247e0bfc6f28e3f05a2374467e80e3009a5664436947d10c1137609e8df909ba36742e08389031a38422e0c4dd1b3a04f408f87430fca1ccc35a86b30f9e170467e8af71b720ed432c8e112b4e0b6c4fb89f5031e552471d859516e22dbc32b8b6c95ef13746ce85c1027a047c3a286af0e661ad4a2b8af704de06341864af7827a1f9408f87cf0766196626e86588b8313740c58d9c89bb04f46fc8153023e137407380e101b6379467e8d1f28ae00fc0cb80512d0e56e4ad58e3d1aba563c0e5944889bb04f46fc84d109b9138e35786b1051e0a8c14f8e3f1bca1eac38c44dd827a37e40a98227027a37e40a9811f115622b447c88db062236e4a2b8de5053e13741c2840e89bb04f46fc811f28ae379414f86af0d6a09bc168833a862322ac47c815305360c4209ec03925ae04f46f284e31b3a054407384dd095627c46e885c105264bf252cc6950c95283e3ab950893231664294452381ce59d226ec13d09c636746f284d30e761ccc40e8e3f0f5e1e6462b41f38fae1cec34c8d5b1c7904f626e813d242a1abc35a81f319fa00fc0479453032e36e4708838d031636740a881250206041492b80531ab907ce26e813d1c0629642918d1f010a028416899271b720b6c708865914b204f470185231a3e021405082d103e6649c6dc95831c7e0a7496b80390e761d140a8947d10c2218c43c8893074a4fa44c883348a47296429181f32b0638fc26e813d242a283c6dc829d0d4236740a88125020604146ae81f728fa050418c83bb2722374252cc52309ba04f490a806701c203640928d9d1a3e040c08281ef02863572291c4dd070a55f46dc838d1c22148c0708659831a3672291c1f309ba04f470187d70e76148c05080851a3e5a1c71e883b018e20cc9934523870a55f46dc838d1c22137c0f982b305a2560c57b878d049a38fc14e84dd25ae00e4399818d1b3a0544383801b14b1137626e8d9d09c71a840f944dd9afa137467e810703e604f490a8e0302a2566c985812505a2148c70883851bca0accac184df0cb2335226ecd7d020e4b5c0f9813d242a138c6ce8151024a0e14abe8db90b82137414c829d1bca560c71f52d7809a4c8ccb18dd089c7138c6f292d72c364c2e083813d242a04941c2838d2afa36e296bc1f301f200fc09e88b70296357490e92e91ba20abc6dc81a31c220b54a2a44e383e600fc083813d242a0acc271812502964ba46ae44e38d6a1abca298db9071a586a26ec1f31afa041c09e92151b3a054409283852afa36e41c68e1109ba3794159958309be4b5c66a44dd9b3a05446be803901ce218443c84dd2ce6347a26ec0391b3a05440738d7d007e07cc08f87e30fca1ad43598051011a00cc08e956f1c7a0714269929683e704f445b803903e63744026887b09c6379414984dd1b3a054471c879d3126218446c84d30681137627181f30e761d1426e832c91af15bc05344dd89ba138c6f2813d116e07cc6e8887b1c72380c39d873311ae33f40d18e110f6613243ce8c5691af027c2919599014e35f4a28818f1c75148e35786b505a20b5ca3c8db889c704f445b81f31ba221ec70185231a3e138c67e80852616367405082d1324e235c6dc530b8a46347c2718cfd010a04f445b81f31ba221ec02698931c0600e40a895931b720a4443088ab043e07347158991837a56240e08d5d2e5635f2271c5231a3e04f445b81f31ba221ec026989300721abc35a94531b720a4427181971afa02240d18d9d02a207044308879017d138e35a86af28a636e429182b303e6374409e88b7242a047c39d87450fca1f3c70883b7071a51541688991011e35f4083812502a2052c6ce8d5d09c60ee419a49918e861cccb9a858d033206946be8d9d020e5672291c13d116e07cc6e8887b242a01445078db90a4636740a88991007e023492b810314563844929c38d024928ae3a1873305f206bc2c6946a932300e40f98dd1027a))))) (q (q (q (ReplayFast.packedGroup 6 0xc6402d8013007a1d1435786b11bb237046c28d651c8a396411b848109e21aec36f95e516be33144948203109a11240ae8c168903070c18d8e3082c712040de81bf039651fc2da8d848277058c09d44818d6a022c3579453011a014401f92570fc61f94097811d063201a418d8631112a12044648d711ade178cb2346318206022c18c805100ce035c09c8631079a0f146fb82b325b118c66e783c11b8e0acca4d448181160c6c0d4805106321ad4357945300d2225444688a70902178c6e78dcb0c1712c4110450b8022142a2f1c03f01ae0f341e296951bed120648788c90bc612046db96471b9d178e6e596471b6912062588429090114a6463813882fb04bc033806b002616642da85b1067a390c09d84f102c7224c49685288117039c07487e30fca2c3c67a8de900a2023401f925702c604bc0458ded033206ac08e408b81ce2c3c67a80e91bd2058c5bb8051007e023492b810300ce004c0be86131a6a552c6b9808b0b3216d42d88def1bce18c4312867b0275022e07380e91bd2004c0be86131a6a33d458780512a961844305816316ee00fc04692570206019c35886b328fe14d4513808b0d2a37ba045cde70caa1f8c3a186511ae604bc10b87d70d4a1ac43328bd70c62178c312820f2f9a30340458cad0942031c5ed87fb32de630a0bec0e719ea2c3c0748de902c62ddc0be8b4896ef06f40e5947f0b6a37ba5a4c65502c604bc028803f011a495c081873b0fc61d143f28b4917ae37bcb4382091ae604742248de3065a1d143578733035204ac6f0923f085236bc1848b9b180e09345bb4bd78442229c44695770c4a55946f34b49807e01443eb947f165264b42da93d71bde2d1c063417d81ce2c3c67a80e91bd2058c0be947f0b6a16c46f78de70c4a32720bec65500a200fc04692570e861f8c0be8de303fa08246b986511bde18c4650417dab7a05f40d48d3482fb04bc3f187e5023e5f820b1c051007e023492b87d70fc61f943e7817d1aa2093cab78d732f5637bc0e28e112be2220490a8899115208847158ded0c622d240b1813f04062f5c2368de29c57085c0d7996f1bc13846028803f011a495c0be80130c261a6c6f64e099b1234acb438e589bf3134c69a4013aad6004a6f2c107038248ea6e8c1c72c2936e629e88629b3b0c6c7164d7dacaa21726bac0f12d0912b668f84ad2ae935761508299053e370c6ed8e089ab71cec3a286b10d6a0aa4146921d07b603fc97144dd80a6137269ec4cd25f933d607380e119e9347e027804d1ba533f6727856f1a0d33560e097852ce52dc607495a896c7023404a81b89683366c6c583191b1a08dc0818d2f0fc61f946a5811d079a065ca648d991102494a57bc2b7245527de1d6957091371e5caac487f88f6031a43dc1671ae91a4e0a5948e8c3b232443e45e38c62189444d44e38d5e1ac43d592c0895b0f7ccb143b38bfe187219ece551c8618946b1413d827a39342ce8e44849f014c08983b2827b167c2d18e408027004c69e84ad1afa04f40c48d9c827b0cf471e84ad1afa093c68f80131a7a036c0e781930322384467e813d010a561c050d48301410cf60098d3d095a35f41278d1f0d2e574c6ce8d5d038e064419e44ad849e347c25686970d2a55946ce8e391c6e036c0e0853d2c86167443f92dd1296229c2f1821f0f2e055471f881d1bf112b643d87e30e86055c328824f0fae1cec71e883b018e1cec3a195650ba24b3a19eccfd049e347c43d8e3b0d2a559471c94511c6e1674a40424f90f638ec0098d3d00a22d8c6be824f067a35742568e3d0d2e36740a684e30d2633f4a2895808d27093c71c84ad1c7a1a5c6ce80e900a2004c69e8b631afa0cf46ae95cd0776138c399887b0e8616343f186511c761f94a35939713ea1a1c10480c71c564fec96944ad849e38e434980e909591a4e19e8d5d2b1e01440098d3d16c635f498184ad8d26367219ec24f1c7201440098d3d10f638ec020810b067a495c71e8083011a33f4a2880e5014621cc4a596070959093e0098d3d0fae1cec34a883b1c7a031c4198e2b049e583c6ae424f8d42367402880131a7a2d8c6be86951c7a071407980410212563cafb9303111a039c4538de504425a5412749f591fa2d2c444c65716b51a4e43d8e3b002634f43a187e30e8a1f94399819d0312067c119822d0d2616546be84471112514447ecc7117f6056459c488999fa384409e887b1c761f5c39d86991c7a20ec31880c7188e2e3442296a3199521ee0098d3d032a06b40d081ab1afa38446ce8cfd027a566c70188a90d2238f426581c5044117a602894008b831334ae244e3802634f40df81c71afa07cc68f44dd8216495a201c7430e6617a219ec10b3275093e2688df883ef053410f41f380a22d8a09ec2d105b60b646dc99271bc9004e009813d1bf2047c14f829b1bca515c6dc401383e638e409e8df902a6004c6ae8105049e33f419e8125110e07dc45d80eb10f637946e8994718a90cf609e8df90d5e1ad41c2838b071236e470882ff04dd093e0098d5d020a012c0f98e39027a37e40a9811f00721abc35a80e503ee04941c2838b1b72515cab8826f1bca38fcac882d10f36133c93241f7809638e409e8df902a600e435886b3110e218c29e958c802707cc71c813d1bf2054c01c80532b6a1374443840303ee347c024885d1c06) (q (ReplayFast.packedGroup 6 0x362cabc8d8d096206bc6cc838d024a5224ae444b181ae022c01f824f002a34bc00986af1b46184c54d94912d2a337a10dc7e30fca04740458745034a068c22384b101be1a8410d44b182721abc35a8d090962514c68b86a12b2d12c60098139034a349430981a31a3a1f943e792031a260e345d9421b8fc61d0c32880130a061ccc2c68e4b1b02074c11689f483e70e3406f8baf1b42138cabc413b8d6a022c3579453002a019c03487e30fca04e408e818b06362d0209cc03f0d6a1acc2f4408b8116038c06c80150026140c3a187330d6204e435095650d361a546a58d111b1e367c6d18da709c60c64312857132ea1654635413981c6036407280150fae1cec6d08d231bd21a5c726883b018e20cc6ce408b8116559467f408b99d6022c09c862519d2041400984f1002a33bc0f981bd0276166c3508d0083e71994674801519de004c3eb873b0e861f8c34e883b0c96340c0638613168d04e600a813919dd022e675801519de022c31281398d2e3412045c01309e233ac0458d0101be339c0f98ced021204e4682859b03ae04ea09cc0150d2e33ba045c0150d4233ba00ac06b0026038406d808b0272562c67384e30632341c679817d19fe13c436f801519d6086c6768109037e12c429685cf2aed12c60be8cff0c4a1a54682421b802605f467f84f103e65a1c6748d05039618940b1d62b1371005607081390116562c2718d0701b6339c18c8cf302fa33fc36f816300a256e400a416380261abc358804302c62b5200ac13901c2022c06d8ce7063233ccac584e31a0e05f467f86df0e8a1f943588ced002a33e42238c1d08520c6c67d41638d7633c200ac0150082137409c80e10116036c673831919e6562c2718d0702fa33fc36f80130d5e1ac4c948cf10d76058c10184d916be086c625416399da1abc3588cfb0386033c5af401581c204e4676808b01b6339c18c8cf32b16138c683817d19fe1b7c02880130fae1cec3a287e50d5e1ac40b1992919e21aec00a8ad50636495c67d8449038630745af8205027e210c43f8be2802b04e4070808b01b6339c18c8cf319e208dc009958b09c6341c35d8ce9020e05f467f86df09e2016c035803d0d5e1ac4041831b19f6070c00a885116be24c444e82052bca14b40b086671a09058e10b81b08273022c07480d70026140c35786b5007e514c0b18b71145636f4028808d0632386c6ea85110bc6360409c84dd06363504716838d0962070c91e45e38d6a1abca298dbd0026140c3a187332a963504a2a82d131b202da09cc0e902c63584045801316e2140c5158e1b1b0206fc09c888d114e0c6c3058e2c827303a40b1808b16e2014401f808d24ae040c18c8dd500ce04e41e68d9c8a2303a40b180130d6a022c35794531b7a2dc418c8dd5046e014401f808d24ae040c2818a2b00ce22d445d88870bc635842888d9c8bc7386c01f84dd24a63502288c069079a53220b1c0db02c6559469080130116138c69586b50d5e514c68986bb007e035c35885111a16093c68a86df15ae5a54ca38d19078a2f8a288c5110026036c0b195651a4213c404584e31a561ad435794531a261aec01f806b01ae1f5c358805301020a9c68a86df192216d449197ad0aca17ec34a928b125e349c06386730a5916d6035806912e61c0a288c1632aca1cec3a186950ba1093e02a8c552d2a651a09dc06700d604ea0b1c16302fb16c4c9941638116058c0cb819900260144aa59687049e055c01f808d24ae040c18c84e30d6a1abca2980db00ce1ac428885990b6a05f42f18d2d1a8a34c46998d3f0d761b7c3128cb482fb358c72a81cb02f9178e03380130d5e184c0938881124e329400985032e0657946d645b59ad2370c7048d471c4e39240e58625071a5122288c08b00a200fc046925702ce4a82240c7ff06da64220b1c051007e023492b808b0632138c35a86af28a6016c3eb87e502c61204950831b137616d4c9985e32ade1444be68dc118f636da2f1c10300261d0c3f187e50d62352408e8d4d1a9e357cc9781ab046e13c4a668c1d0ca2178c4614511802616d435d808d0902022c950803f06321f5c3f187e50d5e1ac43e784dd2ade5eacbe69565018e14446a28d330cf634fa288c08d25421f5cbe680c70fca1f3c3f197ab00261aec0de8051007e495c08183190d5e1ac4318838d0a22388c6e58e150cf7320c36f8cc48a23004c35d8051007e023492b81030632019c03580d7035e0be405b85650a22248c49288c91116049c3098dd71c8608dca66451180261444286861309e2390a318c06700d21abc0928881110e226445d95c904a635c46ec800f190605822dac08b011a120418d92a102c6138c3eb8d691c6a55bcbe68c7b1cb112060b18051007e023492b81030116138c35a86af28a61f5c39d85990b6a16c424086310636210c63d8e348c631ad404586af28a6138c0468051007e495c08181630b3216d42d884810cf60714318467b8632004c6b88d6f1afe579411b892f11925332318c6b501161abca2984e3011a014401f92570206058c2cc85b50b6212043f287cf0fae1f8cbd5831900d2004c281873b0e8a1ac418d88430892034c06386311b5a1aecb8195e51b6e1b7c4978c1d119211ec13d46318d5e2d5c3348b4e8bc7004c01e86af0d6208dc35d884d02ba3312240c7e50f9e1f5c3f197ab0116) (ReplayFast.packedGroup 6 0x10a657986f315d50c9e0208045064e2a445758ad10a4e3ea48d4865d0c2646ea1fbcae30ce62a0a1dbd12706050c16a158451305908be09d805f01020c141178a62860b017c040813b0606199418286732cba007402180450fe61b5c39b876323e22972182c665238a29d4117c763045d04ee181805f01020074332813b060a0edc2ad965d23e10ede55d8665238a2bec193c67315190c1633291c5060a0c845688aa90ce629fa190c3210cd2199c5484321864e2afa182c6652cba00748f88737045f1fccb89413b8606128402f8081003a011433291c5045e14dc09d8321060a034cc468547076e19a45618ac512fe142438c8ac90de6326a1dbc6650b92174c5548aad1562195c28487570fda5424379897f15690c161908665238a017c0408303045e04ec1828aa9064f19b453d43218cca471402f8081060608bc09d8823003a14dc369830514f62ab455885490a121d5c190932914020c9cbb4897923b6420c50d432785760af4bd28a3c86432ac45568a7b0aca01142fd8719156a1754baf43058cca471402f8081060608bc09d8565094200fc02286730bfe2a1454185090fda0c1454385fb0e321bcc8d78ec30ade4daa182c6731506142499489fd008601148418a15049a20cc881413b803a14dc020803f157e2bac570813b15a208b432f816d036504ee3f687570a12199432b854b0cce2a4406985c90bda174c09d8af2845f128400e8665238a52bc3c291c705165ae42dd80d32d5a49fc19582bb057e0b243d583652a3649ac117815706ce1f9c8fc844b0d36192c190830515a25a74523432195525a7451e43058cd22b32181c05f010227b402f8081060619948e28afa860719dc55d42e58a12476a030c3472e8d017e33291c500a2015c030805f152647cc2ad821b15a612844f9866b1581017e33291c500c20144029805f13e61284116821284370154028874b0e7e0cd20afc4d51b9a5112030c66500c20294250821502be29f4334816d1501057e3398abc814b02944f2867313c5029633b867914f9023604686710cf22a02046c9e30cda279a030c05700aa0144332878b23e6156cb3e83350942018433b8671155501864f2866913cd017e33a8ac080b759342ce8e4680b3038c16b968d117e22e4492886d2f5a00440524007800e016c73e4007811a0b4402c815f07760124779804d1fd20c9480983191fea001c02f82d71fbe54ec1c283a1075a40047b484b529a9016e04682d100b20124779804d1fd20c9480983191fea0b9402d806100be51ac0d781a30352162c8168fd71ed2407430984bb2bd9023602c82e500923bcc10d8e7d01da02341828327016d086e0268fe900923bcc192901306323fd425e80491de601347f483191fea001402f951480b301347f480491de60c9480983191fea001402f900b095e0c8402c95151cf9016610d8fd7009a3fa40248ef306323fd41908325202612bc172805900b60174030832728d60c0c0ce8fdf1ed20e34c774327809a3fa40248ef306323fd417287390e62359c6b283f70ece1d7c814879d1409086e0268fe900923bcc18c8ff506420c9480984af04350c8617280491de601347f482d105aa0b647ef8e7d24521d8ca35421b80923bcc0268fe906323fd402d805d00be59c20afc0491de601347f4832520260c647fa8059000e001402d805d00c2017c19092011fbe086c168832720160c1c257833b31de23541c688991ed206440ce8fc31fae070c214815e864f086c17283051cfa0b440248ef3009a3fa4192901306323fd4002805f08ce1194a8a84b52c42400210dc04d1fd20c849008fdf00923bcc192901306323fd4172800700b6282c16b82d51cfa402ca35858b043606bc0d181a9203a3f0c8168fd71ed2070cb1f4321809a3fa40248ef306323fd41728737297e359c6b286e720620c84b5d875f0eba48a4a358fdf1cfa0b5c50186bb310a4072190d4bf009a3fa4373903100923bcc19294bd0db2404c18c8ff50f32016c030805f145e2bd423a834111b224ac38242e580923bcc0268fe9297e359c6b28321064e170c3a684fb297d05e60bc83812ddd093ea4482e484370b540cb900a83e706fc0a6957e82fb203c97c413b8de65422045c01500261f8c3f286af0d6a1f3c045813b1a9606940ce818b0346358c696811d1aae184c09c8d0b01ba05f46a88d6928a6353490186bb2b2905f609d80df01ba35842718d508277022c00a80130a061d0c3a287e50e6604ec0ce8191035606a46b58da31b32111c0f9817d1b42163406f85691a222fec214831b1b3505f600a808b0276067435a86af03e6514c0c880130a06138cabc817d2aca35ac4cf86af0d622d84669820b062e65d20bec6b50d5e514c0098503033a138cabc86b1063205f4cba8cd283e7022c09d8015033a06a40d58d8f01ba344409c812b03e6376cab8991683e7366439980130a061d141848d8b28d64b9c930947f2d5265bc5bf413b811600fc00a806700d6004c10d818b032e06646978da3020a184c0938881124e04ec6c780dd01d634446d0805102fa5a1c43d8d9f1b4e51fc2788625132104ee00a8d991a5e022c00985030fca1abc35a87cf28a604ec6c583b703e6344210dc08b007e005403380d70026140c3f187e50d5e1ad408e8139043634bc6888d6b020a037c06e899f1b42363ca2984e3049e))) (q (ReplayFast.packedGroup 6 0x492a529d56b243d291e1b598869487208cb984a3d8fde428251dc7ef2af528e639b9458946b1d54a894a2f88ce5cb22bac8250ae928ae233928694471d0cb3d4a1b802e0ad47144a19abd64bac46a45c1853e170250ac10502491b2e36586e726c1284e0748db894175cdc5984a09897e12e485544e5868e13921fcd5cb07f11ca63968729104a18049dc9822940b15ac7424a0383823bc2500c7310e6e172a4ffc77f251e0d4c39c92fa93fb015c02880531dc216747e849fb839a077c7e949f58c2604140a594ce8baf3a54872856b21ad02ee2a485d70176169a4f9ce770ade40624f6c1cd03923bca4f3c5e726ee1724b4794b693cb26b4a8592548807004c28186630805278600b877f24022024386954f2a7648a43fa89c2937717142de874c9353081c0a143b58fea0ed24c8d5cb2932051a4c5c2d90cb125fe00b959e925f5504a5484f52bf6474c38a876324d257ca496c0371af924a606d8de4921f036c66a490189e214ec28748d9855e0e9ca9494c291ab073c10f48c78b62035245fc12d0fea530c40e88152c9613e41cd4899883651d23e6c6e10f9a169244ac6730cf22d32112c15509a20892449c5410a8a46a2440c039006e39a243fc4150fea0de491994b308ba5b9cbd748438a921dc42d247cb812a27623d5c7ef08a20af418290a1096a650a382c2bd089e5f6230fc03b2859034616580d10139186630f87bd0c311a4e164832c8cf7005cb6493ba8c73005c0409695056a207a310c01701fe59a4b4a881e8c1f067c0c9820a8bd342cc786859d2161173e3c2971b2a765c2a22cc75d0e265a221dbc01700a602021d7c3c12b410c0e8ce8ebb0ad6464a03ec1c71cb901eeca88df080c30e2c83e40458fde5052021c759076d01063be85ed0cfa545a01fc56f229500d63bc8c0e80370da42e140198fe61b5200bc01b00324a945668aa30c02006c00c845914124f04511803515ba09343f884850956005c0208043008a17a4222896b2cc64ef44f68157146a0d9c31c847f1f0e184c88140359546006c00c93c114461fc42558017008601143f986d50e162b9c01a8acd0c0217a42229663277a27b451a83670ce24ff201ac01b254a00665218019146a006c1818a09057a420c511836b15461fc40308419091601f403d801d13c2005c4118035007e1fcc3e58add15ce24043fd8773106a11f44f6822b157613ac2ff9309066e233c9a5403f80360c0c50482bd2106288c1b58aa30fe21064245807d00f6007400b88210de20ebc577876f0eaa08cc55d84eb0ffa17fc19b830515ba1c2c01f8ae714e21aa4a86939d0a9627b4bab8acc875f006c1818a09002e1e341a9869309d61884ca140198b9e00643828a0915461a4c3f686a7075e005c3ff804100860af45118451049a630c33d860f1f091c1600c87050d26112c00b96ab120a0db43ff8aa310461a9c3f687ab25d920c63fa841f103d1c162e78a08803300642e78a09075e005c1b6847b1546208c021804514461fc422894f7120e2414468870515ba1fcc36a870b15ce4fc43d5c5ff15750ebe00d804100860eba00cc0170ede11ec2e787ff0776006c00c844b14125aac95889d3028a2aec41a98010cee199454689ed01a612449564705857a650c3cc934a8cf7282451196ab3036476a2e7c303003500fe02180450ec61b5a00dca531546005c411807b007e010c022807d108a2bbc349932900361a9c3f68a090ebe29c428487ab159a197c55d87fd0bfe1c14511824d08a63a7c88693dd0cf6173a3d5c017108a2bbc00d875f14e24ca45048aa30d261fb4353882300f601f43008705144609342298fa7003a20c49ee8a348e0b005c8418a350ffe262c52182bd089e630a36cc4850da7116c2744061a106288c2259663148611442268a0900c2294a352c80b295e0a2c40e83f528ea12840a14693808a2b743678aee8d17012c349467b803a28d232ec7ff318518c61f98615862e0fd2305c2bd089e10c22f4c45b14a5178e164944306f20a2c40896ad1389173e02180450ae215bc88786952215170e35392ee88b3116403045bb83b6074c7eb45119e36075c77044fb8ad65932258d07f071a42aa257d039288e3f3200bcafb002e2a8a214d08721d21aec86a43f78f12441a00bc789220e0fdc00c8017312a26d40c3941b028201040228a3514862aec5668159306204dc7dd86151eb90fdec4a89ec864f1ee44b3430388ca018209dc527126502863c4942e80bf021406c80a10749007633291c500be020409d8aa7064e04ec181805f0102007454c866915290ede3539267119a4d2a00ec0d309420074332868b0da6174c29b8811295e0a2c37896ad06560aec15f82c9066e1eac1b29819147628644ff8a9d06d611443b787550f3e546cbb189a8864f0c9c09d805f010229e43398a94864f04ec02f80810cca471455343218fda4daa117d4af051620741f7413b8606017c040803f008a19948e2813b157608bc193977b06420edcb308ad0876f00fc022977b0ce6598453f432794ea19a43398a67318e2972117c05f01020c0c09d822f1576128400e8665238a0c9c53a8a690cd219cc5338a5d0da6034c29b94af05161bc4b56832b21060aec15f82c9066e284c4fd830514710c9e02f8081045e2aec00e8665238a0edcb5c853306421c641fb8327085219cc54286f3150d) (q (ReplayFast.packedGroup 6 0xabc1834d19820e64fa68bc1052b4534562c1851493371aa4293899a9a271c8c38f9824886b0af4c3d89070869342e02a823b16e114a635787f30fd10f663b29688801f0dc41d8400d85260f6443c80bf001a003c2944aed968e5d6256dc59f01892b2e06c978507492ae61078f8f04192a863c196990a62034c250833505960b1c6358033027e50ea545c2ad076129be2db89ca9483202438587f3103d28ce3fa881e944320249db4a07a76a00d2246c4190456123427349df8ee6640a4dec5f12ae51c3eaf780b6850b0a1438797e692af473c2e54939904a615249ac5530a0107ce1e281f291a71c4c3d64577816202021c9c0f90bf509d6157842482f711d4bf2400380062b940bd8aed0726281c2bb827515b6186e3ae8713307d09d6550803b007a1fb43ac86c526c609d22bbcab910022a8401b803d0ba617cc2f6869514de2a2cb5085490eb6149c57c85770ce624d495c893287272b941c9954e8c3317e41af87b48727277c16e8a8b15422ae42ff86f10e2e33144748ad72ada1dec57c42dd8ec24c5c662899882f7294416e8a0715722a84572861b126a05ec1c98a8a82f72b9455c88011542277c01e85270c3229bc3b388d304ea254c4a6930d255e255c4c089c112662b6c37886730cea199cb448af913d62b2c12e817a91a72a844ef87ed0fe22b6c1628a208c3717fc01e803912ea254492889810c362b6c3f889bd14422a2cc8293f485bb2a8455c8ae5100229441c98a8b0a4e0b7446788d3257224e449986190cea199c53789eb2eb62b2a16ec339006e00ec16e844f08a62904510884527162be21c9d205072526f69028af9108a33fc57649818fda53ba4a7c4753001186601b803d0a921d4c2ea85768727211457c4003800647fc57c400395ca000c56d89df0d521fec3b98ab907261bc438a881d010208d430c846b15de13aa30ccaa10bfe23a430c8a8a91d31dcc2938673139118664ef8081046a2a843b987fb168218644de82731301186601e8039130e49444a789cd0c3220d432a86650d450e4e55085ff10461fcc4108a33072623a451089c7130627aa4e3c677026e49c4361498389224b92474caa106d21fc448b894d04e90e4e20f8a2106d21fc43e488e9072526063c5808115de17bc066832f0e96385a4aac5270bfe27221e4d2370259000e1e480028d8719dc8fb43c987921fb455043c98eae00ec01e86c51302255413a8aa0872700ec01c83fb083e342c5104275807a00e430d85ff1571000e5728a6f23fe0bdc57c8aed0ff61d443618979130625dc474925b04ea28cc245800284eb47fc57c82f715da1bcc3a886c312f225dc4db851f0ff6496c4c188e9138e1dcc13a8835157219a42938acb1d622a2a13ac03b00720f2423d83bf14824f0451087ef0725000e13984ab0006018c032803b00720eec20c94b304ea51d451088c106ce1fbc47b840d0725342e1b483929a13107c99746c3807600f437986c29a0f00ec01e87ef0d89239e1ca88e705c533fe3ae8713133133ee1e2944a8cb3038c14992ff0cb133d6a2a838d1176221c4634cf39002149c3ba86670a9a180c8f285a499e346d42b58ec4802f005c6ad487b802e21ea26ec01709b933b600b92d8944f005c5134b45802e2d12674c01732b9339e00b995899bf005cca64cd5802e64b2662c017255532d600b990a995b005cbdc4c9b802e5a7a610c0171841324600b91cc9387005c4e147b7802e1eda5aac01716a9323e00b98b29907005cc564513802e144a63dc0172a5d0b3e00b82ce98d7005cbb24c55802e5b5a60bc0173015303e00b93c6981b005cbea4c07802e5e325f1c0172db92f6e00b96f282f7005c0bd4bd7802e5c5a5d7c0172ee12e6e00b96c896ef005cb6744f7802e13da5b8c0172db52d5e00b96de969f005cb5a4b4d802e5b125a4c01725d10b1600b82c486ef005c1bb4183802e060a5a3c0172d292d0600b95f4964b005c9d64b0f802e552257dc0172cd1190600b864095eb005ca904af3802e52b2577c01726e12bae00b935895cf005c9af4ae3802e4d721abc01706ad2b8600b933695bb005c71449b1802e26c256bc01725a92b5600b92bc95a7005c8e54363802e0d8a568c01724dd2b3600b92569593005c90e4ac5802e483a019c0170065020600b80809587005c8fd4ac1958200fc8a8856b229900fe2b8803e95833aa475385691d492afe2b58e7a95772b3c55e8a8f131a2ba255ac2d905aa3a822b1c09b0ac52ac6927925930012ab635387ef06d226ca1eac8f507a92aae11d82f528a654eca0384110eba5a4a554c01725652a9e2c195e704c61472534c76114d1284e0278a12954720949dc41f3821207ca0fbc0e103ed1c763fe99088b5b00ec2d642d38e3a0b4a061c7fd018505fe026817e908717544214a9d905a4f32182c2bd06092a6e2289922868713341a1489b8ba6226a54cc47516492a563bb951e95231fb4c66498d8eea2632546c7572a0d28ee33593e0942b114451d48c7829628522aec0f3118d03462ae80d08bc712542f1449f900e127a1d2c0d907492a1e32f98b0950b1fd49ec4a838fea323a53fc7f52ba129ee3fa94f094f31fd4a7d43b18fea0ec2003c04b000d0d36245834d05020caa53ac675239129c633a944c94d31dfcbe342378fda5dba0bfc23702fd299e3af98a094c71feca864a5d904a) (ReplayFast.packedGroup 6 0x3f3c8aa4fef90da532a71bce3704de3f9635a87e89f9f15042a2914e9f3f150497e4f8d9f1a1e6c7cf4f798986133489f4f71a18a130c8a24f6f9c9e061a7b6c1050ae241fa784c04f009a3f9276ad0f9053a45e203ec1bf00f93b4e02a82a7010112c62588389071642024d2c9a51eea0e1c7b74ed185f262ec2348789054e0b2424e83349d13428c82681bf1fe139d674581bf1ce924867f7856b1fe12206901818690df3dcc7b681c11da920fe7698ed08a1702540fe81868253397c4408f0902523d7c7be8f751ef23dc40a783c50a820a5441f4129a5d204a4443886f0a1642547e990b3052a47e2437cfcf215e424c08283c5052a5352285c92110de1504b22850b1d114ba60a9815102963f2288dc5410a1d3e4688d8f909d4b0144752450b8ad6142cb1252e7875202da971c055010145568aa854322953a6674987971d314b665ae878911213b4e76981c1037e3b3a769cf5f03a63b4a8e4d1c5239207340e48edea52b4a54207440b878a102a88dd1351fe233ec88d4ff78f2e3fda799cf2d0f2e3cca756ca7924353a9e75687971d4d4b5e96b80e101d23a9a96bce8b01ca428a96ac7db103d39867308f0b01b23a2a72fd2d51cbe4b5a956d2ad1e2d397e07280df1cbd4b5e74980d91e2d4b5607080e901b6398a95ec5e730ed4ace8228797207d2cd678b87971e39177e2ef85db166937564058dd4a55b27ec8654f31838e072c7984f839efa1e5c7c14f6382aa05347b152ab80a203b404050a9a8c251747964f95a1461e5c8544f659f2a1e5c7c84b33963a11ec5994ed99eca3b64767528b9e163f1c0f090a69cc3038406d8e6095772aec4f7528795fe211452b527184620202937c755141949ae39a87470b25499e06681009ed713248974ed79ec63dd40e38ed69ebb1e14bc846c78d8e1da2768ced11ed6071c7ae526581ba3c5a8fcc3c523f149863b4870ea4b33c0c92bc1c71f7d494e0ff87a8a4971ce4196523d85ae029a91dc0491dd948e606e80e31cbd48ae0e781c720613da60e781c71ed1487e0e38e7c94b7296c0604f65838e07347b2521d8226051276cc1c91db1483e41d8201030e0254901c099065d3b2e3ce8ecaa3f71e747d651f982a6534c09451f58eca47a63f991e8a3e715a4aeb51f18e661d0c2c843eb87d605128f6c2d7211544863fa839f0fd1447617a97349e1301340248f08a1e743cc89b829921f143ce14d829f21e5446688e911905420a4c8905119a23a446414b913aa23b0a54151829f223947961ee81449d133a2414a8e8ca1ef0e241c690f6920352d448051dd82aa64f278fc38507163c7c17a96909d7707240e38ebb063639928e8c5ff138f1ff44e351cd856a1b428e5c0312a7128f61b58451060a60ac51e51c99f7240e40e38efca38b47140ec81c303aa3b828e2c4af038206fc77445bb8a2216ec0df81c51de514468e285bb0a21471677b8fb103c2410a7a6c4d109a63e3275fc56f0ad63d32678c5d31d7e33c48d34ebf8ade15a475f51a98e621ce4197519d8a020dda345c6130d15216e15e844f2656216c51a51938a4216928aec7db0fa6207c38a8080a29b107c273510f8c0647741ad510b82b249dc8f793db23a1270e3f989c286c317e456b8ac306c213aa881c7f50d622044a7c448182b21202858c0fd12fd42ae15f86af0eca1d32676c05119d9251640a881b075634cc3f440018ad2150407285e1128e251448f8e0300025812850c53d2c210bbe177823d847a09a22e5c7430e76172a595cb2b166619a459650838b3a58cca6e852aa0ff052caea507581e601444bf48738a7613c42ce95e30a5624c443950538f0a5c6a2ddc1c10b751b5e35786d72f5200b411f94669df33be481981c71f654066353836b104e20049cd8dac9fd309349a591f528213ea657798689f1f17fc40293f6933b1e2c4ce49b38a4e26cc4ac89329f0b32248ea4f778cd226b2727c0291c9d3b16120828c9d6f04bc98d81bf038e3c12758d0d50ae23a4a70bd3611c2e14da5eec7ff0ff61ff45ee4e83a0c2418c2b58e8299075ba46414ea581e20202750c6cd2a053a1607780f109d539de2a887830b9539a6029805507dd393e01383829c8f01541558080933b034c9c745c182aa17021d9c5ff133a0eca71bc23f04dd2ad655a8e369c8b1cdc398805100ae17425dfc7ed0fe22efa71fc2a302aa63ec2074e3d8fda1b024b1c04512c6476a71dc2db0d762e4271cce390f3a1e6483a4e39a09a1e5c8294e37a1fe0b5c75b4e358f32454a706c7390e623832716c7ff07a138ae37999429c531d647bb408d811a0cca70bc02f00620e0a708cfc3038e3c1a383c6bb0a861c1a704c32326ae1d323dfd8f90761100e20187be9bef0fbc11799189be343ec8ae838b1f41379632f817715a611226f1caa312cd1ede11a8cc50d421eda6e7c36d27ce05646e74dd98c0618b26eac7f5082a207a6e7d42711d934f614f8d3c9b9b1e2c8f64dc786d611342184cad8abe32b26ded50112d136e62398369104a180c09b89b31b5f23b4a1b47ab86d61eaa6d6c6f32855367628493652821366e33e8be29afb1e1416484950516510c2f197011ae7025419a4a018be20d540668a010f6535c6250874b15a20a1cb564d6f819a0d24c284d5b86d6170a550c28b154135261d082689a6713e428c4d318ca204440964d2b8566)))) (q (q (ReplayFast.packedGroup 6 0x6554c32417f8f1a182401584ef09fa035403f8789107a0c94a6b86b70f3a3f1c8198e8b20fa423c084808702fd3c267be96e7100e20a4096802f005a009c088810f0a6614a459c8f5701aa01fc93691fd28361e24977826d08d2109441e94e705a20c9471c88931f2a3c2488c81bf1ffa381c82689209dff145428e93bf005e14a41ce812c9da31fd41d1881e9d6f1e745604e759cea42626c0c79d21492cde81d8eff038206fc775486f9df23d5c22146319f2a428c40e84cf216501867ca881d2a061e7403044439e1648ac92c43bf8d221a5434b86830cfe1a1c403878d10de0cdc84a81b328d603dc4c2973525ce3b4c015801f004e0a3c15a82ad2bce14cc31c81432eaa3e2483087d30fea1fcc18086311da2136422184af060a22241df8a131faa4244866490f9cbe3a54c7290df21ae434c2b5805a90df1a4434a86970d0619fc3438807105206cca3f890f0286051cae5802f022a14a42998b3710de2ceca748d231b4207046c04b3b9f2a38e40e08f2c90df1a5434b8829167620e41f3879d1d6e3c943c6886f02a23b8ca7494d7002655a41478f9e9dc738e40e08f329d6f3e54a74879d1b1d2cee41496bf0e7653a47ca8e390382070c7954b379052222459b90991c9653a259bc8290f3a37b4a769158921f06cca3f890f1dc622248729071204e63047aa488991122d2a487cf57166e22243ce8f931e5e42948278151121d2cde59d85d5166d22264448b389ceb1e748ac492d9d6e38e2490cf0912424124825904709a20a6c7cf49219e123df40df8e751eea3f847f58921052a24b21cbc7e9103e0e5c99d52ef8f1a1ac4357871911353b8e78b8ee324b13d5e3ce8ef89e5b3cb43cc8f569dc748ac7714f2b8f3a3caa8acc79722b142668a88799237d3eae88890991f5548ae0e081bf0f3a3bba785c79d1e2d3be677c8ee39e1607040df8ee29e173c2c0e98fc6a0a303c431c503f9fe65c348274f179fa63c5c0e9903e9d6f06fc8154a03a0a23adc501931a9f5b1e647d6520d8e22020244dd55911361e646f45131897e13448984f95a41a3e52834d077037e40b280acfd503be3c627e2cfc520d206fc80a50cba1963f4c0ea903e85df1d8c368978305de16027add22b1eb63bd2006c14f0019220619788810e8a528a0fcc1f928714ba604780b6a5af55ac8fc45578b2e00ac2ab93d2a33b3354323919ca4cb48dc1cf826b0fd249260188608a313155c04e4f439e8616748c4523b9c8e0c940805203a4023b141da5021809640828fcc7330e8616328e4c7330e861652566c7e50fc62b328dbc377244d43be7ec90ef03ae41128d2c10b028900361e2800ca33b05d4322919d0fd141860259060a1d3284c874963a9eb7072c7ad517586ea0ed28b4d1191e122182828ceb71f813ece7d981cb037e4142174c2fb05d12d7e37c86fd16bd459e15a8ea4a1533f5486681d520813f160e181c91f89172eab285ca9ef33de4854513b86923b4a891c7330e8a0c3a175c2eb05fa1d327b8cf7122ce131c89d511f8e661d141864f638e6e4f8a7afc73130210c067b18f5e85db0bb41804873802665d46888da11b3e21cc6774ba1857a2e8258dc2b52df12c4654c8b1108e22c6a5e3c47d178d38dea4d83a9030d312e3c4832e92e338dc4b88528988b1cdcbc74c3f8ea2313a618cc4b187e30c46798c44a22700e40a89296a1d3150c29f91a49f1b05440aa8f8c9f3305440aa8f98a1bb4cd461940598ae2016285fc6bb235542e68ba911307163eb284cc38b22e542560d982f9036901867b980612135421e60e8c11180233cc60a507f82aa585a792c04f009a01247924fe7805247e2737c039007a00dc7374fe5ac4e527c7f24f7d9fce3df283dd1b70a7646ba7a2c1c9038e3d12005d0d521ca3a4c8598fd3001642cc14d9086a00705340aa9002a0c3013c91d5017837e41827bac53d0a82405a7afd2e91ebe053c7ba4ffda2f205340aa8feb0f36400a005c14f0ae2002a7f3c0e725ad3df696b80eb01c63a4a735c039007600dc73543e380565cea120c24107c60e0a76aced5037e07148184ed59f8a072c83d4b17a1720f1484c4b15aaf265545c84b0b9e3a3f640ef90d0912714f44494b019daa0a6c1519116860b2c2c58b8b1116022c543798304878343747be90d51fa641fc87243bf877e45a480783c522450efe1e08ffd077e3f9a1e0c3c1079a447a848c3c1079a4242278d0d51e2e3f4c859903f217e43a484390dd212a022408483870d7613c40bf44afa39212ba8fcc02d030d471639c98e6a2f305340aa8ffca2c3022452d4acd823a2b328aac6b3249112c60cb819109614316074804b029a5914b1c501f899a3fba7ddd01f037e07148144eff9dfe071c7dd50af839e3b7a7bccf7922c2131c89a50a9a14642cc26090be93f73bbc4fd900ea0e717342acc5c90ab214da836c0e90a8a4bf2509c0e9043e22ac45688611426224a80fd07303963efa7cfc03d01d23e7a784c04b1e113c7e80f81bf20d93b6e07390a8934b03a406d8edb1e3e3cda257c4af238a3bdc0ef8fb083ef07dc85444b1896226927d9cfb3038a3fd2849c1bf0392072c8335001a00207147da4fef81ce59c27b1c1511ec507de07592648023072c0fb400b80163fbc0085081ac4e00c411d95f2a09b39e43cd8e7e802300f4430886d0ae25814008939e9f9f) (q (ReplayFast.packedGroup 6 0x1a1c03e867f2d7e10ec1f186950d22201c41494a3030e155c28a881f1282539c285878d0d0614cc442844b0de211ac34b95d302ae1994417824114260c5ca0d86ef1c9e0e14519892112aa2cb451187710a921754005908709a237f421a4a2398fe3234b528c008017434c72f85d51446002a596cb8917262e0c4c68b8c92ab319ca328b5292432ce44908c5f18de31dc3b889549467397c1808c29146629fe11388af1342211a519c1291866288e2ea8f7b21ca184c86a4a1380fa19fc34a86972d7e142c40381011c8e483a120c829100e207c03e86872d7e10eca51894129ce19fc28588910e72119c17d8241189518c675b86311581221651182b11c6e64dc44882ed0d9248a4a6b440f91f2221420781251dad25c60cb84e69297118c7b749418c8a5d2227ed4a31d12226a244c50b1136528a182c4cb225d0bae23281ba80fb01f433f86830d0e1a5c34a86910912110c41b882925ae0baca3f8305102e28cc1e44305a5ae25c459742eb89fa000c29c882925ae5b9c3c682eb10de0c1443783bf20c220a496b85650f1a25c459781a9016a02c45968ea7103e0a3c53f8b37112625040748d0d0f2e01cc7cf894b09963d0c2f049418f2e3bfa27ec82925ae1e0427888170e220f2404080b1146513c641486e90a6600bc27e812d0fea3b8a175c82925ae1e3429c894105d60c1640b82b5079228cc07b80b51d4d0bae19b96e720c2000c41492d70f1a25c459780f7035202d47698b2d1d4e207c14782ad0fa61fd453f83f5238a111c18284f11a1a284c5af80db05d53436801879722f12d7e509963b21d241ea58bca0b166213445a98b4316ca149c8af44f189e21e5c58b8fd8965f165c0db85191da2573a4a0d6e70a72418441492d703ee250440e881707924cbcbb98a33035202c44f7808105620ec41b98a0b225e2cc2519d2370b2e06dc1ce87e909f313e43044941800620a496b96e70aca3e544a081a9016225c459684ed14662d7c7b88b30965b206cb20839b079218242108025010128ce40f8ffd0fea58ec096828f293525c63f987632d1248dca61881e92833e5471c81b716763b44ac083c910363ff2244d1ff091112664b8964a891301f440386870d221a5434b88290912050c0a395cb005e0454294851923f229e424c448980fa1a5c3488d0d100e1e3405a81b5128262ec2448985056a28ca4a0c6910d2e1a0c34386951a1a01f4058947f10de07dc4da85df070a250440e8e47165a3e443188b30965b1e745988b2f165925060fb8e391f2a2504765953f1f5925060fb8f331c723e547b28107011254fc0a88385043e177c4538427128134363488697036533ee2a89680965f13447a6953f20912cb67e3909b211e33ec7b94499adce051c24c85de9653314c6278bf7174a38ac5bf4ae78f9e1f943f18ae6933f267c6864b27aab62b323cac0e72471177e2ef81b48dbf1d9c1864229816208a40db45df836602d423441f79db607da03ed1ff00f90efe78b83bf0382495a1dfcf03037e3bba175ceef1e6e0f14793407d80fa19943c686870cfe1a0c34b86950d2206d40db96e7013e51fc1df80f71da6296cbaa853905d63a4c17ec889231643948df9129236a132c36f8b2e85d71e3433f86830d2e01f434881b70cca1a1c34a81b52dce027ca3f83bf14b65a4c07b8ed3100e20a43cb85df095e360441c82fd00f23a243fa87f3025a49849ad82ea8bbf1e5c44485df0f29296e414881d056a64c43c482fc8f2b5d548769079232240bc8969117000614e42658291237614f4b0142fd81ee020497383a9004a0afc17e976c877f0efc437881d1112184476d8a5b22a241c48138f790f2a4c0c5948b2d164e17fc2bc4a5b8f3a3fcc82791411e5e0534265808914b617545934eff9e3a41140e98fd89dc7207c91b839a9d971e74a9f8f648c63134c3184e939e2e3a4c78f84cb21b93b1e26584c521353a9e24983649d27401c79e81d320b53a2e40e8e749d1303dc31c492d9f2a38e40df892d1b131e747fb492d9f2a3a243cc892c9b03267c6c44489891211a2632cfc521a23f640ea92b296773a9c3cc8eca96371e6481545bd8b7a5762308cd8121c90efe73a8f9511122cec3ce8ee282233d943cc91fa80fb0efc3c68829100e06b408881a91dfe1a1cb7386950d2e1a0c33f866518ca1fd4231846702560e7422f83a31da264c43788b1b28361e243f4883d0bfa182418b84fd0dde319c5018b3700fa24843088c6f17f62f4cc188c7098cf2d945a98b430eda53f2632c3bf0f1a20a440381ad02221a0c33f812d26b6110c41c84d924da506c189846927260becc98874c98c72224b1d84ef829a358a221c7892d7d01f62b48f170ad215c403e8e7882231a54088417f9bda1e6472b4111877e1a1cb738807105219fc34186971dfe05fc0d48111025a118c1d6844311123a2427784d318b730e46148657188d13be74990d50c6215c461444439d8e4544872902720e2444416b95848223009c088810f09de222474484430f32035403f92ef29ce24b47ca44ef9cea392ca73417f9052201cb7381a91dfe3adc3c68f09070a1fd4231846702560eb41ce83a31da22ce47ab817f09de1fa4ab48c2889df3d5c75b860909fa1e2441e832509de2e0419c8c289243319462d8c63131a319a277c921029a05547f5417f90521e340bf87e92ad2) (ReplayFast.packedGroup 6 0x1f3202dc0e500b5057e226815e965b20949f94b2981c25e1a58dc82b181d2c5e4158c0c94ff20ac5bb4a5ba02241940eb91a0946722344dc4a2f8396073c7784a23978e2f4215cc325057112668aa84989427013c8104a0b8e7a1d1c2e849d98fe61c5440f49d7899a0a7c83f49a5a2b638d48e04993b03e303a4abc5450e05255606d80e71e5d252e44291bd1d9a15ac8d849219f1a3e62487d0b70982430a2c0c50300260ca419185808baf1acc35887430e763af2207c40f0bad224e757856f0ae245ba442c8851d8215a476448858ade15c48d648818e62492a207c40f1d61218e43180e901ce454a431d0a701d6439a1f5c21107d608321a2c349068a020241cc155029a3ffa3dfc43d09511e5673b868a8dd33e8c7cd83871f151b260a88f9a8d8f098c1ec468b8aa252dc4ab85968c6318c483481c503963f02318d0411faa075c87546119d0239cc0eb8e968bb71644619407d80fa46d22d6c41f09d91646600844d1759158ea3589d9016d13f60cc820c814f3dac05344f182521e64258cf5b2e99123e76a90ee8913453c3ce91ae887f03cc2fd443581e61a8a214c59b21410f0634d8590825304a4945439f8f2a3982182c69d0d4252da005c00b26e90bf632f8e3682533cc4b908ff4814f3b1c897407d8b463d5201fcfb32e65002e03e800b032200fc03e800b032a043409688070cfe1a1c34a85970aae4b5c9178a83030d00fe03e800b032201f4005803f021a26d433f9252807f1a0c2218839220e029c35a86b1001601f4086812d100e064c01f86af0fca04a4210826f083e2074ab28443040206240ca95d30cca1a541828d231b4235840e382fc860b1ac43cb892119fa395a094c7f50f7e207a053c07d08860804005810d100e20a4053839b136a2502053c00b00fa062441488070886080434a8e5f0cfe00fc41c810d025a1fd40c981952ba61994417878d103e1bc405383b10fce0dcc182818707c61b1c3b4801f010614cc385915d20c25a5c1cf83c111122484758812922f229fa1e0d173222246d487291ab2316131429d91dc873f418472f867f040219941cf89210bba0f042558429086a5c54596843f1d7639ea21fc2db0ad6443221ac56f0ad23a7c8ee8eae8853243c207c56f0ad23a421e0ccf10cfe0f0409490dc8783243c7478c5b0ade1314746439f9112243c1cf84ab0442229c96e8b3919e257a475f8e64873f22245058eb91671029e10087f5021a0e7c15887e924ca13fc4a086c9087d00fe005807d03261e3401f9123223e376cc98403f85a201f422182010016043409687f5070a064c0c48829100e0654ae9878d0cfe1a54207881d0736530c45f8a2f083e550c278922d062e00fc17e80a70782132c62d8c31237e42fc88840a79d32029c21490d50ae231ca01fce5f11261e5c21a84890962071c247803f205d12c677a8f291e4605342d6448f838e39fc02d902489131e5c4498e5f1d32029c59a90e3007e016a21ac88921da445c8d9902f225a0a44862440f9052201c100867f1072043409687f50326207c4da889112820f8c3b287e90a660bb4183913b0dde4b021e0cf3d038e401a182c7e9087a2242176c39f0562527a146ce79038e398a137d41b0519049658d8ff0814f43b43cb90e4801701f4ae98665105220bc403867f0d061a1c34b86950d22002c047947f136a0f8c0c381970a6600b4081811b023214a428c82ed060229ec053856525ae02c4b9283cf29ce38dc13796bf051e049418284ab09da211c4eb89951162088411389a5081d0c16235808f030e065c53d86e928fe2ca40948b16824b3e24180906121b63e0c25883c1024a221c43185db1759029e4148807011e061c1768021032e029c276835717ad0bb6010881d103613f2053c829100e023c0c38119023614a4a3f878d014e205ca738a5b0e76276c44040a7832e029c07b8bd7068a38da10cc7970f3a4512094c4d109963cd2053cf95060a01866148c39188e4a34627400b8d221a54343867f100e01f4414800b103626d403092d70aae5ce2030c68300fa19fc4da800b1036207434a88071052110c0308d750911018603e95d30d2e1a54348800b103a206c4da867f0d0e06ec34183e30a6614542218665100e1ba4001883909ae0184a0d899310521e3472f90610252119c3b492d92b22658c99282ed086a318c10c8073132e029c4908c730de631da21ac0131f06368c17dc68b1a950bb661490dd176904a699d939305522202053cbab176a071c692959119fa00fcc8e99770e05018636a91f5074211a201fc5690ade1e5c761400b8f121a5c34881bb23fe01f4341867f0d0e5afc21d83e30d221a5400587f30a32165c2b18e6f0a66205c3fa87cf0d2e574c180882908d20b4401f82e90c623df47ca8b3b014e21b4030916900aa0c9483081011c0e0a3c040406189a63f3a01fc46905da165c1808ba5007e30a418b8eb715821e6485c403f85a2165c15f874d05f63e5459d91191cea3fbc01f8c2880171a4434b81bb100e207cb5f869700fa574c18086910d2a1a1c341867f10521e3421d83e30a662214735800b0d5e1f94009956b2aea022cc9b993113b65544aad8ce729ae0ed49bc828f048218446d08d2f00c2184c094424180264bf47cf853b1c81002eb5f807d0876201c40f86870cfe20a4a51894129ce002c247894a8017))) (q (ReplayFast.packedGroup 6 0x413650490baa09763fc5ea413b900204ea812c2bd104e5da26f1c36d07a1322e6f1929a91a71d744694c8586d64092617cc2f0cda19a46424c2f991619cc6574c2d985a30ba4b2c60312c930b63368669185930bec2d8c2ea09312fc85350478e162882822c49b03014106402801a9f0b149c7c2503d9852211463c46d78fe61b5a81dc7750a4e01d495785a9303a493a0c0c681030140de3c2979ea06b1e1419850338ede4052815d7cf24651e3e250878ea04b0af4c455021aaba600252ec7bb14b9407e4228c1ea02b1ff4334938285130b1c1445007a5a64bd2801cc39108a32a2112c8a704493ffe1b883b49ffb52dc2cb91cf26ed3fde52b8ff1908a2bc2388d2f3267e3382109c213243a0842141c2830e225c62550c8111eba2a82507c7ed0a121dfc3b0834b2a9e1ecc37885d3141d3fbe1908cda9fd717fc1b487f12bfd3ec63858fb127653f864228c409fbf21145fb426784ce4df27ecc53327653f462ff8d5a9bfb1e146fe4c8f900252ccb7a92328f071e0cb8c4a27944e126c8d1821b191d31ee8ab8ecd05ae445210ac9cd1396501455141818302085463d4fcf8bfe3b0a7e5c5270f993f1e1b5871c9f8b209cc4c4fbd8a9a1f327dac12f0c593ece2ff94aa9f634e9c8fa49658a9a25927d6c49130293b0e3f88ec29f4720141b692ec9f371dfc1a596ec9f33034c3c58345283d243e0a887068987130c4874397899e4d0a1bfcdd5103e10841cb42cd859a0dfc1214e9b9d3615ac87e4f91a2da3e448094f0984223c2410945598ab249fa7c8c3c52249003606e800c9f1b1cecab285d09f170de4a924f898e6e1cfc3d64f838e7a1d1c2e64f798fa21f6440f45ab8b566202794d03703ae3f2a785cf0b1e52433a261c4c322ca13348a14f759e6240e40f18fb0989739a4625433f89921e7419f4f7386ba60ea174c2e905665be27b8c0130a0647c2320c6410ca13dae85a8f7f071642224a0c11b12813d9688f9121060d3d6e15783ee9e9b0abc1344f2b8fca649c9034ef39e56432a75dcebb1661262e54283e3236d23767a68f4303aa3bca36bd1cb0dad21c685582bf2aad0cfe071898b05b221c446e833e9eaf014c57081469e9b07647a1486b85b221ac4c54f49959257ca792cf2516190b2e16591889e173ca47854f439e92419c0e990129e7b41dc81681d514b51856a92880b0c293cde4058eee956b2ad48a84f358aba00acb1e44c3898e130c89c4f339e66070ca5c4f33a0ce07347834f299e52424c7e181d11f713cc60eb81dd1f990bd688e82f500525a42795cf2b038606fc8074f2ba0c607247df4f29838606fc8094eb783823ada793c25504853c96583845116453b767b48edc9ccf3a5c90f8e669e473d2480981c7219d3c8618c83ee9e3f0a7c80f4f1da5d6517a78bce8d202a5f4a78ac47b31fd1e562c787948907202c2414f0faa82173c8e74f0ba08607547eb4f0988324872780cf211fbe071c845421d829a087277fc2c70f160cc2136d1f504d93bee3c590aa96432fa423d8b209deb61c45ba4eef8fea53e2590c47f16413bb61bd83f49db703e49744ed784e64f9a76ac2c9090a597a58dc77f16353b2e12b83b085130a241974ec9815e0402763c417010131361638c4c96fb1fb4bbc4b7b96fa2e442848b7a9d870dac22697da9ab7209c6ad4ec189523af61b884152846202cc174ebb96461134586442f885e4bb2487c90f214d1c1e14e87069d7320ac9394eb781b64582758c80b07e93abe2a6896530ad3aae0ab871c9d4f3c6c0ef8fd696db0e2c16b8b6c9d3f004c2b885691a013a660098503016a472274ac77b2dd93a4e816979920ed3a4629f8543234d3a3e7da8efb038e40d2740ce8121513a3674681c9038e3d1a746d011039a3bc2740ce81039206fc8324e819f82070c8084e7f8a7a15048d34e7b8efa174273bc0e701c23aaa724ce49214a038c74a4e4981ce03847544b01960254ec88c4c4d84fa0cba61bc0130a8614ec7244c27986e31342848c269ce715ac02d4e6f98ca33b43d94315862a433a735c1870a21399602880570b910d3e1a783550101398e2348e6186b20d7c04048199df2133c26988189c6f4d0489c84d1214d38d639b873f0f6538ae3b987fb2705384623e8bf682f71ffc0bd4e078e264d426fec0c9283d17de3af8713198a17dc058989e9b13108404047c3ab8e27623e0c7770eb60af4a7b87c325621f049b34d818e2659dc6624d75812e5762632c05120a11d363cb8c64863b0c4c18e874c945f5ca4517902d038e3d626a4c1db1e21058e29e81629a5314f48414d2581122862687d2dd074934366868f151fa2074c81e4d0d9a1a3c040e38fbc9a1b07040df8eec8a2316ec2888e11039642ba67ecc671b0e073c6874c678382071469441259b12049260bd809182d318e3b1973c989731ac1f948d581b6235250cc0e914310fe63f383f8917f55ac45f405b8a7a016a594c15116512d562338b5494d300a45344c0fae4e3c3a53fc65f14fd235e07288d6978f11dc5e34c0d81c648f22ddc1570b75120623d848097b72094be149bd8efa26f256dc0df15b528063bf8a0093c301544f044e588ca139244ac66d11291b9640086e485230a44a434bb585225a2a5d7c77d312d2eae1578d488d8f1c543634b778efe611a5a6c49517b52cd62508bae965f119c5a647cd8eea) (q (ReplayFast.packedGroup 6 0x1acc29b80130a061f5c39d87430fc61abc39987cf00121a543259373018e047440f83a1186e12b400b8dc5153e12c42f385f52f6263f40cb85d1159a184c65185fb802600f42fd4acd8e661cec3d78d351a8e3514383c799185d1746399873b0f5e1f5c3e7881f26e6031c35886b30a6e004c28186af0d6a17440298f57006606f408187072af265d44228cd08e0f004c00a963f1bf1174639d874525f62b32258c9db0d621acc29b811d186e1f5c3e7881f095a002400b8dc5153e1ccc39d87af07421a549b980c70e861f8c3258013007a140c3578b2718b6208421184d708ca33b469382130ba222240a383930252022c2588b150f321c1c0a88ed8964f276c35886b30a6e047461b87d70f9e207c2568009002e371454f87330e761ebc1d0869526e6031c00985030e8a1abc593830b162a134c4228d350c2632a2593c6b10d6614dc08e87d70f9e207c00487330e761ebc1d086950e8603e41c98f8d0ac60144673988d1ead2a7e009803d1b46350c53685fb802a054497e411d8e7600244ed8745103a3f8caa88311023a1c5c97d8ad683f319cc3348a80823b3f8c34a86b10d6614dc00985030e761d0c3a286af0e6664dcc8d8d1f023a179cbd898fd032e2c9c688832e823b36c43f283b52aa21d0c3f1864b0d621acc29b80130e76316c2fd84eb08b611947c68563036641940fc850b0602040c08e8d2f2aa665543098b6e823b004c01e92fd044e14ec4548d3f242a184cb57400993b61ccc35886b30a6e004c28187d70e761abc3e787b323f21a8c004881f0742226c4d48cd5023a1a1c97c96bf09ae516c6138ce714da222454f8197162a3a7c2698c5d18da31d42938de6953f364c0d9411d93b61cec39987b30026140c8fc800911361f5c3e7881f0d5e04740cb8a9f15b33f246134a9f8026140c8fc873b0e661ecc53681399d3e31e208ec0c713b61cec39987b30026140c8fc8009113626a466a87d70f9e207c35181b3023a3f24004889b13b6004c28191f90e761ccc3d986af184e29b454f8da10ad240f208ec7e30fca1a3c2e580ed02723d5c08e4a9f93b6004c39d87330f66002444d850323f206cc4d486b10d6614dc3eb87cf103e12b41d086a31fb600f43a287e5037a2a7c56c807f051e108405b8b5f08d2009c0a68151089247946964ad993b6004c28191f903661a8c3eb87cf0012207c1d0873b0e661ecc44d89a9153e51ac358808101525f24566813f040e4e3a54fcce7015e0edc103820515d929b66d184d31bd926a600986af153e29b42848ad88013276c35180130a0647e439d87330f661abc40e8fe32ab664dcab4991b19aa0024b5f800b0926309a004c6b10d6614dc68f8db11fb6004c28191f9007a0c4462d84eb08ca26a4ae9819704020c0474f868f048216648698da132aa00224d4c0130a0647e401e81b3016e009c4d48301048236846978d6b23e6367a188cda31c02350c6df86c9002a0c4411349db835a1a6c7f287d70f9e276c40f4e05837a4a5a69bc15102aa34da4edcfe515ce066c4ed4ae78e761abc39986b128ae0ac43d9871893b7276c7f299310026140c3eb873b0e861f8c35886b30f9e1a4409a853718ca4b6c3298e7b018e06bc702906909b20d8c108805315cd41a63f283b500261abc5cf8c2d32d13816967996a93b73f9439d87330f6636c47ed95511fca276c3eb873b0e861f8c35886b30d2204d429b86530bae031c68f92cf002600f46d38e051a8a054c1204fe583361a6c40e873b07421f5c3a187e30d621acc34881350a6e175c32980c7095a4b3c6e0c013007a369c7268e591a8a370400a8797121d348669083191a3d36ae0098da31c96360c6818d630ad65e9a3eed12300261abc6d543a18026140c3eb87e30fba1abc3e782af07423f92833ce9931f1328eabc99751945419600a8d8f01c633ba831c0130a061ccc35a82af280d3f6e00a8da101d6363a557c193076110967ed8424952f4bec6c44a6580261abc5328a970a122aba688c73b0e8a51fc101832c80b7004c2818da119de103c6cf805b1a213476009850332ce386c67c8d1d00b63852830c99f04163c9282dc013007a217497e8e031b4235acb188ceea0a351c4a36946e9b6f1f94b3192089b6336dccad82991b61348602780491a413f8e35786b52ae2119cc7c442588be2d1403c84249fb71f5c3f28b4508764cb2573c7d70fba267c4f78ae69fab328463f8ca7193a26345a54fc993e2657a7bfc0130a061abc35899752af2334a6eec2b1076136ae6c58d9919de38ec6d54db7b2b63772693cdc1106636da09ec13d112a349a6e1c04d0096353a6c9d47f133d354e6e282a10532658cadb8dc29a97354c6c9814f1a95354e0a681551aa53c3610396e69dcb38d4c404e8f8eba1d7c28d43e989520fa4c2841c19d1e070478681d31f9107060e081bf1dc90efe5018b370ad20efa3d0c7a10f4e599a5b6c56b16d926ee19189ba843308648c68799227d3d86b3583409ea3126c16492c891071ce44414f198efa5a0c3d946c99e3205543644f19a16a054c7bf4ad5a98a164c56a84488b3f54ec78c407d8b3e01f278ccf19212e3f5485a800d2149167e2cd859f1ea1251e3cd85e48bc30b5c12840098bc25c3c4a3804d0096002445c8fdb1ec253947f14f97a41a5c627c3c70b23d10e1e87b8f87070e3e5a827c2b104d1) (ReplayFast.packedGroup 6 0x3664abc81391b1507ce2558015099612fc69d8db51c4e35e4ca581510c3e0ee445695111aad04e61c68bbc80f701641598ac5095a2074348801d1b81016600487d70fca1f3c02c813900f607cc1d8881f0d5e1ad483341f3801201ecadd80590026140c09c91f9239203e439987d70e8a1f943e7881f09da55c4184826f0322391c22398fd20a213746cc8df51af2372c04581f31aad09bead58ba480f701640098503027247e48e480f90e761d1454b80590026140c09c91f9002e09bc8e480f90e8a1ccc004957d061263f426e8dc301161f940c8844700f620746e2803d0d621acc29b971f186e3dfc56192fd20a205346ab426faafa01ec40e80590026140c09c91f9002e371439d87430fc61ac435985e70d2a14dc3259373095a30dc7bf80c70bf62b3203dc81d00b204e403d8e9920c501ee02c80130a0604e48fc8017103a1cec35886b30d2a14dc9b98f7f00f6031a0bfc7d70e761abc39986b10f9e1eccc92881e8273198c02c411d80261abc72b8dbf1c76340a02cc11d0fae1f3c02c881f1bb61ccc39d87af0012004c01e87430fc61ac43598537186e12b409c826f0d2a005c32593731b8a3dfc063801500f64bf40a6817f1042107c21191a52e3e2d046b28d690e0e35420bfc7330e761ebc00986af184e316c0bf407b8e661cec3d7807a84df002408e805902721f5c3e7881f0d621acc29b84ad1bb61ccc39d87af002600f43578fdb113609bc613882113e246946e28f7f048205346b18d610ad231e2137c01314da31e42b48da11c36131c6f441398e661cec3d787d70e861f8c0ca86910d3604d42eb86531fb6226c0638c2f0356388c6f78da71b0a34142638d5d10d50166004811d103a554427681390e861f8c35886b30a6e09bc34a864b18b6368c02c8dec84df554439d86af0e661ac47ed87b306221c64aad991b0562335468f8c5b05f104e600987450fca1abc39986b5032a111c0d5830d31f20ec48288db51bc233e416b8b7a823b09bc3eb87cf023a207c399873b0f5e04e400487430e8a1a540da81bb1db60e4c1848f8d055e33b2137c69b0271047600480130fca1abc40e955109da489cab8811c8273002417d873b0e661ecc09c889b037626a43eb87cf103e1ac435986a30a6e12b413782af20c602bc040426f8d621acc29b873b0e661ecc44d89a9036a21ec66a81bb0026140cac88fdb0e8a1ad41848aeb28d601fc2e5868f04de37147bf8a9f18f215a470d8de91a82131c30995ec85f704e444d87d70f9e207c39d87330f660024009803d0d621ad43598691026a14dc4d48be30bae031c2568c2f159a388c7268def1cb2369c0a884cb1aa641b209cc73b0e661ecc00480130fca1abc40e956909da489c573811dab562e7a004c0130a06276c09c811d00110be66d18dbf1c0212c48ee4009827200243eb87cf05f2138c3108ed12e3d0be609c81930fae1f3c0048c650e8a0be43a1809d09ba267c4ed929f0e661ac435985370e761a8c02d82fb103e1eb426f84251d3e2224343903d018d10962778daa85f71ac435985370622276c09c87d70f9e002463282f900b6064c3a28743013a13744cf808b253e1abc40e92c11a961e346d58e9f11120bec30784d918b50c46009853b0a82390217dc21f115a25242f284d11bfd04e600489db0026140c3eb87cf02724b5c8e484e3103e17cc4c2413993b61ac4359853700123484c9480130fae1cec3a187e30e661f3c17c81b302720c4461b87ad103e558c07f86210d2a005c1598425076e0ea4a4d8a650c964c940c3808b067a06f42e082fb1a5d17060458013007a58ec200c151029a34b2188c1390f1a002417c89db03661f5c3e78c650d621acc29b8d213252004c01e881d09c6016c2e58e5f1a6e10041138241115222b40388e0312920c4474f85e51a0259346914401b2521f941da80130d6212ac2008a6509623a7c5308a5f14d6184c2938d3e896313447004401968a398a09cc0090fae1f3c63281390e861a547c6969a82730024c9884df0d5e1ac496082f913b606cc3eb87cf18ca1acc29b8d2132521a8c02d85cb1cbe04e41d0c9a900164a1a09cccd510f61a3c0058139002600f46df8d43121e395a17cc7d70f9e0be4744801f2e6904760d491c880b3004c35886b30a6e390c29d804f002a00f440e8e0102aa490414f83bb252e10040de8dd7028e0f146b1400993b61ac43598537002600f428187d70e761d1435787330f9e002408e869526e6031c1d08c370f5e207c76884ad0352005c6ed924320ca0c2c6e28b1500f64bf40a68d6319d635a46a88d4d00b2353a03dc0130a061abc269884500f6335a1d0c11d0d2a276c399800903264a7c35886b30a6e004c01e85030e8620744fb95511b620e840d4859520ca316c23192431a9655d48cf84010962363c6cf8d6b19de65546c6853b0cb112c6aba8013007a4bf429d8d5f1bf635fc0f98dd28743004c01e8da31c02390c6f68e551b06013c29d81c50b8104761d087330e7604743d880130a06276c8fc87d70d5e1f3c40f889b15b10e86399873b023a1ec44ed80130a0647e4004889b14da06a409c411d9fb6276c009850323f200240c9929f0d621acc29b803d0e761ccc40e89f72aa21ecc3518db13236347c08e8c5b035213ac7868d4b20b60904912411d802600f46d18e0102aa0902004c9db0d62)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2453c473b801250a2399c00929d11c8600494ec8e330024a734707801248da35ac0090fd11ace67e8d6c8d63016c92689c08d5f1d7ca934687908a311a33dc76f0ee6337232cc7390e821eb2212cb6b084a2d9a329c4dd0bf51906666866b1981187ea5d835a8c1f3eec87345fb998619ac66745e596a619a45ad45d7990219dc59f45d186e20fd22e5c4771c21170609b8a711f7d16ae4008f8512d115f64008f848a6b3b747c044ef864a0fd2271c00901e235d2270c47323c51376338986a89b70f9cc2844c788ee11fc5e744b18cf24d32256cf29038a072c7db43659e160d947ba90931f7111060e88f7483b311040ec81dd03a2079477b41d988823ccc82181d91e35110622084ad1a9240e2256c1c5039e3bf2220cf33219d10964228b30881740f463e44018a8a251a1fcc5ab0b910f060ab88dc8773190494143a98fce305a1b0c7b706c104763ec811c87430d246fe4365838a3cc21b1c36d31210cf6269913080f7053c03d43118fb20fe2144c78505110a0e3c2828285f715f4b8842f99056467215ad5471325090618b923a83e720146dc41b18fde40620bfc7211a2504f603c8aec82730a9c55541358cc619ea08ec6071699031e07389d6813b04647b7408d82aa3c7a045c667221d01ee14a840a80b719d47c740598fda3672023c29b1a3100560d99095004e5cd2009c0ff168d002600486a1008e004c28191f9002a01442e5805700a6002439d87430fc61a5c1168a650c964dcc19e808d018e393409e856914bd005600486a1008e3354009850323f200543998ce900121f5c3a287e50f9e08c4119863900b205fc1d8830920a2557c62d8e1e80b31cec399800904621f5c3e786390f661a5c9b980c70bae08cc116804719aa0054674881d15c2226c2548b21185e38c2023c69d0011005e5d98ba90a122ef200ac0090d421f5c3e78017103e005c00484e1002a068c66a89b10e661cec3d6800911361a5c009850323f21cec9b985d7018e30bc4a5903c802f002400985030e761f94399881d14361ecc0bf801523f2067c0d18cd5076a005c74f82330d2e31e462d9373108a031a00bc7450e660c2c009850323f237b47008dbf1c96340c5b68d42802b069c004c00900b21abc35a80150fca011c1d894530e8a64c4c9389dd0fae1f3c40f84e31ee2489c00b807700ae014415a86f10026347403d805b09962924525407b80a2172c02986b10d22065432f820d1575011e00b8021025a0164a3d8015001256ac00b80590fae1f3c00a881f09c601442e58a170d62287ca3d80531a96015c0238009002628742938dfb1c2a39046dd8d9f053613147cf401780b21f5c3e78015103e0ad4271993100121ccc39d87e50d621acc29b8e6f25be39841b18e89076234746749050802b207400a8ddb013a005c3e787d700b2188415980ff158a002403d8f7f19da1cec3a187e30d2a022c32593731f1a107c0638a5709964b3c711409d903a1cec39987ad00f6004c28191f9002a376c00487cf00b21f5c35886b50d6614dc632808b083e1054a9e8f7f013a0e84744409d8026140c8fc91231a3a04742658e9f1851022e03d801500b200243eb87cf025a5c7c0868e89036d01ee34d874500121f9400a8195088e376c3e780590fae1cec3a186b10d6604d429b8c65018e0be40d580772246027468e8ae309ba04ac83084db20a1005600480590fca1abc35a8015240e514c0dd80590d5e1ad400487e5002a481ca29807b0026140c3a18733078101ee34d881d0e761ccc3d680590d5e1ad400487e5002a481ca2986b1082a54f479582d1083e1f3c00987d70d6604d429b8c651a3a21cc2658c27250e0d1200ac0090e660164159881d0026140c3a1947b00f60054a9991f9158a005c67684ad186e022a00ac07b00b200245eb805928f60024159881d224603dc56284ad186e005400b8ced01170edc9928f7f0802022c009803d0d2a4bf42e084cb181d005602c82b3001251ec89180f7158a207409c84ab13e24c947bf8015158a12b4009803d04820edc200413980b203dc9c9941b103a1cec39987ad00b20acc0409287135101ee02c947b056620740048013007a140c3eb87430e8a1f9435787330f9e04e403d9533158a12b461b81f30622161400b862119da526c1db83a90fba4c9404582fb09b6110433081b1080238140c342fb85660bec1b2431180b20acc00985030e861ccca99881d0fae1cec7b887ad03320d948fe82f9018d0bee1fd83372726293c50889f9263e2a6c522426f81ee4b9a03dc69b03e604e402c947b0012207403d89f109b64c9413787dd002a016426d8419103a004c2819591007a1f5c35886b30f9e1a4429b8c65095a090478485fb029a051c696426f8e761d14a35833480f707cc40e8059001201ec13741f38d361f5c39d805903e6136c41e80c7001251ec89180f703320be602c82b3158a1f5c3a187e30f9e1a440408c65076e175c329820d0a2204f44f141f380b20024a3d912300f701649c9947b0d36016407b807a827304e439980130a061d0c1e080130a061d0c02c87332a6612ac9c9947b0b0a01ea09cc05909564e4c004881d027207cc34d826fa8f61ccc159873b0d621acc3d696f90b9636dc29a90511a3907ce15998bb2e6a007c66f4139a8f60acc00985030d5e448c0578199158a12b461b81f31a5e) (q (ReplayFast.packedGroup 6 0x4be411dc263002d06e6828844b098208ec65a40978ee215242ea85a6802f41444158a3909823aec0dc844d08de2f1404b8bad0ab619f4b5b8efb176e147400b8590812f4144260865f0896166404b92cb16c506e68288a3909823aec2258c590b961d3c620865f012e4b2c62b8c330cf21ddc15f9801139e27344e5807511de240c0dc8c291086147c86e8785238e0cd476b8bce837330cc5d28555016a51a4c3e81b90ba643740ab85a50e5a4db23a7c4c11d76172c828882b0ab619f4b5b8efb187230a4620851d0e9e313a5b1c845178529a634c94689473308c5fb84c11d7611dc8288a45173a2d8c5f18a3914d2407a51cc82b0ab65adc77d8c0b17f6304428e8c1b0e9f14242c8c6772329098e323844d09823aec23b8a4520a2112c41584a9057e337c5fd82630b22156c4f187e91b363bec60f874f18165dfc6088c1b0ede1fc428482452626641a131c44b20a2130415f8a45105616644228c1f0ec21f941a596a30efe08ec1848a39015e51fcc28923f04c6526a66fc82b0aaa1d9c18e927896c7113433e8c010cfe191c66f901e8373197c69881b8812f20aca3f887106924a849bd80971a622d8a66fc5990982414422582bf06965a8ca3f92c88c8f308c2268c5884770b04b51877f28fe08ea260c65f089608b4bb5816d036a181c09640ab944a112c055816d19cd02ae8288cdf015e02ac2cc8a25089603542608be3058208ea260c59920a220bc66f80af0156035475d882b0ec22e943f282bf06964b24c288647246212a41ed83e70382130477c423b8ec20d2cc28823b0611339e32f822d16ae06d4016812c99bf112cb51905099ab1d747034cd18c02152c9d24cc1a1b23d3c0e3901c995f58d4b734ca381ce34f2640c1dd03ae401263acbfb28862f4a4fdd2ad1e8a27ea2fdcccf0bf626b23eec46f288903463ee80d098db402c0df90c28597118c2d640ad815a0b2a136c26d1e9924063668d3313f1049e480812698cf14f4b1d4c5d8b7e4e9a621c3a72a7530f67c498e0986f0e24a688d16985f58a44dc4c27873a1ad260bc3c5029a518a438c3071ebe3d8c4384c05985a31243338c429807036c78e88d497fb05446924bf98b624e9a5d3c5af274d2df69ab87e528d52dee15b8ac4935f118455d89af025a5c924d7c461058626bc93d82ad24e12aee1c0816f272d2a0e225885294cf3f342688ffa846b08d40404a1f8bf255b230cc75d08b21c4c36787f3003a145c703851514ca4ccc01280810c324eba3afca0308765c52357d6a10ef61a5446945f7900a2a0a2c6ce9b21fd15de50f8caa8a3332ac4ef8ca6879f2b7c5528acf13ca29ca00ec5f30d5e627400e83cf0a321c4c3af80b50cc602c4bad85f71b02163417b821b0936291455e934515be295c5528a37141a51945be4519879e62742f9875f0a3263240588d808a330f3cc4e87170aee627437885f30d5e203455d401d803a0f3ec4e87130cc6299a00ec80b313a1c4c2f9875f0a2e00745d38053004a008402a80b50cc6611440e88170a3239a41fa83cf0b1a0de41b8989b07921364c398b7a89b313642344ba7b13a1c5c2bb49f59ea6408c0e9906e803b03d4c4e87170e261594c6b82f7031649c4331819d0346510c029802500ae0074a1a90510d2e14648c2918f20163e944fa9186963f30746018c05163e26345fe4b33966611fc23c8bf8973f480411d92452f3d07360e684bb174d2deebfe864703692dde0828613024d2dbe6ea992528452db6132845896d306b41da46358c6a5ffa5afd1a503652d660ac86010ce2509a5a8c51f206d29964058a650d9d2d369ab890e951305b45444b4588fa19c47154b3f8d5220047d989c0967b2564316425b86ea096a30ec61d07490cf619e8b3d097212f484d4b3d867a42b4267909e95cf2b9c3208b6896570ccc4a54b2788822caa590c883065d2b8e6b38da9037e361a2accaa101a61562220c441189219dc61e464195c6190258ac81726c12b9e5718ae716a12bb657797f495cf19dc3348b588db32bbc36c4ae38ce219dc6574ad9900e486a566c77d20e52aae40587f5153f1f3c91945d784820fd2220c6710cd6310a1b2cf0b08820d92045c52701150cce19985d706662254334867116791ece18e87b2953b0c5c3da4a978d4e1fbc0f94a83a81650f253cc16b2f3929c6c01820e94db3e6cc3a87e494d71aa4c53425b84b60ec23e0c4510f8129969df852894c31fcc38587652761297e22f8a84949f1064c554a4b88c64532524c845179d287e4f28cda82ff18040bf9382943b1d5c3ad8b90942f04dc5e74a1190023f2a4c9c47f1e451ace3598c671b51175e44a85d686530ca44c949bb81e64de2004c00913751e8600487a086ff00241bf42e980120ba24fcc009224127de0048f3693e3002490b49e380123ae24eec0091ddd0c76004831c85df002417745bd801216f24edc0091dc5275e00494e093530024930499f80123ab24c9c0091c11251600489448e1f002438743c980120f224c8c009132126160048a9c85cf00241734891801222424a3c00916ed243e004928091bb0024b33489b80125f7a43dc009243121ce00497dc90d70024a0e47e980125d823f2c0092d751f8e0048a828fbb0024af747d7801257623e7c00929bd1ec600494a2873300241cc439b80120e6a3d1c0092c811d1600487a28e87) (ReplayFast.packedGroup 6 0x6f402b8233070620bc0118021003e014402985ed1daa1a3c735448d957a0bf402b83830ede120c10089cb24c654b40ab815912d62912100cce715d22af417e80570706014c4ef86c308fa0802241c0230a9a152c54785e714e50f3e02b8383105e008c02a8051254a1214164868f0b660cd217ec38305fa19a455e42fd87062af433b8acf0cca33ac4f741f980ae11ac67c4057957a07e402b802305fa1a641e78b690a4e0e0c2e48ff6879f008c17e8699070607e4339805700a2014c4f78681041611acc0089cb24c63fdc2f98d0085fb015c028805305fa083428889ee83f32a3c01185ed1fee0e0a052c2bf06961dfc97d405794ae2af41c180230906015c0b5817702ae0e0c417833313de2b3c5478477094d015e1c187fd079e055c011805100a607e467584e7014a27bc2c68a45151e2a544e58903288a4f3c5128a0d08ce015c3508f2280af0e0c4f78a450ffa2a3c54a89cf00ea1ddc052882f0046174c02b84a919be471c539848d2a31139e1e781f900ae0144722967d0fd107e61c181570046120c0fc8a4508e22b3c54784a792ca600224ed2632a5912366778a8e890717b47f843cf8d2a008a1c1caff0706002c578438380460c4e34a96a085fb1a8401140798d523e1448c40778eae3342011c31300f2008c03b421b8d0233aa03bd28715e100962458a308047008c1898af0804701e4011802515fe08cc552876f004201440298ce715d201dc4fd8a4b05fa1e5c0968a8f1db2175453986631d1a18344748abc80ef08cc2358485091601dc5228a370cca0db48fb89cd13964ae45ac8acf0cfa2a3c02d8abc804b2bfc012846b00ae01443b78aa50436399433e8acf157a405467d8a72843708cc54789fd004a2af409b848b146d0096119805700a2014c4fd8797004a0bf454790c908fa11fc100ca45090628da012c05100a608cc585802505fa2a4a012c23300a2014c25789fb0baa29dc10d8e0d0cc6164c40e8970804701e41c1823313de121c0118663079e5c14c1b819b091a009457f4023846608044ea888d13de015c02898cb090e00840118a4508c604b457f849100ae014454790c913fa3dec23d95a0870712ac10b8221115e2684100c9ef00ae0144c65848709560804231846524de0f3c67e8a45108e2af45528a8f144a2834567946519ce0dac3f882bd0a9a298c574420193de121c24680230cc60f3c4f784ab2e0a211c012c49d146e11ec522402393de1234028848700aa008401180250d46129c09681b50d020804304838309ce205440d86b50e7a1d2419a44a7879e453224ec6650ede27bc5398abd154a1a043fe9383159d0f3e24889ee85fb015c028821b2d0101e61898a7d0042007c011802500f2002c5264079888601e400584a713d101e63c081bd00f2191c5594079837a12749ba867f0cca0f3c32381bd003e00840c3878100a6307456381590a9a180ca96896712da4ae445285c10ba101de0de807700a2014c03c86a305fa1442323c64700162ada323c49d0042007c293878926ea441c0c3869716d1127624e821b1c1a226a2e8c781283628b21e7c46b08850c4e1e7831300aa014402989ff0ba228dc3bf8f9b0656086c706890f1cd20cdc52283fb2466234c5b145d194ae17243bf8f9b0436383448787ad141a2914378932b120e4abc4e08abc8b93015c01a8ae88b1b295c2388a448927015c01a8ae90d5200745398abd1486273cc0043138626015c01a83cf08d601dc012807915d22bfc3ba801d14e62af42a485270ce660044e789cb00ea498c2d2877f1f36234c973851b19e2197c68043138ef6234c56f83cf062626d452243138b1a124c40385d1146e015c01a8ae90eea295c35385c91f360c4c50682bd0eb24cac4838bdb30662b3c4f88a728ba3015402985d08b931dec02a8051164116362498a57144a26d43bd88d3266201dc01280790b921bc494887ad148a146c53987610c8e4b9c5068469049a16322e4ca450f563e6c50643cf951e015c2e4805107f22034c4086f10e26156c1e74a7d8d0639922e4c05700a219942e486652d422a4c53e80a50cd233ac5404d038efe2c82680ca73159e26b45524cfd845605b4c1b448780a2014c115848702d6082a67cc05500a2605a4fec05313fa3f4a677c52715d133ae0288053045a6222674c7632305339e4048f5c8ba310542e84cb5882a3ac25b4c05700a2014c6864b63944a283454d8ade94731d8c8f4407d80fa4a624f1c1b72ea606ea439cf13039e072c775474fae4640040e581bf20ad176e07c80b68b23179c7fe44c18fea0ddc35a423b80520ddc6c48eca83732da41d840ab8fe25ed200bc23b0156164400580168157414411d8647002e32d416089e30371005e11d84c120a2112c00b826308d612a415f874f0b221dfcb51834b13c651fc2ed832f015609cc145844d18a62ac4620474f8476130400b84a908d6098c3a786471d76197c828882b0ede21cc2ad91e11b363bec2fe977f048a28e42268ba917662edc5de990d320d28e65d28c41189e641c3fe8d5b139921ce131876f0982005c254846b0e9e3aec2ed8679108a30a46209907139e01d4421851f238e43723a7d051089621cc66f80168c8f28942268a568b232f0c2268c5684c7191c5e2423b84c6291411d81b90aab002c60f423b97ee08ec5ce426397ee2e7432f91e10fb2))) (q (ReplayFast.packedGroup 6 0x23849ef839102ae5eea1d0d6b9238e154caa08594871f2f141b58cab0c021adc5df86a7104a2464402880117da33842508351a95e0e8451542e382b64fb462c427bad6e3262124c16b144d05761a8805282b732ac03bc27b00ee2f143f78c7d0cae180428487a10c2e118416186570a121d5c2a586010de21fbc353882512a62534986893726d249dca08943f0e621d84b8e8245013e055c183939723b20d9c3ed8379122e0c5c3758ce10de6200c5f54077984631f403b894d0f420b8c35d8bc50fde32ac30086570c2d01de6558bc50f4209ec1718c7d0a9649dc35d82490d7200ec1b582d10fde1a9c41286010cae26b4b8e891702b605741c7862310ca01dc30b8953126e50fc072959915fa5eca1c7cbc50f4209ec1718c7d24ee5c740ae815b06d61fbc35388250c02245c4d686570a961aec12486b900760b4403b86170a8a254c49b943f01ca566457e886d122a213c432859b0db614ba171c2e30c0232aa171cc7d1956195c02c427b930a31f211cc2bd08a20dac12687590c021fbc430885510da230431e81210a9e0b8c46788cd12ea23946ad91ef071e10dca7b815d078609ec36282390a0a212a13dc6dd04f5153e2a780a28c7b0af4228836b049a1d643f78a1511ce0574051454f88a2021c2a7863c930b32ac3008bc50cae2e5c126805892c719ac5c5483da8862fb23d0c7a118f91fae33598ec8f431e8465547a988c25b0a3d0c6570c020c8225ac2bd06d614241728fe912c625e425a97ee8c7b180415e836b142a10dc4838909261a21648ed86130c79155635481f2848315444c24185983e061400e8bfa830b06143578554830b506c3c493730d2247fc4038b5d220e06143f587f51822306c3538a9c830b1e249b986970f1247fc4038b5d26e61a0c883866500161a543d0834f0f6a207412080a717e22c745f9818517dd09063c4910726e61a0c34a88070cca1594a0d91ff16ba002c3d0834f0f6a1bc43868b1f1f361474414846904821ea40d4839d081e2b0435a84d30bfa2fd462d83208f5306cca3f89ef16425bb423487b50796278440e91748f433064609928d18110f2e38683cb164109063c48807107a2d749b991ff283620a44a088910f621ea40c381970d6a393c233837f0ed209043d08b20954b5ff43d881b48be3243c2f880cd1402484c5904a9d97922c8c5fb8b9d03e63052549c6630b92460c0588052830b1bc4386898d1839060e0c2818284ff09fc79349b38bfe1aa440089b294d71e2c6b748f585825cba31dd4130c76152c634472986d21fc4300854b0ea62094354876d10064fc453587c912ce1ca447a97cb2e392a3eba281b695030a947ad4a7f86e21fd4b7387cf07c2489a209c41304c2003a530c80914c129f63f9880914825c2c9d984232952420253bc45f0fd129ce0bb944294b31a5454e4a5786a6293604087b49497128411685ed0d0a5bdc93f81671485099638a82652d1113de15f84f68f5b1eb44d74497892e4afa522c45f2cc5130673b90a701c63a5a00fc01f098108ee00f823a846b007c11a49af803e26ba521c01f1ae11b6600f86d8947f007c5764013803e004a51bc01f216128c600f8f96945b007c56a4a2b803e4832512c01f1f310ee600f83b89317007c4c54a1b803e2c6a506c01f1b1127fe00f8ec6869f007c1a749fd803e39821a2c01f06890ea600f83a8856b007c15a49fb803e5bf24f8c01f236d27be00f8e8885f3007c17c49e9803e49c24e1c01f1385275600f8de49363007c7d44361803e0d823dbc01f0f6d264e00f8d9a85bb007c16e4135803e04d24bfc01f155125c600f8a1a8c73007c31c4621803e18824b5c01f12fd259600f8af6921f007c66248a5803e32b244dc01f19351fde00f87f6901b007c61047e9803e32423d6c01f16a9144e00f8512859f007c16747ab803e31aa3c0c01f18a91b0e00f8b168c8f007c603460d803e2f8a08ec01f0239174600f8b348b93007c5cd45c1803e29fa27bc01f09ed16ce00f8a2a8b27007c5b8458d803e2d5a273c01f169d12be00f8b2e858b007c1624377803e0dda0c1c01f0305129e00f8b468927007c5a0448d803e5782243c01f1649120e00f8b0e879f007c57d4383803e2bd21abc01f15e50bf600f8aee8437007c1ab4201803e2b820fcc01f15b9029600f89b08103007c56b4057803e2b4a02ac01f15a100ce00f803280a7007c0404051803e2b0a012c1df1f85008e0e58f10803f008c1c1801f004a2bc452285ed014a07e45478a0d057a124a012c01f00ae01442438ed5079e27a200fc3830ede007c02b8acf043627bc10089cd139623bc4818053068e49bc012405380ae007c56792a5148a0e0c10d89ef08fa2af43fe823300aa0144195848b146e04dc1b683d307f662ac9978a0d30522892012c3830ede007c567821b13de08044e58903139e25f46738ae90d52015c9528a450cbe008c2e98337068e2834c3d879f0a8e60a43788a25083e00867bc8a58803f0e0c55e82fd00ae08cc411805500a2009400f802109225c141958685068e49bc2418a45151e283467382bd23aa2ba200fc01f00ae121c4f7402580ae00842488cf915e100864f7801f8c5e2af402b82330706008400f805100a606f424684a7079e061c51f84af090200921e7c1bd05fa015c119838300a2014c22d9663090a0f3c4c98a30894f) (q (ReplayFast.packedGroup 6 0xe469c40bf81e2377c05182531b2e2d24031828f1aee051c0de81f11a36037404480bf10f222e446286b91b920aa41528df31b6607b403342538146019ca538e13009e03c46ef80e70146017401c8145243a0a6c0178d771a2a021c67b424f8d42365a078c0f104a637cc05191a51a7225fc90e828f055a35dc1278db284a70acc129429b8d5a1aac0a28147020606f4425962e81e303c46f98e190146339414d8e250e66051214dc0a300ba1ab435582a30a8a0a6c6d982ad00a63a9407b8d1b19ee012401b94c7010a212c081814485370a8c051921d234a35dc69c824f849e07b2078c2b3076e386407d80f101ee365c68d8cf7010a028c02e8ce50d561aa450c8e21028e574c1038d77028a382c694802f1c2614dc62e94e284a703fc1db41ed8d5a1a9c1c582528147028c0f6837d1b920f7c6f9942505460a6c14f8e251b66377c72383492a750df60f68295052e09e60f78df283db028c69c80390776017435686a907b6372402682791182229c0f68d9706fa346c06d885507c238642a0853d0a8a383c70994851c490f8602e869511aa38821bec1ed1b2e0eec35686a907b6372413c88c1114e230c02680a31a7200e435596131aee041c426808719ee03b41be81bd0406382c1008a0904410df6b098d971a7200e402e8143005e06d4afe8e0f0d363864074854110a907b61dd86ad0d520f6c6e482791186485402680a31a7200e467286ab2c3e35dc083884d0112021c68d8cf703e206940a18e1d03da00bc1be86131c1e1454955858111310f6e1dd805d07be0f9c6f98e0b07b6365c25c83e11bbe1a5c3508e211c321034419879d11fe265442441138226184c34e8e1c87c30a9c0fc43db874e0f7c6f983e71c1612dc1dd907f037a070ca1c8d76874f03a40738e191bbe0a9c4bf41ef903a38920f6c05d2929054e14982971bbe25c471241138d561a9c88d83e08147044c0518d97045a5b9a089c06f1be63394147829f052a0a8c14d8ddf1b9238946d9897f07ca0fb492189011c32383c0298ea501ee346c3658cf71ce6384a051d24300de37cc1dd805d0d5a1aa41c280a3118209e46e483e71c1612dc20396e711f206f44558220814701bc00783851be60eec02e88f7114e101c2668ddf055a25fc70c80e9195d01be1ee83df2966490a02ec6ad0d5201b402e8d9702a205540a68d391be6355403783bb07be490c6e4948d02c101be02e8d97029a35540a88067a34a34e202ec11300ba018c6aa814b031234e2031c1ed02910176089805d1be6054c0a781ef1a7101766bb80671a72052c6aa810700c6017403686ad0d5601bc4c788c11096022468d863d0d723722037c81d1c4a01bc03686a90d4e1c0a033c11300ce018c02e86ad0d5606840ce8e1d19ee021c1d383db1aaa04244258869014615bc1f0c6a11c310f6e0ce8cf7322606f40f8822b1a364e4c13a8ddf1b660b5c02f43a7833a33dc043811300c6017403686ad0d56058445a884b021207be8d28d5482c31ab43538385074e1aea089c3bb00c6017403686ad0d561aa40898d55029634e40b08dc904f2230c0c486dc82c307bc0898d55029e37cc0a58d3900ce018c02e86ad0d560f6c70581a10312067470e8d7719ee0754084808710962144434889d0146058432b8b4a83df044c6aa814f1be60eec0f78dc90552226a0f7c14b1a72018c02e806d0d5a1aac35482791186231443c83e11a3607bc36ecd770212213404386db833a33da1f0c14b1a720f8404481891aed1aee1298db287c306f403380be822708b41dd806300ba01b435686ab0d520f8468d81430206044c0858d771a7202240a9884d1be6230c1ef82791b910f86077814300de01b435686ab0d5200bc013810b01aa34e42cc81531be60f7c1f08dc904ee232c498852b1c262dec7a446b98d5a616231ec1f107be051a311ca99166516568c0900503c23cea2a9cf430a9f153c0ed81d71dd1153e77e81e11f71060e0c1864e86131dbc3b88c9881670d1415f87670dbe0c24059826100a50d0e1a1966b260114be20c89b08a0b2904385841f14f90f0e3f189dd09510e863798fca82cb0594bfc4395ac76053494942418ec609021c8d103238e2a84961438f903e0ac411a940885c7181c01941f388fa1f020adc123003a056a091c123184607cc1648bc51956056c6718c9905c626bc5cb960b2886055c5b58d7d0cde33844b4930d1b590b8e5f68cab0c021adc5df815b0d4e20944d78b97049a09ec62c845327ba201466141f3978a32ac35b8bbf02b60b8c5f686a71986449c13d8b6b03e63162171c82d02b621ac5e286b7172e093467185e3328220b443584952cc6510c3c582c9224e4e0462c970902de06341718143103a37da171d109097e423213dc4850473116c11982fd09d1048e5e28ce305c609ec0ad84270d6e32ac5df95b1172e0dac30085650d4e209409191ef122e53dc2358c590466330c0d8880519c22fb4bca8a3c82470af4126875106d625e446688e11a0e50acc6f839515fa1bf437f812304710b8e13d8ce305c60ce45cb42e3978a09ec5cb8ce32d7a12e454d427b85c632ac0ad8bc5071e2dac0ac846f288a242442c978104f50e3e6718bc506d6109c17184ab04c6056c05a87671956180435b8bbf0d4e209411686632d6e3264661838f255e5ddc67083a117da0ff4820951d120a) (ReplayFast.packedGroup 6 0x365c0028d55037e386402e97f8814701347078e19000a3554025805d0d5a1aac0518d770212037c67b803701ca021c426884b10d203c468d80ef00a60a3c42e853d2c46582470940f1800a355408481d30105037e06f819d1a71037e0268e0f034a387424680a31aee03c428e95e70eca037a078c04d1c1e069470e848d014635dc2c580df81be1a5c0268e0f1c3200146aa8e2103ae26e405f88971c26244427a96490b3214ca06fc04d1c1e00146aa86971c42189470984f52a82474cafd87c28147013470780051aaa028c34e86971c421894709954129524e9c3b1818b2e79028e0028d55009a383c0c48d39020a00e470c804b0d5a1aac05189b9111e21340c780bf1c265504a548763031633dcb9e8085232e346a05fc6ab0d52058a051c697009a383c0028d5519ca38840f081e31a36382c8cb83230f16294cb2b84f52bbd020e06f804d1c1e00146aa804b00ce16642ce93a71c25019e35686ab0f0d01360338e19009a093a034cdf303da36ca026c0671c3200146aa804d1a72041403486ab0d4e01cc34d8e1d0c2658fc035850e80e700140418d5480cf013469c80690d561a9c2a0911b0a1a184c2b58e1d19ee019c6f981a51b2e01cc0028d55037e06646bb407381d21aac35380690a8214342b58cf72236184c70e80051aaa06646bb953f2b9a0ffc86240678d561a9c03485410a1a15ac67b804d1a72446c3098e1d00ce06946cb406783de03a435586a700d21504286856b19ee00f428180051aaa012c02e86a90de2559c147829705420a746e48ddf1b6603dc09c8ac5173d0136034803d0d561a9c0338e250a8614340268d97014637cc05f80051aaa012c02e86a90d4e004c6ef82a101ce01cc4cb80c18f321c02051c04d1b2e1aac353806900ce38942a1850d007a00146aa86a90546041c6ef80a31c3203fc4bf8ed3055a37246d982910e06265c465404d8d4e1aac03480671c4a150c286819d19ee15c40264067807a019c0608e19079e377c0788df3049e041e0028d550096017465140f18182386435586a700d2019c286896b0d3603e470e857119ed030635386ab00d2019c051850c817f3864051c56b0ad233dc0d58e1c80cf1ab4353807100d6150429d8e191c260f3c6ef800d1b2e019c07e88c317fe22dc6d9825105ae1b6a006c0051aaa0034041c1bf038e072c6bb8d1b2d0e3882006c00d1a3641d40798df301d62304112400d879e377c0028d55010625947238df3001a3722041c6ad0d5203e467b80831b92187413b408381f233dc04280830b32030440e92dd044a37ca041c6e70a7101a601e80051aaa248c48d891d124a232496e88a9111602fc6cb806900e201ac2a085430a7638647128e13010634e407580f301f2346c67b81c70749020e44680051aaa012c35686ab020a028c42581bd038e020c2ae8d1a81d700146aa86ad0d5225947238df3322a3722051c0051aaa568446396f107fa20746f94069817e365c48d888d124a00f40028d5501e201a469c80a301ce03a41d380eb1bbe38646e48d770026305c6f940a3807a24940028d550096017403980a3020e377a051c0051aaa012c02e8925007a01cc147897f1c32028c7528d1a8147247c436891b124e00f40898e13014603dc27d8cf682271aac354815280d300f449280bf1b2e03c448d888d000a3554025805d0d5a1aac082884b00d201cc08981071a36377c0428cf701ee049c2538df282a716742954127800a355414a83af1b920c5c7054069817e365c492888b124622f40028d5500ba01a407380e101d2377c67b8e190026231c5bb8df3070a38740f6858505ea36ca089c0051aaa03c4025805d00e6041c6ef81130636382a089c0051aaa56841e6810b86323722083c29f054209e2078c0051aaa012c02e81c70392346c705831b1bbe039c0398293064a3722075c0e1032233da05fc9231192019c48f886d124a246c01e80051aaa012c02e86ad0d561a8470c80bf01ae03ec07780f500e6377c68d8cf702a60a7c14c95e3010a37246f98db305a2212c62181051a7102fe3508e1912462324033891b124e00f40028d550146384cb2d86971c41028e4928923000a3554025805d0d521a9c562828f00e6037c0758d1b1bbe459c2da8e2480cf00146aa86a90a82150c29d8e191c4a384c07e8e47146e2ffc031cdc91be60a446d9404f800a355402586ad0d5606740c48cf71aee021c084884a800b028c0028066809b068470e40058146013c0318d77000a383c01e86ad0d56041c02681f11a360124044884b1236044a027c04d1b2e0014707803d0146017490e8d77009e38841028d1b0092036c044829a809f028c90e8d771b2e469469c8145020601340de80051c1e01740278e1312b6166460180d31a35013e02e86ab0d521a9c29d81270c26387434d8e192ff2166cad288a6800b0014026c0a3028d0016051804d1aee0014033404d81464872002c0390216365c0de80f11bbe02fc70c80eb00ba01340028089010e346c67b82032556382c14784bb252e14f44978e12809b041c0858d97007206f405f8e190146017435686ab039a346cbfc88a71096013c0268e131b92256c49780cb25c5073605f8e1901e2377c02e8bfd039a38841038e0a821706f405f8e1901461ab4355806303ea07c46bb8e211a3601240448adb028a21dc081810b109a)))) (q (q (ReplayFast.packedGroup 6 0x9343da8f89177226f425381b883e31a44b50869b0caa00746558c7d1986197c2ff8653199e2dac3338c9919fe0b7466d807b172e1fb428483210c2e1bc44a6865931aa37548f7939518b22fb49958c2283df3324669928d18ed0756317882f095622542a681d508d611dc238847516a62c8c58c835b059235f44b4842516ca1dfc81d41d583de1ff43ff933f17be211414581d483df5f940f6c6010c0632720eac7fd267e44cc65f41cd897a41220e0c7a3117d06ae53f8146826304c40d586710cee2e1a0d5c963171d04c65848b050cd22c0a05ec0bd026106863018dce82cb27946378c7718be263459c4163a40a43d43bd93730a721c3452c913282c31d8435e8e950d1d054e1168888827b3be420a81c1053e0e141dd840911f6236c77c85110d2a07dc437834082731c341428a4c824f181428041138f62142c080410b81f225aa084c67f1111041e3e992d4820b09a496280310a2a1b3a081c8271f4503ce3b18a9281e300c411d40eb803a299206dc0db1ba103968018caa81c7109c803400d8e720032068c8dd01a1037e1168a7881b301fc09e40c1858209fa05fc5510f29028e3fa82f88113180410a408790560ad2042c7e3133d020e5ef8bed16ea2f248258b9880f7336c0ad8cce80e70e1c6f8406b8ca61792034c0692016417c0ea918080d3320482c81e31f6d019e0f181e51dcd0196141805280c720141eb405d814a4024bc48fdd204e40bc7f983072cde1e6cb3f8bbb071a06747b3404f804e04b2026c7a32985012e6168c348077166460240398efe1f5c3d74011855a07e2006c74105e21c3a004c5ed137500160068d390012012c6cb801119ee038401d80391c2600146aa805d0d2a087c71088a70c4a28ca025c6a1001100ee02780088073004467b8009009a383c27a94931c4214cc0028d55001a34e4082803b0012012c2cc85b11a36036404281e100cd0046004800d1a7200146aa80111262225c01c89b9009f01cc12740398012013470793391c26001401c8d548023013470780092672384c68a802b0022389429f80051aaa1aac354852d00731894041401180120134707965305a203e40068d39000a3554a398db3002222ec44388c7071625ac6f94011801a34e435686a7176a53946e48ac91be500360268e0f00121ab43538065001a33dc2c180f90072345428e80531b6600bcaf3812d05a24fd4128948b01d500360268e0f0012018c0068ddf079e389429f94a71c250036031804d1c1e00ec00480051aaa0034712853f1c2613d4a5494930aca388403488691c06013c45480111b2d01a6004804d1c1e59345fc8d1a801b019435686a700d221f4006805301d60ac44618db3116e1782034c06300d6019401d8009000a355402586ad0d56232445e80eb01fa03cc6cb8d1b00e6021403488a7001a21e44278103025a05846f984cd04390036031806b00ca003400440698012019446480eb01e6346c07e8d9700e6343a031c065007600240028d550096017403492dd1182018c6ef80e310be25cc03d8e2501d6003607e80f31b2e346c039800d2c3a384c2d180838d2a388203dc0650d521a9c0604063801200146aa86a9002603fc4bf8ed3055a018a034c065007600240028d550096017442a80e1049d01960268e0f00120a3c4bf8ddf053e0a8414c8df31c4a36cc36688d8807700240268e0f007600dc6d98cf7007303e455380528013013470780051aaa017467286a90d4e38640518d97001200e401d803700ca2b9469c8db319ee06446bb81bf10125fe4455892b12ae389440b89010791002670c80a31b2e03a40268e0f000a355402e86ab01120024710807b1a72087c45388a9115a249c45b8949085201a203dc0a30012021c0ca86a2801302240048cf70106021c70c80a31b2e013470780051aaa0174672922f0d2238742b797f9115606ec47c810d025a22fc1c280bf1be601ec0858dde8113028c6cb80051aaa072c71080890d223872044c083010e028c6cb80051aaa0724705831b1bbe013470781cb1c4248bc0048cf71c3201742b780891a7204340968523017f38640518d9701d2339445488ad1c06252460684011b66389440989f88113028c6cb8cf71c3215bc074804d1c1e00146aa805d09a64fe445488ad1c0648544a488d7181a231c20082d11b660e147508e248013021c04180a31b2e013470780051aaa33940768089037a07240e5947f1c1638842c0800925d21d9428e40899c32028c6cb8087009a383c04181911a7203a402e97f9115222b445b894901ca01a670984f5274e52a42cc8565260a5e8c0388e25294a20740344083810e028c6cb8e19000a355468d81c7011234e40828083010a33dc0028d550146365c68d81c71c320134707805d19ca5fe445388a9124e4854463838501be02fc70940df8a7a044a05fd3a7239e52a4aa091d3290a488c2df87830b1649a417740898146365c0028d55038e386402e8191032a33dc70e81652c9d021e0518d971c3200146aa8d77021206fc0438d1b0112020a043c0a31b2e00146aa8d77037e013470780df010e33dc05f865501ca384cae186a281cb38640518d9700ba03a40028d550096319c14792aa817f028c6cb80051aaa06fc70c804d1c1e38742c481ab295234e470980bf0c4a1a4471040df800a3554084804b0d5a1aac42688a90146) (q (ReplayFast.packedGroup 6 0xd4c276812700720e0c98880830efa17c2041c0a30f6e0d4c06384ed08ca028c8ff86550f6e0d4c06384ed024e00e434783830e1a1bc433284eb08d64c44075801d090e4cbc0418711268a04f46378c8719862e2460887c1176d04f62ff813d16d62efc9f28c22827b17fc411813d12f616dc5d49255177904f64ac89cb0c526004c31403980721a8a093c0a306a661a4063c423103a295a051c34f0caa0074051822d018e1c5c04086a30d02316c40e833d0942028c11680c7103a195400e871701021a8c3408c5b014e243c19e8209020206a4764870d1ea2340c9018468818f028c1a781270f6a1a5404085f9045a007409e81652efa613c28b80c702ea05b40fe8c5b25120aa419e41758caa193c0db81b318b6075419e8175093611a20bac3ad0571031ebbe86550a2e031c3bf8c4d065e203415482a518b6041c7bc80a708d21fd41da837f032604ac1f5413d8d2a00740b2946b1db6176c10680270289049e1a787b501021954051822d003a106c0108c5b09420cf2089c13f0065031e0b58b5f0419028e1a780a30d4227a438b87b481470d3c07586550a2e00743c6817500721ed43518817103a204c386890f0cca028c19e80c7024e065c21d8112824f222440e833d102e204c3e786f10caa206407681b30792117c1ce86b50bfa175c44484a924ce0614082934503de049c9f286b10fda324a093cbe117a64a345f240c7869e05d401c87b5103a028c19e846b102e145c40987cf121e1c5c38686550d46220c71a80eb003a14748cd986d0a72049c06386510fce181c09e84a902ca5f1469881f503664aac681827303e104f61fa8287006602a4c3f40c78c8a120c9e5837b0d69028e1a7817500721ed438b870d1026205c32a86a3110638d4075801d0a3a145c62d986d0a72031c32886b5032e05dc051949f301e11a2063c655003a316c0ba80390d4619143f3986d23362cc41a787b5102e145c40987cf0e1a20743788e3501d614740b281f52f8a04f45558ef3018e07e43118a2283f3431c80b900c818f00742b480c718de2f343588c24827b12a4277813c83eb61b48cd86550d460074698974303e905d61a780eb003a147432a85170efe05940fc80a718b6466c3f4986d0042205c409870d0e2e14e43e780811c6a220c351812702ea19140db81b525560f24760808682eb194435a81750f561efc762970080431ed4c27802083f3145c00e881d0f6a17e40ea8aea83ef0f240d941f581d6007428e86550a2e1a5c3478b370c2620fc1e48d31102e3e220f8cb5316862dac5588b6482a3208c3ff8a6f23ed04e638b89e881ff116415786cf0a2e586446980ff05f61d1450682e7047903ae07586950c3503ae22c865501d61a8c04082ad0efe5862075c4590d4200442bd40c7803a317a01cc5f90bda020434a96a1069e031c1998038818f243cbbe984f00b2192c3f38f79055e2b24121860c8073007402c85ed01021a542fc890f069e0a3c3508039032650e44dd8197073e031c44481291cce14d40758fd71e36077c867843b07c6145429990d91eda4382075c081051e1e3426981511ec2089a063c00721d6455c8e18faf145e134c889853f0a8660f48dc4039803a01642f680810d2a17e4487834f051e1a8428b803903662df4063841b102a3d5c50680511592001c2888cd52266222428e853921d6455c8e18faf1d2225542699112818f1a5400e80590bda17e4487834f0d4238dc08380390ba6145c5be80c7028e050c988813901d6009c62d8c310a3a176c17f933c818f0c04288888921d6394c8ab91c31f5e45dc8168f5920ee255406389291c7e0f1c1de8eb719162d6a01cc5f90a2e07540d4803883ab2054506881b079100e628b96e700b21a542fc890f003a17b41a7984f0d42174c71b81d51e6a035401a877f007200ac01396191d1e04b499783ad18b64cf461841d58a2222248758ecd1eb220e456541658efe553c50f890e811727f41898e9480d731446248c3b251a30aa02cc6912d421a6c32a801d00b2197c0358ccf195631f4661860126424a344b38cdb257233fca878c9902763382035c01d0caa1a4434d80590cbe01ac045861b0209022eb5094650ffa05946508c692642259c42c92b913a218a4313812f0a3e00d46538519011611ac63f96d9121e30f20b2d465069e15ec3da86f10e1a07540f788e918be324c9468c8c80d7016434d8691003a01ac67f810528ca06e4378870d03aa2b340b28ca683ab1bc43868acd03de05968b38773139238d4c714105996231bc64e928d196d01ae02c869b0caa00740358cb1190e31bc64e81d5251a310465b871331a901ae035869d0d361a4432a801d28ca04140b28ca118e2331c19086f103730d3c3da4165803a1954348869d0d3601ac08287fd00b20d3c3da86f10e1a3f540f781650116324a082d4650d9e234c38984590af614543b5831f31aa0ab44fe802f138e04140a18dd50b762f8426380c280d7016434d801d16a62ce45a58b5b0ffa26b4946896716c24ae467f950f25ee24ca02cc6912d4207c432f806b03e21a6c3488655003a197c9678cff05ba06e46588cb718de32745c486010d4e1fb4284832100b21d5c30b86f1049a254c32c8bb7126e4e546ea943f05a630445ef82db0cb906e641186550cd251943fe8ca118e2331c5c68237064201641b386f1048a) (ReplayFast.packedGroup 6 0x52a213cc1cb1ce109de086839a84a71cf492e40d18f160342128d3bb016a3112127c05312ca3772051c0090146220c1b984470f6a1fd4416857b0efe5bb4409881d0e321ec41d898f902ee492211ec355121d028e1b98215014508ee50b8c40844b107402940098012020210ec2b71bb900261b9821f043a48d43bf82c9065e00249e2421f85520a941d8421d92fe08561598a8a8413290c93f4207921e1ed2102c77f069e586208ec11d0e75080e35487730ff610bc4d141f986f660320facccd02b633620eec54f03c607940ee8ede83e307940f18ef083df1e1495141d59e0a07847e041b98ece627a0d2c0bf0a2906166198175992e03d64228c9880c346840f08f4680bb0cacb47832c809b0afc186873510e1011e88090f9071a458a01bc22d058605d422380372d961f6c0ce838106f20b3c119814124f6069403096c10f521d9402396212a9a59bc350883b0a3a01745738e751c720134092405d85a2269407a933d00ba44548c78faf19ea44aa07ac40b01ca195c665404d83ae2222023c0612cde05d41618447070200dc0d2927b06f205040ce82cf046603d43ed883b020e391c0c2804702a6133c2629142808f316c593911520ee3ebc0268046830b061462d8b2722ed06160a9913909924592030c2c302ea111c1bc96cb046600dc13a8061020d05d60c5803680c30ac4246404da05a44ac1e29176806f00dc0ba804d00c21a74a608307030a06e40ea83ab071d0756161882d088e1ad43d88609071e00c4aaa41b9903613b20c2c81509d901ae0c2918e80c300dc0ba823313c500de01b804d82ee0b3a01bc037009a1a7455d816b2d9a62d2026c16b2dc500de93e82c3300e1b7ca608061006e1a8434e806a806f0b0c18394c10dbe601c93e8037009a1a8c249826113c50136a6082c30dbe01847b18f5f060e601c93e80370d3617340268d2b035303340294061a4fa054a01bc333006e1a6c026881d134a32a463c8cd7251a332a026c69d0986018201bc04d006e01ae205851d129500de350843f0982130c62d806b0a3a43ac8bb91571d9a3d648d8815501ca40f414f803700925582026c82d103a25140d486a1009a06ea0d4c9a5129631e20c2cfaf071245da0bac5ad08ae0624b6541658ae62b9a0b1cf811ed23b3c0e58534827b198c59c8b5316d62d6c5a5903316cd041634e865f037a002c0a986630d221a6c32a8105198632ac63e818528ca058c2fd928d18b2259c66d895125721fcc51d8bed101631944f781650a22399c0ca819b181e50d42658bc521ce1fc409e4165837a50e435987ce820b059408281751fc1059634e865f037a002c0a98165030a11f417e86d902c630420c2c65f037a002c0a98cc305fa058a082c65f037a002c0a986630ede05d46378c9d020a4e0c282933e82eb1dbc32f81bd0016054c331865528ca271c061990702ae05644e59263264231d20b2c16508e611dc2378bed2806308a0b1c00b0d3a1a4434d89a5103a38dc0b1846b09d6059662c84c72806172a0b1c6910d3a1a6c4d2881d1c6e002c331816318b230e48198c2882c71a4434d89a5103a1a74276819b02c6051c01f879d0c1d058e348869d0d36269440e8a3e82a7194c2f28b6a827b15ac30b40cba59e032c2f241099f2a38e40888ba3167503fe637867518c103ae3118b111625020e293867513e900e63b0830e8043020c01a851f0e1a00e40758cab00420d3c3da85ed18fe1ddc09e40218caa00e404180ff19421c341a7802081ff00e40758cab193a020c3bc870d003a31a4317866901fe316c1a987b7018e63541b084ed265e3dcc2f6846b08b62ecc5c28c7f0f82302a07fc01d0caa18bc01c80eb1956327433486030ffa020c07f888902a661e463f810917b2253c4e692b9140d042637b808281ff00e40758cab193a19a430187fd010620243bc89c3194a11dc07f8bb3152e1bdc5ec40ffa26609cc38688090fea375440f8a0717b20fec4b0813707a903ae04181630069020e01c801d193a03ac0418cab100e466cb5086af240a62948ff81091942506c6528fd518722f643788a97103e1fd45d9408381fe06e432a8039193a05940418ca10cd2519465387730de21c5c02989c90a3e28020b2c039194e1dcc64e8801003a31a463f85490a4e19cc0b286f10e2627043e68ca5130e15a42b6897b0d7e1ef44e44165837203fe0758039193a329c400801d18d2174c2f68c7f0a92149c3ba8313195619cc50885a50de224fc03a8107257249444e7924f0a3218ac139846b079a51d45ec40eb8072329c64e80eb194203fc2e985ed19e631fa07fc03901d632840638c39193a00740b28bd901fe32ac40396a10d5e4814c528109194a3f5454b86f117661ed421080a281ff007401c8c6901d632842a58c9d0cd220bc0638c3902ca2f6423a85191396498ca968157120627344e78ca70ee62094a3288010d521dfc7cd80ff170a32943ad932b003624e460598dd176503ae32a8039193a329c8cd8083195631fc3b98527027a03ac0b2c41b00a620741aa87b481d700e432a919b1956020c63f8ca70ee63274293813d018e30e45ec894f139e4abc4db86f101d504f600e803918d2152464e8673018e30e42e985f90b4a080403a8bd9139e253a093c5f9121d03ae3da82b301470d5402940838cfa0104b6a85368073195405180c70f6e))) (q (ReplayFast.packedGroup 6 0xbf402980ef04a5115e5b2844716d61ff45b388230d4e1fbc92d8987289e2d2a223c44100162d9a02bc17700ad11068cd8b5b0d5e5a8400e8b4b16c219949468b38880b0af4202442f82aa4a549fc406180c24042214c1e30396433220ec71513d10a5e34082972ed50e66405839886b30d6411180a687732a1421083b883b717d405889fa80df01bc8d241d59d26076c0ea440da886131a204c081251d0bd62ff87fd0cee0bd21c6c6a70719101e7c393a72765101623d91df248d100640083a087ff2d442d243998fe6007428b86cf08b21c4c40f8619277e0e621aec8091456207a112c76106ba1af415f877f2a9e6124b1696a3143e0894bfb43f385fa13aa1f6c36b12310f6e301974a87874fbc0fb43afa14a3fcc0e4914684f320ac3bf87610fca0afc1a58f9b14da157c2b09357065e0f6c254828704f10e6e248899c867f1c5412c968885db610428942d593ae083a051c45f01450a56164960b1af9067e405877f138504c61b49796821f0ebc6614085a04e2afc80d408384620674029819f01061f443ef87e70fb20f24506821d1ef1020e11696e7033e08cc0c480530d3a1a5c32680830fa61f843ed810f0c72276c1e4839b1c8e1c54176808513ee0f0c3f18f6501d60b540988f9116e9020e34b8189045a5b9c0cf829526ea008434e86970c9a08b411980530d420cfc212830d01ca195c1418cbf18ae337463c85910a7205d42ab97fb01050cfe34e8697045a08cc35080210c9a014c19f84a7042a0d1430a93c520a212a40348424867f008418680e50cae054c20589a524d61c6214ac69d0d2e0624326822d033e1a8414a937502a641dc7669157237a0cfc8c743d79d26109214ac6970d421a740c48233045a067c1f68971094e0a549b783d726e50a56b7383f3084a0a5426284411d260c6c79e43f3a322463c8c584250f2e19021f6c34f040d0fae07c80508047078401143e9983e0db45f443e5857a113c21b43b98fce18249109206870321cc66042e3895a31b482f427990560b8c00f41c58c220e040e28278870339f40df8e8684eb09d4b10824280af015c7fc83b90892157c2b0838100650f8617d8c1e87b71f5419483e882175a8caa7810b1f350dee5c6844f188d03061bd80c087af1cfc398882906390f5601080e4808f011c37443cf92fe1a8a13bc1b70376250413b43cd8ebe3c5a1e3c379092a0fca1e2c77723ee29245f443c1a0e2281483543bd8efe0d3c62642db850e3bb216cc65f30b90b561de82d91d460b5474e42d985b60b6487843bda1f644f416b8eb4876f391c7bc43af96d604dc5f643ab880a5d421d3d53b2a064c3a1d2ca5d2a690e76353839c873f113c15e92a6873b20143f79522839b073418a438f8ae231a2075c62301d62f1c5e5846f17a10e362ff87ed020507ae09b862d03d6147c05c8cfa870f0dac23e843286fb0dacbed4361904a0a82178c77705e10d560ac86710f8e4aec31d432d8efe1eca10cc219028d07ce33c81f286471a8c71a89711f110c7e4498eb322e10c4e238890b28890c46a9595031ef105a623b8671270502b60b480cf01590c3e1c8910305160c4217cd4392dce06ca173c28707e9086640587ce835f1ff42ff82f482131a4408441ad9f3651aa084c0590d360be4331869d061e0b9c0828109108a06b4072840b1882294452a8f770ffa19a44b4896722a6429c43189a5251a4abc95c85dd103a313c1ca913914824dfc62941ad8d360b9c18781050cbe06b440e881b0832205402889a5019617949678f830202275c27e41ad85ce0c3c082865f09d611ac4d8813c82131a6c34e82f905ce0c3c082865f2692198c32a8b6b195631f4661988f0626308c08484ab262a211c5f68995100a0db445882370442336c6c890a71f2a1fcc2828667103a204c38a8c99265e385c641410985f21a6c331865f0d3a0b9c187810516d60c4c655988f198631f457c8afd0caa31640848e37014e199c0d681af19323df4c418053051e086437887151fdd08667ca892109a258ec2ee9134821331645b5881d134a3e5433384cb193208640cd81ad035e0424c4182d1141a11a2189c82d31ee05ac62c849b257e5efc7fc820f04220cf4a35807b14e22eac40e881b102a1b544eb93bf0e750b9e671830f0d36198c32a8ca90c0231e465f8f770ffa19a44b390a7251a4ae466b86270c521fcc28f812f0626307c17390152fca1dac33d8c972cae1c2c404938685cf11ac25f82e718ad0c4e28f93b30cf6337480a8b450a4e11ac5b39815192d0c3e32f8ccb0cbe0c346678cb10ede0c3c60a831317c20c6620c8a3e8627197ca32869b138e11ec09e849130424b3c8a4430fa8ca63dc9c08b5b138e2f82186cccb0d0e333a17dcfdf18450be6348937485eb1fc49ce42f1857a153441194f72fe24ac44e5872e85df11f40ac8fc685cf08cc36942d390ea505a167c54d0c0601e2021c6a70eaa010c433879912ea50aa15cc46f2d7904663f3837b02321e0215bc7eb056b215cc8342a584e61b92151c36d08e6180c3358159284e227c27042a186da11e430189bf0fd6180cba7429b88ce104c3b380b50b9223d44fd42998a9a149c3338dbd2a5900961e08553004a3c1a0edc1d703b63bc214bc7f70c9d0a5682a98bd22ed089611289ff240108963848225247d0a4602884ea850b1fd4613427f8b1e) (q (ReplayFast.packedGroup 6 0xe240b1421b8c06271a0fdc801059d01be03784ab0886001c239847717da01bc2558443000e11dc23781fb18460e64221837910fe275403d41fb9016110c25583e1105a50341bc9443286627540b7830d02b6336c3f98529138a1f3c27c953b078e07de40e86d48247202c54f40cf907a308a037c4bd097212fc09180cf108a11d4238806f03032fa40bad443183d033e09184bd097212fc067806f80b2008411690b5214a0acc2538ea501ee082c03781b2819f048c0fb844309564fbc5e28181061a4d248ec822d19862e5c30197d717da0e74b7b8cdb02ea199c0678a4101ca3fac67040cfadde1f6c3e9822d02f247649f78ff9105a3d344eb820f04161a4406780332a6e51ac1e141f7845a110c09184b9097e12ac1f0846d2dee05d4071880b03ee1fd41b884152966365419e828105164d8475286210bd107de2218cc3104e2f141b580e52eae01ec3f8830d0d6e199c4d9966483eb11a40db412382da07d40b5935302ae12e425f84ab08860c341f0847108da08b4072821b03f648740fb8123198507de20a94b3067a4134153819b079d048e3008bc5024601ec1b587f103ee599210dc4ab08860c34072860107c211c49a984b901c6330c919822f178a01ec670836b0fe207de35488010156245c7e2890511c25c7421b83e5148e31f415d8b97048a1d8c05a8345061507d625e84bf045a008402c834f2149073633a8cc283070b34019416582d620b424d84452dde1f4c3ed8165034e1a4416a416582d65bbc3ed87d309360924c6298bf105a08b44eb820b28d607da0a7cba516fe0934627414b966205b4623413d8b7a138a09cc4651729049e2318bc281ff1fcc03d408581fa021207dcc11171211445db40a5983a2f042288b9280d3053c0a58f9c806f08cc01b812701f601a434b869d0d4208c411680a513d20abc69582230b0e09440c582011eae193c25480eb01fd00de09380690d2e029401b412780d21184350881d014a1ed407d80690d2e1a74118822d13d2068c0c682011eae03ac25482af0d8e31140dc864f01ff001c072840b061a195c52d40fb93d21a5c11689b508362b62034c069055e27a206cc67701fd03462588c9880d303640348697045a049c06c822d028e08c45648a0d13d21a8440e80a5103601a434b869d07f6109c41689b5059a164c16482830272068c0c580fb2bce51ac05b86d52352034409e40fb936a4f141b382cd0b26109c235979b027a279c28f87b501ca001c186860101f6054c4d240fb97d205940fa8bb101f64ff465d413d85921ed4b068333065e26941eb876b17d207d41ea8007061a18044e38cbe827308b434b869d0d4204e42c88557060a5fec1974139845a1a843da86970d3a102c072830d0cae39d40b28c7b1729049e56c84a880d301a406cc41b13d101a605286a1309a01a4221881d102a1a5c34e86a1045a08c40758a0d15920b24349928511020174182878b26a2102c28e8b2a80d3110c40e88150d2e1a74350822d046227a40a38007141a2b2406c888126a2049c0d1818b24be414403441278886001cc4f840b0a3a0c0c44280fd03ae054c74185c1232d03f64f985710ad239e207dc137100a5fcc31540a781fa029a003c007084903be07784bf01f603bc25e909c81f712cc077c0ef01f6132c89e40fb89a603be84f84c92175029e07d80ef1e3101f632f975b2e8501063a59838800f0d3c00396b10272001e1a780410042001c598807d103a045c348844716d6197c2f28e3680fb00843da805901021a5408b841b2d4203ac25490cd09a6451a020c34f00fa1c5c0038b31103a01044f480a680fb010400e8517000e2cc402c834f0f6a17e404086a100120d64053881510360f245754041869e11040038b3100fa1c3438986f1003a2d2c5b58b6116722d4c5b2925512f249dc4bb8f77138226dc5ad8b430a3e010203ec01d0042145c3da984f2efa016435086950bf217b404081172d420aa45068201102a206c15783c9059a01f40e683332daa060a03ed3cb30c21f94ba1400780fa262417b931123fe01f4255802106a61edc02c814713d61ed4c27851d018e02042fc85ed0d2a3de4147864b00ca0ccc29c800721d6455c8e18e911072571203ed311024e1dfc0108059069e1ed410385f1103a1c345a18539020e2cc408b869701de01f208bc397216a134c89b4107822e086c0838d091619041e083811704362d2c5a9846b088e2dac1c2823308ca49e4c558225167201445b39033015e2d6c32f89e2822f04f408b86a70d522d845b28505101228e44188f0f2765045e083848b160e045c59182bd16a62d2c2ff844716d62c6417e8d09161a3c943f8865c827b08cc5a98b4b0bfe111c5b587fd020e11ac37882530e161c543898b650cf6014c4748b430926614c5ad85e5027a4e0c59c80b10ec65cfa129c81d0de2045c5918b07020e11ac5b09943161a086617e932e822f1214083c239022e107c586842307f62c8c0838b1906da111c5b5847b0ffe08cc0298b5316960bf42ff87f109d2112cbed88ed139638b4c0082732fda2d0a08bc23307e5041e20c81170fa61f84083821907de0aac20c823507e5045e20c880b28ea54940a18117005e009c1298b0d1baa007c723873d0e920bf4742833084a71064a928143022e51d41398b5310164c441b5828b0502115c5b0852907e6) (ReplayFast.packedGroup 6 0x5d432a880b1afa1254b31867b138a065c654828102d231e42f381a90d1505d60268c5702ba2d9c23b812702ae04dc5f48cbf018635f433d415d82d6049a050c12702ae013462b813717d232fc64b815d0142338c3fe867302ea332c3018eaf08ee5f5c5b3417582ba05dc09340a182ba04dc0508be882bb325c0938157009a315c09b8be9197e307c0ae81751996199c2a6952d10b227440bf84a519c505fe3fe877708e220d20bac16d024d05760268c57183e2d9c2378c97197e19d40938157026e2fa40ae8ccb07c6180c2a696b90fd633744b4896d10024ac4757839f19c62e543c484a3057e40ea0aecb67183e325c09b8be9283620ac0268c5708de32fc33a812702ae04dc5f48ce30ffa1ddcc00831313962f0c48193cf172a5bac306864513ed049e09b8be9024e506c6714139901e482a093c127197e04e4334867719962a245b34139824e210409b8be9199604e42508ccb026e2fa45b381752fd2057465f86030ffa189a0bacccb02ba32fc30187fd0c4e049c6658175197e060466e89df1396498ca96854b18f2179c33d80c30caa619c09c851f024e013462b813717d232fca218cfb183e0c6c177839f17865dcc5ca4175826e2fa40ac817482bb049c0c08cbf0ffa04dc5f489592572498c4e689df106a33743919443154254b460f815916cd04e60938181009a315c09c8685045a0c5209cc181197e2d9c0ae96e70272307c0ac82ef30ce35ec38e8bc30f8e0d9c3fa844b1322489a0aecb67026e2fa40ba813717d232fc17792331785049e0c08cbf0ffa04dc5f48c970eee19cc1298b67106a0aa44e789cd139601d495c89030272307c0ae84a102fe16a405c822d0416049c0978dd9199506060268c57026e11c40c042a984e632fc09b82a917d1094e0268c57026e2fa465f847704a609cc154c28b15623372129c139183e1ddc65f86730ffa013462b8477106a272c16a8cbf0eee19cc3fe804d18ae11dc41a89cb24c604e460f89cd2572240c0ae817f0fd6332c415813717d20dc440589f7082a17f47da83f482ff013462b813717d232fc3968dc717860dc465485ff0c5a04bc65a415d826e2fa465f851f0a4e471c66e4139826e510c5f441278d02094a02ec68d16cd013609b8be9197e122c0ae8b67024e2f0c0bf8ce30556307c23e82a9009a3374be894af172a1bc4ca1965d19ad01365b3847d0cee2f0c4ef89cb120660a45ca8139057e0d1c02e804c855305fc671815d16ce0aac60f847d055232fc09b8be904e60a2c1438cdd1562264c64b42aba54a0aa665f815d16ce05fc6718127178604dc5f48ccb05de4e0460f41f9904e180c1694127826e2fa4208848b256a0e14093415d826e2fa424594a1026e2fa411581f901a60d340ae931483f32f0c0fc87f1195107e665f8bc302fe338c64b8777026e2fa493a8c1f083213945ca82bd10161ff41b5822b104e07e466586030a9a0a5c66b931513b2057214bc6a72fc507e609b8be91016122c20c81f90b1905fe09b941b17d104de0bf813716ce0a5c24f8ce2852f32fc14b8ccb0cd205fc09b8b67100a08b40b580df09365e84b7798f7192e2f0c1b387db18ae1ddc4a7854d07fa11d44e789cd00ea23bc34483d304e604bc10580b90b52147c2938cdd0f0a1bba14bc17f026e41145b3417f856631e41dd82a9183e338c1f4813716ce32fc0bf8ca9059e11ec1558c971512546c7558cca82ff2d9c67182cf045a0eec60f847b07d2201462b82cd17860a5c665871d02ae0bdc64b8685157204bc65489ad0cae259c3dc817e85ef11ec3bb938319510a5e23d865f02da2a2414b8ca9192e335cc00838d13990b3e334867319962a2464b42cd889a2d9c23d8805059a6004c678c970e4a1c7c54492a9199624145518ca8859b201423d82cf13950ace1dd82a9183e338c23d83e9026e2d9c65f88052eb6332c38e81570566272c48182cd18ae4cac5ca96e505ab2f0c167cfcf19510b364028c1f08f65d6c66586690566273495c8603104e0eec1f482cd19ae4ea46548cdd015608645e142cd939a307c1c68ca8856760048938c96855717fc23d8805077660044e692b9071a04ec66b93a919b90aa609b989516cd0a8638593b32e363ec49d3953b003104de1dd81bd026e0a8467141378556307c1dd847f037a0aa465f89cd056612046659801192e19f409b8c570433107c10c4137877606f4155847f197e19dc4178137095612a40a3901285534ae415442ab997e32a42ff82b308fe19dc09b81bd100a0eec1b993c118ae5f1422f940d281e332c0a381571d5e0aac64b84cb09a6402c7f68691042a0c6c80484930cae014c63c80f7017d0b2606685ef2d050ace65f8bc319520da423f8677104604dc40285ff0fe24ff466e8785056609cc94e88ed11de16dc4e6871f319d0ace404880520a61bbc66b851f155a2cf2155c67729ea479c44f872309390aa65b38be9195232fc2ff82ab192e19d415442ab96ce2fa465f8137100a481467186770c510aa647793e704e64ae409b88050bfe016c1c6862d19ba335c28f86ec854348144038c97197e2fa45b382a12a0a332a150c6750a9a26d44128137100a307c15083270fd5094e0b6821084a3152c2a68c60849331a463785ff17a631f44e38c6e845f1ff45ef42258d463b6c4f142238446303a03bcc9f196601dc65c4223a5c2))))) (q (q (q (ReplayFast.packedGroup 6 0x399c0e581cf1cb5094e1e583670659008e0118252887f2e9462980ab18810f9e1bf83ab062e0bda1e9c46917ad07762348aea839b06cc84a9734830b473c2e3849f2c01034606884b10399012e1bc8146807700ec0254023830a008c77481cf1f9900960ee802486cb05dc62d435f98661754614425384a63c8a194c3430a1e133a18ec4612cc50b8620580208593211400d8c4e851b32946058d5b1765094e4f68ea684a30d94107800683e3508418398132351077e08882f680c301840f88f5903be40b2033c59500ce402c0ef8f4083cb115c17b84b51db5074625483e70a2d071e1af8328830b008c0e881e51dc1052e2e082c900a208ccc25849313b262ac18240fd851a03f40e38f4b0ae23d5207ec0fd204d04ce3b182650b9103d6116816d0d025d6c106946b0cbe06da070c007088e094c003822d01c2211425080f50d0e052c2c6975b0cbe1a04544802d0d46051421f820c81eb21142508bcf18821ff45bf876f01ca11ac81986690982633c4e789cd257217fc3aa849b224e0bec0c282bd071a2f6c6278c530e161e1451040e1800e12841298b9718b20ce43aa8007198603945f680e109360beccb08827057a4cac42d8907120a0914468838d05c2336cb858ce10d521db42b38c7d2eb6449c6678bdb030903861298bed04a6001c6618805172e316419c875501ca11ac3fa838509360beccb0836d057a4cac42d8907120a47bc12288d111de0e3448982e119b65c2c67080f507f613541e983d101c204ccb3695c881eb1db424d82fb104e1aa44d18547255e08b428c831d0c4203d432f86910cc6333c93f8250863b1f543ec831d2ed6333c3b1893918f903d640f89d90de20f3c4e0868501e914660848116888f107c4c14253b12a001a04cc9c50f5602646b9400f882a117c52f800f02d329ecb7382531d79041e14d846714f5001e00381071661001e22384ab000d05963c68168809b059402640a7814e013211ec23d0099067e0cf804c86a70d4c026440988120132051c0a3009909e613c804c877b0ef402643c58f1a0f121d3c3a700990b6616c804c8217042c02641ad835a0132167c2cf00990c8e191804c8117022c026402180420132063c0c700990026004804c830b1e340c2440b8f1a102a28bd8610099144e968804c840f081c026403980720132287cb4d00990816102804c80b30164026450da6220132280c659009905860b0804c89fb2db402644fbb1aa013227ac5f100990f2e1e5804c89db292c026401d803a0132274cee500991396cab804c89c729b402644e1941e0132196c32d0099136e944804c899f3e6c02640e58f1a0392266cf1900991326441804c8987601c02644c18f1a40f225fc8d300990fe61fc804c897b3e2402642a98f1a0aa225dca1b009912e671a804c896f4b2402644b5b07601321a7c34f009912ceb76804c87271e341c9443f8f1a10fa257c78d135112b63c69934894f1edc02644a58af60132251d19b0099127e5d7804c893b33fc026448d940e013216ec2dd009912164f0804c89075df4026447fa6aa013201ac035009911d6aa7804c88db5a8c0264459b06a013222bd8a900991136c4d804c888b61e40264441928e0132201c403009910deb53804c884b1f940264411a63a01321fad6b100990fbeb50804c87d3586402643e58e8a01321c1c38300990f8637b804c87af266402643d58d7a01321e3d0f500990f0e2d0804c875744cc026439da6320132040c08100990e6628b804c872f4b2c02643898e1201321c3c71300990dfe386804c86cf1e9c026435f8f4a01321acc77f00990d363be804c86971dec02643438ec2013219ec75d00990cc638b804c865f0d7c026432786960132189c5f300990c362f6804c861717e402643058f1a1da217bc7b500990bb622584e7002d0ba6bfd930685ab19b475742d38fe20eaa15bc47d056d0a6e331829a834319ac0d040cb89ba032a0aac4cd02a9078e22884b482ff19cc0bf402383c6008a14cc77505310b3e1a991ea81e301fc0784165afae059208cc119075100363a4800c8403202c10083f080f3200403c42cd89b612a2159c6570e510abe1b485f6855720c41bf415582aa0d0a136c2af04d90aa626f82e884a71d8c12f82ec830314c4377417d84e2574c54041758bfe54720b8c2330631048e1b887f5105606f40918dd5101627dc20a87210c0a0fd430a8281050e0c944f48483103105a61b88467082a4e145b7415d8b6621ea09cc69528d104de30296b8824f0bf427640a18ffa0dacc13405d8ffa3f42026c12700ba332c026816d16cd013602e8ccb009a028409b8be9197e19dc09c8ce280bb01340508cbf0cd219ac02e8ce2809b02840268ce3026e05f45f4404d82d2332c0ae8c1f0142049c0ab804d18ae04dc5f48cbf08e21c74c33836706d64f3c5e18b9508ce104c20a942314f64e1412d824500aa32a466b8fa7026a31e20b4c13717d205d41b8816919c6013462b815d183e049c0b68b6708de02842ad81711056055c20a89f70c8619142578b95279e4ac44e989df0d4a33720baccbf02d2338c3fe812702da2d9c0ae8c1f0142055c0268c57026e2fa45e18017070e0c4c482867b2cba57e466b85fd1ab505a6050813702722fa20aec12702ba05dc665415d826e2fa41bc80a1024e013462b8cbf02ba2d9c4da8ce30ffa) (q (ReplayFast.packedGroup 6 0x2f140da8b972b624f420b6c0550016333c2a58c230fd625b4958896902b21d4c0b682bd172e05f421981a304c606d611993fa8347333c02a8cab259a068c71986911c5d068e27b830f328215da0bec2bd172e0dac2158bc508ce32ac8c092cd0d2245fa0b6d3a1127104fe2a4854b1919015602a809b18f90466476943081e30c9c230882d084a161cb3182c30652121428b40d98466031cc554067861a0d3404584fa80ab036402a8ba90432130202acc6f00aa001c33b87fd01e22fec23e80d90ede20d44e5890300ce2f4ca7b8b81023230a47e78c68823308cc52740d980ce2f4c06c83e118ed03660338bd3033e31cc0788bfb00aa001c23e8c6f0cee277c4e689cb24c603645d4805d18d103662868c290042001c0918c6918e223f4a09405580ce2f4c637804118e2180c11680f117f61ff441780550a5e2ea4614836b08e20364bae8c5f05c25f9202ac06717a61284637804118e2180c33492330f1e52cc09f8281051631dc3b98c8f0a4e317c34280d30f16124c02a85cc81e3019c5e997d700ce2f4c18e8119175203c40338bd3270230a4003847718de19dc5c0816d033e31cc1269403092a510c8d0817d220905b641782e0823303c405140f5833e3af2078c06717a64e04260406798de20bc03380f107760922078c76f0ee61ddc63b8c5f061a0dfc1a782f680cf0eec03384ab105e001c078822d0816016422240f1800e010463886030776019c255882f18be0b840bd40d982ae05ac38e8bfa80cf2f4c61480670466036410c876f17520da407898cf139a272c477890304f62feca7b8b8108ca62acc2483fb000e50c463740f18cca005c638866918dd03666148bd300b2129c06380213156049c6378b810896116c06c8bfb18be0b642228c7106aa001a033c06708f62fea06cc44b08b610145fd40d5978a114c5cb40c18e320bda011c00703b2001ca1c802280fb206c40a89ef13c5019e235823880831a0400b402d86b20c9c1668396804b1a5c00bc09b008208b4306802d0286183403e84e7008208cc033801706ea000411680292ff6001c32f96d5006e27c412d83b10312097c760802480cf01f42738041000208b430680292ff6001c11980670952202c01b82da80fb0104000822d0c1a00a4bfd8007005a197c119818d034654c4326864f02861cdc03e86a101b2576c06a80c1010a07840eb8e5d1d7e3c0a06cc33f13d10356aed894b081501f6350832280831834014865f000201f4020843501a9030606c8c6e808303c403e860d0cbe030400380230a2205dcbbf814b05fa010413e811901ea1cdc2048649005a551441581618e3213c207ac0070a22197c51780010c965d4c0b186a3010217249df838107260cb2020c2c704860104b6340c1823201f400380f10cbe342c0b080c105fa03d415884f081eb03c403e8119000e030407a816d04e2063e057805282db1834014865f01e609742ed86a281eb1444ba981630cbe28bcb6a81cf05d609c4079851501e90306306823f0cbe342c003851102ee28bc01196d5002e052c607819308d2065c0b196e101820bcc0e78041026a146c07ac0f50701058632f860d058e0ef41e78516823301f400380f10a2205dc0118219023210540a5c09b0951046632f96d50c1a00a41bb807d000e03c428886a302322abc1da411984be095c040897f00a60a2425684f081eb184c1c7407d8c1a0b1c078882b02da5dac107820d0fa21f9c3ec8325048601f41e496d1075a03d203ec16d0cbe06cc0da82ff00f903c641580f10b1a05b4bb587d10fce1f644eb84a10ba20a1c44c40f18c1a00b40a140018232179c2f795f90fce264c32f8841150e000424981610296063c0788a0d03260ed20c7c1610fce5d4c0ee82c10182090c13a83b6829704642f3830d2bf21f6433e814a82c3095412c825706210466c298001a40a156c33e859915122a1c420865f2bf208cc0c681890316587c3f381190d4212a407580372bba489c13f801722fa45fc8bd8eb500023e82095c47708e62fb208cc80b0cfa264c08c803705cd046608c818f0751026e005800c806b0dfc01a85af05ed022e11e84f4801b62544da800c805731bc32b8cb0803f402482e81d31e7d0036006869707dd00368ff83ef0d061a4400f809b036651fc0da8443106e001c1a5882901161044086909501ee13640e6800d0e1e1fd4015809307ca0cf43e7851b140620fc59b83bf0c2631a2086c69505ed022e1f78691003e026c1a58829021a022c34a84b2811720a422183ef0d22007c04d8683036651fc0da8837000e11a43fa87cf011504360d9909506ce03dc00e870e8137007c1f78691000e110c786808b013647fc1f784431e1a007c3418691000e128c414882f28fe0c6c0e381b702c23df423483a3075a008481f90f3022e212446f8340813747fc00f844307de20dc341869109460d2c414809b28fe0c6c0db82f7096a11a4142963702565bea04dc3ef08863c3400f8691000e022e0108a02803f026c22183ef106e1a44251834b1052022c00e801f03762a945eb881703c9007e4a0808b23fe1a542518fe707c6110c41b834b105211a43fa8743003e0aac04a823d0795026e1f7869509463f9c22188370d220d2c414819103260434547850b013604b44a082770fea1d0c129881e83eb51ac0fa432d8c2631a42b881cfa786) (ReplayFast.packedGroup 6 0x1ff43b78099106a273495c807100da0a3c0de86030ba6014c61c80af0c4e4e0c02a93050cc606e4a5b90472669004e0de8c410c06002c62c80990ffa1dbc5288a5500261e5c61c80c5106a4e0c4e6805525725adc1ca85d91865031662c846b257e4b4c5128351186623a46294013837a088445392dd011a002c62c8c4101321ff43b78a5114aa62fc15f8bf701ba20d423592d308f641fc0be879f1356269c95c893b072a039c61980c50d0a034c6e68f39002615620bec1bd1882180c0058c5901321ff44118a5114aa1bc4a578dd518a62e9461c86a90df20dac3f893a30729037630189cf139a25f495c879f072a14fc313408d801631643b7879d0f32023406e416da06630e2073c54d232502360de8221115a236c073833705a2310404c87fd011a0cecc5f82bf05262fdc0be846b02da373462990dd1f7a30ca0bec7fd106a273c4e692af11de1b8c6298de32f822f3a06ec7990f3a0cdc1688c410c0618bc0058c5901321ff43b78a5114aa0594619854d1422314cc5f82bf17ee05b441a8943139e273405c807511de4ae490881ef0b4a09cc5e7852106da0f4414f80dd258e4e320b6c46b29b24b4a0b2c22d0d0a5adc873869b18b643aa0a4cba50016316462087fd10462f3c16483690fe65d9c7ec843e81bf316406f92d2825f35f462940ff881a172a068c46b3222172a04cc6650cd2005c62340978de6314a043c7f501fd017e0e193d0802b002c61180150e4a1c8c1848001199e017c0438bed1986025c003822d0d0a546cb7b8ab918b2038c097409782b21fac95d8362810f002c00a83090002333c3b68ce10e46308c5508007198605643f58087091605f2043c00b002a1db46708309154206040038c2318b211bc0b6405f8016005418480010eda33843b5805f15422044145800707c6060404c846b091605b202fc1570016308c5f6836d002a0c240008ccf0eda3384392805519565c744b4896d0aea4ac466d84390a0a038a00ac015012e017c0ab80d10016308c0718bed06da010466780550ea6330c4028cab074a54d404382bb057a1fc466d8b97178a0d14a7940d1801601540ab816718460104667822d0432034434281451f5903465f68cc3100a180c5e2854b1932175414c866719c254b44b387851ab60a8466d405f812e005402f800b18462fb41b68041199e209c65592cd0c0208646618bc500f61fc42828ce127e2259c1ad951b1931017e0058c23012e2fb41b680150082333c11681bd00aa1d4c62c80e301a232ac3008cc3025e052455c8c990baa199c02f41498082333c30081bd00aa1d4c33286851932175402f412f97da330c4028041199e32ac30092cd06da06f44138055025e051401782370a2a336c0a08bc527aa03820a0cec31b5d03460058015012e308c0718c5917da0db40208ccf045a06f402a87532dee330c64c86030baa199c655805f80aa152c96689ad0af225a44b680752562169c305805e812f002c00a805502820dc404b800b198612840208ccf00aa055c0b380d119321a1410485ef09260a041004141802a128402a800b0082333c2a58c230ea62f141b5852f04c6025c0ab8cc301a232645508ce1144a1aa45d08b9681a3152c0d1866710864d1ca96409789420104667822d2dee330c64c81a30cce210c49e9263135a32aa043c7ed2a690056003800b18460154661818101a22fb400a84a9010e23c4476890305fa08cc23c8219178a53dc5cb84653156108c04b8325031e07c204bc097193229ac02940878466308c5f6847906da50c49f383fb04e6021c66780011932025c4838219178a62aca7b8b96812f01d4421851f0a4e33843c293fe810f08cc402854b0fd60d844b487bb30f662ac5cb401580aa002c0688cc317da20140038c2308f20db40878181002a333c2a581a102b2180c3f5836104e6509cc7589690f76227c47680b930f6079c1958b97042e0d1c0b2401580aa002c068800718462fb423c810f0002005c64c85d5038e0054478890703690056087800717da11e400b8055000232642ea81c70cbe060466180751086025c28f8527017233843c281cf2dce05240a08015010d073e3c28055000232642a48479104e1d4c6ac89a330f60aec5cb8335206a5e7c1a48e46838f1a640a3900e836b002c6118bed06da001c23c8cc328620fec0b293fb25ca2e5ca7b8bc482cb2fb41b6800708f2330ca1883fb021e31640a38a6681a3002c0c0800701a211ac0058cc3184601542458c5902da338435481b5199e152c3f5896912da61ec9588b9729fe05945e241b59002209c0008c990a9217540d1884313360e84508893d057a336c3788b9727ea2f147e78caa8303199400b815282db52bc378828b0f0a20440058c591986308c02a816d00020604667854b0fd625b495894ff073e2f145cb97410aed05b68e3851f18b2330c6118c990a92210c49e926312061fac667865f0b72048c0e340d18016001c611805502da03440b88c5881a300040688c991986068c421893d1206197c415846f036a338418785b9038f5e4c5e241b580023264421893f24a217542a480171986209c4cd88010742270415e8cdb0de22e5c8fa93a70d2a46620d1c51f0a4e471c670416d8016330c61180550ca6333c2a581590fd605f462c846f02da1e2c3c28c9919c2175414c417d801608644b692b11846))) (q (ReplayFast.packedGroup 6 0x126c516406fab8e1c5452089d92d1233843fc880b048a1aa49ee8bec800b0344c4a804100262114c478cc3045a2e5c213844f002a198c0378469178a01ec00289e30fe202c4bbc805301ba106c40589d880df004c4229895172e0af42278755037a0384009989500de211421380150cc60104667934901a2623c661822d224e3264072854d062a47546d2869519c2055c1418053016203240d9926b04160e448d240e782763322072d2cf1932330c3338cce81bf1f6cc5c40dd908a62545f640d1b12a039204bc14d2f7902360de96cd011901c609c801680bf017ca7b40138026311c000809700e21a9c3548c4f18a6030e3b1840680e3025c0098c4700e22e9402080070016316462080990ede030c5fb82f51871030e0bb93ab1872510c2fe8151179d025e0098c470082001c0008c330016316462080990ffa1dbc411805506be152404b8c5321ba10044cd8c4f19121fcc4e79907078a04742e540978026311c000800b18b231040208007186601540388ba50ede1e1404b8b7f03e62fdc0bb80ff0542641c627814f139e63d461c40978026311c000800b18b231040208007186601543c2880900e20bb45d2865f01321dbc32380d117ee641c1b589cf139a408403a88ef02ae210c2dc851f179e3b5c37740718026311c0208007000230cc0058c59188202643fe97c517ee30e454a89cf261a01d40388b7f02ba0154421851f21ba40dc13386f124aa313a038c013188e0104003800b18b231043fe800118665f145fb8a95139e4abc41582bd00e2015404b8c4f2eee03746298bcf2d7218144fb40978ec60994079407180ea004c62380011866002c62c8c4101321dbc411854910865ffc28f90dd2766313a009c00b18b2310404c87fd0ede004c00380711872025c061882d01be01549c1846b1556131a06fc45f06e6001c620860318b202643fe800f179e131c9e291f702ae27344e882d52572228c61985e703d5003e331845f105a06ac75e8133001d030e04b80711872004c0038c410c06002c62c87fd0ede2fdc2e581592712120481982d50186112c5e780551866195420a9423286a179c0b4409780e230e400980071882002c62c876f012e2fdc2e58481056e40cc2a38055179e031623384130269025eb65845d0f5a055c1b2846b018501c600980071882180c0058c5901321dbc5d282ef17ee01c43d680550a9603141bc8096818b4e5ca19815708d60ad4a96407180163164009800718822e941778bf7105a18bc04c87fd0ede2dfc03880c510160de406f990708d603fc0b789c50bc609cca9d8c5301ce313c3f985290f9e13e40fb8f8a81cf36b4adf925a81bf03140058c591882004c5d2800705de2fdc09789cb24c6273c986800b18b2310404c8013174a01c45bf800705de2fdc6d68c4f18723ddc1208054818b004c0038c410c06002c62c876f012f271c5e74071801631640038c4105de2fdc30187fd0ede208c6198071179e131c11d836923ee273447792b905924a74316827320a64372038c0071882202ca21829506f212544e282a518a5004e61c807117ee5f5c009807117ee025c5d287f102d62dfc3aa800b18b2310404c8823179e0da4062846b01be30cc92f98b903f6112c3e987db18a6173c62786a702ea38a2062c01300e22fdc04b822d1882180c0058c5901321ff43b788352706273402a8663257a052204bc1bd011b0384bdf407180262dfc620800b18b202643fe876f084e01c45e792d306da20d49c1871d1396037402a81571206313c33194f72d561d8c5d2844b04ca08a4029407180262dfc0de8c410c06002c62c80990ffa1dbc0388835139a272c95c890329ee2e94070902a80e3004c5bf82bd0eaa08b40058c59188202643b7846b00e230cc89396f7154201540ab8c530d522cb2038c00b08d631043018c590ffa1dbc411854d23aa314cb2e828b189e52cc35397ff0fda0fb45d240139882180c0058c5901321ff43b7807117ee004c38d8753187e1e443c980552d6e0b146198c39174a025c50892d301ce314a009cc39011a004c0388bf70016316462080990ffa1dbc41180c5186615340748969139e54b441a842d01ce475462940c59882180c317800b18b20264b5b816500aa1e5c062903281d302340388bf705a23104301800b18b202643fe876f104615342be8c5301ce4e0c16a809700aa055cc32885281cf11ac1a840978fe220d49c182d5139601540ab8a8306f902360388bf71882002c62c80990ffa1dbc4118bcf25a60db441a871d139a03740ab8c4f18724e0c02a96b72dca3ec421f40719882002c62c87ad257e0154235816c8027023416881bd1882180c0058c5901321ff43b78823044222a4486801301ae03a40388835139e272c4be879f012e2fdc22a849708c25b340028bcf174a16dc61c40978de22734620800b18b2025c5e780dd00da313a06ec9cd18820e3461c409780da37546278ba500ba30e2038c0d71882180c0058c5908d64afc969806d189e03141a8809680db1b1c029401380163164009828f00da11ac95f92d3057e01c41a88c410c06002c62c8c5301ba23a461940dd8d0a034c3c58dcd12fe41ca038c6f10df652bc629406d851e023462086030016316404c87fd0ede20d44e789cd12fa4ae4036879f0de21bec6298c3914424e0c39f813500a901b60058c591882) (q (ReplayFast.packedGroup 6 0xf47ca85070c2604448d28191079204944378e51012e37aa030c005083e00dc26f807c809712243cc8797229500a63f4800e801b0014006400f8052001c002800f078e016c009804b006e1a840418a5f003a016424e869700f60154034851d09ba252a025c029000e003c02d8005009650e400e802100b20c3424e80551e2e14740d68085081e0724181404b8052003c02d882d000a0184025814308921ccc39c83d680c3001c01080591d01003e014805b000a0c34007800500c2018a034c34d28d661bc266406380b21a8a030c00500b60d3425f800f0146001c009801d0042016402a851d00c20be4207808513c606fc21d83c080c30d3425f851d105a51ac0308173087a5cd401a84e905ee204c58a406180aa001c41683bf0096050cb7395cb004e0734060400f8d2e00dc0418a5f000a016c1a686a1097e004c41683ef0806029c02a83e70ac6061402c807b001e252a02dc029000a016c1e3802100b20184025943928810186199868f000e018479e89bb012a0ba202dc0290026001400e800d00420164347833300b640b4031843b231e01a4051822480d327a401b8083051e45dc7d78069098a30da031c00500b20084003863103aa08c4350831b040d016e24a8146805300140264019836600740a280270e6607342ed82f680270014026800501e1003e26e8006800b004c422800f00aa00a44da801908be139c6678cab000a2914a0781572e3a259c95c8bed000e28ec661400f8052006400287ad001e004c01489b50f5a2e5c3aa80191956117c2738ccf0c024d2400280070256503c5f6814702ae05bc0b98cc302a6201402d87e3101233840318c990bce01b4450895d03d501b64da8ce10eda1d5498692af0482336cca087ed1302496c36086e10a0609cc122851f126a060a031c54d0b5619ba02dc45f06e61eb40b7866309ce26d400384f909fe0d5c1dc81890322165c2fa85e70b9226ec127868f042a13c2014c09b000a001c17d8029199e0564009846f002a198c00c8cab0c02330c0a9805b17da10540318107172e658419c82bd073e442c1ed8909119a326445196ff0bce07a404f80b9017d018e00c8013000a001c17d8029199e0054031896d25620e7c5cb84670165018e17d8013000a001c237802902a6333c00c8cab0c02132c88588cd09a6085c661805b17da202c20a837102b20054331863f2f021cb42a38c99018a179c5cb8a352dfe091404f97b705f213bc05f405b82b211bc1b682a3284e134408c4029802600542b28019000a001c317866107ee0bec00b812308de330c08790bd09522fb46ac90110cb625bc45c8139003232ac2ff8013000a001c2378385172e658415e885b2ef2018c3f695c88033026c00c8263178a308c00a8cab00b601b40098005000e055c3ee890711a224143318029172e11a419c82bd2dfe027c4f1402991de308c1b58827002a001400380132d6e32640148ccf002e51a4b698cc3174e02aca1e8ce1238e2fb2036c157000a001c009818d031606240368b972d6e32640148ccf14d2005a036c2170fba241c468846f06720ae415e815f19b628d41c587630fe6091473691cd13d1016e00c80150cc62f14611836b04c60014003801300b62e5c23483390e0a0ae415e890719b61fcc46887632dfe28d404f8245036e1074368405b9956006400a8c23178a001400380132d6e32640148071199d00a6c6894fe803326d465589b5178a001400380130fe200645cb80d5005204ac5f683fd00b601540378ccf010e01ec03682b319c25c2c520870b1e9a096499d406f86d20ff43aa83390fe22be457e800700020c2464c8cc303021754a1888f111da01d44be88e310861e7ca3b813105a6149414e8247024229d202dc9b5178a004c00c8b9701aa00a45f6836907fa0014003812b00de00049d58c9919861f443ec943111e623ac4af8e2900b6336c2e78ce080df2f145f687f1002600140039349199e01ec300876300da4d443858ce10d520abc661406d901233842aa8cc2805326d400c802914e6021c03d97670e76510c0b7860880530eec4da8427005201ec0bb80ce805300143f9811d136a4b3400c89b500262e5c19c96630fe6202c4168005000e1f3ca218379101620b4294816f09f213fc36b8731087606340cd95251e2e0aa41d7401988c2598c4d789b50c8e2f140098bed07fa0014003812b00aa333c03d82b314c23382002c005317e0014c4a804100262114068806f00f61d945e287f1010e4d24c47822d18460054131836b016a5adc3318c990052091412e801900da202c2fa81db24d6059c38385de8033330c5f68fb1003101bec4a8013108a010466780d1311e330c002808d08ce308c00a8853058a5adc0ab816719b63264072829b0d4e1fb42a6863f17da040c4b3402980824d241ec937d19861bc459f8ce080332014c5b8ce0800b62540688013108a2e5c020822d0672623c043800505f605ac0468bc500f61fc403792cd01d2037403f80190366042406f863880331c5403f80b72bce00a400c826d2d22146206ed895000a0bec0208013108a0344c47808d00f62f143f8806f259a03a45cb8339045a014c07080dc81d302340bc812c81c303e407b851902123a2a06ec16b045a06cc34881091d4a126c108406f811a03545e2816b0082021c9a486630ec601bc2e480530162) (ReplayFast.packedGroup 6 0x208c6438c11176e15341b587f101ca00ac05a80fb17121d5415e82f114c6010c23d8cbd196e1c2cc6d40e581c2001410c8bb70fe20374643854d31ee1804bf598a312da4ac442c896712d22edc608876f1046001407d8b892d561d5445993d117be080c65b8419148232f2071c0050d4e1aa460d8c1d0fe64ea4385882081c30334002827b01ba0864c5180e117be2edc6438c11171203ec23d875505e1038600298a3043209ec06e8bd918fe302c5d98f151709037e3ff822e81bb033406840db939a273c3b7882308a22e4431a85c281ab52c400240b1816217acbba40d181a60014248822b0d0a084a067c113189503362978004816b02d4232801b0caa08ccb929753036d029e00280208037006c010403f816a1d9c01f800481374b4c053807e8093026c02440cb81360392062c09b030100ee04d803a805b026c01640c18136043a05fc09b03a101de04d80768173026ca7540b7813609e2059c09b01d501ee04d807a815f026c0ad40a78136038a050c09b32c1027604d95b0812f026c66d409581362be2046c09b1955021e04d8bec810b026c661407f8136308a03ec09b19c101d604d8c5880e3026c64c406f81362e5a036c09b199d01a604d8bc480cb0194517819b0a2101960c681a703a9018628185092da6015201fc46527d500be1bf8dd4804f08cc002401b84320012005c00b02860454a1c81470046009c0028233000e006c27595b303b1006e005814709160012005c0050466008c093846308b6112cc5580270036002c003806504a2144417e802f007e0ccca3f8799091e0184409881715c60f2408281b280cb00141198023024e118c22d98ab004e006c00580070336064c0cb8fe700ca0bf4017833300d204a473392e109e2058c8278f0105ae0e2c5b9406993761a8a017c02700360014119848b005d009e00d800b0d1e009c34a80050466001c011806900de01b42758ef322ce1d32036c06f0036002c34780690b8a00141198023024e116c225821931561a5400382fd125a0184409807100160014192848b019a28c4388806c80e3001410c807b13b206a2037c01b00161a3c03485c5000a08cc011812708b6112c10c98ab0d2a1a44003819705fa13ac192848b019a28c4030871100da01ec631801480db001422d844b0ede4e24608821b179101a600282330046049c22d801b00161a3c34a8691000e01a41f18197034a02fc02a840f01fa1e7417e8ac080d3001417e886e803700141198023024e112cc5582190cbe121c000800b00362eb45db8bc5173a2dcc20283191731006e000800b061200141198023024e112cc5580170cca197c243800706320fcc235801b00d2272c481806d1792302c8e88c1080db53dc3e28b85035e2e22034d8cf320e2f7a00dc0050466002c32f8487002e008cc5581270632051c17e8695000e00546118b9719862fb4655806d104e01a440285ff19b6006c482406d8cbe03cc6748715032e24b2034d4f708d60fca032c3f3000901869a48ca11772333c6588c15171a1fc4a3280a0805f00bc0058181004e00bc0118005024e601422d878b08c60bf4c5580611ace3fd43cc879d206240a44098817092617bc34d89d907920c14257889103650186013802f00460014093980508b6015422582fd315612ac00380690a221d3c01f80cd28d61e6414f805300ca071424782b100c206fc8f68a2880c3002c0304069804e00bc0058023000a049cc02845b0f160154231844b05fa62ac003815707c6066c04e86a309260a0c3e58537030e046c0308a0b02c1018623580070172043c3b78bdd106a3bd44e589d124c6240c45198d303d23054bc58c0a805f00bc01ac50d00cd00be1a7802f061a0334103402f869a0d3c1f4839d0a3a0154013800700020c3402c8063001e13a41df803507c614da013d43902865b9c017802700c200141cc873308b201ac034831b062e0eac29b83f90d421a6c0e6406980c200140a183990e6601ac08a81471016008c1f882a713d201a2035c30d05ed01a60a18061000a0e643998459004e5b9ca1c8059039901860b88146809708cc51f4049895211a416d826b1ffd00f64c5806b17490036002800d00b20074010800105ba127402a800f006e001c0c0803d199e32c46238b8d198e30542ff844f057a078c35387ed064219745dc86f11baa2f8201ed28d1722313cb528c1a806f08b42224023804601640118037103a00f417b881510360e64040830b0d2a00740638421002e0f24007847503b900f61a7802380461a6c0028037103a205440d8419007a20b4c7b89d7000e0bf47ca812503961a444d2403d800a106440d881500461a6c0058037103a197c331869100a2005402489a5007a054c06592cf033208347c189d680930bf4002403d8202032c4d24023800a008c01e8005083e008c01b845b13c602c4028403d883e108c20c881b102a00dc40e80510b921a8c05889e324d6165c23284df038204040d981ff12821ec424c4023800a00dc20c8423083e00f467683eb13c61a5426b8213004500f60308005083e108c20c881b102a015440e8e7500a200f4025851d0a2a00c4034873500925a242b78269015e2cea034d3bf000a09ec8aa403d903a00dc7ca85710ad22cec0768f2d007a01244eb83c9024a036c0ef40499ca21e646f5403d8ad23cb402485711676)))) (q (q (ReplayFast.packedGroup 6 0x164029805b102e204c1e48117065e0f4a01fc005066227a41c3839900422074020865f002e0bb4003811706ce04f4029881710261c841e4832f2e2a3c5c1e68048806b180c31b40139882001401f800b006630cc3bb801316fe1bc43fe8673006a311c32f805708d620d44e7930d255e50ac4e08043189d00d60198c33000a1bc401a403f800a004c5bf80331866002c3788bf7188263fc2e580070082311c01ac02106fe187c6294013988200cc619800b0026311c336854d0de200141a184cf064e174c50883c318a5004e002800b006630cc3bb801317ee0dac1a186f1070a20ac020865f05da001c9a78c4108fa1ff441a9021139e055c95784bb09c627042af814b2d72314a019c033002a0152019c005006a00cc000838500161ff401f86030cd2008424e932112ce0034007828c80870e24629403f800200346504035800a00d2019c00500660d340454033800a08f4002834d089a0f542768005067a015400086f1070a001c03b84dd193a32dc4f28cb08057008c7bc401b9872302c1cf8b848017001410280050056036401580130016006c04d807f00ea021c034808d00f6010404280c1100a17fc0a0401b812e02340158467003601b4002843708ea11b402a86f1013e2a3200dc0050056004c1cc808d00fe006c3ed87e7114a109200dc005012e00ac03087ed0016021c1b6882708ce006c3538085100a0ecc08f810b244d00ae015821900ea00ac04b806f0d4e002c0438085011a1fb42ff977900fe117c273800f00fd00ae0428097005602bc036844b09ce0272015c005012e01a43f7800b010e02e4037802b00ea51dc47088eb23de50f49958007009a01fa015c097015e01b4034806f006600ac41392a500fd00ce2ff808c805700141a9800b010e20143f783690d4e4bb4a8e890511c201141fd823309d6049c235845b29ee01fa005c00b0119009e002804c8017002c000800500e2005402a802b012e009c2a4802109c100ae002819e804f00140cf802b00fa002c0208007018a197c037808500e2005402a8095012e00cc03f938114ee009a019c5090fda1dd429388010d521d6c2ff8549104e0af4812983311660a5c4bc895d256e13cc1b786c524aa18b42d480bb04961bd405e402b801620ac408802b026e2772015c005002a0154b2e80970a1220440058041000e0094037806901720e9c172897923de009c9c0851d00fe027402f9084804f01a400a8055001601d40f18a7300fd0056002801c80170014011800b04661392005c00d01960014036801d033e01549468096800b001410c804300560234015807f007e01bc15e809d00161adc05c8015004e01b403480850ea217fc0d8807d00a2233c48282df29ee4f4419b846b02ae536c3c293c90d86181c302873900665364056808708f2001a028c02b00d200fc0378085001601fc2ff81b100fa1fbc3538975020650acbca8086807f00ac01f8014804f00ac057800b800a0bf4015804300fe209c04b80150ec6002cb44808d2e161bc403e802700d20dac3f8805100e22cfc04240518056010c00a805d015a001424880970ec6002cb448715046a5c2c3f9953701a602c41cd8eff00a2202c067405d8056010c00a80970016023401380690fe201fc1b5800527da0274b85807d0d521d8cb4486f100de0af44138007010a20040558b3f03f22414038806d27a21e2c0ab86c2804f00140158097008600543b1800b2d121c5411a82ca801700ac002800b043201a2005c00b000a00ac021801527da0e14013953b092259e406482908057002c06680050056010465082191772029404480d100562f8423d8ca10fe20dac658946500aa1d4c4118c8d259e04fcc0098ff00f227345c68cc900ba298466340a5800a0104044821900561dbc41180d5177232c464692cf06d603345f0847b319e63fc4e68b8d00ba02ac3b38cc7080e3322044c00504f600ac60a8041001500ae015800a808709ec002402b81c2180406e862f000a0864c7b92cf00561ff4052804318022e74bf589672572038c6458369019a2f22021c0a500561ff4002821901c21804044854d2fd65f944b3847b008603345cc40438ffa208c3f8836b0156010c00282190ede208c06698a30b9e03945ba4089814a00ac3fe862f01ba0014967821901c21dbc5d6836b011220d423d80cd17a9029601587fd01c20014c7b82190c020374411865700aa02d405287270a9a18cc6008bad17061fc41b58451190a1f22052c00501c2195c02a80b500561ff406e98f7043218043b78823014a30045d68b830fe20dac3aa82bd052e298c64985cf1929029600280e10cae015405a802b0c5e037496798f70432208c05287f10fda2e745b98bbd0eaa0af406191d51781029600280e10cae015405a802b0ffa18bc06e92cf0c0203a416a9857019a272c48189cd139e0014070865700aa02d401587fd0c5e037496798f7043218043b7882301d61cac97884312ffe4c2405280c301b62ef2075c9cd2572272c0028219173a038c2db8bc881d31ff400298f704321dbc41180e9173a2de43aa80cd17923fac60e80c318361a9c556824d02ea24f44bc8e3d0de21e5c1ff40e988f603a40668b7481d31ff400282190ede208c3aa82bd23aa010c06180cd01cb0af4978829717c9010e0668be68057038400298f70432180406e862f0ede) (q (ReplayFast.packedGroup 5 0xd6c620401f800a007c0018011000e004c1ac802900aa006425094af09da01044b48c47027e30cc6298483188219b481d4029800a115a00fc011000e010400f4013800a00641a98013059d007e0028019070a067c03d4011800a000c01582f70d3600140158003090600140088019003e0f7c1ee802b09b5007e00881bd2dce00a4002801f005606f400c802d007211fc01e94428073001401d402d800a007c1868011037a0064b318039005a51fc2364039800a007c18583130056000c1fa8aea803f001400f802b800a0d3a008c0230021007e00182f68027001400c8003082e020417b40118052001400f8011037a0064001838500260bdc189803d08ea510c1fa81f4802700640098010803f001400881bd0006007c01f803900560bdc01ec005061a26ea01cc00509ca0062015c0030022007c01f865f00320e143488251007200ac24a8468805700ac1714039800a11d2015c00f20a1007e00c801386363c82008c01100261a44032803c80270014008802b06a60e141a2801308d24144b8a40139e2e125400c40118022001401586990d3e020403281d5055a004a008c0050056000c28080110d2e019434e800500560d4c00c8385008e06240ce801f00725acc828402b800a000c1fa802a807f001434f82f6805700ac0328a2f007b14440ca822280570014001810c8053012c00cc00500060e14010802300520d4c11984fb0a260e0c093806b0032643c015800713760192015c02b000a000c01180290466144c1c2838306a600640fe81bd321e049c0c980d900b200842cf8f6a80570014010802906a6000c02c82330046049c1c283830032065c72484ab0a26643c0c98301044e22b446d80d9160206f40fe8341000a0d4c1198e490956089c45789a122ae3cbc7548f931fe621245948673185d006600280d9046601641cc8021005600f49218018807b08ccc21402b800e051c3184029800a000c01580590052003c00b81770d2a12f43284029800a00a401dc003070a11d42344029800a000c0118059005200ec11683f5010600440a580b300e500ee00280590052008c00e8021070a278c01d8007029602cc0a390cd22d640448bf8e811e2e134421482ed011e064401e9687035900ee002800308ea00ce002800300b200dc020838513c600a4011801d004241448b190c109a200ec8c7869505ee5cd40278bd6802706240234003800a0cc404080050042004c02c8353103a0e141c380d92a0643cc1bf8003006614e4198850d0732007411984ab00a6147440b88130792275c06b86c91f563dac5098e7f25f9004e01983850026001401f833113d20e6400e8021103a) (ReplayFast.packedGroup 4 0x103c14f8155085e2ad200cc0050026112c00084c909860bdc008821d0732207425289e914f60ec4135871900c6016401886090c8a06da000c0050026112c00880010032104c00f40198022004c225800106e2005400c821504dd006600280190152081c00280110026112c00c8015012251ac00083710102087c28b4019800a0054a3580010026112c00885db0992028c00c801d017e03d200ec005002a176c264946b096d006600280150bb61324a3584b70942000600280150002024c00c857f2e6a12e200cc00500021d1c009844b088100060028011014600141cc801d013608142128bf71882026461c801500aa004c00c8c4f00024a341bd401d800a0e6400984250141004e002801d0025007e04084ce8027002c00280110042015400980070082009c6238c4103da152c3fe8669006a259c42c92b913a2123462989df08d640ac04d4013800a004402a8013003e00845fb8355188d007e00280a280270044be28bf7000a0044009800108fa081400cca1d104631046198b7f189e60042a48777057a475a009c0052f8a06f405b4011974a000e0028021000a0044003801300060c9c116804d070a11a40194003800a007c0018011000e004c00c84a1009a08b41c2847508d203ba00fc01f000a00440038013003213b40208c471866))) (q (ReplayFast.packedGroup 3 0x39a004c0a703da003406589ad12ce216495c89d1001e000c000800b00122e746008c1102f61ff4c008bc908d640aa004c005001611c44ef8009190e32543fe848c8013000c002800b08e2615c0bf80df267e00bc5db4001800a0d3c00280010026112c008801900120c1c13080808013001400e80130896004400c8009061a000400a8055014230e400b8c47185a26b44b38951003e1a840dd401f800a00441858a0d061a174c00a80550fea047c548805306ba13f461840178d2a005a00ec69b0033001402c801308960004008801906ea005400280030992130c17b80550042207419884a50a3a27a418f826b1582) (q (ReplayFast.packedGroup 2 0x19c5cc8b73024e2eb42258404800f08cc000c005000e197c0008021004a008c1a78116800f001c0068ca0800f001402c800f0016005402a80a7000207b40048c0b193a11c43fe86692fca4c8463f896d05ba00dc958801b000d0036002800b000232c43fe9465001a032c646800f182a05fc4e692b9091a) (ReplayFast.packedGroup 0 0x10432000c5db8005000e0004001827b173a002c28680d9018e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40222 : (runProg 6 (evenMask 217) (s40222,get4 s40222 0) p40222).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H4_R1_H4_R1_H4_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z141 := (m.pinC 3 0 (by decide))
  have Z142 := (m.pinC 3 1 (by decide))
  have Z143 := (m.upC 3 0 [2, 1] (by decide))
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z159 := (m.upC 3 1 [2, 1] (by decide))
  have Z160 := (m.upC 3 1 [2, 7] (by decide))
  have Z162 := (m.upC 3 1 [2, 19] (by decide))
  have Z164 := (m.upC 3 1 [1, 7] (by decide))
  have Z166 := (m.upC 3 1 [1, 19] (by decide))
  have Z169 := (m.upC 3 1 [7, 19] (by decide))
  have Z174 := (m.lowC 3 1 [2, 1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.sepC 4 (by decide))
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z192 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z256 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z296 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z345 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z346 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z347 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z351 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z352 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z353 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z371 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z377 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z378 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z627 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z708 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z709 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z711 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z712 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z715 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z717 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z718 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z721 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z724 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z750 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1348 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1613 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2416 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2419 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2442 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2580 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2621 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2727 := (m.upC 52 0 [54, 60] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2734 := (m.upC 52 0 [60, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
  have Z2739 := (m.upC 52 1 [53, 60] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
  have Z2743 := (m.upC 52 1 [54, 60] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
  have Z2749 := (m.upC 52 1 [60, 36] (by decide))
  have Z2750 := (m.upC 52 1 [60, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3217 := (m.upC 62 0 [63, 58, 46] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3287 := (m.lowC 63 0 [62, 61, 59, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3951 := (m.poolC true [49] [1, 2] 1 0 (by decide))
  have Z3966 := (m.poolC true [61] [1, 2] 0 1 (by decide))
  have Z3967 := (m.poolC true [61] [1, 2] 1 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4140 := (m.poolC true [21, 31] [2] 0 1 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4181 := (m.poolC true [21, 61] [1] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4183 := (m.poolC true [21, 61] [2] 0 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4264 := (m.poolC true [25, 31] [2] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [2] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4355 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 37] [2] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [1] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [2] 0 1 (by decide))
  have Z4448 := (m.poolC true [31, 49] [2] 0 1 (by decide))
  have Z4461 := (m.poolC true [31, 61] [1] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 61] [2] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4545 := (m.poolC true [38, 61] [1] 0 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4581 := (m.poolC true [41, 61] [1] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [14, 26, 50] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [14, 31, 44] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [14, 31, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 38, 49] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6040 := (m.poolC false [6, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6092 := (m.poolC false [6, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6197 := (m.poolC false [10, 30] [48] 0 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 29] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6509 := (m.poolC false [27, 39] [48] 0 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 45] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6544 := (m.poolC false [29, 34] [60] 0 1 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6564 := (m.poolC false [29, 51] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6668 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6689 := (m.poolC false [45, 46] [48] 0 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  intro h62 h64 h78 h87 h108 h112 h124 h126
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u23 := (R u87 Z1129 87)
  have u44 := (R u108 Z2242 108)
  have u107 := (R u124 (R u112 (R u108 Z2274 108) 112) 124)
  have u106 := (R u124 (R u112 (R u108 Z2280 108) 112) 124)
  have u100 := (R u124 (R u112 (R u108 Z2285 108) 112) 124)
  have u76 := (R u124 (R u112 (R u108 Z2287 108) 112) 124)
  have u48 := (R u112 Z2454 112)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s40222 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R u57 Z3013 57),Z7245,(R u1 Z4 1)⟩,⟨Z747,(R Z4154 u107 107),Z747,Z747⟩,⟨Z1397,(R (R Z5540 u62 62) u126 126),Z1397,Z1397⟩,⟨(R u57 Z2089 57),Z6518,(R u57 Z2089 57),(R u57 Z2089 57)⟩⟩,⟨⟨(R (R (R u68 Z174 68) u76 76) u100 100),Z3412,Z7401,(R (R (R u68 Z174 68) u76 76) u100 100)⟩,⟨(R u87 Z948 87),Z4524,(R u87 Z948 87),(R u87 Z948 87)⟩,⟨(R Z1574 u23 23),(R Z5717 u107 107),(R Z1574 u23 23),(R Z1574 u23 23)⟩,⟨(R u112 Z2431 112),Z6764,(R u112 Z2431 112),(R u112 Z2431 112)⟩⟩,⟨⟨Z384,Z3589,Z7527,Z384⟩,⟨Z1120,Z4906,Z1120,Z1120⟩,⟨Z1706,Z6006,Z1706,Z1706⟩,⟨Z2689,Z6925,Z2689,Z2689⟩⟩,⟨⟨Z641,Z3782,Z7738,Z641⟩,⟨(R u121 Z1280 121),(R (R Z5136 u62 62) u126 126),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z1957,Z6270,Z1957,Z1957⟩,⟨(R u117 Z2843 117),Z7079,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3105,Z7274,(R u65 Z25 65)⟩,⟨(R (R Z781 u14 14) u48 48),(R (R Z4305 u62 62) u126 126),(R (R Z781 u14 14) u48 48),(R (R Z781 u14 14) u48 48)⟩,⟨(R u124 Z1435 124),Z5583,(R u124 Z1435 124),(R u124 Z1435 124)⟩,⟨Z2200,Z6557,Z2200,Z2200⟩⟩,⟨⟨(R Z249 u14 14),Z3464,Z7426,(R Z249 u14 14)⟩,⟨(R u4 Z989 4),(R (R (R Z4581 u62 62) u106 106) u126 126),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u87 Z1596 87),(R (R (R Z5766 u62 62) u106 106) u126 126),(R u87 Z1596 87),(R u87 Z1596 87)⟩,⟨(R u112 (R u108 Z2498 108) 112),Z6800,(R u112 (R u108 Z2498 108) 112),(R u112 (R u108 Z2498 108) 112)⟩⟩,⟨⟨Z450,Z3637,Z7586,Z450⟩,⟨(R u87 Z1167 87),Z4975,(R u87 Z1167 87),(R u87 Z1167 87)⟩,⟨Z1770,Z6074,Z1770,Z1770⟩,⟨(R u53 Z2727 53),Z6956,(R u53 Z2727 53),(R u53 Z2727 53)⟩⟩,⟨⟨(R u78 Z691 78),Z3808,Z7791,(R u78 Z691 78)⟩,⟨Z1325,(R Z5342 u106 106),Z1325,Z1325⟩,⟨Z1988,Z6326,Z1988,Z1988⟩,⟨Z2892,Z7128,Z2892,Z2892⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z3261 u128 128),Z7303,(R u68 (R u65 Z63 65) 68)⟩,⟨(R u65 Z851 65),(R (R Z4413 u62 62) u126 126),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1495,(R (R (R Z5623 u62 62) u107 107) u126 126),Z1495,Z1495⟩,⟨Z2322,Z6630,Z2322,Z2322⟩⟩,⟨⟨Z303,Z3498,Z7449,Z303⟩,⟨(R u117 Z1056 117),(R Z4620 u107 107),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1617,(R Z5813 u107 107),Z1617,Z1617⟩,⟨Z2582,Z6860,Z2582,Z2582⟩⟩,⟨⟨(R Z540 u76 76),Z3684,Z7648,(R Z540 u76 76)⟩,⟨(R Z1207 u23 23),Z5007,(R Z1207 u23 23),(R Z1207 u23 23)⟩,⟨(R u4 Z1831 4),Z6146,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u117 Z2745 117),Z6998,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨Z707,Z3866,Z7840,Z707⟩,⟨Z1347,(R (R Z5410 u62 62) u126 126),Z1347,Z1347⟩,⟨Z2021,Z6390,Z2021,Z2021⟩,⟨(R u57 Z2920 57),Z7184,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3353,Z7362,(R u4 Z147 4)⟩,⟨Z901,(R Z4476 u106 106),Z901,Z901⟩,⟨(R u78 Z1534 78),Z5662,(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨(R u78 Z2383 78),Z6719,(R u78 Z2383 78),(R u78 Z2383 78)⟩⟩,⟨⟨(R u4 Z345 4),Z3563,Z7471,(R u4 Z345 4)⟩,⟨Z1100,Z4690,Z1100,Z1100⟩,⟨Z1644,(R (R Z5868 u62 62) u126 126),Z1644,Z1644⟩,⟨Z2634,Z6902,Z2634,Z2634⟩⟩,⟨⟨(R Z621 u14 14),Z3724,Z7691,(R Z621 u14 14)⟩,⟨Z1226,(R (R Z5045 u62 62) u126 126),Z1226,Z1226⟩,⟨(R u117 Z1917 117),Z6210,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u117 Z2783 117),Z7040,(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨Z723,(R (R Z3967 u62 62) u126 126),Z723,Z723⟩,⟨Z1377,(R (R Z5486 u62 62) u126 126),Z1377,Z1377⟩,⟨(R Z2052 u48 48),Z6454,(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R u121 Z2941 121),Z7215,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R u124 (R u121 Z3027 121) 124),Z7253,(R u1 Z10 1)⟩,⟨Z751,(R (R Z4182 u62 62) u126 126),Z751,Z751⟩,⟨(R Z1416 u60 60),(R Z5547 u106 106),(R Z1416 u60 60),(R Z1416 u60 60)⟩,⟨(R (R Z2131 u106 106) u107 107),Z6526,(R (R Z2131 u106 106) u107 107),(R (R Z2131 u106 106) u107 107)⟩⟩,⟨⟨(R u1 Z186 1),Z3418,Z7407,(R u1 Z186 1)⟩,⟨(R u87 Z956 87),Z4540,(R u87 Z956 87),(R u87 Z956 87)⟩,⟨Z1583,(R Z5724 u107 107),Z1583,Z1583⟩,⟨Z2441,Z6780,Z2441,Z2441⟩⟩,⟨⟨(R u1 Z398 1),Z3595,Z7537,(R u1 Z398 1)⟩,⟨Z1124,Z4920,Z1124,Z1124⟩,⟨Z1729,Z6030,Z1729,Z1729⟩,⟨Z2693,Z6933,Z2693,Z2693⟩⟩,⟨⟨(R u78 Z679 78),Z3787,Z7752,(R u78 Z679 78)⟩,⟨Z1300,(R (R (R Z5163 u62 62) u107 107) u126 126),Z1300,Z1300⟩,⟨Z1968,Z6286,Z1968,Z1968⟩,⟨(R u117 (R u87 Z2847 87) 117),Z7087,(R u117 (R u87 Z2847 87) 117),(R u117 (R u87 Z2847 87) 117)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u121 (R u117 Z3142 117) 121),Z7280,(R u65 Z29 65)⟩,⟨(R u78 Z786 78),Z4312,(R u78 Z786 78),(R u78 Z786 78)⟩,⟨Z1450,(R (R Z5596 u62 62) u126 126),Z1450,Z1450⟩,⟨(R Z2212 u44 44),Z6564,(R Z2212 u44 44),(R Z2212 u44 44)⟩⟩,⟨⟨(R u78 Z256 78),Z3470,Z7432,(R u78 Z256 78)⟩,⟨(R u68 Z1004 68),(R Z4590 u107 107),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1602,(R (R (R Z5784 u62 62) u106 106) u126 126),Z1602,Z1602⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6825,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩⟩,⟨⟨(R Z466 u14 14),Z3644,Z7619,(R Z466 u14 14)⟩,⟨(R u87 Z1175 87),(R Z4981 u106 106),(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨Z1787,Z6092,Z1787,Z1787⟩,⟨(R u53 Z2732 53),Z6969,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u78 Z695 78),Z3827,Z7801,(R u78 Z695 78)⟩,⟨Z1329,(R (R Z5361 u62 62) u126 126),Z1329,Z1329⟩,⟨Z2003,Z6340,Z2003,Z2003⟩,⟨Z2901,Z7156,Z2901,Z2901⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R u64 (R (R Z3289 u48 48) u60 60) 64),Z7332,(R u4 (R u1 Z89 1) 4)⟩,⟨Z873,Z4424,Z873,Z873⟩,⟨Z1499,Z5631,Z1499,Z1499⟩,⟨Z2339,Z6646,Z2339,Z2339⟩⟩,⟨⟨(R u87 Z315 87),Z3505,Z7454,(R u87 Z315 87)⟩,⟨(R u117 (R u87 Z1064 87) 117),Z4634,(R u117 (R u87 Z1064 87) 117),(R u117 (R u87 Z1064 87) 117)⟩,⟨(R u64 Z1621 64),(R (R Z5830 u62 62) u126 126),(R u64 Z1621 64),(R u64 Z1621 64)⟩,⟨Z2599,Z6871,Z2599,Z2599⟩⟩,⟨⟨(R Z545 u107 107),Z3692,Z7657,(R Z545 u107 107)⟩,⟨(R u87 Z1211 87),(R Z5013 u106 106),(R u87 Z1211 87),(R u87 Z1211 87)⟩,⟨(R u53 Z1874 53),Z6170,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u117 Z2750 117),Z7006,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨Z711,Z3881,Z711,Z711⟩,⟨Z1352,(R (R Z5429 u62 62) u126 126),Z1352,Z1352⟩,⟨Z2025,Z6409,Z2025,Z2025⟩,⟨(R u57 Z2929 57),Z7191,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3372,Z7368,(R u4 Z153 4)⟩,⟨Z911,Z4490,Z911,Z911⟩,⟨(R Z1548 u126 126),(R (R (R Z5670 u62 62) u106 106) u126 126),(R Z1548 u126 126),(R Z1548 u126 126)⟩,⟨Z2413,Z6733,Z2413,Z2413⟩⟩,⟨⟨(R u4 Z352 4),Z3570,Z7477,(R u4 Z352 4)⟩,⟨Z1104,(R (R Z4704 u62 62) u126 126),Z1104,Z1104⟩,⟨(R Z1656 u128 128),Z5958,(R Z1656 u128 128),(R Z1656 u128 128)⟩,⟨Z2660,Z6908,Z2660,Z2660⟩⟩,⟨⟨(R u78 Z627 78),Z3738,Z7699,(R u78 Z627 78)⟩,⟨(R u57 Z1239 57),Z5053,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z1935,Z6226,Z1935,Z1935⟩,⟨(R Z2805 u126 126),Z7050,(R Z2805 u126 126),(R Z2805 u126 126)⟩⟩,⟨⟨Z729,Z4108,Z729,Z729⟩,⟨Z1385,(R (R Z5504 u62 62) u126 126),Z1385,Z1385⟩,⟨Z2059,Z6470,Z2059,Z2059⟩,⟨(R u121 Z2945 121),Z7224,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R u121 Z3040 121),Z7261,(R u1 Z14 1)⟩,⟨Z755,Z4264,Z755,Z755⟩,⟨Z1421,(R (R (R Z5557 u62 62) u107 107) u126 126),Z1421,Z1421⟩,⟨Z2153,Z6538,Z2153,Z2153⟩⟩,⟨⟨(R u65 Z207 65),Z3425,Z7412,(R u65 Z207 65)⟩,⟨(R u4 Z973 4),Z4550,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u87 Z1587 87),Z5738,(R u87 Z1587 87),(R u87 Z1587 87)⟩,⟨(R u112 (R u108 Z2481 108) 112),Z6785,(R u112 (R u108 Z2481 108) 112),(R u112 (R u108 Z2481 108) 112)⟩⟩,⟨⟨(R u65 Z422 65),Z3613,Z7553,(R u65 Z422 65)⟩,⟨Z1128,Z4952,Z1128,Z1128⟩,⟨Z1738,Z6042,Z1738,Z1738⟩,⟨(R u124 Z2701 124),Z6937,(R u124 Z2701 124),(R u124 Z2701 124)⟩⟩,⟨⟨(R u78 Z683 78),Z3794,Z7764,(R u78 Z683 78)⟩,⟨Z1311,(R (R Z5181 u62 62) u126 126),Z1311,Z1311⟩,⟨Z1973,Z6304,Z1973,Z1973⟩,⟨(R u64 Z2870 64),Z7112,(R u64 Z2870 64),(R u64 Z2870 64)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u64 Z3217 64),Z7290,(R u65 Z33 65)⟩,⟨(R u112 (R u78 Z799 78) 112),Z4356,(R u112 (R u78 Z799 78) 112),(R u112 (R u78 Z799 78) 112)⟩,⟨Z1469,Z5602,Z1469,Z1469⟩,⟨Z2299,Z6590,Z2299,Z2299⟩⟩,⟨⟨(R u78 Z269 78),Z3475,Z7437,(R u78 Z269 78)⟩,⟨(R u68 Z1012 68),(R Z4602 u107 107),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1609,(R (R (R Z5794 u62 62) u107 107) u126 126),Z1609,Z1609⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6833,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨Z500,Z3651,Z7634,Z500⟩,⟨(R u87 Z1179 87),(R (R Z4989 u62 62) u126 126),(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨Z1803,Z6114,Z1803,Z1803⟩,⟨(R u117 Z2737 117),Z6979,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u78 Z699 78),Z3833,Z7812,(R u78 Z699 78)⟩,⟨Z1336,(R Z5378 u106 106),Z1336,Z1336⟩,⟨Z2010,Z6358,Z2010,Z2010⟩,⟨Z2908,Z7173,Z2908,Z2908⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3323,Z7340,(R u68 (R u65 Z115 65) 68)⟩,⟨Z887,(R (R Z4461 u62 62) u126 126),Z887,Z887⟩,⟨Z1505,Z5642,Z1505,Z1505⟩,⟨Z2346,Z6668,Z2346,Z2346⟩⟩,⟨⟨(R u87 Z323 87),Z3531,Z7459,(R u87 Z323 87)⟩,⟨Z1076,Z4646,Z1076,Z1076⟩,⟨(R u64 Z1625 64),Z5853,(R u64 Z1625 64),(R u64 Z1625 64)⟩,⟨Z2608,Z6885,Z2608,Z2608⟩⟩,⟨⟨(R u4 Z557 4),Z3710,Z7674,(R u4 Z557 4)⟩,⟨(R u87 Z1216 87),(R Z5025 u107 107),(R u87 Z1216 87),(R u87 Z1216 87)⟩,⟨(R u117 Z1900 117),Z6186,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u53 Z2754 53),Z7018,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨Z715,Z3885,Z715,Z715⟩,⟨Z1363,Z5442,Z1363,Z1363⟩,⟨Z2029,Z6418,Z2029,Z2029⟩,⟨(R u121 Z2933 121),Z7195,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3378,Z7384,(R u4 Z157 4)⟩,⟨Z916,(R (R Z4506 u62 62) u126 126),Z916,Z916⟩,⟨Z1557,(R (R Z5685 u62 62) u126 126),Z1557,Z1557⟩,⟨Z2417,Z6748,Z2417,Z2417⟩⟩,⟨⟨(R u68 Z366 68),Z3577,Z7503,(R u68 Z366 68)⟩,⟨Z1110,(R (R Z4716 u62 62) u126 126),Z1110,Z1110⟩,⟨(R u1 Z1663 1),Z5974,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2666,Z6913,Z2666,Z2666⟩⟩,⟨⟨(R u78 Z632 78),Z3749,Z7708,(R u78 Z632 78)⟩,⟨(R u121 Z1265 121),Z5080,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z1942,Z6242,Z1942,Z1942⟩,⟨(R u53 Z2809 53),Z7069,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨Z736,Z4118,Z736,Z736⟩,⟨Z1389,(R Z5512 u107 107),Z1389,Z1389⟩,⟨Z2066,Z6486,Z2066,Z2066⟩,⟨(R u57 Z2956 57),Z7232,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u124 Z3093 124),Z7266,(R u65 Z21 65)⟩,⟨Z764,(R Z4274 u106 106),Z764,Z764⟩,⟨(R u124 Z1427 124),Z5573,(R u124 Z1427 124),(R u124 Z1427 124)⟩,⟨(R Z2158 u44 44),Z6545,(R Z2158 u44 44),(R Z2158 u44 44)⟩⟩,⟨⟨(R u65 Z218 65),Z3441,Z7421,(R u65 Z218 65)⟩,⟨(R u4 Z982 4),(R Z4558 u106 106),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1592,(R (R Z5752 u62 62) u126 126),Z1592,Z1592⟩,⟨(R u112 Z2489 112),Z6791,(R u112 Z2489 112),(R u112 Z2489 112)⟩⟩,⟨⟨(R u65 Z430 65),Z3629,Z7567,(R u65 Z430 65)⟩,⟨(R u87 Z1161 87),(R (R Z4964 u62 62) u126 126),(R u87 Z1161 87),(R u87 Z1161 87)⟩,⟨(R (R Z1762 u100 100) u106 106),Z6058,(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,⟨(R Z2715 u100 100),Z6942,(R Z2715 u100 100),(R Z2715 u100 100)⟩⟩,⟨⟨(R u78 Z687 78),Z3801,Z7776,(R u78 Z687 78)⟩,⟨Z1316,(R (R Z5325 u62 62) u126 126),Z1316,Z1316⟩,⟨Z1977,Z6310,Z1977,Z1977⟩,⟨(R u64 Z2877 64),Z7122,(R u64 Z2877 64),(R u64 Z2877 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3257,Z7298,(R u4 (R u1 Z37 1) 4)⟩,⟨Z833,Z4374,Z833,Z833⟩,⟨Z1473,(R (R (R Z5615 u62 62) u106 106) u126 126),Z1473,Z1473⟩,⟨Z2318,Z6606,Z2318,Z2318⟩⟩,⟨⟨Z281,Z3491,Z7442,Z281⟩,⟨Z1018,(R (R (R Z4613 u62 62) u107 107) u126 126),Z1018,Z1018⟩,⟨(R u64 Z1613 64),(R Z5806 u107 107),(R u64 Z1613 64),(R u64 Z1613 64)⟩,⟨Z2573,Z6844,Z2573,Z2573⟩⟩,⟨⟨Z514,Z3677,Z7640,Z514⟩,⟨Z1197,(R (R Z5000 u62 62) u126 126),Z1197,Z1197⟩,⟨(R (R Z1816 u100 100) u107 107),Z6129,(R (R Z1816 u100 100) u107 107),(R (R Z1816 u100 100) u107 107)⟩,⟨(R u117 Z2741 117),Z6989,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u78 Z703 78),Z3840,Z7827,(R u78 Z703 78)⟩,⟨Z1340,(R (R Z5395 u62 62) u126 126),Z1340,Z1340⟩,⟨Z2014,Z6370,Z2014,Z2014⟩,⟨(R u57 Z2914 57),Z7179,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩⟩,⟨⟨⟨(R u4 Z143 4),Z3337,Z7353,(R u4 Z143 4)⟩,⟨Z894,Z4466,Z894,Z894⟩,⟨Z1528,(R (R Z5652 u62 62) u126 126),Z1528,Z1528⟩,⟨(R (R Z2370 u14 14) u48 48),Z6702,(R (R Z2370 u14 14) u48 48),(R (R Z2370 u14 14) u48 48)⟩⟩,⟨⟨(R u4 Z335 4),Z3547,Z7465,(R u4 Z335 4)⟩,⟨Z1090,Z4680,Z1090,Z1090⟩,⟨Z1634,Z5859,Z1634,Z1634⟩,⟨Z2613,Z6892,Z2613,Z2613⟩⟩,⟨⟨Z615,Z3718,Z7683,Z615⟩,⟨Z1221,Z5032,Z1221,Z1221⟩,⟨(R u117 Z1909 117),Z6197,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u53 Z2760 53),Z7031,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨Z719,Z3891,Z719,Z719⟩,⟨Z1370,(R (R (R Z5471 u62 62) u106 106) u126 126),Z1370,Z1370⟩,⟨Z2036,Z6438,Z2036,Z2036⟩,⟨(R u121 Z2937 121),Z7200,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3385,Z7393,(R u68 Z162 68)⟩,⟨Z941,(R Z4514 u106 106),Z941,Z941⟩,⟨Z1565,(R (R Z5703 u62 62) u126 126),Z1565,Z1565⟩,⟨Z2421,Z6758,Z2421,Z2421⟩⟩,⟨⟨(R u68 Z373 68),Z3583,Z7518,(R u68 Z373 68)⟩,⟨Z1116,(R (R Z4729 u62 62) u126 126),Z1116,Z1116⟩,⟨(R u65 Z1694 65),Z5990,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2672,Z6920,Z2672,Z2672⟩⟩,⟨⟨Z637,Z3775,Z7728,Z637⟩,⟨(R u121 Z1274 121),(R (R Z5113 u62 62) u126 126),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z1948,Z6254,Z1948,Z1948⟩,⟨(R u117 Z2833 117),Z7074,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨Z743,Z4140,Z743,Z743⟩,⟨Z1393,Z5520,Z1393,Z1393⟩,⟨(R u112 Z2076 112),Z6502,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z2999,Z7238,Z2999,Z2999⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R u57 Z3014 57),Z7246,(R u1 Z6 1)⟩,⟨Z748,Z4167,Z748,Z748⟩,⟨Z1400,(R (R Z5542 u106 106) u107 107),Z1400,Z1400⟩,⟨(R u57 Z2095 57),Z6520,(R u57 Z2095 57),(R u57 Z2095 57)⟩⟩,⟨⟨Z175,Z3413,Z7402,Z175⟩,⟨(R u87 Z950 87),Z4530,(R u87 Z950 87),(R u87 Z950 87)⟩,⟨Z1580,(R Z5719 u107 107),Z1580,Z1580⟩,⟨(R u112 Z2435 112),Z6770,(R u112 Z2435 112),(R u112 Z2435 112)⟩⟩,⟨⟨Z387,Z3591,Z7531,Z387⟩,⟨Z1121,(R Z4912 u107 107),Z1121,Z1121⟩,⟨Z1712,Z6014,Z1712,Z1712⟩,⟨(R Z2690 u60 60),Z6926,(R Z2690 u60 60),(R Z2690 u60 60)⟩⟩,⟨⟨Z644,Z3783,Z7744,Z644⟩,⟨Z1282,(R (R Z5146 u62 62) u126 126),Z1282,Z1282⟩,⟨Z1963,Z6278,Z1963,Z1963⟩,⟨(R u117 Z2844 117),Z7080,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u57 (R u53 Z3116 53) 57),Z7275,(R u65 Z26 65)⟩,⟨(R (R Z782 u14 14) u48 48),(R (R Z4306 u62 62) u126 126),(R (R Z782 u14 14) u48 48),(R (R Z782 u14 14) u48 48)⟩,⟨(R u124 Z1438 124),(R (R Z5586 u62 62) u126 126),(R u124 Z1438 124),(R u124 Z1438 124)⟩,⟨Z2206,Z6558,Z2206,Z2206⟩⟩,⟨⟨(R Z250 u14 14),Z3465,Z7428,(R Z250 u14 14)⟩,⟨(R u4 Z990 4),(R (R (R Z4582 u62 62) u106 106) u126 126),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u87 Z1597 87),(R Z5774 u106 106),(R u87 Z1597 87),(R u87 Z1597 87)⟩,⟨(R (R u112 Z2504 112) u128 128),Z6820,(R (R u112 Z2504 112) u128 128),(R (R u112 Z2504 112) u128 128)⟩⟩,⟨⟨Z456,Z3639,Z7599,Z456⟩,⟨(R u87 Z1169 87),(R (R Z4977 u62 62) u126 126),(R u87 Z1169 87),(R u87 Z1169 87)⟩,⟨Z1773,Z6078,Z1773,Z1773⟩,⟨(R u53 Z2728 53),Z6957,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u78 Z692 78),Z3809,Z7794,(R u78 Z692 78)⟩,⟨Z1326,Z5346,Z1326,Z1326⟩,⟨Z1995,Z6334,Z1995,Z1995⟩,⟨Z2895,Z7133,Z2895,Z2895⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3263,Z7304,(R u68 (R u65 Z64 65) 68)⟩,⟨Z859,(R (R Z4414 u62 62) u126 126),Z859,Z859⟩,⟨Z1496,(R Z5624 u107 107),Z1496,Z1496⟩,⟨Z2328,Z6638,Z2328,Z2328⟩⟩,⟨⟨(R Z304 u23 23),Z3500,Z7450,(R Z304 u23 23)⟩,⟨(R u117 Z1058 117),Z4626,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1618,(R (R (R Z5816 u62 62) u107 107) u126 126),Z1618,Z1618⟩,⟨Z2583,Z6861,Z2583,Z2583⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),Z3686,Z7649,(R (R Z541 u76 76) u107 107)⟩,⟨Z1208,(R (R Z5010 u62 62) u126 126),Z1208,Z1208⟩,⟨(R u4 Z1834 4),Z6154,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 Z2747 117),Z6999,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨Z708,Z3868,Z7849,Z708⟩,⟨Z1348,(R (R Z5413 u62 62) u126 126),Z1348,Z1348⟩,⟨Z2022,Z6394,Z2022,Z2022⟩,⟨(R u57 Z2922 57),Z7185,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3355,Z7364,(R u4 Z149 4)⟩,⟨Z903,(R Z4478 u107 107),Z903,Z903⟩,⟨(R u78 Z1538 78),(R (R Z5663 u106 106) u107 107),(R u78 Z1538 78),(R u78 Z1538 78)⟩,⟨(R u112 (R u78 Z2389 78) 112),Z6725,(R u112 (R u78 Z2389 78) 112),(R u112 (R u78 Z2389 78) 112)⟩⟩,⟨⟨(R u4 Z346 4),Z3564,Z7472,(R u4 Z346 4)⟩,⟨Z1101,Z4692,Z1101,Z1101⟩,⟨Z1649,(R (R Z5871 u62 62) u126 126),Z1649,Z1649⟩,⟨Z2635,Z6905,Z2635,Z2635⟩⟩,⟨⟨(R Z622 u14 14),Z3733,Z7693,(R Z622 u14 14)⟩,⟨Z1228,Z5046,Z1228,Z1228⟩,⟨Z1919,Z6218,Z1919,Z1919⟩,⟨(R u117 Z2785 117),Z7042,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨Z724,Z4080,Z724,Z724⟩,⟨Z1378,Z5494,Z1378,Z1378⟩,⟨(R Z2055 u48 48),Z6458,(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨(R u121 Z2942 121),Z7216,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R u124 (R u121 Z3029 121) 124),Z7254,(R u1 Z11 1)⟩,⟨Z752,(R (R Z4183 u62 62) u126 126),Z752,Z752⟩,⟨(R Z1418 u60 60),(R (R (R Z5549 u62 62) u106 106) u126 126),(R Z1418 u60 60),(R Z1418 u60 60)⟩,⟨Z2141,Z6533,Z2141,Z2141⟩⟩,⟨⟨(R u1 Z192 1),Z3420,Z7408,(R u1 Z192 1)⟩,⟨(R u87 Z961 87),(R (R Z4545 u62 62) u126 126),(R u87 Z961 87),(R u87 Z961 87)⟩,⟨(R u87 Z1584 87),Z5728,(R u87 Z1584 87),(R u87 Z1584 87)⟩,⟨Z2442,Z6781,Z2442,Z2442⟩⟩,⟨⟨(R u65 Z415 65),Z3596,Z7540,(R u65 Z415 65)⟩,⟨Z1125,Z4937,Z1125,Z1125⟩,⟨Z1734,Z6034,Z1734,Z1734⟩,⟨(R u124 Z2694 124),Z6934,(R u124 Z2694 124),(R u124 Z2694 124)⟩⟩,⟨⟨(R u78 Z680 78),Z3789,Z7755,(R u78 Z680 78)⟩,⟨Z1302,(R Z5164 u107 107),Z1302,Z1302⟩,⟨Z1969,Z6294,Z1969,Z1969⟩,⟨(R u117 (R u87 Z2848 87) 117),Z7091,(R u117 (R u87 Z2848 87) 117),(R u117 (R u87 Z2848 87) 117)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u121 (R u117 Z3148 117) 121),Z7281,(R u65 Z30 65)⟩,⟨(R u78 Z787 78),Z4324,(R u78 Z787 78),(R u78 Z787 78)⟩,⟨Z1452,Z5597,Z1452,Z1452⟩,⟨(R Z2214 u44 44),Z6570,(R Z2214 u44 44),(R Z2214 u44 44)⟩⟩,⟨⟨(R u78 Z262 78),Z3471,Z7434,(R u78 Z262 78)⟩,⟨(R u68 Z1006 68),(R Z4592 u107 107),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1606,(R (R (R Z5788 u62 62) u106 106) u126 126),Z1606,Z1606⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6826,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩⟩,⟨⟨(R u78 Z472 78),Z3645,Z7627,(R u78 Z472 78)⟩,⟨(R u87 Z1176 87),(R Z4982 u107 107),(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨Z1788,Z6094,Z1788,Z1788⟩,⟨(R u53 Z2734 53),Z6973,(R u53 Z2734 53),(R u53 Z2734 53)⟩⟩,⟨⟨(R u78 Z696 78),Z3828,Z7804,(R u78 Z696 78)⟩,⟨Z1330,Z5362,Z1330,Z1330⟩,⟨Z2005,Z6342,Z2005,Z2005⟩,⟨Z2904,Z7159,Z2904,Z2904⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3317,Z7335,(R u4 (R u1 Z90 1) 4)⟩,⟨Z877,(R Z4430 u106 106),Z877,Z877⟩,⟨Z1500,Z5638,Z1500,Z1500⟩,⟨Z2342,Z6658,Z2342,Z2342⟩⟩,⟨⟨Z316,Z3506,Z7455,Z316⟩,⟨(R u117 (R u87 Z1065 87) 117),(R (R Z4641 u62 62) u126 126),(R u117 (R u87 Z1065 87) 117),(R u117 (R u87 Z1065 87) 117)⟩,⟨(R u64 Z1622 64),(R (R Z5833 u62 62) u126 126),(R u64 Z1622 64),(R u64 Z1622 64)⟩,⟨Z2601,Z6872,Z2601,Z2601⟩⟩,⟨⟨(R u4 Z548 4),Z3696,Z7661,(R u4 Z548 4)⟩,⟨(R u87 Z1212 87),(R (R (R Z5019 u62 62) u106 106) u126 126),(R u87 Z1212 87),(R u87 Z1212 87)⟩,⟨(R u53 Z1879 53),Z6174,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 Z2751 117),Z7010,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨Z712,Z3882,Z712,Z712⟩,⟨Z1355,Z5430,Z1355,Z1355⟩,⟨Z2026,Z6410,Z2026,Z2026⟩,⟨(R u121 Z2930 121),Z7192,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3373,Z7373,(R u4 Z154 4)⟩,⟨Z913,Z4496,Z913,Z913⟩,⟨Z1553,(R Z5675 u107 107),Z1553,Z1553⟩,⟨Z2414,Z6734,Z2414,Z2414⟩⟩,⟨⟨(R u4 Z353 4),Z3572,Z7483,(R u4 Z353 4)⟩,⟨Z1105,Z4706,Z1105,Z1105⟩,⟨(R Z1657 u128 128),Z5962,(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨Z2661,Z6909,Z2661,Z2661⟩⟩,⟨⟨(R u78 Z628 78),Z3739,Z7701,(R u78 Z628 78)⟩,⟨(R u57 Z1242 57),(R (R Z5056 u62 62) u126 126),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z1937,Z6234,Z1937,Z1937⟩,⟨Z2806,Z7053,Z2806,Z2806⟩⟩,⟨⟨Z731,(R (R Z4113 u62 62) u126 126),Z731,Z731⟩,⟨Z1386,Z5505,Z1386,Z1386⟩,⟨Z2060,Z6472,Z2060,Z2060⟩,⟨Z2946,Z7227,Z2946,Z2946⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u124 (R u108 Z3086 108) 124),Z7262,(R u1 Z15 1)⟩,⟨Z756,Z4266,Z756,Z756⟩,⟨Z1422,Z5562,Z1422,Z1422⟩,⟨Z2154,Z6541,Z2154,Z2154⟩⟩,⟨⟨(R u65 Z208 65),Z3427,Z7415,(R u65 Z208 65)⟩,⟨(R u4 Z976 4),Z4552,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u87 Z1588 87),(R (R Z5741 u62 62) u126 126),(R u87 Z1588 87),(R u87 Z1588 87)⟩,⟨(R u112 Z2484 112),Z6787,(R u112 Z2484 112),(R u112 Z2484 112)⟩⟩,⟨⟨(R u65 Z424 65),Z3614,Z7555,(R u65 Z424 65)⟩,⟨(R u87 Z1157 87),Z4953,(R u87 Z1157 87),(R u87 Z1157 87)⟩,⟨Z1744,Z6046,Z1744,Z1744⟩,⟨(R u124 Z2703 124),Z6938,(R u124 Z2703 124),(R u124 Z2703 124)⟩⟩,⟨⟨(R u78 Z684 78),Z3795,Z7772,(R u78 Z684 78)⟩,⟨Z1312,(R (R Z5185 u62 62) u126 126),Z1312,Z1312⟩,⟨Z1974,Z6306,Z1974,Z1974⟩,⟨(R u64 Z2873 64),Z7114,(R u64 Z2873 64),(R u64 Z2873 64)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u64 Z3221 64),Z7295,(R u65 Z34 65)⟩,⟨(R u112 (R u78 Z800 78) 112),(R (R Z4361 u62 62) u126 126),(R u112 (R u78 Z800 78) 112),(R u112 (R u78 Z800 78) 112)⟩,⟨Z1470,(R (R Z5606 u62 62) u126 126),Z1470,Z1470⟩,⟨Z2304,Z6592,Z2304,Z2304⟩⟩,⟨⟨Z270,Z3481,Z7438,Z270⟩,⟨(R u68 Z1013 68),(R Z4604 u107 107),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u64 Z1610 64),(R Z5795 u107 107),(R u64 Z1610 64),(R u64 Z1610 64)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6835,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨Z503,Z3671,Z7635,Z503⟩,⟨(R u87 Z1180 87),Z4990,(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨(R (R Z1813 u100 100) u107 107),Z6118,(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,⟨(R u117 Z2738 117),Z6980,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u78 Z700 78),Z3835,Z7813,(R u78 Z700 78)⟩,⟨Z1337,(R (R (R Z5380 u62 62) u106 106) u126 126),Z1337,Z1337⟩,⟨Z2011,Z6361,Z2011,Z2011⟩,⟨(R Z2909 u128 128),Z7176,(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3325,Z7341,(R u68 (R u65 Z116 65) 68)⟩,⟨Z888,(R (R Z4462 u62 62) u126 126),Z888,Z888⟩,⟨Z1511,(R (R Z5645 u62 62) u126 126),Z1511,Z1511⟩,⟨Z2347,Z6689,Z2347,Z2347⟩⟩,⟨⟨(R u87 Z327 87),Z3533,Z7461,(R u87 Z327 87)⟩,⟨Z1082,Z4648,Z1082,Z1082⟩,⟨(R u64 Z1626 64),(R (R Z5855 u62 62) u126 126),(R u64 Z1626 64),(R u64 Z1626 64)⟩,⟨Z2609,Z6886,Z2609,Z2609⟩⟩,⟨⟨(R u4 Z560 4),Z3712,Z7675,(R u4 Z560 4)⟩,⟨(R u87 Z1217 87),(R (R (R Z5027 u62 62) u107 107) u126 126),(R u87 Z1217 87),(R u87 Z1217 87)⟩,⟨(R u117 Z1903 117),Z6190,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2756 53),Z7019,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨Z716,Z3886,Z716,Z716⟩,⟨Z1364,(R (R Z5452 u62 62) u126 126),Z1364,Z1364⟩,⟨Z2030,Z6422,Z2030,Z2030⟩,⟨(R u121 Z2934 121),Z7196,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3380,Z7385,(R u4 Z158 4)⟩,⟨Z917,(R (R Z4508 u62 62) u126 126),Z917,Z917⟩,⟨Z1559,(R (R Z5696 u62 62) u126 126),Z1559,Z1559⟩,⟨Z2418,Z6749,Z2418,Z2418⟩⟩,⟨⟨(R u68 Z367 68),Z3578,Z7508,(R u68 Z367 68)⟩,⟨Z1113,Z4718,Z1113,Z1113⟩,⟨Z1680,Z5978,Z1680,Z1680⟩,⟨Z2667,Z6914,Z2667,Z2667⟩⟩,⟨⟨(R u78 Z633 78),Z3756,Z7719,(R u78 Z633 78)⟩,⟨(R u121 Z1268 121),(R (R Z5086 u62 62) u126 126),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z1944,Z6246,Z1944,Z1944⟩,⟨(R u53 Z2817 53),Z7070,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨Z737,Z4120,Z737,Z737⟩,⟨Z1390,Z5513,Z1390,Z1390⟩,⟨(R u112 Z2070 112),Z6493,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R u124 (R u121 Z2974 121) 124),Z7234,(R u124 (R u121 Z2974 121) 124),(R u124 (R u121 Z2974 121) 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u124 (R u108 Z3094 108) 124),Z7268,(R u65 Z22 65)⟩,⟨Z766,(R Z4278 u107 107),Z766,Z766⟩,⟨(R u124 Z1429 124),(R (R Z5575 u62 62) u126 126),(R u124 Z1429 124),(R u124 Z1429 124)⟩,⟨(R Z2160 u44 44),Z6546,(R Z2160 u44 44),(R Z2160 u44 44)⟩⟩,⟨⟨(R u65 Z219 65),Z3445,Z7423,(R u65 Z219 65)⟩,⟨(R u4 Z984 4),(R Z4568 u106 106),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u87 Z1593 87),(R (R Z5753 u106 106) u107 107),(R u87 Z1593 87),(R u87 Z1593 87)⟩,⟨(R u112 (R u108 Z2491 108) 112),Z6796,(R u112 (R u108 Z2491 108) 112),(R u112 (R u108 Z2491 108) 112)⟩⟩,⟨⟨(R u65 Z431 65),Z3632,Z7572,(R u65 Z431 65)⟩,⟨(R u87 Z1163 87),Z4965,(R u87 Z1163 87),(R u87 Z1163 87)⟩,⟨(R Z1763 u106 106),Z6061,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u53 Z2724 53),Z6943,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u78 Z688 78),Z3803,Z7779,(R u78 Z688 78)⟩,⟨Z1317,(R Z5330 u106 106),Z1317,Z1317⟩,⟨Z1982,Z6314,Z1982,Z1982⟩,⟨Z2878,Z7124,Z2878,Z2878⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z3258 u128 128),Z7299,(R u4 (R u1 Z38 1) 4)⟩,⟨(R u65 Z840 65),(R Z4382 u106 106),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1476,(R Z5616 u106 106),Z1476,Z1476⟩,⟨Z2319,Z6614,Z2319,Z2319⟩⟩,⟨⟨Z290,Z3493,Z7444,Z290⟩,⟨Z1023,(R (R (R Z4614 u62 62) u107 107) u126 126),Z1023,Z1023⟩,⟨Z1614,(R Z5807 u107 107),Z1614,Z1614⟩,⟨Z2576,Z6852,Z2576,Z2576⟩⟩,⟨⟨Z515,Z3680,Z7641,Z515⟩,⟨(R Z1203 u23 23),(R Z5002 u106 106),(R Z1203 u23 23),(R Z1203 u23 23)⟩,⟨(R u4 Z1822 4),Z6130,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u117 Z2742 117),Z6992,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u78 Z704 78),Z3841,Z7828,(R u78 Z704 78)⟩,⟨Z1341,Z5404,Z1341,Z1341⟩,⟨Z2016,Z6374,Z2016,Z2016⟩,⟨(R u57 Z2916 57),Z7180,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3341,Z7356,(R u4 Z144 4)⟩,⟨Z895,Z4468,Z895,Z895⟩,⟨(R u78 Z1529 78),(R Z5653 u106 106),(R u78 Z1529 78),(R u78 Z1529 78)⟩,⟨(R (R (R Z2372 u14 14) u48 48) u62 62),Z6714,(R (R (R Z2372 u14 14) u48 48) u62 62),(R (R (R Z2372 u14 14) u48 48) u62 62)⟩⟩,⟨⟨(R u4 Z339 4),Z3548,Z7466,(R u4 Z339 4)⟩,⟨Z1093,(R (R Z4685 u62 62) u126 126),Z1093,Z1093⟩,⟨Z1637,(R (R Z5862 u62 62) u126 126),Z1637,Z1637⟩,⟨Z2621,Z6895,Z2621,Z2621⟩⟩,⟨⟨Z618,Z3719,Z7685,Z618⟩,⟨Z1222,(R (R Z5034 u62 62) u126 126),Z1222,Z1222⟩,⟨(R u117 Z1911 117),Z6198,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u53 Z2763 53),Z7034,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨Z720,Z3892,Z720,Z720⟩,⟨Z1372,(R Z5473 u107 107),Z1372,Z1372⟩,⟨Z2040,Z6442,Z2040,Z2040⟩,⟨(R u121 Z2938 121),Z7202,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3386,Z7395,(R u68 Z164 68)⟩,⟨(R Z942 u23 23),(R Z4518 u107 107),(R Z942 u23 23),(R Z942 u23 23)⟩,⟨Z1566,Z5704,Z1566,Z1566⟩,⟨(R Z2423 u48 48),Z6760,(R Z2423 u48 48),(R Z2423 u48 48)⟩⟩,⟨⟨(R u68 Z377 68),Z3585,Z7522,(R u68 Z377 68)⟩,⟨Z1117,(R (R Z4730 u62 62) u126 126),Z1117,Z1117⟩,⟨(R u65 Z1698 65),Z5994,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2673,Z6921,Z2673,Z2673⟩⟩,⟨⟨Z638,Z3776,Z7733,Z638⟩,⟨(R u121 Z1276 121),Z5115,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z1949,Z6260,Z1949,Z1949⟩,⟨(R u117 Z2834 117),Z7075,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨Z744,Z4142,Z744,Z744⟩,⟨Z1394,(R (R Z5530 u62 62) u126 126),Z1394,Z1394⟩,⟨(R Z2079 u100 100),Z6506,(R Z2079 u100 100),(R Z2079 u100 100)⟩,⟨(R u57 Z3010 57),Z7239,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R u57 Z3015 57),Z7248,(R u1 Z8 1)⟩,⟨Z749,Z4175,Z749,Z749⟩,⟨Z1406,(R Z5543 u106 106),Z1406,Z1406⟩,⟨(R u121 Z2126 121),Z6522,(R u121 Z2126 121),(R u121 Z2126 121)⟩⟩,⟨⟨(R u1 Z176 1),Z3415,Z7403,(R u1 Z176 1)⟩,⟨Z952,Z4534,Z952,Z952⟩,⟨(R u87 Z1581 87),(R Z5721 u107 107),(R u87 Z1581 87),(R u87 Z1581 87)⟩,⟨(R u112 Z2436 112),Z6775,(R u112 Z2436 112),(R u112 Z2436 112)⟩⟩,⟨⟨(R u1 Z389 1),Z3593,Z7535,(R u1 Z389 1)⟩,⟨Z1122,Z4913,Z1122,Z1122⟩,⟨Z1720,Z6018,Z1720,Z1720⟩,⟨(R Z2691 u60 60),Z6928,(R Z2691 u60 60),(R Z2691 u60 60)⟩⟩,⟨⟨Z645,Z3784,Z7745,Z645⟩,⟨Z1288,(R (R (R Z5155 u62 62) u106 106) u126 126),Z1288,Z1288⟩,⟨Z1965,Z6282,Z1965,Z1965⟩,⟨(R u117 (R u87 Z2845 87) 117),Z7085,(R u117 (R u87 Z2845 87) 117),(R u117 (R u87 Z2845 87) 117)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u57 (R u53 Z3122 53) 57),Z7276,(R u65 Z27 65)⟩,⟨(R Z783 u48 48),(R (R Z4308 u62 62) u126 126),(R Z783 u48 48),(R Z783 u48 48)⟩,⟨(R Z1441 u76 76),Z5593,(R Z1441 u76 76),(R Z1441 u76 76)⟩,⟨Z2207,Z6561,Z2207,Z2207⟩⟩,⟨⟨Z251,Z3467,Z7430,Z251⟩,⟨(R u68 Z999 68),(R (R (R Z4584 u62 62) u106 106) u126 126),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1598,(R (R (R Z5777 u62 62) u106 106) u126 126),Z1598,Z1598⟩,⟨Z2507,Z6821,Z2507,Z2507⟩⟩,⟨⟨(R Z461 u14 14),Z3641,Z7602,(R Z461 u14 14)⟩,⟨(R u87 Z1172 87),Z4978,(R u87 Z1172 87),(R u87 Z1172 87)⟩,⟨Z1776,Z6086,Z1776,Z1776⟩,⟨(R u53 Z2729 53),Z6964,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u78 Z693 78),Z3823,Z7797,(R u78 Z693 78)⟩,⟨Z1327,(R (R Z5350 u62 62) u126 126),Z1327,Z1327⟩,⟨Z1998,Z6336,Z1998,Z1998⟩,⟨Z2897,Z7134,Z2897,Z2897⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R u64 Z3273 64),Z7305,(R u68 (R u65 Z65 65) 68)⟩,⟨Z864,(R (R Z4416 u62 62) u126 126),Z864,Z864⟩,⟨Z1497,Z5626,Z1497,Z1497⟩,⟨Z2334,Z6642,Z2334,Z2334⟩⟩,⟨⟨(R Z306 u23 23),Z3501,Z7451,(R Z306 u23 23)⟩,⟨(R u117 Z1059 117),Z4630,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u64 Z1619 64),Z5823,(R u64 Z1619 64),(R u64 Z1619 64)⟩,⟨Z2585,Z6865,Z2585,Z2585⟩⟩,⟨⟨(R (R Z543 u76 76) u107 107),Z3690,Z7650,(R (R Z543 u76 76) u107 107)⟩,⟨(R u87 Z1209 87),Z5011,(R u87 Z1209 87),(R u87 Z1209 87)⟩,⟨(R u4 Z1837 4),Z6158,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u117 Z2748 117),Z7003,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨Z709,Z3875,Z709,Z709⟩,⟨Z1349,(R (R Z5417 u62 62) u126 126),Z1349,Z1349⟩,⟨Z2023,Z6402,Z2023,Z2023⟩,⟨(R u57 Z2927 57),Z7186,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3357,Z7366,(R u4 Z150 4)⟩,⟨Z905,(R Z4480 u107 107),Z905,Z905⟩,⟨(R u78 Z1540 78),(R Z5664 u106 106),(R u78 Z1540 78),(R u78 Z1540 78)⟩,⟨Z2401,Z6727,Z2401,Z2401⟩⟩,⟨⟨(R u4 Z347 4),Z3566,Z7475,(R u4 Z347 4)⟩,⟨Z1102,(R (R Z4701 u62 62) u126 126),Z1102,Z1102⟩,⟨Z1653,Z5914,Z1653,Z1653⟩,⟨Z2639,Z6906,Z2639,Z2639⟩⟩,⟨⟨(R Z623 u14 14),Z3735,Z7694,(R Z623 u14 14)⟩,⟨Z1234,(R (R Z5049 u62 62) u126 126),Z1234,Z1234⟩,⟨Z1924,Z6222,Z1924,Z1924⟩,⟨(R u117 Z2786 117),Z7044,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨Z725,(R Z4088 u107 107),Z725,Z725⟩,⟨Z1381,(R (R Z5497 u62 62) u126 126),Z1381,Z1381⟩,⟨(R Z2056 u48 48),Z6462,(R Z2056 u48 48),(R Z2056 u48 48)⟩,⟨(R u121 Z2943 121),Z7220,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u121 Z3036 121),Z7257,(R u1 Z12 1)⟩,⟨Z753,(R (R Z4184 u62 62) u126 126),Z753,Z753⟩,⟨(R Z1419 u60 60),(R Z5551 u107 107),(R Z1419 u60 60),(R Z1419 u60 60)⟩,⟨Z2143,Z6534,Z2143,Z2143⟩⟩,⟨⟨(R u65 Z202 65),Z3422,Z7409,(R u65 Z202 65)⟩,⟨Z967,(R (R Z4546 u62 62) u126 126),Z967,Z967⟩,⟨Z1585,(R (R Z5730 u62 62) u126 126),Z1585,Z1585⟩,⟨Z2447,Z6782,Z2447,Z2447⟩⟩,⟨⟨(R u65 Z418 65),Z3599,Z7542,(R u65 Z418 65)⟩,⟨Z1126,(R (R Z4950 u62 62) u126 126),Z1126,Z1126⟩,⟨Z1735,Z6038,Z1735,Z1735⟩,⟨(R u124 Z2697 124),Z6935,(R u124 Z2697 124),(R u124 Z2697 124)⟩⟩,⟨⟨(R u78 Z681 78),Z3791,Z7757,(R u78 Z681 78)⟩,⟨Z1305,(R (R Z5170 u62 62) u126 126),Z1305,Z1305⟩,⟨Z1971,Z6298,Z1971,Z1971⟩,⟨Z2859,Z7107,Z2859,Z2859⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u121 (R u117 Z3149 117) 121),Z7287,(R u65 Z31 65)⟩,⟨(R u112 (R u78 Z788 78) 112),Z4352,(R u112 (R u78 Z788 78) 112),(R u112 (R u78 Z788 78) 112)⟩,⟨Z1461,(R Z5599 u107 107),Z1461,Z1461⟩,⟨Z2215,Z6578,Z2215,Z2215⟩⟩,⟨⟨(R u78 Z263 78),Z3472,Z7435,(R u78 Z263 78)⟩,⟨(R u68 Z1008 68),(R Z4598 u107 107),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1607,(R Z5791 u107 107),Z1607,Z1607⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6827,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩⟩,⟨⟨(R (R Z490 u76 76) u106 106),Z3647,Z7628,(R (R Z490 u76 76) u106 106)⟩,⟨(R u87 Z1177 87),Z4983,(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z1789,Z6102,Z1789,Z1789⟩,⟨(R u53 Z2735 53),Z6976,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u78 Z697 78),Z3829,Z7805,(R u78 Z697 78)⟩,⟨Z1331,(R (R Z5371 u62 62) u126 126),Z1331,Z1331⟩,⟨Z2007,Z6350,Z2007,Z2007⟩,⟨(R Z2906 u128 128),Z7161,(R Z2906 u128 128),(R Z2906 u128 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3319,Z7337,(R u4 (R u1 Z91 1) 4)⟩,⟨Z882,(R Z4432 u106 106),Z882,Z882⟩,⟨Z1501,Z5639,Z1501,Z1501⟩,⟨Z2344,Z6662,Z2344,Z2344⟩⟩,⟨⟨(R u87 Z317 87),Z3527,Z7457,(R u87 Z317 87)⟩,⟨(R u117 Z1067 117),(R (R Z4642 u62 62) u126 126),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1623,Z5834,Z1623,Z1623⟩,⟨Z2602,Z6878,Z2602,Z2602⟩⟩,⟨⟨(R u4 Z551 4),Z3707,Z7663,(R u4 Z551 4)⟩,⟨(R u87 Z1213 87),(R Z5021 u107 107),(R u87 Z1213 87),(R u87 Z1213 87)⟩,⟨(R u53 Z1885 53),Z6178,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u117 Z2752 117),Z7012,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨Z713,Z3883,Z713,Z713⟩,⟨Z1358,Z5431,Z1358,Z1358⟩,⟨Z2027,Z6412,Z2027,Z2027⟩,⟨(R u121 Z2931 121),Z7193,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3375,Z7377,(R u4 Z155 4)⟩,⟨Z914,Z4500,Z914,Z914⟩,⟨Z1554,(R Z5676 u107 107),Z1554,Z1554⟩,⟨Z2415,Z6738,Z2415,Z2415⟩⟩,⟨⟨(R u68 Z361 68),Z3574,Z7484,(R u68 Z361 68)⟩,⟨Z1107,(R (R Z4713 u62 62) u126 126),Z1107,Z1107⟩,⟨(R Z1658 u128 128),Z5966,(R Z1658 u128 128),(R Z1658 u128 128)⟩,⟨Z2663,Z6910,Z2663,Z2663⟩⟩,⟨⟨(R u78 Z629 78),Z3741,Z7702,(R u78 Z629 78)⟩,⟨(R u57 Z1248 57),Z5076,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z1938,Z6236,Z1938,Z1938⟩,⟨(R u53 Z2807 53),Z7056,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨Z732,(R (R Z4114 u62 62) u126 126),Z732,Z732⟩,⟨Z1387,(R (R Z5508 u62 62) u126 126),Z1387,Z1387⟩,⟨(R u112 Z2064 112),Z6478,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R u57 Z2954 57),Z7228,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u124 (R u108 Z3088 108) 124),Z7263,(R u1 Z18 1)⟩,⟨Z757,Z4270,Z757,Z757⟩,⟨(R u124 Z1424 124),(R (R Z5564 u62 62) u126 126),(R u124 Z1424 124),(R u124 Z1424 124)⟩,⟨Z2156,Z6542,Z2156,Z2156⟩⟩,⟨⟨(R u65 Z212 65),Z3428,Z7417,(R u65 Z212 65)⟩,⟨(R u4 Z978 4),(R (R Z4554 u106 106) u107 107),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u87 Z1590 87),(R (R Z5745 u62 62) u126 126),(R u87 Z1590 87),(R u87 Z1590 87)⟩,⟨(R u112 (R u108 Z2485 108) 112),Z6789,(R u112 (R u108 Z2485 108) 112),(R u112 (R u108 Z2485 108) 112)⟩⟩,⟨⟨(R u65 Z427 65),Z3620,Z7561,(R u65 Z427 65)⟩,⟨(R u87 Z1158 87),Z4960,(R u87 Z1158 87),(R u87 Z1158 87)⟩,⟨(R (R Z1760 u100 100) u106 106),Z6050,(R (R Z1760 u100 100) u106 106),(R (R Z1760 u100 100) u106 106)⟩,⟨(R u124 Z2707 124),Z6939,(R u124 Z2707 124),(R u124 Z2707 124)⟩⟩,⟨⟨(R u78 Z685 78),Z3799,Z7773,(R u78 Z685 78)⟩,⟨Z1313,(R (R Z5188 u62 62) u126 126),Z1313,Z1313⟩,⟨Z1975,Z6308,Z1975,Z1975⟩,⟨(R u64 Z2874 64),Z7116,(R u64 Z2874 64),(R u64 Z2874 64)⟩⟩⟩,⟨⟨⟨Z35,Z3237,Z7296,Z35⟩,⟨(R u112 Z804 112),(R (R Z4362 u62 62) u126 126),(R u112 Z804 112),(R u112 Z804 112)⟩,⟨Z1471,Z5607,Z1471,Z1471⟩,⟨Z2313,Z6594,Z2313,Z2313⟩⟩,⟨⟨(R u78 Z274 78),Z3488,Z7440,(R u78 Z274 78)⟩,⟨(R u68 Z1015 68),(R Z4606 u107 107),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1611,(R Z5802 u107 107),Z1611,Z1611⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6839,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨Z506,Z3674,Z7637,Z506⟩,⟨(R u87 Z1181 87),Z4991,(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨(R Z1814 u100 100),Z6122,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u117 Z2739 117),Z6982,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u78 Z701 78),Z3837,Z7819,(R u78 Z701 78)⟩,⟨Z1338,(R Z5381 u106 106),Z1338,Z1338⟩,⟨Z2012,Z6362,Z2012,Z2012⟩,⟨(R Z2910 u128 128),Z7177,(R Z2910 u128 128),(R Z2910 u128 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3327,Z7349,(R u68 (R u65 Z117 65) 68)⟩,⟨Z891,(R (R Z4463 u62 62) u126 126),Z891,Z891⟩,⟨(R (R Z1524 u14 14) u62 62),Z5646,(R (R Z1524 u14 14) u62 62),(R (R Z1524 u14 14) u62 62)⟩,⟨Z2348,Z6690,Z2348,Z2348⟩⟩,⟨⟨Z329,Z3545,Z7462,Z329⟩,⟨Z1087,Z4674,Z1087,Z1087⟩,⟨Z1627,Z5856,Z1627,Z1627⟩,⟨Z2610,Z6889,Z2610,Z2610⟩⟩,⟨⟨(R u4 Z563 4),Z3713,Z7676,(R u4 Z563 4)⟩,⟨(R u87 Z1218 87),(R Z5028 u107 107),(R u87 Z1218 87),(R u87 Z1218 87)⟩,⟨(R u117 Z1905 117),Z6193,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u53 Z2757 53),Z7023,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨Z717,Z3887,Z717,Z717⟩,⟨Z1366,(R (R Z5462 u62 62) u126 126),Z1366,Z1366⟩,⟨Z2033,Z6426,Z2033,Z2033⟩,⟨(R u121 Z2935 121),Z7198,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3382,Z7386,(R u68 Z159 68)⟩,⟨(R Z938 u23 23),Z4510,(R Z938 u23 23),(R Z938 u23 23)⟩,⟨Z1560,Z5698,Z1560,Z1560⟩,⟨Z2419,Z6752,Z2419,Z2419⟩⟩,⟨⟨(R u68 Z371 68),Z3579,Z7512,(R u68 Z371 68)⟩,⟨Z1114,Z4719,Z1114,Z1114⟩,⟨(R u65 Z1689 65),Z5982,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2669,Z6915,Z2669,Z2669⟩⟩,⟨⟨(R u78 Z634 78),Z3757,Z7721,(R u78 Z634 78)⟩,⟨(R u121 Z1270 121),(R (R Z5100 u62 62) u126 126),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z1945,Z6250,Z1945,Z1945⟩,⟨(R u53 Z2818 53),Z7071,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨Z738,Z4126,Z738,Z738⟩,⟨Z1391,Z5515,Z1391,Z1391⟩,⟨(R u112 Z2071 112),Z6494,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R u124 (R u121 Z2976 121) 124),Z7235,(R u124 (R u121 Z2976 121) 124),(R u124 (R u121 Z2976 121) 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u124 (R u108 Z3098 108) 124),Z7269,(R u65 Z23 65)⟩,⟨(R Z779 u14 14),(R Z4280 u107 107),(R Z779 u14 14),(R Z779 u14 14)⟩,⟨Z1431,(R (R Z5579 u62 62) u126 126),Z1431,Z1431⟩,⟨Z2161,Z6553,Z2161,Z2161⟩⟩,⟨⟨Z225,Z3446,Z7424,Z225⟩,⟨(R u4 Z986 4),(R Z4574 u106 106),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u87 Z1594 87),(R (R (R (R Z5759 u62 62) u106 106) u107 107) u126 126),(R u87 Z1594 87),(R u87 Z1594 87)⟩,⟨(R u112 (R u108 Z2493 108) 112),Z6797,(R u112 (R u108 Z2493 108) 112),(R u112 (R u108 Z2493 108) 112)⟩⟩,⟨⟨Z436,Z3633,Z7576,Z436⟩,⟨(R u87 Z1164 87),Z4966,(R u87 Z1164 87),(R u87 Z1164 87)⟩,⟨(R (R Z1764 u100 100) u106 106),Z6062,(R (R Z1764 u100 100) u106 106),(R (R Z1764 u100 100) u106 106)⟩,⟨(R u53 Z2725 53),Z6944,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u78 Z689 78),Z3805,Z7783,(R u78 Z689 78)⟩,⟨Z1320,(R (R Z5338 u62 62) u126 126),Z1320,Z1320⟩,⟨Z1984,Z6318,Z1984,Z1984⟩,⟨(R u64 Z2879 64),Z7125,(R u64 Z2879 64),(R u64 Z2879 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z3259 u128 128),Z7300,(R u4 (R u1 Z39 1) 4)⟩,⟨(R u65 Z843 65),(R Z4386 u107 107),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1485,(R Z5617 u107 107),Z1485,Z1485⟩,⟨Z2320,Z6618,Z2320,Z2320⟩⟩,⟨⟨Z296,Z3495,Z7445,Z296⟩,⟨(R u53 Z1032 53),(R (R (R Z4616 u62 62) u107 107) u126 126),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u64 Z1615 64),(R (R (R Z5809 u62 62) u107 107) u126 126),(R u64 Z1615 64),(R u64 Z1615 64)⟩,⟨Z2580,Z6853,Z2580,Z2580⟩⟩,⟨⟨Z517,Z3682,Z7643,Z517⟩,⟨(R Z1205 u23 23),(R Z5003 u107 107),(R Z1205 u23 23),(R Z1205 u23 23)⟩,⟨(R u4 Z1825 4),Z6138,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u117 Z2743 117),Z6995,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨Z705,Z3854,Z7837,Z705⟩,⟨Z1344,(R (R Z5406 u62 62) u126 126),Z1344,Z1344⟩,⟨Z2018,Z6378,Z2018,Z2018⟩,⟨(R u57 Z2917 57),Z7181,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3351,Z7358,(R u4 Z145 4)⟩,⟨Z897,Z4470,Z897,Z897⟩,⟨Z1531,Z5659,Z1531,Z1531⟩,⟨(R u112 Z2376 112),Z6715,(R u112 Z2376 112),(R u112 Z2376 112)⟩⟩,⟨⟨(R u4 Z340 4),Z3550,Z7468,(R u4 Z340 4)⟩,⟨Z1097,(R (R Z4686 u62 62) u126 126),Z1097,Z1097⟩,⟨Z1638,(R (R Z5864 u62 62) u126 126),Z1638,Z1638⟩,⟨Z2622,Z6898,Z2622,Z2622⟩⟩,⟨⟨Z619,Z3721,Z7688,Z619⟩,⟨Z1223,Z5035,Z1223,Z1223⟩,⟨(R u117 Z1913 117),Z6202,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u117 Z2780 117),Z7037,(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨Z721,Z3951,Z721,Z721⟩,⟨Z1373,(R Z5476 u107 107),Z1373,Z1373⟩,⟨Z2042,Z6450,Z2042,Z2042⟩,⟨(R u121 Z2939 121),Z7211,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3388,Z7399,(R u68 Z166 68)⟩,⟨(R u87 Z944 87),(R Z4520 u107 107),(R u87 Z944 87),(R u87 Z944 87)⟩,⟨Z1569,(R (R Z5707 u62 62) u126 126),Z1569,Z1569⟩,⟨(R u112 Z2429 112),Z6761,(R u112 Z2429 112),(R u112 Z2429 112)⟩⟩,⟨⟨(R u68 Z378 68),Z3586,Z7523,(R u68 Z378 68)⟩,⟨Z1118,(R (R Z4731 u62 62) u126 126),Z1118,Z1118⟩,⟨(R u65 Z1700 65),Z5998,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2678,Z6923,Z2678,Z2678⟩⟩,⟨⟨Z639,Z3778,Z7735,Z639⟩,⟨(R u121 Z1277 121),(R Z5117 u106 106),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z1951,Z6262,Z1951,Z1951⟩,⟨(R u117 Z2835 117),Z7076,(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨Z745,Z4146,Z745,Z745⟩,⟨Z1395,(R Z5532 u106 106),Z1395,Z1395⟩,⟨Z2083,Z6509,Z2083,Z2083⟩,⟨(R u57 Z3011 57),Z7242,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R u124 (R u121 Z3026 121) 124),Z7251,(R u1 Z9 1)⟩,⟨Z750,(R (R Z4181 u62 62) u126 126),Z750,Z750⟩,⟨Z1415,(R Z5545 u106 106),Z1415,Z1415⟩,⟨(R u121 Z2128 121),Z6524,(R u121 Z2128 121),(R u121 Z2128 121)⟩⟩,⟨⟨(R u1 Z180 1),Z3417,Z7405,(R u1 Z180 1)⟩,⟨(R u87 Z954 87),Z4538,(R u87 Z954 87),(R u87 Z954 87)⟩,⟨Z1582,(R (R (R Z5723 u62 62) u107 107) u126 126),Z1582,Z1582⟩,⟨(R u112 Z2437 112),Z6776,(R u112 Z2437 112),(R u112 Z2437 112)⟩⟩,⟨⟨(R u1 Z392 1),Z3594,Z7536,(R u1 Z392 1)⟩,⟨Z1123,(R (R Z4919 u62 62) u126 126),Z1123,Z1123⟩,⟨Z1723,Z6022,Z1723,Z1723⟩,⟨(R Z2692 u60 60),Z6929,(R Z2692 u60 60),(R Z2692 u60 60)⟩⟩,⟨⟨Z651,Z3786,Z7751,Z651⟩,⟨Z1299,(R Z5157 u107 107),Z1299,Z1299⟩,⟨Z1966,Z6284,Z1966,Z1966⟩,⟨(R u117 Z2846 117),Z7086,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u57 (R u53 Z3123 53) 57),Z7279,(R u65 Z28 65)⟩,⟨(R (R Z784 u14 14) u48 48),Z4310,(R (R Z784 u14 14) u48 48),(R (R Z784 u14 14) u48 48)⟩,⟨Z1447,Z5594,Z1447,Z1447⟩,⟨(R Z2210 u44 44),Z6562,(R Z2210 u44 44),(R Z2210 u44 44)⟩⟩,⟨⟨(R Z254 u14 14),Z3469,Z7431,(R Z254 u14 14)⟩,⟨(R u68 Z1002 68),(R Z4586 u106 106),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u87 Z1599 87),(R (R (R Z5781 u62 62) u106 106) u126 126),(R u87 Z1599 87),(R u87 Z1599 87)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6823,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩⟩,⟨⟨(R Z462 u14 14),Z3642,Z7608,(R Z462 u14 14)⟩,⟨(R u87 Z1174 87),Z4979,(R u87 Z1174 87),(R u87 Z1174 87)⟩,⟨Z1782,Z6090,Z1782,Z1782⟩,⟨(R u53 Z2731 53),Z6965,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u78 Z694 78),Z3826,Z7799,(R u78 Z694 78)⟩,⟨Z1328,Z5351,Z1328,Z1328⟩,⟨Z2001,Z6338,Z2001,Z2001⟩,⟨Z2898,Z7142,Z2898,Z2898⟩⟩⟩,⟨⟨⟨Z88,(R u64 (R (R (R Z3287 u48 48) u60 60) u62 62) 64),Z7308,Z88⟩,⟨Z869,Z4418,Z869,Z869⟩,⟨Z1498,(R (R Z5630 u62 62) u126 126),Z1498,Z1498⟩,⟨Z2336,Z6644,Z2336,Z2336⟩⟩,⟨⟨(R u87 Z310 87),Z3503,Z7453,(R u87 Z310 87)⟩,⟨(R u117 (R u87 Z1062 87) 117),Z4632,(R u117 (R u87 Z1062 87) 117),(R u117 (R u87 Z1062 87) 117)⟩,⟨Z1620,(R (R Z5826 u62 62) u126 126),Z1620,Z1620⟩,⟨Z2598,Z6870,Z2598,Z2598⟩⟩,⟨⟨(R (R Z544 u76 76) u107 107),Z3691,Z7656,(R (R Z544 u76 76) u107 107)⟩,⟨(R u87 Z1210 87),(R (R Z5012 u106 106) u107 107),(R u87 Z1210 87),(R u87 Z1210 87)⟩,⟨Z1871,Z6162,Z1871,Z1871⟩,⟨(R u117 Z2749 117),Z7005,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨Z710,Z3880,Z710,Z710⟩,⟨Z1351,Z5418,Z1351,Z1351⟩,⟨Z2024,Z6406,Z2024,Z2024⟩,⟨(R u57 Z2928 57),Z7190,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3359,Z7367,(R u4 Z152 4)⟩,⟨Z908,Z4482,Z908,Z908⟩,⟨(R u78 Z1543 78),(R Z5667 u106 106),(R u78 Z1543 78),(R u78 Z1543 78)⟩,⟨Z2412,Z6728,Z2412,Z2412⟩⟩,⟨⟨(R u4 Z351 4),Z3568,Z7476,(R u4 Z351 4)⟩,⟨Z1103,(R (R Z4702 u62 62) u126 126),Z1103,Z1103⟩,⟨(R Z1655 u128 128),Z5954,(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨Z2649,Z6907,Z2649,Z2649⟩⟩,⟨⟨(R u78 Z626 78),Z3737,Z7695,(R u78 Z626 78)⟩,⟨Z1235,(R (R Z5052 u62 62) u126 126),Z1235,Z1235⟩,⟨Z1933,Z6224,Z1933,Z1933⟩,⟨(R u117 Z2789 117),Z7049,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨Z728,Z4092,Z728,Z728⟩,⟨Z1384,(R (R Z5501 u62 62) u126 126),Z1384,Z1384⟩,⟨(R u112 Z2058 112),Z6466,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R u121 Z2944 121),Z7221,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R u121 Z3038 121),Z7259,(R u1 Z13 1)⟩,⟨Z754,Z4256,Z754,Z754⟩,⟨(R Z1420 u60 60),(R Z5555 u107 107),(R Z1420 u60 60),(R Z1420 u60 60)⟩,⟨Z2145,Z6537,Z2145,Z2145⟩⟩,⟨⟨(R u65 Z206 65),Z3424,Z7411,(R u65 Z206 65)⟩,⟨Z970,(R (R Z4548 u62 62) u126 126),Z970,Z970⟩,⟨Z1586,Z5731,Z1586,Z1586⟩,⟨(R Z2453 u107 107),Z6783,(R Z2453 u107 107),(R Z2453 u107 107)⟩⟩,⟨⟨(R u65 Z421 65),Z3611,Z7543,(R u65 Z421 65)⟩,⟨Z1127,Z4951,Z1127,Z1127⟩,⟨Z1736,Z6040,Z1736,Z1736⟩,⟨Z2699,Z6936,Z2699,Z2699⟩⟩,⟨⟨(R u78 Z682 78),Z3793,Z7763,(R u78 Z682 78)⟩,⟨Z1310,Z5171,Z1310,Z1310⟩,⟨Z1972,Z6302,Z1972,Z1972⟩,⟨Z2865,Z7108,Z2865,Z2865⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3211,Z7288,(R u65 Z32 65)⟩,⟨(R u112 Z794 112),Z4355,(R u112 Z794 112),(R u112 Z794 112)⟩,⟨Z1464,Z5600,Z1464,Z1464⟩,⟨Z2295,Z6588,Z2295,Z2295⟩⟩,⟨⟨(R u78 Z268 78),Z3473,Z7436,(R u78 Z268 78)⟩,⟨(R u68 Z1010 68),(R Z4600 u107 107),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1608,(R Z5792 u107 107),Z1608,Z1608⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6831,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨Z493,Z3649,Z7633,Z493⟩,⟨(R u87 Z1178 87),Z4986,(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨Z1790,Z6110,Z1790,Z1790⟩,⟨(R u53 Z2736 53),Z6978,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u78 Z698 78),Z3830,Z7806,(R u78 Z698 78)⟩,⟨Z1335,(R Z5376 u106 106),Z1335,Z1335⟩,⟨Z2008,Z6354,Z2008,Z2008⟩,⟨(R Z2907 u128 128),Z7167,(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3321,Z7339,(R u4 (R u1 Z92 1) 4)⟩,⟨Z885,Z4448,Z885,Z885⟩,⟨Z1502,(R (R Z5641 u62 62) u126 126),Z1502,Z1502⟩,⟨Z2345,Z6666,Z2345,Z2345⟩⟩,⟨⟨(R u87 Z321 87),Z3530,Z7458,(R u87 Z321 87)⟩,⟨(R u117 Z1069 117),(R (R Z4644 u62 62) u126 126),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u64 Z1624 64),(R (R Z5837 u62 62) u126 126),(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨Z2607,Z6884,Z2607,Z2607⟩⟩,⟨⟨(R u4 Z554 4),Z3708,Z7665,(R u4 Z554 4)⟩,⟨(R u87 Z1215 87),(R Z5023 u107 107),(R u87 Z1215 87),(R u87 Z1215 87)⟩,⟨(R u53 Z1891 53),Z6182,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨Z2753,Z7013,Z2753,Z2753⟩⟩,⟨⟨Z714,Z3884,Z714,Z714⟩,⟨Z1361,(R (R Z5441 u62 62) u126 126),Z1361,Z1361⟩,⟨Z2028,Z6414,Z2028,Z2028⟩,⟨(R u121 Z2932 121),Z7194,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3376,Z7380,(R u4 Z156 4)⟩,⟨Z915,(R (R Z4505 u62 62) u126 126),Z915,Z915⟩,⟨Z1556,(R (R (R Z5678 u62 62) u107 107) u126 126),Z1556,Z1556⟩,⟨Z2416,Z6740,Z2416,Z2416⟩⟩,⟨⟨(R u68 Z365 68),Z3575,Z7486,(R u68 Z365 68)⟩,⟨Z1108,(R (R Z4714 u62 62) u126 126),Z1108,Z1108⟩,⟨Z1659,Z5970,Z1659,Z1659⟩,⟨Z2665,Z6911,Z2665,Z2665⟩⟩,⟨⟨(R u78 Z631 78),Z3745,Z7706,(R u78 Z631 78)⟩,⟨(R u57 Z1253 57),(R Z5078 u106 106),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z1939,Z6238,Z1939,Z1939⟩,⟨(R u53 Z2808 53),Z7068,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨Z733,(R (R Z4116 u62 62) u126 126),Z733,Z733⟩,⟨Z1388,Z5510,Z1388,Z1388⟩,⟨(R u112 Z2065 112),Z6482,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R u57 Z2955 57),Z7230,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u124 (R u108 Z3092 108) 124),Z7265,(R u65 Z20 65)⟩,⟨Z758,Z4272,Z758,Z758⟩,⟨Z1425,Z5572,Z1425,Z1425⟩,⟨(R Z2157 u44 44),Z6544,(R Z2157 u44 44),(R Z2157 u44 44)⟩⟩,⟨⟨(R u65 Z214 65),Z3430,Z7419,(R u65 Z214 65)⟩,⟨(R u4 Z980 4),(R (R Z4556 u106 106) u107 107),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1591,(R (R Z5748 u62 62) u126 126),Z1591,Z1591⟩,⟨(R u112 (R u108 Z2487 108) 112),Z6790,(R u112 (R u108 Z2487 108) 112),(R u112 (R u108 Z2487 108) 112)⟩⟩,⟨⟨(R u65 Z428 65),Z3621,Z7562,(R u65 Z428 65)⟩,⟨(R u87 Z1160 87),Z4961,(R u87 Z1160 87),(R u87 Z1160 87)⟩,⟨(R Z1761 u100 100),Z6054,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u124 Z2710 124),Z6940,(R u124 Z2710 124),(R u124 Z2710 124)⟩⟩,⟨⟨(R u78 Z686 78),Z3800,Z7774,(R u78 Z686 78)⟩,⟨Z1315,(R (R Z5192 u62 62) u126 126),Z1315,Z1315⟩,⟨Z1976,Z6309,Z1976,Z1976⟩,⟨(R u64 Z2876 64),Z7119,(R u64 Z2876 64),(R u64 Z2876 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3256,Z7297,(R u4 (R u1 Z36 1) 4)⟩,⟨(R u1 Z814 1),(R (R Z4364 u62 62) u126 126),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1472,(R Z5613 u106 106),Z1472,Z1472⟩,⟨Z2316,Z6602,Z2316,Z2316⟩⟩,⟨⟨Z277,Z3489,Z7441,Z277⟩,⟨(R u68 Z1016 68),(R Z4608 u107 107),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1612,(R (R (R Z5805 u62 62) u107 107) u126 126),Z1612,Z1612⟩,⟨Z2560,Z6842,Z2560,Z2560⟩⟩,⟨⟨Z512,Z3675,Z7639,Z512⟩,⟨Z1182,(R Z4992 u106 106),Z1182,Z1182⟩,⟨(R (R Z1815 u100 100) u107 107),Z6126,(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,⟨(R u117 Z2740 117),Z6986,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u78 Z702 78),Z3839,Z7821,(R u78 Z702 78)⟩,⟨Z1339,(R (R (R Z5388 u62 62) u107 107) u126 126),Z1339,Z1339⟩,⟨Z2013,Z6366,Z2013,Z2013⟩,⟨(R Z2911 u128 128),Z7178,(R Z2911 u128 128),(R Z2911 u128 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3331,Z7350,(R u68 (R u65 Z118 65) 68)⟩,⟨Z892,(R (R Z4464 u62 62) u126 126),Z892,Z892⟩,⟨Z1527,(R (R Z5648 u62 62) u126 126),Z1527,Z1527⟩,⟨Z2353,Z6694,Z2353,Z2353⟩⟩,⟨⟨Z334,Z3546,Z7464,Z334⟩,⟨Z1088,Z4676,Z1088,Z1088⟩,⟨Z1633,(R (R Z5858 u62 62) u126 126),Z1633,Z1633⟩,⟨Z2611,Z6890,Z2611,Z2611⟩⟩,⟨⟨Z599,Z3716,Z7682,Z599⟩,⟨Z1219,Z5030,Z1219,Z1219⟩,⟨(R u117 Z1907 117),Z6194,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2759 53),Z7025,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨Z718,Z3889,Z718,Z718⟩,⟨Z1367,(R Z5465 u106 106),Z1367,Z1367⟩,⟨Z2034,Z6434,Z2034,Z2034⟩,⟨(R u121 Z2936 121),Z7199,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3384,Z7392,(R u68 Z160 68)⟩,⟨(R Z940 u23 23),Z4512,(R Z940 u23 23),(R Z940 u23 23)⟩,⟨Z1563,(R (R Z5700 u62 62) u126 126),Z1563,Z1563⟩,⟨Z2420,Z6756,Z2420,Z2420⟩⟩,⟨⟨(R u68 Z372 68),Z3581,Z7513,(R u68 Z372 68)⟩,⟨Z1115,Z4720,Z1115,Z1115⟩,⟨(R u65 Z1692 65),Z5989,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2670,Z6917,Z2670,Z2670⟩⟩,⟨⟨(R u78 Z635 78),Z3763,Z7727,(R u78 Z635 78)⟩,⟨(R u121 Z1271 121),(R Z5105 u106 106),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z1947,Z6253,Z1947,Z1947⟩,⟨(R u53 Z2820 53),Z7072,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨Z742,Z4128,Z742,Z742⟩,⟨Z1392,(R (R Z5519 u62 62) u126 126),Z1392,Z1392⟩,⟨Z2072,Z6498,Z2072,Z2072⟩,⟨(R u121 Z2981 121),Z7236,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R u124 Z3100 124) u128 128),Z7272,(R u65 Z24 65)⟩,⟨(R (R Z780 u14 14) u48 48),Z4296,(R (R Z780 u14 14) u48 48),(R (R Z780 u14 14) u48 48)⟩,⟨(R u124 Z1433 124),(R (R Z5582 u62 62) u126 126),(R u124 Z1433 124),(R u124 Z1433 124)⟩,⟨(R Z2162 u44 44),Z6554,(R Z2162 u44 44),(R Z2162 u44 44)⟩⟩,⟨⟨Z228,Z3462,Z7425,Z228⟩,⟨(R u4 Z987 4),(R Z4576 u106 106),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1595,(R (R Z5760 u106 106) u107 107),Z1595,Z1595⟩,⟨(R u112 Z2495 112),Z6798,(R u112 Z2495 112),(R u112 Z2495 112)⟩⟩,⟨⟨Z440,Z3635,Z7582,Z440⟩,⟨(R u87 Z1165 87),(R Z4969 u106 106),(R u87 Z1165 87),(R u87 Z1165 87)⟩,⟨Z1765,Z6070,Z1765,Z1765⟩,⟨(R u53 Z2726 53),Z6953,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u78 Z690 78),Z3806,Z7784,(R u78 Z690 78)⟩,⟨Z1322,Z5340,Z1322,Z1322⟩,⟨Z1986,Z6322,Z1986,Z1986⟩,⟨Z2882,Z7126,Z2882,Z2882⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z3260 u128 128),Z7301,(R u68 (R u65 Z62 65) 68)⟩,⟨(R u65 Z845 65),Z4408,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1487,(R Z5619 u107 107),Z1487,Z1487⟩,⟨Z2321,Z6622,Z2321,Z2321⟩⟩,⟨⟨(R Z302 u23 23),Z3496,Z7447,(R Z302 u23 23)⟩,⟨(R u117 (R u87 Z1053 87) 117),(R Z4618 u107 107),(R u117 (R u87 Z1053 87) 117),(R u117 (R u87 Z1053 87) 117)⟩,⟨(R u64 Z1616 64),(R (R (R Z5812 u62 62) u107 107) u126 126),(R u64 Z1616 64),(R u64 Z1616 64)⟩,⟨Z2581,Z6856,Z2581,Z2581⟩⟩,⟨⟨Z531,Z3683,Z7646,Z531⟩,⟨(R Z1206 u23 23),Z5004,(R Z1206 u23 23),(R Z1206 u23 23)⟩,⟨(R u4 Z1828 4),Z6142,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u117 Z2744 117),Z6997,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨Z706,Z3861,Z7838,Z706⟩,⟨Z1346,Z5407,Z1346,Z1346⟩,⟨Z2020,Z6386,Z2020,Z2020⟩,⟨(R u57 Z2919 57),Z7182,(R u57 Z2919 57),(R u57 Z2919 57)⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3352,Z7359,(R u4 Z146 4)⟩,⟨Z899,Z4472,Z899,Z899⟩,⟨(R u78 Z1532 78),(R (R Z5661 u62 62) u126 126),(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨(R u112 (R u78 Z2378 78) 112),Z6716,(R u112 (R u78 Z2378 78) 112),(R u112 (R u78 Z2378 78) 112)⟩⟩,⟨⟨(R u4 Z341 4),Z3551,Z7470,(R u4 Z341 4)⟩,⟨Z1098,(R (R Z4688 u62 62) u126 126),Z1098,Z1098⟩,⟨Z1643,Z5865,Z1643,Z1643⟩,⟨Z2623,Z6901,Z2623,Z2623⟩⟩,⟨⟨(R Z620 u14 14),Z3722,Z7690,(R Z620 u14 14)⟩,⟨Z1224,Z5042,Z1224,Z1224⟩,⟨(R u117 Z1914 117),Z6206,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u117 Z2782 117),Z7038,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨Z722,(R (R Z3966 u62 62) u126 126),Z722,Z722⟩,⟨Z1375,(R (R (R Z5479 u62 62) u107 107) u126 126),Z1375,Z1375⟩,⟨Z2046,Z6453,Z2046,Z2046⟩,⟨(R u121 Z2940 121),Z7212,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3390,Z7400,(R u68 Z169 68)⟩,⟨Z945,Z4522,Z945,Z945⟩,⟨Z1572,(R (R (R Z5715 u62 62) u106 106) u126 126),Z1572,Z1572⟩,⟨(R u112 Z2430 112),Z6762,(R u112 Z2430 112),(R u112 Z2430 112)⟩⟩,⟨⟨(R u68 Z379 68),Z3587,Z7525,(R u68 Z379 68)⟩,⟨Z1119,(R (R Z4732 u62 62) u126 126),Z1119,Z1119⟩,⟨(R u65 Z1703 65),Z6002,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2679,Z6924,Z2679,Z2679⟩⟩,⟨⟨Z640,Z3780,Z7737,Z640⟩,⟨(R u121 Z1279 121),(R (R Z5125 u62 62) u126 126),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z1954,Z6266,Z1954,Z1954⟩,⟨(R u117 (R u87 Z2836 87) 117),Z7078,(R u117 (R u87 Z2836 87) 117),(R u117 (R u87 Z2836 87) 117)⟩⟩,⟨⟨Z746,(R Z4150 u106 106),Z746,Z746⟩,⟨Z1396,Z5538,Z1396,Z1396⟩,⟨(R u57 Z2086 57),Z6510,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z3012 57),Z7244,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40222 ok40222)
