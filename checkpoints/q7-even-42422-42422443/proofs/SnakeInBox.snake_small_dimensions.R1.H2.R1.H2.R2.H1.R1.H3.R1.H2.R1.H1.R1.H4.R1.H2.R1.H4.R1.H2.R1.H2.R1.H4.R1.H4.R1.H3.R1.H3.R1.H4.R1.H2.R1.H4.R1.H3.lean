import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H4_R1_H2_R1_H4_R1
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
private def s40270 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1941709) (lf 5903651734897633214476) (lf 90117)) (node (lf 17044242358287) (lf 3440973) (lf 7305739403486046912544) (lf 17044242358287)) (node (lf 94905178124558541550665770) (lf 1035953265466703877) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 6107619411) (lf 9371927886321861476428) (lf 6107619411) (lf 6107619411))) (node (node (lf 1646725) (lf 8389566517) (lf 720654008926339086) (lf 1646725)) (node (lf 95119098552483) (lf 3383707) (lf 8191201136722760400934) (lf 95119098552483)) (node (lf 106115691307167) (lf 8043744273325080887326) (lf 106115691307167) (lf 106115691307167)) (node (lf 8120901719) (lf 1022438071088152588) (lf 8120901719) (lf 8120901719))) (node (node (lf 3288473613) (lf 8523800687) (lf 8117396136133673811988) (lf 3288473613)) (node (lf 90673421238057828838834188) (lf 864786794892754990) (lf 8191345265104976052286) (lf 90673421238057828838834188)) (node (lf 15369609413) (lf 7600896323561772761134) (lf 15369609413) (lf 15369609413)) (node (lf 69825364353055) (lf 137999447097376) (lf 69825364353055) (lf 69825364353055))) (node (node (lf 10805780629) (lf 3490079) (lf 8191327228716233981974) (lf 10805780629)) (node (lf 93091568025198314593337364) (lf 963875882433953856) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 51132458639373) (lf 9372062981116543303732) (lf 51132458639373) (lf 51132458639373)) (node (lf 57731273252903) (lf 1022425979412856888) (lf 57731273252903) (lf 57731273252903)))) (node (node (node (lf 1204359) (lf 1958095) (lf 8191093036038052151308) (lf 1204359)) (node (lf 122606352326811) (lf 3359067) (lf 7305793446681575456800) (lf 122606352326811)) (node (lf 35738222026805) (lf 1144040758115811430) (lf 35738222026805) (lf 35738222026805)) (node (lf 14832787653) (lf 9371981930616901648462) (lf 14832787653) (lf 14832787653))) (node (node (lf 11476770955) (lf 8523800679) (lf 882783596853985294) (lf 11476770955)) (node (lf 10847144907794660253702) (lf 810734803271188510) (lf 936852081955274800) (lf 10847144907794660253702)) (node (lf 35738356260913) (lf 9297942734051098345516) (lf 35738356260913) (lf 35738356260913)) (node (lf 104576584825607806998102042) (lf 1022424877082640398) (lf 104576584825607806998102042) (lf 104576584825607806998102042))) (node (node (lf 10134659219) (lf 8523849793) (lf 693636809208578070) (lf 10134659219)) (node (lf 34637904994319) (lf 1144009971319816199) (lf 8117540284307098763344) (lf 34637904994319)) (node (lf 127008023109831) (lf 9371873826633658515502) (lf 127008023109831) (lf 127008023109831)) (node (lf 6376104025) (lf 1044959918857977888) (lf 6376104025) (lf 6376104025))) (node (node (lf 12550627475) (lf 3260711) (lf 8191102050933888303130) (lf 12550627475)) (node (lf 12416606359) (lf 1135012667535654917) (lf 12416606359) (lf 12416606359)) (node (lf 130306960629901) (lf 9150548933142830039098) (lf 130306960629901) (lf 130306960629901)) (node (lf 13282196222757233557544) (lf 1022425979815510078) (lf 13282196222757233557544) (lf 13282196222757233557544)))) (node (node (node (lf 1220741) (lf 974965) (lf 8191210129628363997196) (lf 1220741)) (node (lf 7010483411371519295630) (lf 3539301) (lf 6936723459416915230756) (lf 7010483411371519295630)) (node (lf 12685107381) (lf 9297933719155262193694) (lf 12685107381) (lf 12685107381)) (node (lf 1098999269854576788) (lf 9371981937213971415130) (lf 1098999269854576788) (lf 1098999269854576788))) (node (node (lf 11611021453) (lf 66527500640313) (lf 7674728318260832927758) (lf 11611021453)) (node (lf 3825541157) (lf 1116979577932939294) (lf 999917870841004080) (lf 3825541157)) (node (lf 4362543153) (lf 7527136367765052981292) (lf 4362543153) (lf 4362543153)) (node (lf 8389369933) (lf 1022431474555158548) (lf 8389369933) (lf 8389369933))) (node (node (lf 1220755) (lf 3227913) (lf 8191075027137100775446) (lf 1220755)) (node (lf 8781505959233624260750) (lf 1135006071204577332) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 7047159881) (lf 8412553066105004310580) (lf 7047159881) (lf 7047159881)) (node (lf 729169) (lf 137999849750566) (lf 729169) (lf 729169))) (node (node (lf 12684845205) (lf 3260721) (lf 8191210137324945391642) (lf 12684845205)) (node (lf 1107986675349635222) (lf 1144026464464650316) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 100949364644899552838074382) (lf 9298077853035035983936) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 892971) (lf 1130525565549002822) (lf 892971) (lf 892971)))) (node (node (node (lf 598023) (lf 2056439) (lf 6936651389728249266190) (lf 598023)) (node (lf 864779649745617040) (lf 3391859) (lf 8560136017098110894116) (lf 864779649745617040)) (node (lf 69823350956091) (lf 7527136360068471586846) (lf 69823350956091) (lf 69823350956091)) (node (lf 122610110881943) (lf 1022401787203895308) (lf 122610110881943) (lf 122610110881943))) (node (node (lf 113811198713999) (lf 1007707) (lf 8117261028144852451348) (lf 113811198713999)) (node (lf 11745468587) (lf 864785695515344940) (lf 8191246184813662093372) (lf 11745468587)) (node (lf 13624713411) (lf 9371927868729675431980) (lf 13624713411) (lf 13624713411)) (node (lf 6376087583) (lf 1022405086678351898) (lf 6376087583) (lf 6376087583))) (node (node (lf 7895918115861830975622) (lf 3195157) (lf 7969840199041750106134) (lf 7895918115861830975622)) (node (lf 12148170915) (lf 1135009369000722439) (lf 12148170915) (lf 12148170915)) (node (lf 13893214411) (lf 8412643138097551884340) (lf 13893214411) (lf 13893214411)) (node (lf 64328208785445) (lf 138001326243888) (lf 64328208785445) (lf 64328208785445))) (node (node (lf 990879889287708812) (lf 3506491) (lf 8191093047033168429088) (lf 990879889287708812)) (node (lf 16711622837) (lf 1135024762768031830) (lf 16711622837) (lf 16711622837)) (node (lf 8191291231262545068174) (lf 9371927879724791709760) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1958059) (lf 5903597691702104670220) (lf 1958059) (lf 1958059))))) (node (node (node (node (lf 548871) (lf 15906676909) (lf 6051252709085342334988) (lf 548871)) (node (lf 52228882915343) (lf 3440975) (lf 8191183119025716002848) (lf 52228882915343)) (node (lf 94905178124557991190806554) (lf 1117018060974129252) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1761491) (lf 9298276018015710412876) (lf 1761491) (lf 1761491))) (node (node (lf 1384601) (lf 2040053) (lf 7231844330904412749838) (lf 1384601)) (node (lf 99517413531813) (lf 3506559) (lf 8191210143922015158310) (lf 99517413531813)) (node (lf 12819325087) (lf 9298140884738121613342) (lf 12819325087) (lf 12819325087)) (node (lf 14564384921) (lf 1022398488803180558) (lf 14564384921) (lf 14564384921))) (node (node (lf 5436219409) (lf 8523735103) (lf 8117423157731438084116) (lf 5436219409)) (node (lf 103915460010125) (lf 963865986695086126) (lf 8191291225207982391364) (lf 103915460010125)) (node (lf 56630687899719) (lf 9150422825756193669166) (lf 56630687899719) (lf 56630687899719)) (node (lf 140202699612367) (lf 1022421579755667488) (lf 140202699612367) (lf 140202699612367))) (node (node (lf 14563942553) (lf 3244321) (lf 720660605996105754) (lf 14563942553)) (node (lf 103916265447589) (lf 981890280943468608) (lf 103916265447589) (lf 103916265447589)) (node (lf 100344827939107644646129676) (lf 7896071256936496496698) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 108203214782563297027211302) (lf 1130525564609478712) (lf 108203214782563297027211302) (lf 108203214782563297027211302)))) (node (node (node (lf 1335435) (lf 16040911023) (lf 972854491231944716) (lf 1335435)) (node (lf 105014166282383) (lf 3490139) (lf 7674737335355692335136) (lf 105014166282383)) (node (lf 68723570860085) (lf 1135043453861691399) (lf 68723570860085) (lf 68723570860085)) (node (lf 14832836757) (lf 9298140915524447191126) (lf 14832836757) (lf 14832836757))) (node (node (lf 13624270987) (lf 16712130791) (lf 7010591488410552565774) (lf 13624270987)) (node (lf 127005338443943) (lf 864777994168942597) (lf 882809985133166640) (lf 127005338443943)) (node (lf 35738356228129) (lf 7527082324569524437036) (lf 35738356228129) (lf 35738356228129)) (node (lf 122610245066907) (lf 1022438071222370318) (lf 122610245066907) (lf 122610245066907))) (node (node (lf 14161207443) (lf 1024121) (lf 7231817313704694988822) (lf 14161207443)) (node (lf 91277957943850287122169870) (lf 864790093427638324) (lf 8191345279398627213400) (lf 91277957943850287122169870)) (node (lf 8486466157489772093574) (lf 9298140893534214635566) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 6376071249) (lf 1022420480512458788) (lf 6376071249) (lf 6376071249))) (node (node (lf 14698373275) (lf 3391789) (lf 6936804518712649908250) (lf 14698373275)) (node (lf 12416508055) (lf 1144019866924613637) (lf 12416508055) (lf 12416508055)) (node (lf 8707854109071898132620) (lf 9298185936127558189114) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 15638257865) (lf 1022425980218163268) (lf 15638257865) (lf 15638257865)))) (node (node (node (lf 122887) (lf 974947) (lf 8191291194421656813580) (lf 122887)) (node (lf 8191210140077751713934) (lf 3457383) (lf 846766893926055972) (lf 8191210140077751713934)) (node (lf 16980091067) (lf 7084333437505344225310) (lf 16980091067) (lf 16980091067)) (node (lf 48934106488855) (lf 9298194966416557129828) (lf 48934106488855) (lf 48934106488855))) (node (node (lf 1171471) (lf 136905641238745) (lf 8117504219226196017166) (lf 1171471)) (node (lf 7046897705) (lf 1134993975837704199) (lf 8191201146618365050936) (lf 7046897705)) (node (lf 106115691421857) (lf 8486367059599694495788) (lf 106115691421857) (lf 106115691421857)) (node (lf 1810651) (lf 1022405086409916438) (lf 1810651) (lf 1810651))) (node (node (lf 1482901) (lf 3178765) (lf 8117315072439892623382) (lf 1482901)) (node (lf 35737416622097) (lf 1144013270459334708) (lf 35737416622097) (lf 35737416622097)) (node (lf 15638012103) (lf 7527136372163099492404) (lf 15638012103) (lf 15638012103)) (node (lf 12986931216839938277408) (lf 1022421580158320678) (lf 12986931216839938277408) (lf 12986931216839938277408))) (node (node (lf 14832607387) (lf 3424565) (lf 7969930273233320935450) (lf 14832607387)) (node (lf 66524816023605) (lf 1026933973798649934) (lf 66524816023605) (lf 66524816023605)) (node (lf 122609573945543) (lf 8412643144694621651008) (lf 122609573945543) (lf 122609573945543)) (node (lf 811051) (lf 1022439175163199568) (lf 811051) (lf 811051)))) (node (node (node (lf 335897) (lf 2056419) (lf 7674521152677973508110) (lf 335897)) (node (lf 11476967587) (lf 3539315) (lf 8191246171619522560036) (lf 11476967587)) (node (lf 34638576082975) (lf 8412580075608140677150) (lf 34638576082975) (lf 34638576082975)) (node (lf 122609976631447) (lf 1022408384273760268) (lf 122609976631447) (lf 122609976631447))) (node (node (lf 113811198828687) (lf 2056411) (lf 6936696429023057936404) (lf 113811198828687)) (node (lf 11745452195) (lf 981879282806915079) (lf 8117540273311982485564) (lf 11745452195)) (node (lf 8338874188302428700867) (lf 9298194935630231552044) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 8523604047) (lf 1130507970409906202) (lf 8523604047) (lf 8523604047))) (node (node (lf 3825410071) (lf 3326229) (lf 7674701301061115166742) (lf 3825410071)) (node (lf 1466515) (lf 1144016568994218042) (lf 1466515) (lf 1466515)) (node (lf 13893198019) (lf 9150548929844295155764) (lf 13893198019) (lf 13893198019)) (node (lf 130307766132933) (lf 124807857881136) (lf 130307766132933) (lf 130307766132933))) (node (node (lf 990895282853150860) (lf 3309885) (lf 8191102054232423186464) (lf 990895282853150860)) (node (lf 16711622825) (lf 1144031962157006934) (lf 16711622825) (lf 16711622825)) (node (lf 8781650092016033906830) (lf 9371972915721065496640) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 2056363) (lf 7674485122781442850828) (lf 2056363) (lf 2056363))))) (node (node (node (node (lf 286739) (lf 8523735143) (lf 7674566187574735667212) (lf 286739)) (node (lf 52231030431767) (lf 3178833) (lf 7969840204539308245024) (lf 52231030431767)) (node (lf 105015911276699) (lf 1144039658738401380) (lf 105015911276699) (lf 105015911276699)) (node (lf 14698602707) (lf 9298122896727891165262) (lf 14698602707) (lf 14698602707))) (node (node (lf 1138699) (lf 16980549813) (lf 8117288046444081840142) (lf 1138699)) (node (lf 8412490009117514285188) (lf 105562042269703) (lf 8191327237512327004198) (lf 8412490009117514285188)) (node (lf 140200551866527) (lf 9298194927933650157598) (lf 140200551866527) (lf 140200551866527)) (node (lf 1117012018962432152) (lf 1130491476929937422) (lf 1117012018962432152) (lf 1117012018962432152))) (node (node (lf 10805715085) (lf 140203773386943) (lf 8191246162823429537812) (lf 10805715085)) (node (lf 1062952877763674276) (lf 1026916381478387758) (lf 8117504250012521594950) (lf 1062952877763674276)) (node (lf 98531217821732469624815622) (lf 8043645202929371578414) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 122609976598687) (lf 1022425977802244128) (lf 122609976598687) (lf 122609976598687))) (node (node (lf 50031738740763) (lf 3195173) (lf 7231844337501482516506) (lf 50031738740763)) (node (lf 6936804533563976614036) (lf 1026926277217255488) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 114912724082829) (lf 9150449853951027707962) (lf 114912724082829) (lf 114912724082829)) (node (lf 9076870068535266394310) (lf 1022431477239513148) (lf 9076870068535266394310) (lf 9076870068535266394310)))) (node (node (node (lf 1597603) (lf 16040927441) (lf 7674674273965792755724) (lf 1597603)) (node (lf 122606218076311) (lf 3318163) (lf 7969930276531855818784) (lf 122606218076311)) (node (lf 68723839311917) (lf 1144050653854679160) (lf 68723839311917) (lf 68723839311917)) (node (lf 14832672917) (lf 9298194958719975735382) (lf 14832672917) (lf 14832672917))) (node (node (lf 1155085) (lf 17114783959) (lf 7674692289463813898254) (lf 1155085)) (node (lf 15503581351) (lf 927828393717252126) (lf 891820483057057840) (lf 15503581351)) (node (lf 4362592289) (lf 9150395803058917769260) (lf 4362592289) (lf 4362592289)) (node (lf 9224371956933029675162) (lf 1022405086275698708) (lf 9224371956933029675162) (lf 9224371956933029675162))) (node (node (lf 1220629) (lf 1729451534465302592) (lf 720658406972850198) (lf 1220629)) (node (lf 105015105872015) (lf 927840488345157684) (lf 105015105872015) (lf 105015105872015)) (node (lf 5436416071) (lf 9298194936729743179822) (lf 5436416071) (lf 5436416071)) (node (lf 6376005665) (lf 1022424878559035428) (lf 6376005665) (lf 6376005665))) (node (node (lf 120409073868947) (lf 3359023) (lf 7010609509406131847194) (lf 120409073868947)) (node (lf 12819259543) (lf 981896878013235276) (lf 12819259543) (lf 12819259543)) (node (lf 52232238784583) (lf 9298276008120105762874) (lf 52232238784583) (lf 52232238784583)) (node (lf 15638241449) (lf 1022438074846249028) (lf 15638241449) (lf 15638241449)))) (node (node (node (lf 1171591) (lf 811059) (lf 5682263785514463297550) (lf 1171591)) (node (lf 10625612834976808763408) (lf 3391851) (lf 7674674287159932289060) (lf 10625612834976808763408)) (node (lf 16980123837) (lf 7084360459103108497438) (lf 16980123837) (lf 16980123837)) (node (lf 103367511432038939215151174) (lf 9372081021903331885156) (lf 103367511432038939215151174) (lf 103367511432038939215151174))) (node (node (lf 81605370651179753903570950) (lf 1121531563521933496) (lf 5682272796012252938260) (lf 81605370651179753903570950)) (node (lf 12416524453) (lf 1144001175831429150) (lf 8117450199120411656248) (lf 12416524453)) (node (lf 106115624304824) (lf 8043699245025388494892) (lf 106115624304824) (lf 106115624304824)) (node (lf 16980353229) (lf 1022420479572934678) (lf 16980353229) (lf 16980353229))) (node (node (lf 84023517438318590189256710) (lf 3293453) (lf 999881586956959766) (lf 84023517438318590189256710)) (node (lf 11215908654132681310224) (lf 864793392096739386) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 14564335817) (lf 8412580087702768582708) (lf 14564335817) (lf 14564335817)) (node (lf 811075) (lf 1022431475763118118) (lf 811075) (lf 811075))) (node (node (lf 12684894349) (lf 3211577) (lf 8191345245313766752282) (lf 12684894349)) (node (lf 11511308769138242388008) (lf 1135020364855738446) (lf 11511308769138242388008) (lf 11511308769138242388008)) (node (lf 131405666967695) (lf 8043744292016778559552) (lf 131405666967695) (lf 131405666967695)) (node (lf 1958125) (lf 1130524467245318232) (lf 1958125) (lf 1958125)))) (node (node (node (lf 1106053) (lf 1859763) (lf 693632411162066958) (lf 1106053)) (node (lf 8338730055520019054755) (lf 3187075) (lf 8117540260117842952228) (lf 8338730055520019054755)) (node (lf 96114251527134608856825886) (lf 9371810767442782191646) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 9076798002144061571270) (lf 1022420478901846028) (lf 9076798002144061571270) (lf 9076798002144061571270))) (node (node (lf 7600842271574581174406) (lf 8389369917) (lf 7969714097152671875092) (lf 7600842271574581174406)) (node (lf 12550758539) (lf 1035922481221517356) (lf 8117450202418946539582) (lf 12550758539)) (node (lf 11953940559313576148996) (lf 9372080991117006307372) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 69825364451415) (lf 1022438072027676698) (lf 69825364451415) (lf 69825364451415))) (node (node (lf 5972893717) (lf 3277079) (lf 7674728322658879438870) (lf 5972893717)) (node (lf 33538661834789) (lf 918839886160166976) (lf 33538661834789) (lf 33538661834789)) (node (lf 14698504331) (lf 9298140896832749518900) (lf 14698504331) (lf 14698504331)) (node (lf 134706081079461) (lf 124809334456368) (lf 134706081079461) (lf 134706081079461))) (node (node (lf 34636831121435) (lf 3195205) (lf 891800691847594016) (lf 34636831121435)) (node (lf 136902151184565) (lf 1117012563281772634) (lf 136902151184565) (lf 136902151184565)) (node (lf 12396576851988690042896) (lf 9298276011418640646208) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 8389501029) (lf 8191020978444014092300) (lf 8389501029) (lf 8389501029))))) (node (node (node (node (lf 1204357) (lf 8523735087) (lf 7010501415318493364236) (lf 1204357)) (node (lf 86441664369572064459407374) (lf 3424599) (lf 7674701306558673305632) (lf 86441664369572064459407374)) (node (lf 9224227824150619963546) (lf 1135033558861054054) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 14698569875) (lf 9371927887421373104206) (lf 14698569875) (lf 14698569875))) (node (node (lf 5033271307) (lf 2023543) (lf 7010510423617259749390) (lf 5033271307)) (node (lf 1368103) (lf 138547525812229) (lf 855785088431358000) (lf 1368103)) (node (lf 140200551768223) (lf 9372080983420424912926) (lf 140200551768223) (lf 140200551768223)) (node (lf 104576584825608357357961290) (lf 124804099604494) (lf 104576584825608357357961290) (lf 104576584825608357357961290))) (node (node (lf 1204243) (lf 1148555359906676926) (lf 8191327227616722354196) (lf 1204243)) (node (lf 1062952877763625100) (lf 1135002772535476270) (lf 8191327255104513048646) (lf 1062952877763625100)) (node (lf 127008023060679) (lf 9371810776238875213870) (lf 127008023060679) (lf 127008023060679)) (node (lf 1004422578034032798) (lf 1022438072430329888) (lf 1004422578034032798) (lf 1004422578034032798))) (node (node (lf 10671579283) (lf 3326245) (lf 8191075029336124031002) (lf 10671579283)) (node (lf 9002857884217955877012) (lf 1116998268757737477) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 114912724033677) (lf 9371864826031473524794) (lf 114912724033677) (lf 114912724033677)) (node (lf 66527500755045) (lf 1022439173821022268) (lf 66527500755045) (lf 66527500755045)))) (node (node (node (lf 172037) (lf 130857723298000) (lf 7969840193544191967244) (lf 172037)) (node (lf 105014031999119) (lf 3375461) (lf 8191327234213792120864) (lf 105014031999119)) (node (lf 106115557187757) (lf 1144052852877934716) (lf 106115557187757) (lf 106115557187757)) (node (lf 990910679371776148) (lf 9372081014206750490710) (lf 990910679371776148) (lf 990910679371776148))) (node (node (lf 9887797121270329483268) (lf 2023639) (lf 7305766415188206534670) (lf 9887797121270329483268)) (node (lf 3288670247) (lf 981871589245796382) (lf 972891874627551280) (lf 3288670247)) (node (lf 35738221944865) (lf 7600896322462261133356) (lf 35738221944865) (lf 35738221944865)) (node (lf 1810525) (lf 1022418280415428628) (lf 1810525) (lf 1810525))) (node (node (lf 1243022086067363844) (lf 3547567) (lf 7231844335302459260950) (lf 1243022086067363844)) (node (lf 1071961176664260774) (lf 1026919680147488820) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 5973286981) (lf 9372080992216517935150) (lf 5973286981) (lf 5973286981)) (node (lf 6241853473) (lf 1022438072698765348) (lf 6241853473) (lf 6241853473))) (node (node (lf 10805797005) (lf 3522863) (lf 8191201130125690634266) (lf 10805797005)) (node (lf 16577257623) (lf 1117004866700378188) (lf 16577257623) (lf 16577257623)) (node (lf 52232104501263) (lf 7896125303430559924288) (lf 52232104501263) (lf 52232104501263)) (node (lf 16712016041) (lf 1022431477910601798) (lf 16712016041) (lf 16712016041)))) (node (node (node (lf 57349) (lf 2056437) (lf 5682272792713718054926) (lf 57349)) (node (lf 106113677910169) (lf 3539307) (lf 7674692301558441803812) (lf 106113677910169)) (node (lf 9298023808194401697964) (lf 7084387480700872769566) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 119311441748167) (lf 9372081032898448162936) (lf 119311441748167) (lf 119311441748167))) (node (node (lf 96216999387275) (lf 1121530463204868280) (lf 7674521155976508391444) (lf 96216999387275)) (node (lf 1400875) (lf 837764097616855084) (lf 8191291218610912624696) (lf 1400875)) (node (lf 106115490054304) (lf 8486430109994477797420) (lf 106115490054304) (lf 106115490054304)) (node (lf 1826911) (lf 1022435872735952918) (lf 1826911) (lf 1826911))) (node (node (lf 14429659287) (lf 3244303) (lf 8117396137233185439766) (lf 14429659287)) (node (lf 3959840803) (lf 1026922978548154426) (lf 3959840803) (lf 3959840803)) (node (lf 5302231115) (lf 8043699249423435006004) (lf 5302231115) (lf 5302231115)) (node (lf 1859747) (lf 1044959919260631078) (lf 1859747) (lf 1859747))) (node (node (lf 14832279693) (lf 3359035) (lf 6936714450018637217824) (lf 14832279693)) (node (lf 94300641436780481642561560) (lf 1026938371845161046) (lf 94300641436780481642561560) (lf 94300641436780481642561560)) (node (lf 122609439662223) (lf 9371909865326282195008) (lf 122609439662223) (lf 122609439662223)) (node (lf 1941675) (lf 1022439175968505948) (lf 1941675) (lf 1941675)))) (node (node (node (lf 1646727) (lf 8389599349) (lf 7231817309306648477710) (lf 1646727)) (node (lf 88253503491431971867082756) (lf 3441021) (lf 999890383049981990) (lf 88253503491431971867082756)) (node (lf 140200686117051) (lf 8043708244528061857822) (lf 140200686117051) (lf 140200686117051)) (node (lf 9076798002144061472918) (lf 1022425976460066828) (lf 9076798002144061472918) (lf 9076798002144061472918))) (node (node (lf 2214731791) (lf 1139548161054572732) (lf 8117306064141126238228) (lf 2214731791)) (node (lf 26941055082509) (lf 1144008872412823596) (lf 7969930293024530235454) (lf 26941055082509)) (node (lf 15369543875) (lf 9297969756748374245422) (lf 15369543875) (lf 15369543875)) (node (lf 69825364451359) (lf 1130493677161185312) (lf 69825364451359) (lf 69825364451359))) (node (node (lf 10268893333) (lf 3244315) (lf 8191246163922941165590) (lf 10268893333)) (node (lf 31339638464533) (lf 927847085414924352) (lf 31339638464533) (lf 31339638464533)) (node (lf 51132458688525) (lf 9371972909123995729972) (lf 51132458688525) (lf 51132458688525)) (node (lf 8707908163813707907236) (lf 1022420481854636088) (lf 8707908163813707907236) (lf 8707908163813707907236))) (node (node (lf 52229017165847) (lf 3211591) (lf 999887084515098656) (lf 52229017165847)) (node (lf 136902151184537) (lf 1135026961925505114) (lf 136902151184537) (lf 136902151184537)) (node (lf 14027432137) (lf 9150548943038434689100) (lf 14027432137) (lf 14027432137)) (node (lf 8389500973) (lf 7231799293808627335180) (lf 8389500973) (lf 8389500973)))))) (node (node (node (node (node (lf 90119) (lf 1941677) (lf 7010456379322219577356) (lf 90119)) (node (lf 34636696870935) (lf 3457357) (lf 7674674284960909033504) (lf 34636696870935)) (node (lf 94905178124558541550665754) (lf 1035953267681312868) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 5839151171) (lf 9298185946023162839116) (lf 5839151171) (lf 5839151171))) (node (node (lf 1253521) (lf 7852564533) (lf 6789122473134578204686) (lf 1253521)) (node (lf 99517413499043) (lf 3408255) (lf 7231979452087373643814) (lf 99517413499043)) (node (lf 140200686117039) (lf 9298122870339612098590) (lf 140200686117039) (lf 140200686117039)) (node (lf 12691900403601495359512) (lf 1022439170599796748) (lf 12691900403601495359512) (lf 12691900403601495359512))) (node (node (lf 5435957261) (lf 8523800671) (lf 7674692292762348781588) (lf 5435957261)) (node (lf 103915460059301) (lf 864786790262095879) (lf 8560280146579838173246) (lf 103915460059301)) (node (lf 8412634141899923931268) (lf 7896044228741662457902) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 122610245099727) (lf 1022418281220735008) (lf 122610245099727) (lf 122610245099727))) (node (node (lf 12416393365) (lf 3522847) (lf 8191345243114743496726) (lf 12416393365)) (node (lf 93091568025196665124454420) (lf 981890277923356677) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 100344827939109294114947140) (lf 9372080995515052818484) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 65427854647335) (lf 1022435875017654328) (lf 65427854647335) (lf 65427854647335)))) (node (node (node (lf 1335431) (lf 1958063) (lf 8191102043237306908684) (lf 1335431)) (node (lf 88521357582479) (lf 3391835) (lf 7674728328156437577760) (lf 88521357582479)) (node (lf 35738222026797) (lf 1144040757645852679) (lf 35738222026797) (lf 35738222026797)) (node (lf 14832787605) (lf 9298276019115222040654) (lf 14832787605) (lf 14832787605))) (node (node (lf 13624254603) (lf 8523800663) (lf 936826793187737614) (lf 13624254603)) (node (lf 96218610196643) (lf 810734797835190279) (lf 972880879511109680) (lf 96218610196643)) (node (lf 35738356260897) (lf 9371729710346070769708) (lf 35738356260897) (lf 35738356260897)) (node (lf 122610379350227) (lf 1022425976594284558) (lf 122610379350227) (lf 122610379350227))) (node (node (lf 10403094675) (lf 1040505) (lf 6789095455934860443670) (lf 10403094675)) (node (lf 61027123601455) (lf 1144009971924451374) (lf 8191327260602071187536) (lf 61027123601455)) (node (lf 7896134315035445444742) (lf 9150548926545760272430) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 6376104017) (lf 1022408385884373028) (lf 6376104017) (lf 6376104017))) (node (node (lf 14698111123) (lf 3309863) (lf 846761396367917082) (lf 14698111123)) (node (lf 12819308711) (lf 1135012668140126272) (lf 12819308711) (lf 12819308711)) (node (lf 8707854109071898132676) (lf 9298122885732774887482) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 15638257893) (lf 1022435875420307518) (lf 15638257893) (lf 15638257893)))) (node (node (node (lf 1351813) (lf 958563) (lf 8117450174931155845132) (lf 1351813)) (node (lf 8191210140627843104918) (lf 3359079) (lf 7010510435711887654948) (lf 8191210140627843104918)) (node (lf 139100906021045) (lf 9371720695450234617886) (lf 139100906021045) (lf 139100906021045)) (node (lf 1761367) (lf 9298276025712291807322) (lf 1761367) (lf 1761367))) (node (node (lf 13758505101) (lf 113643491687329514818043960) (lf 7969876223440722624526) (lf 13758505101)) (node (lf 7046766629) (lf 1116979577059786759) (lf 999920069864292400) (lf 7046766629)) (node (lf 4362543137) (lf 7896071249239915102252) (lf 4362543137) (lf 4362543137)) (node (lf 1567320846287716428) (lf 1022438071625023508) (lf 1567320846287716428) (lf 1567320846287716428))) (node (node (lf 12147925139) (lf 3260681) (lf 7674584207470803320854) (lf 12147925139)) (node (lf 26941189365801) (lf 1144013269854748677) (lf 26941189365801) (lf 26941189365801)) (node (lf 13490512069) (lf 9150422829054728552500) (lf 13490512069) (lf 13490512069)) (node (lf 5973352481) (lf 1022418281623388198) (lf 5973352481) (lf 5973352481))) (node (node (lf 14832328853) (lf 3309873) (lf 8560145018799807512602) (lf 14832328853)) (node (lf 1107989974287171734) (lf 1144026464598868044) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 114912858300615) (lf 9371864829330008408128) (lf 114912858300615) (lf 114912858300615)) (node (lf 909387) (lf 1044959921408114758) (lf 909387) (lf 909387)))) (node (node (node (lf 204817) (lf 2023651) (lf 7010438366023221690382) (lf 204817)) (node (lf 1335331) (lf 3424627) (lf 7231979450987862016036) (lf 1335331)) (node (lf 35738356146207) (lf 7600923336363444011038) (lf 35738356146207) (lf 35738356146207)) (node (lf 135804250415303) (lf 1022405085738827788) (lf 135804250415303) (lf 135804250415303))) (node (node (lf 96217938911371) (lf 1007675) (lf 8191048004439824875540) (lf 96217938911371)) (node (lf 11611234467) (lf 918828887084204039) (lf 7969930291925018607676) (lf 11611234467)) (node (lf 14161584323) (lf 9150611975841031946284) (lf 14161584323) (lf 14161584323)) (node (lf 6376054863) (lf 1130491477735243802) (lf 6376054863) (lf 6376054863))) (node (node (lf 1253401) (lf 3227925) (lf 8117414151631694954518) (lf 1253401)) (node (lf 12148170899) (lf 1135009369739460666) (lf 12148170899) (lf 12148170899)) (node (lf 13758980291) (lf 9150512901047276126260) (lf 13758980291) (lf 13758980291)) (node (lf 107598678076773038304280644) (lf 124807320944688) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 990895282853200020) (lf 3522875) (lf 7231871362397781671968) (lf 990895282853200020)) (node (lf 12953526441) (lf 1135024762902249558) (lf 12953526441) (lf 12953526441)) (node (lf 8781587041621250719886) (lf 8486529200181396406336) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 1859787) (lf 6051171644292049518604) (lf 1859787) (lf 1859787))))) (node (node (node (node (lf 155659) (lf 16980484301) (lf 720652909414711308) (lf 155659)) (node (lf 52231030431771) (lf 3457359) (lf 7010609512704666730528) (lf 52231030431771)) (node (lf 105016045559987) (lf 1135032459349426276) (lf 105016045559987) (lf 105016045559987)) (node (lf 1794259) (lf 9372062994310682837068) (lf 1794259) (lf 1794259))) (node (node (lf 1646745) (lf 16712114357) (lf 7305631307199385174030) (lf 1646745)) (node (lf 125905692598437) (lf 3539327) (lf 8191237165519779430438) (lf 125905692598437)) (node (lf 17114325179) (lf 9371927861033094037534) (lf 17114325179) (lf 17114325179)) (node (lf 136903762043033) (lf 1022399588314824718) (lf 136903762043033) (lf 136903762043033))) (node (node (lf 9731956877) (lf 8523604031) (lf 8191210134026410508308) (lf 9731956877)) (node (lf 130304812884133) (lf 963865983540641799) (lf 8191327254005001420868) (lf 130304812884133)) (node (lf 56630687948871) (lf 9297996778346138517550) (lf 56630687948871) (lf 56630687948871)) (node (lf 122610245034143) (lf 1130507970812559392) (lf 122610245034143) (lf 122610245034143))) (node (node (lf 14564139161) (lf 3277089) (lf 6789122479731647971354) (lf 14564139161)) (node (lf 103916265447573) (lf 1026926274868150277) (lf 103916265447573) (lf 103916265447573)) (node (lf 100344827939109294114897932) (lf 8043645209526441345082) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 131407277777063) (lf 1044959920468590648) (lf 131407277777063) (lf 131407277777063)))) (node (node (node (lf 1597579) (lf 17114718415) (lf 990868890009862156) (lf 1597579)) (node (lf 122606352326799) (lf 3539291) (lf 7969885240535582031904) (lf 122606352326799)) (node (lf 68723570860077) (lf 1135043454599921784) (lf 68723570860077) (lf 68723570860077)) (node (lf 16443449541) (lf 9371927891819419615318) (lf 16443449541) (lf 16443449541))) (node (node (lf 11476885643) (lf 16712130775) (lf 7674674275065304383502) (lf 11476885643)) (node (lf 15503532199) (lf 864777998799732766) (lf 891817184522125360) (lf 15503532199)) (node (lf 4362592313) (lf 7600869300864496861228) (lf 4362592313) (lf 4362592313)) (node (lf 122610245001371) (lf 1022439170734014478) (lf 122610245001371) (lf 122610245001371))) (node (node (lf 12013756563) (lf 8389599297) (lf 7674539171474529533974) (lf 12013756563)) (node (lf 91277957943849737030778894) (lf 864790088797028359) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 8486466157489704943750) (lf 9371927869829187059758) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 778329) (lf 1130506871569350692) (lf 778329) (lf 778329))) (node (node (lf 102815008776339) (lf 3440941) (lf 7010591495007622332442) (lf 102815008776339)) (node (lf 16577405095) (lf 1144019867394883648) (lf 16577405095) (lf 16577405095)) (node (lf 8707854107422429315212) (lf 9371972912422530613306) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 15638257833) (lf 1022431477776384068) (lf 15638257833) (lf 15638257833)))) (node (node (node (lf 188423) (lf 974931) (lf 8191327223218675843084) (lf 188423)) (node (lf 1318945) (lf 3506535) (lf 855774093315014692) (lf 1318945)) (node (lf 106115557138605) (lf 9297942726354516951070) (lf 106115557138605) (lf 106115557138605)) (node (lf 52232641470535) (lf 9371981942711529554020) (lf 52232641470535) (lf 52232641470535))) (node (node (lf 43432789811215) (lf 136905641238713) (lf 8191291195521168441358) (lf 43432789811215)) (node (lf 11342766245) (lf 1134993976576671774) (lf 8117423177522647384120) (lf 11342766245)) (node (lf 106115691389089) (lf 9150449846254446313516) (lf 106115691389089) (lf 106115691389089)) (node (lf 139103053766861) (lf 1022407285433204758) (lf 139103053766861) (lf 139103053766861))) (node (node (lf 1237015) (lf 3195149) (lf 8191102048734865047574) (lf 1237015)) (node (lf 91880723694654925561987088) (lf 864793387331960837) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 14027399365) (lf 7600923348458071916596) (lf 14027399365) (lf 14027399365)) (node (lf 1859683) (lf 1130507971215212582) (lf 1859683) (lf 1859683))) (node (node (lf 10805747853) (lf 3473717) (lf 8117504225823265783834) (lf 10805747853)) (node (lf 66524279119913) (lf 1117005966212005966) (lf 66524279119913) (lf 66524279119913)) (node (lf 114912858267791) (lf 9150512907644345892928) (lf 114912858267791) (lf 114912858267791)) (node (lf 1007659) (lf 1130525566220091472) (lf 1007659) (lf 1007659)))) (node (node (node (lf 598041) (lf 2056403) (lf 8117243010447808053262) (lf 598041)) (node (lf 12013838499) (lf 3252619) (lf 7969930278730879074340) (lf 12013838499)) (node (lf 69823216705583) (lf 8486367051903113101342) (lf 69823216705583) (lf 69823216705583)) (node (lf 118211661586583) (lf 1130494775330652172) (lf 118211661586583) (lf 118211661586583))) (node (node (lf 6420178585566483398790) (lf 2056379) (lf 7231844334202947633172) (lf 6420178585566483398790)) (node (lf 12550791339) (lf 1026915279751708679) (lf 8191327249606954909756) (lf 12550791339)) (node (lf 1613893) (lf 9371981911925203976236) (lf 1613893) (lf 1613893)) (node (lf 6375989279) (lf 1022424877887946778) (lf 6375989279) (lf 6375989279))) (node (node (lf 5972893719) (lf 3162391) (lf 8117423158830949711894) (lf 5972893719)) (node (lf 12550824099) (lf 918839882200645637) (lf 12550824099) (lf 12550824099)) (node (lf 14698537163) (lf 9298122882434240004148) (lf 14698537163) (lf 14698537163)) (node (lf 130307766132901) (lf 124808529051696) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 1302559) (lf 3162431) (lf 828750296124882976) (lf 1302559)) (node (lf 16711622809) (lf 1026940570734198874) (lf 16711622809) (lf 16711622809)) (node (lf 1712209) (lf 9150620994035402981440) (lf 1712209) (lf 1712209)) (node (lf 1663147) (lf 7969633027961332547596) (lf 1663147) (lf 1663147))))) (node (node (node (node (lf 548899) (lf 7449927759) (lf 8117288045344570212364) (lf 548899)) (node (lf 52231030431759) (lf 3244369) (lf 8117414157129253093408) (lf 52231030431759)) (node (lf 105015911211163) (lf 1117019159478976517) (lf 105015911211163) (lf 105015911211163)) (node (lf 14430134467) (lf 9371909873022863589454) (lf 14430134467) (lf 14430134467))) (node (node (lf 1006739467) (lf 2007269) (lf 8191075022739054264334) (lf 1006739467)) (node (lf 8412526037914533249156) (lf 112159112134663) (lf 8191345251910836518950) (lf 8412526037914533249156)) (node (lf 12819226783) (lf 9371981904228622581790) (lf 12819226783) (lf 12819226783)) (node (lf 1794139) (lf 1022407284896333838) (lf 1794139) (lf 1794139))) (node (node (lf 14026940557) (lf 1148555360443678942) (lf 7969930269934786052116) (lf 14026940557)) (node (lf 1062944631225090188) (lf 1035923578652311559) (lf 8191291226307494019142) (lf 1062944631225090188)) (node (lf 98531217821735768226848774) (lf 8412580084404233699374) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 140202699579551) (lf 1022431475360464928) (lf 140202699579551) (lf 140202699579551))) (node (node (lf 50031738707987) (lf 3227941) (lf 7674566195271317061658) (lf 50031738707987)) (node (lf 9002857885867424759972) (lf 1035933474257108997) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 121509793849485) (lf 9298023806540972556346) (lf 121509793849485) (lf 121509793849485)) (node (lf 9076870068535266394278) (lf 1022435875286089788) (lf 9076870068535266394278) (lf 9076870068535266394278)))) (node (node (node (lf 7158066364012550996100) (lf 15906709713) (lf 8117396131735627300876) (lf 7158066364012550996100)) (node (lf 105014032031887) (lf 3375457) (lf 8117504229121800667168) (lf 105014032031887)) (node (lf 68723570810925) (lf 1144052852273938437) (lf 68723570810925) (lf 68723570810925)) (node (lf 16443482261) (lf 9371981935014948159574) (lf 16443482261) (lf 16443482261))) (node (node (lf 42334217707533) (lf 2089207) (lf 7969840194643703595022) (lf 42334217707533)) (node (lf 8486285992611741450374) (lf 963857190602063902) (lf 936856480001851440) (lf 8486285992611741450374)) (node (lf 35738222010417) (lf 9297969755648862617644) (lf 35738222010417) (lf 35738222010417)) (node (lf 9224371956933029609626) (lf 1022407285298987028) (lf 9224371956933029609626) (lf 9224371956933029609626))) (node (node (lf 1243006692703223812) (lf 3162371) (lf 6789122477532624715798) (lf 1243006692703223812)) (node (lf 131403384938639) (lf 963869285364187188) (lf 131403384938639) (lf 131403384938639)) (node (lf 5973286983) (lf 9371981913024715604014) (lf 5973286983) (lf 5973286983)) (node (lf 778273) (lf 1022425978070679588) (lf 778273) (lf 778273))) (node (node (lf 120409073868939) (lf 3408175) (lf 7674692296060883664922) (lf 120409073868939)) (node (lf 12013854871) (lf 1026932874287022156) (lf 12013854871) (lf 12013854871)) (node (lf 44535523106831) (lf 9372062984415078187066) (lf 44535523106831) (lf 44535523106831)) (node (lf 136904835899593) (lf 1022439174357893188) (lf 136904835899593) (lf 136904835899593)))) (node (node (node (lf 1237127) (lf 679987) (lf 5903624714399380570126) (lf 1237127)) (node (lf 10805829785) (lf 3441003) (lf 8117396144929766834212) (lf 10805829785)) (node (lf 12685058221) (lf 9150395795362336374814) (lf 12685058221) (lf 12685058221)) (node (lf 103367511432038939215151126) (lf 9298276032309361573990) (lf 103367511432038939215151126) (lf 103367511432038939215151126))) (node (node (lf 81605370723237347941498886) (lf 1121531563521802424) (lf 5903633724897170210836) (lf 81605370723237347941498886)) (node (lf 15637749925) (lf 783720902088310828) (lf 8191246182614638837816) (lf 15637749925)) (node (lf 869299194305118368) (lf 9298077842039919706156) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 1810637) (lf 1022424877619511318) (lf 1810637) (lf 1810637))) (node (node (lf 10256777027746147745798) (lf 3326221) (lf 6936804516513626652694) (lf 10256777027746147745798)) (node (lf 11215908654132547092496) (lf 927843786880041018) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 15638077641) (lf 9150449850652492824628) (lf 15638077641) (lf 15638077641)) (node (lf 1876195) (lf 1022435873809694758) (lf 1876195) (lf 1876195))) (node (node (lf 14832377997) (lf 3227961) (lf 8560280126788628873242) (lf 14832377997)) (node (lf 11511308769138242387992) (lf 1144027563976278094) (lf 11511308769138242387992) (lf 11511308769138242387992)) (node (lf 122609439695047) (lf 8412679173491640680512) (lf 122609439695047) (lf 122609439695047)) (node (lf 1941731) (lf 1022439175700070488) (lf 1941731) (lf 1941731)))) (node (node (node (lf 1187975) (lf 1728691) (lf 6789095451536813932558) (lf 1187975)) (node (lf 1351717) (lf 3219847) (lf 8191327236412815376420) (lf 1351717)) (node (lf 12953575611) (lf 8043699237328807100446) (lf 12953575611) (lf 12953575611)) (node (lf 8191327264458147414166) (lf 1022421578413490188) (lf 8191327264458147414166) (lf 8191327264458147414166))) (node (node (lf 7600842271574514024582) (lf 114852565098911132447113276) (lf 8191075026037589147668) (lf 7600842271574514024582)) (node (lf 6862972516324592599178) (lf 1135001673023848492) (lf 8191237178713918963774) (lf 6862972516324592599178)) (node (lf 11953940561512800755716) (lf 6862999539014284247086) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 52232909938719) (lf 1022439171539320858) (lf 52232909938719) (lf 52232909938719))) (node (node (lf 3825475609) (lf 3326231) (lf 8117450180428713984022) (lf 3825475609)) (node (lf 33538661834773) (lf 927847081589604357) (lf 33538661834773) (lf 33538661834773)) (node (lf 1679437) (lf 9371927873127721943092) (lf 1679437) (lf 1679437)) (node (lf 134705543946405) (lf 124809468690480) (lf 134705543946405) (lf 134705543946405))) (node (node (lf 52229017165851) (lf 3227973) (lf 936836688792387616) (lf 52229017165851)) (node (lf 136901614280873) (lf 1117012563415990362) (lf 136901614280873) (lf 136901614280873)) (node (lf 14027448525) (lf 9372062987713613070400) (lf 14027448525) (lf 14027448525)) (node (lf 7315693645) (lf 5682272791614206427148) (lf 7315693645) (lf 7315693645))))) (node (node (node (node (lf 1335429) (lf 7449731119) (lf 7231862344203410636812) (lf 1335429)) (node (lf 88521357615255) (lf 3473751) (lf 7969849211738563002400) (lf 88521357615255)) (node (lf 9224218816401005428890) (lf 1135033558256893959) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 14832836819) (lf 9298185947122674466894) (lf 14832836819) (lf 14832836819))) (node (node (lf 1812062219) (lf 8523817079) (lf 8191102044336818536462) (lf 1812062219)) (node (lf 10846892702916925472774) (lf 138547391594503) (lf 990893079265738800) (lf 10846892702916925472774)) (node (lf 9371810785588751483038) (lf 6641611587432091074604) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 104576584825608357357961242) (lf 1022418280012775438) (lf 104576584825608357357961242) (lf 104576584825608357357961242))) (node (node (lf 1543675923) (lf 9408965512754617893054) (lf 8191345242015231868948) (lf 1543675923)) (node (lf 1433647) (lf 1135002771930857479) (lf 8560262136579375169606) (lf 1433647)) (node (lf 118211393151171) (lf 8043699246124900122670) (lf 118211393151171) (lf 118211393151171)) (node (lf 1144036915530088606) (lf 1130524463487221792) (lf 1144036915530088606) (lf 1144036915530088606))) (node (node (lf 10671579275) (lf 3162407) (lf 8117306067439661121562) (lf 10671579275)) (node (lf 9002857885867424645268) (lf 1116998269630611520) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 121510062301325) (lf 8412643141396086767674) (lf 121510062301325) (lf 121510062301325)) (node (lf 57731273498697) (lf 1130525564877914172) (lf 57731273498697) (lf 57731273498697)))) (node (node (node (lf 303109) (lf 15973843152) (lf 8191201122429109239820) (lf 303109)) (node (lf 122606218043535) (lf 3424613) (lf 8560262115688654241824) (lf 122606218043535)) (node (lf 12953559227) (lf 6641602572536254922782) (lf 12953559227) (lf 12953559227)) (node (lf 1098999269854691476) (lf 9298185953719744233562) (lf 1098999269854691476) (lf 1098999269854691476))) (node (node (lf 11610988683) (lf 2039929) (lf 8117423154432903200782) (lf 11610988683)) (node (lf 3825541159) (lf 1026907585385365534) (lf 990906273405468720) (lf 3825541159)) (node (lf 4362575921) (lf 9150422824656682041388) (lf 4362575921) (lf 4362575921)) (node (lf 6241869901) (lf 1022420479438716948) (lf 6241869901) (lf 6241869901))) (node (node (lf 10268876947) (lf 3383707) (lf 7305631311597431685142) (lf 10268876947)) (node (lf 1071952929991475342) (lf 1035926877187244037) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 7047028805) (lf 7084387492795500675124) (lf 7047028805) (lf 7047028805)) (node (lf 761937) (lf 1022439172210409508) (lf 761937) (lf 761937))) (node (node (lf 12684894363) (lf 3178801) (lf 7231979445490303877146) (lf 12684894363)) (node (lf 855785096216887446) (lf 1117004866834595916) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 100949364644900102929465414) (lf 8043699256020504772672) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 9150634525732254580904) (lf 1022435875957178438) (lf 9150634525732254580904) (lf 9150634525732254580904)))) (node (node (node (lf 139271) (lf 2007267) (lf 5903633721598635327502) (lf 139271)) (node (lf 106113677910161) (lf 3285391) (lf 7969840206738331500580) (lf 106113677910161)) (node (lf 1564735) (lf 7527109338470707314718) (lf 1564735) (lf 1564735)) (node (lf 119311441748119) (lf 1022395190134030348) (lf 119311441748119) (lf 119311441748119))) (node (node (lf 113809185431691) (lf 2056315) (lf 8117243013746342936596) (lf 113809185431691)) (node (lf 3154485291) (lf 837764092583575559) (lf 8191327247407931654200) (lf 3154485291)) (node (lf 1597507) (lf 9298086849239174463532) (lf 1597507) (lf 1597507)) (node (lf 6376087639) (lf 1022438071759241238) (lf 6376087639) (lf 6376087639))) (node (node (lf 10671546515) (lf 3260687) (lf 8191183113528157863958) (lf 10671546515)) (node (lf 3959840787) (lf 1026922978682372154) (lf 3959840787) (lf 3959840787)) (node (lf 6107537483) (lf 9150503893848021368884) (lf 6107537483) (lf 6107537483)) (node (lf 1876069) (lf 124806918242352) (lf 1876069) (lf 1876069))) (node (node (lf 14832607381) (lf 3391803) (lf 7231862355198526914592) (lf 14832607381)) (node (lf 12953526453) (lf 1035945571099918422) (lf 12953526453) (lf 12953526453)) (node (lf 131405532684431) (lf 8412697187890150195264) (lf 131405532684431) (lf 131405532684431)) (node (lf 1958115) (lf 1130525567025397852) (lf 1958115) (lf 1958115)))) (node (node (node (lf 1187973) (lf 8121131109) (lf 7674539167076483022862) (lf 1187973)) (node (lf 88255274378863047984037892) (lf 3473789) (lf 8191183122324250886182) (lf 88255274378863047984037892)) (node (lf 12953575599) (lf 8486430102297896402974) (lf 12953575599) (lf 12953575599)) (node (lf 9076798001593970114710) (lf 1022431474018287628) (lf 9076798001593970114710) (lf 9076798001593970114710))) (node (node (lf 3288473615) (lf 1139548160517701820) (lf 8191102047635353419796) (lf 3288473615)) (node (lf 33538393350157) (lf 810743599364210734) (lf 8117504245614475083838) (lf 33538393350157)) (node (lf 13758963909) (lf 9371756733043346669614) (lf 13758963909) (lf 13758963909)) (node (lf 69825364418639) (lf 1022408385615937568) (lf 69825364418639) (lf 69825364418639))) (node (node (lf 10805780631) (lf 3277083) (lf 8117504223624242528278) (lf 10805780631)) (node (lf 33538661720085) (lf 963875879145439237) (lf 33538661720085) (lf 33538661720085)) (node (lf 51132727140421) (lf 9298194940028278063156) (lf 51132727140421) (lf 51132727140421)) (node (lf 9003056068993060733092) (lf 1130506872911527992) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 34636831121423) (lf 3260743) (lf 6936804522011184791584) (lf 34636831121423)) (node (lf 9150449853405299277976) (lf 1144034161046044762) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 14027432081) (lf 9298122895628379537484) (lf 14027432081) (lf 14027432081)) (node (lf 7315497005) (lf 7674521151578461880332) (lf 7315497005) (lf 7315497005)))))) (node (node (node (node (node (lf 155655) (lf 16980484325) (lf 8117261023746805940236) (lf 155655)) (node (lf 52228882915351) (lf 3490125) (lf 7969822190140798730272) (lf 52228882915351)) (node (lf 94905178124558541550600218) (lf 1117018060839911524) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 5839151123) (lf 9371972922318135263308) (lf 5839151123) (lf 5839151123))) (node (node (lf 1384593) (lf 16980582645) (lf 6936696425724523053070) (lf 1384593)) (node (lf 125905692565667) (lf 3441023) (lf 7305766428382346068006) (lf 125905692565667)) (node (lf 140200686117023) (lf 9371909846634584522782) (lf 140200686117023) (lf 140200686117023)) (node (lf 14564384969) (lf 1130525561656688652) (lf 14564384969) (lf 14564384969))) (node (node (lf 3288604689) (lf 8523800639) (lf 8117414150532183326740) (lf 3288604689)) (node (lf 95119232770189) (lf 864786795026972718) (lf 8560289153779092930622) (lf 95119232770189)) (node (lf 1630279) (lf 8043618181331607306286) (lf 1630279) (lf 1630279)) (node (lf 140202699612375) (lf 1022420480244023328) (lf 140202699612375) (lf 140202699612375))) (node (node (lf 14563877013) (lf 3178785) (lf 8560280124589605617686) (lf 14563877013)) (node (lf 93091568025198314593222676) (lf 981890280809250880) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 100344237589254090412032012) (lf 7527136375461634375738) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 108203214782563847118798918) (lf 1022438074040942648) (lf 108203214782563847118798918) (lf 108203214782563847118798918)))) (node (node (node (lf 1597575) (lf 17114718439) (lf 882782497342357516) (lf 1597575)) (node (lf 105014166282391) (lf 3440987) (lf 8117450185926272122912) (lf 105014166282391)) (node (lf 68723839311931) (lf 1144040758250029158) (lf 68723839311931) (lf 68723839311931)) (node (lf 14161584277) (lf 9372062995410194464846) (lf 14161584277) (lf 14161584277))) (node (node (lf 10403045515) (lf 7986798679) (lf 999877188910448654) (lf 10403045515)) (node (lf 11342766243) (lf 810734803405406238) (lf 990895278289027120) (lf 11342766243)) (node (lf 4362592317) (lf 6862999537914772619308) (lf 4362592317) (lf 4362592317)) (node (lf 122610379350219) (lf 1022435872199081998) (lf 122610379350219) (lf 122610379350219))) (node (node (lf 10403111059) (lf 8523817025) (lf 6936669408524805292054) (lf 10403111059)) (node (lf 61026184060943) (lf 837768495663366196) (lf 8560262142076933308496) (lf 61026184060943)) (node (lf 8486430125394151096454) (lf 9298122879135705120814) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 778333) (lf 124805575999524) (lf 778333) (lf 778333))) (node (node (lf 12550627467) (lf 3326247) (lf 990876586591256602) (lf 12550627467)) (node (lf 12819308695) (lf 1135012667535654919) (lf 12819308695) (lf 12819308695)) (node (lf 8117504253868195217548) (lf 9298140900131284402234) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 136904835916005) (lf 1022439173955239998) (lf 136904835916005) (lf 136904835916005)))) (node (node (node (lf 1613957) (lf 958547) (lf 8191237151226128269324) (lf 1613957)) (node (lf 8191210140627843104910) (lf 3408231) (lf 8191102056431446442020) (lf 8191210140627843104910)) (node (lf 12685107373) (lf 6641611579735509680158) (lf 12685107373) (lf 12685107373)) (node (lf 52232775721031) (lf 9372063002007264231514) (lf 52232775721031) (lf 52232775721031))) (node (node (lf 13758734477) (lf 136905775456473) (lf 8117459183229922230286) (lf 13758734477)) (node (lf 3825606697) (lf 1116979578067157022) (lf 7674692312553558081592) (lf 3825606697)) (node (lf 4362477601) (lf 8043645201829859950636) (lf 4362477601) (lf 4362477601)) (node (lf 14832853197) (lf 1022439171136667668) (lf 14832853197) (lf 14832853197))) (node (node (lf 12147957909) (lf 3293449) (lf 8191093041535610290198) (lf 12147957909)) (node (lf 35737416622125) (lf 1144013270325116980) (lf 35737416622125) (lf 35737416622125)) (node (lf 14027399367) (lf 9297996781644673400884) (lf 14027399367) (lf 14027399367)) (node (lf 729121) (lf 1130504672680280102) (lf 729121) (lf 729121))) (node (node (lf 12684845197) (lf 3375413) (lf 8117459189826991996954) (lf 12684845197)) (node (lf 1107989973884518550) (lf 981897977524863054) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 122609573945547) (lf 7896134310629814681664) (lf 122609573945547) (lf 122609573945547)) (node (lf 909355) (lf 1022435876628267088) (lf 909355) (lf 909355)))) (node (node (node (lf 335889) (lf 2023635) (lf 7231799294908138962958) (lf 335889)) (node (lf 2617548835) (lf 3473779) (lf 8117423166527531106340) (lf 2617548835)) (node (lf 69823350956079) (lf 7896071241543333707806) (lf 69823350956079) (lf 69823350956079)) (node (lf 119311441649815) (lf 1130491476795719692) (lf 119311441649815) (lf 119311441649815))) (node (node (lf 113810124955787) (lf 2072827) (lf 6051252713483388846100) (lf 113810124955787)) (node (lf 12550774955) (lf 927836090298646572) (lf 8117504244514963456060) (lf 12550774955)) (node (lf 13624729795) (lf 9298185928430976794668) (lf 13624729795) (lf 13624729795)) (node (lf 8523604055) (lf 1022407285701640218) (lf 8523604055) (lf 8523604055))) (node (node (lf 1677910037) (lf 3277077) (lf 8191201127926667378710) (lf 1677910037)) (node (lf 1532083) (lf 1144016568860000314) (lf 1532083) (lf 1532083)) (node (lf 14698520779) (lf 9298086853637220974644) (lf 14698520779) (lf 14698520779)) (node (lf 107598678076773038304280612) (lf 138001460478000) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 990895282853200012) (lf 3195197) (lf 7305658338692754096160) (lf 990895282853200012)) (node (lf 12953526425) (lf 1144031962022789206) (lf 12953526425) (lf 12953526425)) (node (lf 8781650092566125297806) (lf 9150611986836148224064) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1859755) (lf 639588116121894924) (lf 1859755) (lf 1859755))))) (node (node (node (node (lf 286731) (lf 16980484269) (lf 7010483400919983849484) (lf 286731)) (node (lf 34636696838159) (lf 3490127) (lf 7231970441589584003104) (lf 34636696838159)) (node (lf 105016045559979) (lf 1135032459483644004) (lf 105016045559979) (lf 105016045559979)) (node (lf 1728707) (lf 9372081008709192351820) (lf 1728707) (lf 1728707))) (node (node (lf 1646761) (lf 16980549861) (lf 7674566188674247294990) (lf 1646761)) (node (lf 125906229502117) (lf 3309953) (lf 8191246172719034187814) (lf 125906229502117)) (node (lf 105015911243935) (lf 9298185920734395400222) (lf 105015911243935) (lf 105015911243935)) (node (lf 16711885001) (lf 1022401787338113038) (lf 16711885001) (lf 16711885001))) (node (node (lf 10805715087) (lf 115457101795695841518534718) (lf 8117450179329202356244) (lf 10805715087)) (node (lf 130303739076749) (lf 981880385204600878) (lf 8191345268403510935620) (lf 130303739076749)) (node (lf 98530627489893313900199942) (lf 9371783754641110941742) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 140202699612319) (lf 1022424878290599968) (lf 140202699612319) (lf 140202699612319))) (node (node (lf 1269787) (lf 3293473) (lf 6936696432321592819738) (lf 1269787)) (node (lf 101716973625493) (lf 1026926277083037760) (lf 101716973625493) (lf 101716973625493)) (node (lf 114912724082885) (lf 8412580091001303466042) (lf 114912724082885) (lf 114912724082885)) (node (lf 128108608413863) (lf 1022424880169648188) (lf 128108608413863) (lf 128108608413863)))) (node (node (node (lf 1335443) (lf 17114718383) (lf 999876089398820876) (lf 1335443)) (node (lf 122608365609119) (lf 3244381) (lf 8117459193125526880288) (lf 122608365609119)) (node (lf 35738221977645) (lf 1144050653720461432) (lf 35738221977645) (lf 35738221977645)) (node (lf 14564237461) (lf 9298185951520720978006) (lf 14564237461) (lf 14564237461))) (node (node (lf 13624369291) (lf 2040055) (lf 8191183109130111352846) (lf 13624369291)) (node (lf 11745419427) (lf 864777994168942599) (lf 990896377800671280) (lf 11745419427)) (node (lf 35738356162593) (lf 8043591158634331406380) (lf 35738356162593) (lf 35738356162593)) (node (lf 120410684874907) (lf 1130525561790906382) (lf 120410684874907) (lf 120410684874907))) (node (node (lf 14161240211) (lf 1024065) (lf 8117261029244364079126) (lf 14161240211)) (node (lf 96218744414351) (lf 864790093561856052) (lf 96218744414351) (lf 96218744414351)) (node (lf 1646665) (lf 9298185929530488422446) (lf 1646665) (lf 1646665)) (node (lf 6376071201) (lf 1022421580024102948) (lf 6376071201) (lf 6376071201))) (node (node (lf 102815008776331) (lf 3457325) (lf 8117396139432208695322) (lf 102815008776331)) (node (lf 16577405079) (lf 1144019866924613639) (lf 16577405079) (lf 16577405079)) (node (lf 8707854109071898083468) (lf 9298194943326812946490) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16712016101) (lf 1022435875822960708) (lf 16712016101) (lf 16712016101)))) (node (node (node (lf 319495) (lf 974899) (lf 8191345237617185357836) (lf 319495)) (node (lf 2214846489) (lf 3342697) (lf 972867685371478052) (lf 2214846489)) (node (lf 12953559221) (lf 9371729702649489375262) (lf 12953559221) (lf 12953559221)) (node (lf 47834326425623) (lf 9298276031209849946212) (lf 47834326425623) (lf 47834326425623))) (node (node (lf 43433863667727) (lf 136904835801273) (lf 8191327224318187470862) (lf 43433863667727)) (node (lf 12416524455) (lf 1144001175697211422) (lf 8191210153817619808312) (lf 12416524455)) (node (lf 106115557171361) (lf 9298023798844391161900) (lf 106115557171361) (lf 106115557171361)) (node (lf 14832853197) (lf 124804636475414) (lf 14832853197) (lf 14832853197))) (node (node (lf 47830836387863) (lf 3244301) (lf 846759197344661526) (lf 47830836387863)) (node (lf 11215908654132681343016) (lf 864793391962521658) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 14564270277) (lf 7896071253637961613364) (lf 14564270277) (lf 14564270277)) (node (lf 827491) (lf 1022424878693253158) (lf 827491) (lf 827491))) (node (node (lf 12684894357) (lf 3522869) (lf 8191291202118238208026) (lf 12684894357)) (node (lf 66524279119897) (lf 1117005966346223694) (lf 66524279119897) (lf 66524279119897)) (node (lf 131406606508239) (lf 9298086860234290741312) (lf 131406606508239) (lf 131406606508239)) (node (lf 614443) (lf 1044959922079203408) (lf 614443) (lf 614443)))) (node (node (node (lf 598057) (lf 2056371) (lf 8191029986742780477454) (lf 598057)) (node (lf 11476983971) (lf 3408249) (lf 8117504231320823922724) (lf 11476983971)) (node (lf 69823216705567) (lf 9150449838557864919070) (lf 69823216705567) (lf 69823216705567)) (node (lf 122609976533143) (lf 124803965386764) (lf 122609976533143) (lf 122609976533143))) (node (node (lf 7600770206283894702214) (lf 2072701) (lf 7305631310497920057364) (lf 7600770206283894702214)) (node (lf 11745452171) (lf 1026915282100977708) (lf 8191345264005464424508) (lf 11745452171)) (node (lf 11953832472922519257092) (lf 9298276000423524368428) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 8523603999) (lf 1022425977399590938) (lf 8523603999) (lf 8523603999))) (node (node (lf 2214797333) (lf 3211543) (lf 8191210135125922136086) (lf 2214797333)) (node (lf 12550824083) (lf 918839886025949248) (lf 12550824083) (lf 12550824083)) (node (lf 13893197963) (lf 9371909858729212428340) (lf 13893197963) (lf 13893197963)) (node (lf 134705812644005) (lf 124809065988144) (lf 134705812644005) (lf 134705812644005))) (node (node (lf 18144022454295) (lf 3350935) (lf 846764694902800416) (lf 18144022454295)) (node (lf 106115288703145) (lf 1035947767908483077) (lf 106115288703145) (lf 106115288703145)) (node (lf 5436465229) (lf 9298194946625347829824) (lf 5436465229) (lf 5436465229)) (node (lf 9224444023323630321834) (lf 6051198665889813790732) (lf 9224444023323630321834) (lf 9224444023323630321834))))) (node (node (node (node (lf 77978150488493595035746308) (lf 7449927727) (lf 8191075021639542636556) (lf 77978150488493595035746308)) (node (lf 86441664369572614550798350) (lf 3342673) (lf 8191201133424225517600) (lf 86441664369572614550798350)) (node (lf 9224227824150620029098) (lf 1117019160485757030) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 14430134419) (lf 9150566958536455831630) (lf 14430134419) (lf 14430134419))) (node (node (lf 1812045835) (lf 16443547829) (lf 738668407435853838) (lf 1812045835)) (node (lf 8412526040113556504708) (lf 126452897726469) (lf 8560289140584953397286) (lf 8412526040113556504708)) (node (lf 17114325167) (lf 9298275992726942973982) (lf 17114325167) (lf 17114325167)) (node (lf 52233044189211) (lf 1022408384407977998) (lf 52233044189211) (lf 52233044189211))) (node (node (lf 14027071633) (lf 1148555360443678910) (lf 8117504222524730900500) (lf 14027071633)) (node (lf 1062952877763674252) (lf 1116988374025961518) (lf 8560226107782356140102) (lf 1062952877763674252)) (node (lf 118211393167559) (lf 9150449847353957941294) (lf 118211393167559) (lf 118211393167559)) (node (lf 140202699514015) (lf 1022435873407041568) (lf 140202699514015) (lf 140202699514015))) (node (node (lf 10404224882845061103626) (lf 3260709) (lf 7969714100451206758426) (lf 10404224882845061103626)) (node (lf 9002857885867424759956) (lf 1035933476337795136) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 121510062301381) (lf 9371810782835944980538) (lf 121510062301381) (lf 121510062301381)) (node (lf 9076870067985174806694) (lf 1130522266342981692) (lf 9076870067985174806694) (lf 9076870067985174806694)))) (node (node (node (lf 1089541) (lf 130857723298000) (lf 8191183108030599725068) (lf 1089541)) (node (lf 122606218076303) (lf 3408225) (lf 8191291205416773091360) (lf 122606218076303)) (node (lf 11658630518499585720364) (lf 1144052852743716988) (lf 11658630518499585720364) (lf 11658630518499585720364)) (node (lf 16443285653) (lf 9298276023513268551766) (lf 16443285653) (lf 16443285653))) (node (node (lf 9887652990688889487364) (lf 16577781975) (lf 8117414147233648443406) (lf 9887652990688889487364)) (node (lf 1384489) (lf 963857187447488519) (lf 990899676335603760) (lf 1384489)) (node (lf 35738222010401) (lf 9371756731943835041836) (lf 35738222010401) (lf 35738222010401)) (node (lf 9224362949183415074970) (lf 1022408384810631188) (lf 9224362949183415074970) (lf 9224362949183415074970))) (node (node (lf 10182836929063844724740) (lf 3416479) (lf 6936696430122569564182) (lf 10182836929063844724740)) (node (lf 131404458745999) (lf 981883680853491719) (lf 131404458745999) (lf 131404458745999)) (node (lf 7047028807) (lf 9298276001523035996206) (lf 7047028807) (lf 7047028807)) (node (lf 6241853521) (lf 1022431475628900388) (lf 6241853521) (lf 6241853521))) (node (node (lf 8043618172539877081226) (lf 3457327) (lf 7969840201240773361690) (lf 8043618172539877081226)) (node (lf 12819161239) (lf 1035940071326973957) (lf 12819161239) (lf 12819161239)) (node (lf 52232238784527) (lf 9372080998813587701818) (lf 52232238784527) (lf 52232238784527)) (node (lf 136904835899561) (lf 1130525565414785092) (lf 136904835899561) (lf 136904835899561)))) (node (node (node (lf 1368199) (lf 111830139851395718072385586) (lf 7674512145478718750734) (lf 1368199)) (node (lf 10805829777) (lf 3457387) (lf 7010609514903689986084) (lf 10805829777)) (node (lf 16980091061) (lf 9297969747952281223198) (lf 16980091061) (lf 16980091061)) (node (lf 103367511432038389123694614) (lf 9372063008604333998182) (lf 103367511432038389123694614) (lf 103367511432038389123694614))) (node (node (lf 81605370723245044590043142) (lf 9187586568371679461560) (lf 6789077440436839301140) (lf 81605370723245044590043142)) (node (lf 15637881001) (lf 810742499852582956) (lf 7969930289725995352120) (lf 15637881001)) (node (lf 106115624304800) (lf 9371864818334892130348) (lf 106115624304800) (lf 106115624304800)) (node (lf 2072797) (lf 1022425977131155478) (lf 2072797) (lf 2072797))) (node (node (lf 10671562903) (lf 3162383) (lf 7010591492808599076886) (lf 10671562903)) (node (lf 1466419) (lf 963872580610506759) (lf 1466419) (lf 1466419)) (node (lf 15638143177) (lf 9298023803242437673012) (lf 15638143177) (lf 15638143177)) (node (lf 1892579) (lf 1022438072832983078) (lf 1892579) (lf 1892579))) (node (node (lf 14832607393) (lf 3277113) (lf 738678303040503840) (lf 14832607393)) (node (lf 11511308765289616048152) (lf 1144027564110495822) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 113813078204559) (lf 9150548936441364922432) (lf 113813078204559) (lf 113813078204559)) (node (lf 2056429) (lf 1130525566756962392) (lf 2056429) (lf 2056429)))) (node (node (node (lf 1253511) (lf 9224480056518695862450) (lf 6936669404126758780942) (lf 1253511)) (node (lf 55528894308389) (lf 3375485) (lf 8191345250811324891172) (lf 55528894308389)) (node (lf 106115691405487) (lf 9298077834343338311710) (lf 106115691405487) (lf 106115691405487)) (node (lf 9076798002144061571222) (lf 1130507969470382092) (lf 9076798002144061571222) (lf 9076798002144061571222))) (node (node (lf 1187857) (lf 1139548161054703836) (lf 7010501419716539875348) (lf 1187857)) (node (lf 1417261) (lf 1135001673158066220) (lf 8117459209618201296958) (lf 1417261)) (node (lf 13758931139) (lf 7084360467899201519662) (lf 13758931139) (lf 13758931139)) (node (lf 69825364451407) (lf 1130525562596212762) (lf 69825364451407) (lf 69825364451407))) (node (node (lf 5972959257) (lf 3162395) (lf 8191237156723686408214) (lf 5972959257)) (node (lf 33538930286629) (lf 927847085280706624) (lf 33538930286629) (lf 33538930286629)) (node (lf 51132458688581) (lf 9150611980239078457396) (lf 51132458688581) (lf 51132458688581)) (node (lf 9003074085041039229124) (lf 138003608223792) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 18144022421519) (lf 3342661) (lf 972865486348222496) (lf 18144022421519)) (node (lf 136901614280857) (lf 1135026961791287386) (lf 136901614280857) (lf 136901614280857)) (node (lf 14027448521) (lf 9372081002112122585152) (lf 14027448521) (lf 14027448521)) (node (lf 7315693613) (lf 5903633720499123699724) (lf 7315693613) (lf 7315693613))))) (node (node (node (node (lf 1597573) (lf 1958119) (lf 7674584201973245181964) (lf 1597573)) (node (lf 88521357615247) (lf 3490135) (lf 8117423164328507850784) (lf 88521357615247)) (node (lf 9224227823600260169882) (lf 1135033558995271782) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 14564352197) (lf 9371972923417646891086) (lf 14564352197) (lf 14564352197))) (node (node (lf 9597722763) (lf 8121147495) (lf 846754799298150414) (lf 9597722763)) (node (lf 88859811084653856798556166) (lf 774706000279355399) (lf 999900278654697520) (lf 88859811084653856798556166)) (node (lf 1581121) (lf 6862972516317008347180) (lf 1581121) (lf 1581121)) (node (lf 104576584825608357357895706) (lf 1022420479036063758) (lf 104576584825608357357895706) (lf 104576584825608357357895706))) (node (node (lf 1812111379) (lf 8523849849) (lf 8560289130689348747284) (lf 1812111379)) (node (lf 34637904994343) (lf 1135002772669693998) (lf 8191345269503022563398) (lf 34637904994343)) (node (lf 127007486173379) (lf 9298077843139431333934) (lf 127007486173379) (lf 127007486173379)) (node (lf 1144036915530023070) (lf 1022439171941974048) (lf 1144036915530023070) (lf 1144036915530023070))) (node (node (lf 12550660251) (lf 3211559) (lf 8191093043734633545754) (lf 12550660251)) (node (lf 12819308723) (lf 1116998268757737479) (lf 12819308723) (lf 12819308723)) (node (lf 130306155323533) (lf 9298086856935755857978) (lf 130306155323533) (lf 130306155323533)) (node (lf 57731273498665) (lf 1044959920737026108) (lf 57731273498665) (lf 57731273498665)))) (node (node (node (lf 565253) (lf 15973810384) (lf 7231979437793722482700) (lf 565253)) (node (lf 122608365592727) (lf 3457381) (lf 8191345248612301635616) (lf 122608365592727)) (node (lf 139101174472891) (lf 6862963501421172195358) (lf 139101174472891) (lf 139101174472891)) (node (lf 1098997070428668052) (lf 9371972930014716657754) (lf 1098997070428668052) (lf 1098997070428668052))) (node (node (lf 13758472331) (lf 8121032761) (lf 8191210130727875624974) (lf 13758472331)) (node (lf 7046766631) (lf 1035914782559158279) (lf 999913472794427440) (lf 7046766631)) (node (lf 4362575905) (lf 9297996777246626889772) (lf 4362575905) (lf 4362575905)) (node (lf 8389369947) (lf 1022424877485293588) (lf 8389369947) (lf 8389369947))) (node (node (lf 10268876947) (lf 3178761) (lf 7674566193072293806102) (lf 10268876947)) (node (lf 1071961176664260750) (lf 1116991672560844852) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 5973352521) (lf 7527109350565335220276) (lf 5973352521) (lf 5973352521)) (node (lf 6241787937) (lf 1044959919126413348) (lf 6241787937) (lf 6241787937))) (node (node (lf 14832378011) (lf 3211569) (lf 7674701303260138422298) (lf 14832378011)) (node (lf 1107989974287270054) (lf 1135019265209892940) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 100948774286038799349235726) (lf 8412634137495366893632) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 893027) (lf 1022438074980466758) (lf 893027) (lf 893027)))) (node (node (node (lf 204807) (lf 2007251) (lf 675618012652552206) (lf 204807)) (node (lf 12953329817) (lf 3482023) (lf 8117414159328276348964) (lf 12953329817)) (node (lf 35738356244527) (lf 9297996769550045495326) (lf 35738356244527) (lf 35738356244527)) (node (lf 122610110881991) (lf 1022398488668962828) (lf 122610110881991) (lf 122610110881991))) (node (node (lf 96217938927759) (lf 1024123) (lf 8191029990041315360788) (lf 96217938927759)) (node (lf 3959791659) (lf 864785695381127212) (lf 8191345261806441168952) (lf 3959791659)) (node (lf 4765294659) (lf 9371873825534146887724) (lf 4765294659) (lf 4765294659)) (node (lf 6376087631) (lf 1022439171270885398) (lf 6376087631) (lf 6376087631))) (node (node (lf 14429642899) (lf 3293455) (lf 7010609507207108591638) (lf 14429642899)) (node (lf 1482931) (lf 1116994971095728186) (lf 1482931) (lf 1482931)) (node (lf 5167996939) (lf 9298077846437966217268) (lf 5167996939) (lf 5167996939)) (node (lf 57731139018789) (lf 138001057775664) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 14832607373) (lf 3440955) (lf 7969732118148251156512) (lf 14832607373)) (node (lf 12416622761) (lf 1117010364258517078) (lf 12416622761) (lf 12416622761)) (node (lf 131406606491791) (lf 9150566950839874437184) (lf 131406606491791) (lf 131406606491791)) (node (lf 2056431) (lf 1044959922884509788) (lf 2056431) (lf 2056431)))) (node (node (node (lf 1253509) (lf 8121131061) (lf 8117261024846317568014) (lf 1253509)) (node (lf 88255274414891845003001860) (lf 3506557) (lf 7674692302657953431590) (lf 88255274414891845003001860)) (node (lf 12953575583) (lf 9298086841542593069086) (lf 12953575583) (lf 12953575583)) (node (lf 1777753) (lf 1022435872064864268) (lf 1777753) (lf 1777753))) (node (node (lf 5435957263) (lf 9335178535360133824700) (lf 7674674278363839266836) (lf 5435957263)) (node (lf 33538124849165) (lf 810743599498428462) (lf 8191291221909447508030) (lf 33538124849165)) (node (lf 125907840344261) (lf 7084387489496965791790) (lf 125907840344261) (lf 125907840344261)) (node (lf 52232641437727) (lf 1130494776672829472) (lf 52232641437727) (lf 52232641437727))) (node (node (lf 12416393367) (lf 3408159) (lf 8191291199919214952470) (lf 12416393367)) (node (lf 93089501971846011145191444) (lf 963875882299736128) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 44535388872717) (lf 9371981916323250487348) (lf 44535388872717) (lf 44535388872717)) (node (lf 9003074083391570215076) (lf 1130507972423172152) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 52229017165839) (lf 3342663) (lf 7010591498306157215776) (lf 52229017165839)) (node (lf 1531963) (lf 1144034160575987719) (lf 1531963) (lf 1531963)) (node (lf 941365585509941392) (lf 9371909871923351961676) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 1941733) (lf 8117243009348296425484) (lf 1941733) (lf 1941733)))))) (node (node (node (node (node (lf 286727) (lf 15906676941) (lf 8191048000041778364428) (lf 286727)) (node (lf 34636696870927) (lf 3408207) (lf 8117396142730743578656) (lf 34636696870927)) (node (lf 94905178115550791936065562) (lf 1117018059967332359) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 6107586579) (lf 9298194953222417596492) (lf 6107586579) (lf 6107586579))) (node (node (lf 1646737) (lf 16712114405) (lf 7010483402019495477262) (lf 1646737)) (node (lf 125906229436579) (lf 3473791) (lf 7674701309857208188966) (lf 125906229436579)) (node (lf 12819325103) (lf 9150566932148176764958) (lf 12819325103) (lf 12819325103)) (node (lf 16711885015) (lf 1044959917515800588) (lf 16711885015) (lf 16711885015))) (node (node (lf 5436088337) (lf 8523735135) (lf 8191201126827155750932) (lf 5436088337)) (node (lf 103915460059277) (lf 918829990421299246) (lf 8191246189211708604484) (lf 103915460059277)) (node (lf 47834058006599) (lf 8412553062806469427246) (lf 47834058006599) (lf 47834058006599)) (node (lf 122610245099679) (lf 1130506871300915232) (lf 122610245099679) (lf 122610245099679))) (node (node (lf 12416458905) (lf 3211553) (lf 8560289131788860375062) (lf 12416458905)) (node (lf 103916265447603) (lf 981890277923356679) (lf 103916265447603) (lf 103916265447603)) (node (lf 100344827939109294114947084) (lf 7600923351756606799930) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 108203214782563847118798886) (lf 1022439173552586808) (lf 108203214782563847118798886) (lf 108203214782563847118798886)))) (node (node (node (lf 1204363) (lf 16040911055) (lf 936825693676109836) (lf 1204363)) (node (lf 122606352326807) (lf 3473755) (lf 8191237162221244547104) (lf 122606352326807)) (node (lf 33539064504365) (lf 1135043454465704056) (lf 33539064504365) (lf 33539064504365)) (node (lf 14832836805) (lf 9372081009808703979598) (lf 14832836805) (lf 14832836805))) (node (node (lf 11476787339) (lf 17114800375) (lf 6936804512115580141582) (lf 11476787339)) (node (lf 11745435815) (lf 837756396002066439) (lf 999902477677985840) (lf 11745435815)) (node (lf 35738356228145) (lf 7084360466799689891884) (lf 35738356228145) (lf 35738356228145)) (node (lf 122610379350171) (lf 990869989991612430) (lf 122610379350171) (lf 122610379350171))) (node (node (lf 12013723795) (lf 1040449) (lf 7010456384819777716246) (lf 12013723795)) (node (lf 34637770711055) (lf 864790088797028357) (lf 8191345275000580702288) (lf 34637770711055)) (node (lf 8486466154191170060422) (lf 9371909855430677545006) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 6376103969) (lf 1022418281489170468) (lf 6376103969) (lf 6376103969))) (node (node (lf 14698111115) (lf 3375405) (lf 999883785980215322) (lf 14698111115)) (node (lf 16577454265) (lf 1135012668274344000) (lf 16577454265) (lf 16577454265)) (node (lf 8707800064226900869260) (lf 9371927876426256826426) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16712016103) (lf 1130525565012131902) (lf 16712016103) (lf 16712016103)))) (node (node (node (lf 1105927) (lf 958515) (lf 8191246158425383026700) (lf 1105927)) (node (lf 8191210140627843072142) (lf 3424615) (lf 828752495148138532) (lf 8191210140627843072142)) (node (lf 139100906021037) (lf 6862972508620426952734) (lf 139100906021037) (lf 139100906021037)) (node (lf 52232775720983) (lf 9372081016405773746266) (lf 52232775720983) (lf 52232775720983))) (node (node (lf 7527046280383705464964) (lf 136905775456441) (lf 8191246159524894654478) (lf 7527046280383705464964)) (node (lf 7046832169) (lf 1134993976442454046) (lf 8117414170323392626744) (lf 7046832169)) (node (lf 106115691421881) (lf 8412580083304722071596) (lf 106115691421881) (lf 106115691421881)) (node (lf 16980353243) (lf 1022401787874983958) (lf 16980353243) (lf 16980353243))) (node (node (lf 1253525) (lf 3326217) (lf 7305658333195195957270) (lf 1253525)) (node (lf 26941189365777) (lf 1144013269854748679) (lf 26941189365777) (lf 26941189365777)) (node (lf 14564270279) (lf 9371783757939645825076) (lf 14564270279) (lf 14564270279)) (node (lf 663585) (lf 1022420480646676518) (lf 663585) (lf 663585))) (node (node (lf 14832328845) (lf 3391797) (lf 8191246166121964421146) (lf 14832328845)) (node (lf 1515577) (lf 1026933973664432206) (lf 1515577) (lf 1515577)) (node (lf 114912858300559) (lf 8043708263219759530048) (lf 114912858300559) (lf 114912858300559)) (node (lf 811083) (lf 1022438075651555408) (lf 811083) (lf 811083)))) (node (node (node (lf 598033) (lf 2023603) (lf 7305586271203111387150) (lf 598033)) (node (lf 11208532131) (lf 3506547) (lf 8191210142822503530532) (lf 11208532131)) (node (lf 69823350956063) (lf 8043645194133278556190) (lf 69823350956063) (lf 69823350956063)) (node (lf 122609976631495) (lf 1022407284762116108) (lf 122609976631495) (lf 122609976631495))) (node (node (lf 113811198697611) (lf 2089211) (lf 6789122476433113088020) (lf 113811198697611)) (node (lf 11611234443) (lf 963864887317676076) (lf 8191291220809935880252) (lf 11611234443)) (node (lf 14161600707) (lf 9371972904725949218860) (lf 14161600707) (lf 14161600707)) (node (lf 6376054815) (lf 1022420479841370138) (lf 6376054815) (lf 6376054815))) (node (node (lf 2214797335) (lf 3293461) (lf 7231979443291280621590) (lf 2214797335)) (node (lf 1466531) (lf 1144016568389681159) (lf 1466531) (lf 1466531)) (node (lf 13758980235) (lf 9371873829932193398836) (lf 13758980235) (lf 13758980235)) (node (lf 107598678076771388835266596) (lf 124807723647024) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 990895282450497676) (lf 3244349) (lf 7969741125347505913888) (lf 990895282450497676)) (node (lf 16711688377) (lf 1144031961552699399) (lf 16711688377) (lf 16711688377)) (node (lf 8781650092566125265038) (lf 9298185939426093072448) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 2056395) (lf 6936615359831718608908) (lf 2056395) (lf 2056395))))) (node (node (node (node (lf 548875) (lf 15906480301) (lf 7231844329804901122060) (lf 548875)) (node (lf 52228882882575) (lf 3539279) (lf 7674692299359418548256) (lf 52228882882575)) (node (lf 105016045559963) (lf 1144039658604183652) (lf 105016045559963) (lf 105016045559963)) (node (lf 1728659) (lf 8043744299713359953998) (lf 1728659) (lf 1728659))) (node (node (lf 7379454317793767374980) (lf 2072821) (lf 7969714093854136991758) (lf 7379454317793767374980)) (node (lf 6641602578041397330052) (lf 105562176487429) (lf 8191291208715307974694) (lf 6641602578041397330052)) (node (lf 140200551866543) (lf 9371972897029367824414) (lf 140200551866543) (lf 140200551866543)) (node (lf 16711884953) (lf 1022405085873045518) (lf 16711884953) (lf 16711884953))) (node (node (lf 14026940559) (lf 140204310257855) (lf 8191237155624174780436) (lf 14026940559)) (node (lf 130304812884109) (lf 981880382318559239) (lf 7969930297422576746566) (lf 130304812884109)) (node (lf 98531217785703672605851654) (lf 7527136368864564609070) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 140202699579599) (lf 1130511269347491872) (lf 140202699579599) (lf 140202699579599))) (node (node (lf 50029859659795) (lf 3178789) (lf 7010483408616565243930) (lf 50029859659795)) (node (lf 103915996881045) (lf 1026926274868150279) (lf 103915996881045) (lf 103915996881045)) (node (lf 121510062301387) (lf 8486367067296275890234) (lf 121510062301387) (lf 121510062301387)) (node (lf 131407143297191) (lf 1022425979681292348) (lf 131407143297191) (lf 131407143297191)))) (node (node (node (lf 1597587) (lf 16040714415) (lf 7231952416195958210572) (lf 1597587)) (node (lf 87421577519247) (lf 3293533) (lf 8191246169420499304480) (lf 87421577519247)) (node (lf 68723839311925) (lf 1144050653250650119) (lf 68723839311925) (lf 68723839311925)) (node (lf 16443449493) (lf 9371972927815693402198) (lf 16443449493) (lf 16443449493))) (node (node (lf 7453250302387237781643) (lf 17114783975) (lf 7010609502809062080526) (lf 7453250302387237781643)) (node (lf 15503515811) (lf 864777998933950494) (lf 999903577189630000) (lf 15503515811)) (node (lf 4362592305) (lf 8412526040109193527340) (lf 4362592305) (lf 4362592305)) (node (lf 9224371956933029675210) (lf 1044959917650018318) (lf 9224371956933029675210) (lf 9224371956933029675210))) (node (node (lf 7748434236364146507923) (lf 991297) (lf 8191048005539336503318) (lf 7748434236364146507923)) (node (lf 105015105904783) (lf 918833289090400308) (lf 105015105904783) (lf 105015105904783)) (node (lf 4899528773) (lf 9371972905825460846638) (lf 4899528773) (lf 4899528773)) (node (lf 778321) (lf 1130507971080994852) (lf 778321) (lf 778321))) (node (node (lf 120409073901723) (lf 3522861) (lf 8191183115727181119514) (lf 120409073901723)) (node (lf 12819259559) (lf 1144019867529101376) (lf 12819259559) (lf 12819259559)) (node (lf 1695823) (lf 9371981919621785370682) (lf 1695823) (lf 1695823)) (node (lf 15638241481) (lf 1130522266879852612) (lf 15638241481) (lf 15638241481)))) (node (node (node (lf 581639) (lf 811091) (lf 5534689832924518449166) (lf 581639)) (node (lf 4362346527) (lf 3359083) (lf 999889283538354212) (lf 4362346527)) (node (lf 12953559213) (lf 6862999530218191224862) (lf 12953559213) (lf 12953559213)) (node (lf 52232641372183) (lf 9372063007504822370404) (lf 52232641372183) (lf 52232641372183))) (node (node (lf 81604190059559036492267526) (lf 1121531563521933528) (lf 8191345238716696985614) (lf 81604190059559036492267526)) (node (lf 15637749927) (lf 1144001175226662919) (lf 7674728341350577111096) (lf 15637749927)) (node (lf 869299194305118368) (lf 9371810775139363586092) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 16980353243) (lf 1022418280549646358) (lf 16980353243) (lf 16980353243))) (node (node (lf 10256524826167014998022) (lf 3260685) (lf 990874387568001046) (lf 10256524826167014998022)) (node (lf 11215841098488869093392) (lf 864793387331960839) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 15638012101) (lf 8043645206227906461748) (lf 15638012101) (lf 15638012101)) (node (lf 843875) (lf 1022425978204897318) (lf 843875) (lf 843875))) (node (node (lf 14832378005) (lf 3178809) (lf 8191327230915257237530) (lf 14832378005)) (node (lf 11511056563710483300376) (lf 1135020364721520718) (lf 11511056563710483300376) (lf 11511056563710483300376)) (node (lf 122609573945487) (lf 9371873836529263165504) (lf 122609573945487) (lf 122609573945487)) (node (lf 109412288176133264657432618) (lf 1022438076188426328) (lf 109412288176133264657432618) (lf 109412288176133264657432618)))) (node (node (node (lf 79791760605869320014184452) (lf 1859795) (lf 5903651735997144842254) (lf 79791760605869320014184452)) (node (lf 12013887651) (lf 3449251) (lf 8191291207615796346916) (lf 12013887651)) (node (lf 69823216607263) (lf 9298023791147809767454) (lf 69823216607263) (lf 69823216607263)) (node (lf 135804116066455) (lf 1022418279878557708) (lf 135804116066455) (lf 135804116066455))) (node (node (lf 7600842263877932630150) (lf 8389500989) (lf 7674566191972782178324) (lf 7600842263877932630150)) (node (lf 12550758563) (lf 1035922479140667397) (lf 8560289152679581302844) (lf 12550758563)) (node (lf 97926681079912863791333380) (lf 9372062976718496792620) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 52232909938767) (lf 1022431474957811738) (lf 52232909938767) (lf 52232909938767))) (node (node (lf 3825410069) (lf 3227927) (lf 8560145016600784257046) (lf 3825410069)) (node (lf 1482805) (lf 918839882200645639) (lf 1482805) (lf 1482805)) (node (lf 14698504387) (lf 9150566944242804670516) (lf 14698504387) (lf 14698504387)) (node (lf 128108474179749) (lf 138003205521456) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 18144022454287) (lf 3547567) (lf 855771894291759136) (lf 18144022454287)) (node (lf 106115288703129) (lf 1035947770123173978) (lf 106115288703129) (lf 106115288703129)) (node (lf 5436465225) (lf 9371981922920320254016) (lf 5436465225) (lf 5436465225)) (node (lf 1941613) (lf 7231790286609372577804) (lf 1941613) (lf 1941613))))) (node (node (node (node (lf 1138821) (lf 8523735119) (lf 6936714439023520940044) (lf 1138821)) (node (lf 86441664369572614550765582) (lf 3408215) (lf 7231979448788838760480) (lf 86441664369572614550765582)) (node (lf 9224227824150620029082) (lf 1135033558256893957) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 14698569923) (lf 9298140911126400680014) (lf 14698569923) (lf 14698569923))) (node (node (lf 2885787659) (lf 2007221) (lf 6936714440123032567822) (lf 2885787659)) (node (lf 8412526040113757855876) (lf 136348368306183) (lf 846777889042399280) (lf 8412526040113757855876)) (node (lf 17114325151) (lf 9372062969021915398174) (lf 17114325151) (lf 17114325151)) (node (lf 52232909905995) (lf 1130494775464869902) (lf 52232909905995) (lf 52232909905995))) (node (node (lf 936836693155233932) (lf 1148555360443547838) (lf 8191291198819703324692) (lf 936836693155233932)) (node (lf 8707709974640019669132) (lf 1135002771930857477) (lf 8117540278809540624454) (lf 8707709974640019669132)) (node (lf 127007486189767) (lf 9298023799943902789678) (lf 127007486189767) (lf 127007486189767)) (node (lf 1144036915530088654) (lf 1130522264463933472) (lf 1144036915530088654) (lf 1144036915530088654))) (node (node (lf 10404368998033136959498) (lf 3309861) (lf 8117288053041151606810) (lf 10404368998033136959498)) (node (lf 9002839869819446395028) (lf 1035933476472012864) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 130306155323589) (lf 9298077849736501100602) (lf 130306155323589) (lf 130306155323589)) (node (lf 1908841) (lf 1022438074309378108) (lf 1908841) (lf 1908841)))) (node (node (node (lf 106501) (lf 15973843176) (lf 7674692288364302270476) (lf 106501)) (node (lf 122608365592731) (lf 3514795) (lf 8117540257918819696672) (lf 122608365592731)) (node (lf 106115557187765) (lf 1144052852273938439) (lf 106115557187765) (lf 106115557187765)) (node (lf 1098999269854691524) (lf 9372062999808240975958) (lf 1098999269854691524) (lf 1098999269854691524))) (node (node (lf 9887797105876965343236) (lf 2023655) (lf 8191201123528620867598) (lf 9887797105876965343236)) (node (lf 2751782949) (lf 981871586225405959) (lf 999907975236206640) (lf 2751782949)) (node (lf 4362575929) (lf 7084387488397454164012) (lf 4362575929) (lf 4362575929)) (node (lf 9224371956382669815962) (lf 124804502257684) (lf 9224371956382669815962) (lf 9224371956382669815962))) (node (node (lf 1243022085866012676) (lf 3514795) (lf 7010483406417541988374) (lf 1243022085866012676)) (node (lf 855780147877691534) (lf 1026919680013271092) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 5436416069) (lf 9372062977818008420398) (lf 5436416069) (lf 5436416069)) (node (lf 761945) (lf 1022435873675477028) (lf 761945) (lf 761945))) (node (node (lf 10805797013) (lf 3506479) (lf 8117414153830718210074) (lf 10805797013)) (node (lf 16577454231) (lf 1035940073541779532) (lf 16577454231) (lf 16577454231)) (node (lf 52232104534031) (lf 7600977398250670227520) (lf 52232104534031) (lf 52232104534031)) (node (lf 16712016073) (lf 1044959921273897028) (lf 16712016073) (lf 16712016073)))) (node (node (node (lf 1630343) (lf 2023669) (lf 8191020979543525720078) (lf 1630343)) (node (lf 12953329823) (lf 3506539) (lf 7231970443788607258660) (lf 12953329823)) (node (lf 16980091053) (lf 9371756724247253647390) (lf 16980091053) (lf 16980091053)) (node (lf 122610110882003) (lf 9372081023002843512934) (lf 122610110882003) (lf 122610110882003))) (node (node (lf 87420906365067) (lf 1121531562716496056) (lf 6936651393026784149524) (lf 87420906365067)) (node (lf 1044936279962468516) (lf 810742494416699399) (lf 8117504242315940200504) (lf 1044936279962468516)) (node (lf 106115624272032) (lf 8412643133699505373228) (lf 106115624272032) (lf 106115624272032)) (node (lf 16980353229) (lf 1022431474689376278) (lf 16980353229) (lf 16980353229))) (node (node (lf 118208171548823) (lf 3211535) (lf 7674674279463350894614) (lf 118208171548823)) (node (lf 3959857203) (lf 981886979388424199) (lf 3959857203) (lf 3959857203)) (node (lf 1663051) (lf 9371810779537410097204) (lf 1663051) (lf 1663051)) (node (lf 1859779) (lf 1130525563401519142) (lf 1859779) (lf 1859779))) (node (node (lf 12684796045) (lf 3309881) (lf 6789140497428692369440) (lf 12684796045)) (node (lf 11511308769138242289688) (lf 981902375571374166) (lf 11511308769138242289688) (lf 11511308769138242289688)) (node (lf 122609439694991) (lf 9298122889031309770816) (lf 122609439694991) (lf 122609439694991)) (node (lf 1941707) (lf 1044959922616074328) (lf 1941707) (lf 1941707)))) (node (node (node (lf 1384583) (lf 2007157) (lf 7010456380421731205134) (lf 1384583)) (node (lf 55528894341157) (lf 3416479) (lf 882796790993518630) (lf 55528894341157)) (node (lf 106115691405471) (lf 7896134291938117009438) (lf 106115691405471) (lf 106115691405471)) (node (lf 9076770979996205891734) (lf 1022424876948422668) (lf 9076770979996205891734) (lf 9076770979996205891734))) (node (node (lf 1140973581) (lf 1139548161054703804) (lf 7674584206371291693076) (lf 1140973581)) (node (lf 33538393350181) (lf 1144008872278605868) (lf 8191246185913173721150) (lf 33538393350181)) (node (lf 125907840311491) (lf 9150395804158429397038) (lf 125907840311491) (lf 125907840311491)) (node (lf 52232909873183) (lf 1022407286104293408) (lf 52232909873183) (lf 52232909873183))) (node (node (lf 5973155865) (lf 3195163) (lf 8117459187627968741398) (lf 5973155865)) (node (lf 33538930286613) (lf 927847081589604359) (lf 33538930286613) (lf 33538930286613)) (node (lf 42336231399437) (lf 9298185932829023305780) (lf 42336231399437) (lf 42336231399437)) (node (lf 9003074085041039229092) (lf 127558583386160) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 34636831121431) (lf 3162439) (lf 990879885126139936) (lf 34636831121431)) (node (lf 136902151184553) (lf 1135026961187028999) (lf 136902151184553) (lf 136902151184553)) (node (lf 14027448465) (lf 9298086866831360507980) (lf 14027448465) (lf 14027448465)) (node (lf 8389501005) (lf 7010438364923710062604) (lf 8389501005) (lf 8389501005))))) (node (node (node (node (lf 1138823) (lf 2089199) (lf 7969732107153134878732) (lf 1138823)) (node (lf 105014166282395) (lf 3227993) (lf 8191210140623480274976) (lf 105014166282395)) (node (lf 1548349) (lf 1144040757645852677) (lf 1548349) (lf 1548349)) (node (lf 14564352149) (lf 9298194954321929224270) (lf 14564352149) (lf 14564352149))) (node (node (lf 10403029131) (lf 8121147479) (lf 855761998687109134) (lf 10403029131)) (node (lf 10847144904496058220550) (lf 783713199668314119) (lf 855787287454646320) (lf 10847144904496058220550)) (node (lf 35738356260921) (lf 7084333445201925619756) (lf 35738356260921) (lf 35738356260921)) (node (lf 104576584816600607743361050) (lf 1130507969604599822) (lf 104576584816600607743361050) (lf 104576584816600607743361050))) (node (node (lf 1812127763) (lf 1040509) (lf 5903651740395191353366) (lf 1812127763)) (node (lf 26941189316623) (lf 1144009971790233646) (lf 8560289158177139441734) (lf 26941189316623)) (node (lf 127008023044291) (lf 9298086850338686091310) (lf 127008023044291) (lf 127008023044291)) (node (lf 1144036915261587614) (lf 1130525562998865952) (lf 1144036915261587614) (lf 1144036915261587614))) (node (node (lf 14698143899) (lf 3227943) (lf 8117315074638915878938) (lf 14698143899)) (node (lf 12416606375) (lf 1116998269764829248) (lf 12416606375) (lf 12416606375)) (node (lf 121509793800333) (lf 9371873833230728282170) (lf 121509793800333) (lf 121509793800333)) (node (lf 13282128667113555558440) (lf 1022424880303865918) (lf 13282128667113555558440) (lf 13282128667113555558440)))) (node (node (node (lf 1155205) (lf 15839592656) (lf 8117423153333391573004) (lf 1155205)) (node (lf 122608365592719) (lf 3506533) (lf 8560289137286418513952) (lf 122608365592719)) (node (lf 103916399665325) (lf 7084324430306089467934) (lf 103916399665325) (lf 103916399665325)) (node (lf 1098999269451923604) (lf 9298194960918998990938) (lf 1098999269451923604) (lf 1098999269451923604))) (node (node (lf 112711552835723) (lf 8120901689) (lf 8560145012202737745934) (lf 112711552835723)) (node (lf 3288670245) (lf 1035914784774340638) (lf 990910671452045360) (lf 3288670245)) (node (lf 35737953509409) (lf 9371783753541599313964) (lf 35737953509409) (lf 35737953509409)) (node (lf 68725718605901) (lf 1022425976996937748) (lf 68725718605901) (lf 68725718605901))) (node (node (lf 12147925139) (lf 3211529) (lf 8117288050842128351254) (lf 12147925139)) (node (lf 1071961176664227982) (lf 1135006071070359604) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 7047094345) (lf 7600896326860307644468) (lf 7047094345) (lf 7047094345)) (node (lf 761889) (lf 124805710217254) (lf 761889) (lf 761889))) (node (node (lf 10403094669) (lf 3244337) (lf 8117423161029972967450) (lf 10403094669)) (node (lf 1107989974287270038) (lf 1135019265344110668) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 100949364644900102929465358) (lf 9150503900445091135552) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 893003) (lf 1022439174492110918) (lf 893003) (lf 893003)))) (node (node (node (lf 335879) (lf 2007219) (lf 6789077437138304417806) (lf 335879)) (node (lf 12953329809) (lf 3359091) (lf 8191201135623248773156) (lf 12953329809)) (node (lf 35738356244511) (lf 9371783745845017919518) (lf 35738356244511) (lf 35738356244511)) (node (lf 135804653084887) (lf 1022399588180606988) (lf 135804653084887) (lf 135804653084887))) (node (node (lf 113810124972175) (lf 1040507) (lf 5903651739295679725588) (lf 113810124972175)) (node (lf 3959808043) (lf 864785690750451719) (lf 8191210156016643063868) (lf 3959808043)) (node (lf 13356277955) (lf 9298140892434703007788) (lf 13356277955) (lf 13356277955)) (node (lf 8523604059) (lf 1130525562327777302) (lf 8523604059) (lf 8523604059))) (node (node (lf 14429708439) (lf 3178773) (lf 7674692293861860409366) (lf 14429708439)) (node (lf 12550840499) (lf 1135009369605242938) (lf 12550840499) (lf 12550840499)) (node (lf 6107553867) (lf 9371864822732938641460) (lf 6107553867) (lf 6107553867)) (node (lf 59930162274341) (lf 124807186710576) (lf 59930162274341) (lf 59930162274341))) (node (node (lf 846764701211852940) (lf 3473723) (lf 8117306070738196004896) (lf 846764701211852940)) (node (lf 12416622745) (lf 1117010364392734806) (lf 12416622745) (lf 12416622745)) (node (lf 8781650092566125297862) (lf 9298140903429819285568) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1958091) (lf 1044959923018727518) (lf 1958091) (lf 1958091)))) (node (node (node (lf 1384581) (lf 8389566565) (lf 8191048001141289992206) (lf 1384581)) (node (lf 88255274414894044227608580) (lf 3539325) (lf 8117414160427787976742) (lf 88255274414894044227608580)) (node (lf 17114341567) (lf 9371873817837565493278) (lf 17114341567) (lf 17114341567)) (node (lf 5973401673) (lf 1130522263121756172) (lf 5973401673) (lf 5973401673))) (node (node (lf 2214731789) (lf 2089087) (lf 7969822183543728963604) (lf 2214731789)) (node (lf 90673421238059478307651620) (lf 837765197128482862) (lf 8191327250706466537534) (lf 90673421238059478307651620)) (node (lf 15369576645) (lf 7527109347266800336942) (lf 15369576645) (lf 15369576645)) (node (lf 69825364418591) (lf 124805307564064) (lf 69825364418591) (lf 69825364418591))) (node (node (lf 14563877015) (lf 3473695) (lf 8117540252421261557782) (lf 14563877015)) (node (lf 93091568025198314593337380) (lf 963875879145439239) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 51132727140365) (lf 9298276004821570879540) (lf 51132727140365) (lf 51132727140365)) (node (lf 1892455) (lf 1022424879901212728) (lf 1892455) (lf 1892455))) (node (node (lf 52231030448159) (lf 3375437) (lf 7231952427191074488352) (lf 52231030448159)) (node (lf 34638710399003) (lf 1144034161180262490) (lf 34638710399003) (lf 34638710399003)) (node (lf 1728595) (lf 9150566957436944203852) (lf 1728595) (lf 1728595)) (node (lf 2072813) (lf 8191029985643268849676) (lf 2072813) (lf 2072813)))))))
set_option maxRecDepth 524288 in
private def p40270 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x239c728945b28bb249c6f3545b91ce39444758da928a2303460587dd089a113c12b8ce509ae0fdc7b2883b106e0a5c2a98f2f26ee0be40898e74a8a3116c230846d1bce3234a20c3e704ae135aa03c6f51c214fde411833c9453239451453d3880a358c35053cd8c22139c291536d878a0ef4092817d02c1190615f82788c7318e442e8640a68b513435a87ed0c32185c17382e3006535d622293449adf0db41b593e69ad3239c41693f69ac7278c4f78a2a9a87239c45788251229286647493cc920f239444786d511e911e65378a18887b241c6a1843d1b021f643ea87d10ffe35fc4968d5308f2245443393da9ab74db44ff4cf7946e2832483c9070ffe35fa629c9ef13c5241e48388031961293e52e8a48920f238c2158907150229d43f788010ffa356c6ba887f0d8223ca484c7cf27a6277a483c9b1120e35bca03890918a61c34a28490985ba1f543e888b3122a244c22d847f092a1c246a98cf71ac6206c06683450651241e4ec82dd08561f543e8890718a64cf4a2d845b1b0222cc48a49079442238c4838d8128a21c4c38a8d691ac61af42af9454920f0b744718907149e1fbc48488010ffa356c6ba855b2881241e5278a2113b20b7421588e30fde100442988511002356c2ad86bf0f9e241c34c545b88da4cf2a2cc5210f21515e9b78a74a8a31f543e8849726591a7e471845f0322514420187cd0d3d515630086db0d31514e47181910dc21a72a28c45f2679513e9f087eca7af1d3c9eb544d8fc621bc35a544b8a161e12a24c4f50065511e33683c4a88b17cc2f154438a9e023a528c8eb08e60d9420b49ff944629444ff54418e9a1f3aa1fc5650c161b1435a53eb91d64cd420d933706d60db49f5543d832a50ee4c2897594e225d2a1cc98b1287250c037533591d61fac17782f1266950de4c489d394d6274aa1ac43b283550ce5288a77140d275e51889d6927724ec4d35431900220d2a17c823107550b652a87cea857207c48954299006509e2b593fea84b208c19c53e991d621cc1b5836d27d21adaa11c36527b9508647582eb08ea1062a0fc2eb0fd9507607485e4a8370674a01541990be21cc31d5415901e5052a0bc2e5088a50560628314a8272a0451054118a42197aa07c7ff281b208441a540b911e502636a88f89233207c48c5407923e3602a02c82127394f46475836527a1500e47583650912105aa00c60d0c1e00ca33cc8b902be0f12339c67910ca19ca9ffc8210fd94ff62b6856900651e263a78788a7f71d544138521116a1e529fcc8b112254fde2478914a7eb125448a53f1859e0b2c3bb443d923e35fc3ff843d27e14fce3aa8759056510f6475843d14514fc64938d5293ff1a6442787ce8b0f161c9e589ff109e4fbe49d8a4f0f9d28a644788f6926f24dc51453ed94ee288a9f5c57127d315bc01953e78ace158c01953e5a6da288a9f1d3d915094f863ab875900654f7e30887070d6d280e52e8a02a7bb22e40af83be926b1d3c3e78a51126a26cc5228a8306561e242dc890ca7b710ec20a49b990e619ea49cc93913714f665378a46a67f4cfc3e753d78a161e229eac7cf144e4f4e52e8a54a7a3122420a53cf8c2222e4383815f0cf54f3644786c711e94f2e34c858714422a044ff53c994422a0453a53c794ba26d29e2c0f301e2009c0418160a78722b41f388d4a7830f5c03789d51287296c4a153bf86d221d409483bea77b137c292439b80860b2c133829287230e4442f839aa77725845398986a773184435853b781fe09429dac003000a06529d9c35f08294ec645c8160a6630d741df465f916e4cc232bc6570cbe21d29d7c0410306023a9d6c7550f1e1fb29d5c26705214ea616987baa74f225c1ca53a580ae13942b08522a74717142fe53a18ea61d5c2815229a73a1fb447481b4a4434884298852f2445488691485372441174e2e984e50a454e7e2a185450b454e7647582e50fd94e6e01f830d0b3a031a000c00d00020bdc13c539980aa0b3404751dfa3c21a9c8ef5397858a12cc1e753958d561fb29c9c2e1101e4e462b287eca71f0afc006800105ee09e49c2834aa71b29cc4de538b80ae15240475389836e06ec1cc5387839607441cc5385937a2646539899093ef29c44fb538391ce229c9bd538193b629dc4be537f91ba4df434e84031442211c49d8a7511e54df646e89d913c224ec49b8a7514521a6c34e88450f7e23ca9bdc82d090624529bcc469019a085234fc8530d3d4dde1fb83f9011d4dd69ba88f314ea24ec4ec8a5f08021f2442a53758f7a1f049b9c8550802298c53789dca6e320bc2f453418c2223a49a086b70ade14929b7ca8113b14db649a8a82a6d7057c12453698bda15642c35333a6661ada9b3c0e906794d1e3a688830fea4d1a9b2c15f0ce94d8e472880d08ae221447b53618ea61dd29afc8b910e94d7647485650d694d6e0a481e2a6b311849a45357832210229aac25d0512023a9a9c8e90c221c0c2b586aea6a323a430887030ad61ada9a7c7530a021df29a6ca83269729dc4ed534986ae10029a3c2770ecd4d161728418a687064416f869b10a610229a0c56b0c221ada99fca7714a14cf6470819108094cee0a48394a67324dc54453378d6a21cc20d53358d6a4cce30b861900654cc63aa882905621e52997c4e50a554cb6459891aa6571b8c2ac850b0b75) (q (ReplayFast.packedGroup 6 0x1c6c74bc5270bd139ae47488e710d6218438e85251d5a3b7c77a867b1f8208046418c910a1631f2192c86110b2234c43688e71ec2363445d8f451e823a5c1928e9f12622a34518898d0d1e023c08981150bee39ac77e8e2702e603349db4e9f8e9a23a446d8e9f1c7e22843c38a4714de2a1448686e50d0e38a274fc8e911ce1b7c7ab868f011e17dca3a493590c221644698f610fd21f747b2893509ae062408a808f00a2015419e8e9f1e960c7c58e493590c221644698f611efa3d9426088e911ce236c3f487dd11d62e9c6fa8ddf1b2637b440888a128b6023c08785f70bf60cf474f8dcd1b82345c18f855f0fe60b7c49a545b90c22164469886d28e13d86436886108b63d84a2d9471011d516e22d87e90fba045408784d728b5356e3ee883b16b61ee42c387e91ab6116c7b083e707d6023c087945b867a239c47593e31b6a342c2328d92a7c74f8c23584611a2d4f8e69c845d1be93d8622d886d10c23cae02980550789356e1f38b5b0f4e1ee41fb85871ab60faca3c4d5ba8d21f7441d8b5b0f4e0fdc47488e711b623ac2fb85fb1e5637d46ef8d93199a37b46e68dc11022228416e87f50dbe157c35d8d5b12193cae3ee883b0bee043c08a946916b623343d387b90f2e0fdc3ad874d11d2239c46d886b10c21fa4475946528b60f841d183a5052e0cec795946b28c21c5c9f18db51b0634e46788421068a3d82a35c86b10c21b6433a9406a8b751a4475945aa8d32d6c46687dd10761e9c3dc83f70eb6161c47488e711b61fa447583eb28d251e4089831528d60c4aa3cc8cd0e9a23a447388db10d62184475808f2716014c5fc8c3916c6307433b881111422f8c378860107c224345a08a8506ae51de441946d94de298c42a546b91d2239c435886107120a4c0188023011e04542fb94650a4a0e9433b94070e2e5182a34c3c7174e37d46ef8d931bda023c40888a102260c54189841f04e60e2436f8d55121a0d5c4418a8306fe271e53b89c6943f29ac50f495594e22552a32cf65098a3c2aa30d4611e3d501e47488e7280e391c71386ef1c71501ea3294071c51519637886fb1c2d51862628f74a8a323a44738df51bbe37346eb86f528a13cae475845919d237b46d68f2b1af54f8e45088110cee19d436c8505121a4f8c3c24f2b884209dc795545f94e6252aa28c50b1f813dee4938d929ebb057c1e04f2f82fe0f026c6c05300aa0f025adc7dd106d2cde4938ba295db24b456ac91f1755276e215842915a91a5e4738baf114220444748b8911d62d4446d8b0508d60b7c1f08b2d08520d5c20089df13ba278c52e8a6f13de29545318a8b0f9e215434b890c87ef1f744ed85870fba0fdc3dc88368b0f21843ee88590f6e20d41fcc551119d0fde59b8aed07f20fdc3ee883b106e1e9ca3485eb11d2239c46d87e911d6394471d8da9181630346f38e49011e0fc440881130bee17ec6bb83151c36380c67282970dbe157c35d87fb05ba109c795858705f23d8259cc115011d2cdea2f849d28d92bb61fb8aed1ef62cdc2608f60966f0fdc1fc885910c223443dc87b711ce1f7441d8b3728c63cbc12584d8966f302c6068de71672023a576c3f707f2216443088d10f721edc3d3879711a623a447388db0fba2d6c59b8aed0852394471d8e4928a251925adc4bb096e3d7259bc7dd11d636345ad8b5928c12bb643687e90fba216459b839500822bb46068de728c3023c41d8b39822a1362576c0410fd210ac5768b91198e51740474aed80822ce4576808f195f097c26c4b398fd213640e58314966f2ce46bb8b370856023c657945d81820c521fcd45d0f5a0fe2a2ec86110b2233c0c588d087f30fdca35945d07f25182a2ec8e728d63944430885911a6062426c945ca8d7239c48f946b0316062449684d91bd151ae47588e7123e36ac430885911a60fd40c383f91af237a42148f61098a3c1a1fbd46b07ee218442c946f8d1e234a716c45b09ad0fdea37946b1c5a0fdc3ee883b1e5f216443088d10f6e1ee446988e911ce3cbc08a85f7123e38f470e86dd1e3e51d634387169e5f239c797546f84962164430946b11a21edc3dc88d31c5a0fdc20f88e911ce23aca37891f1c7a36ac35e873328e6135c22d868f1cea17dc2fd8e1d1c0a157c3fb937f032211f464754738fba20eaa38c17f077d51be71683f728db239ca31546b9c5a0fdca34c8e707ce518e48f892d1bd1516e1f08458942725045358a129e5f247c73a499394d6264a73acc0f1822023a716c7dd13b71eb441b43f7883e23a447388db10c21f9c47588591ca238ec6d4945128b6323437c819128c607140e483f711a2234c3cb87b90f6e1e9c7248811114238b448685a91506380c53b855b1446276c350885308050fdea3181c511ce39444758da928a2302ca30844d089e131c1fb829719ca39d47b282f91e5d519e087808ea8c723ac6d488e91c76516c646819111ce3944a288ee928c6239c72888eb1b5251444748e3b11b621843ee885928cd516e3ee88db11ce39444748e3b11d636a4a28886110b2516ca33c8d311a21e5c3dc87b70f4e3924a32c83b1c5b22844088c0d1816519470d85f30bee380c04786df0d76156c345890d1c5a2a0c9f69454a8cb2284408874f0dea24345438a5d1492512c3438e2ca8c7131ca2e545ba8b6131ca30cde728bf239c4938e50a8b7) (ReplayFast.packedGroup 6 0x1fc03889ff0f4e006c15983251746501c8ff83f7181609dc8508af2a3ff4aa418f9282a18703245d1807f00e227fc3d3801b05662c6402283f71816215c42f88771116232c59f90c304ee2bcc1de83c1214251d441091fea8eb3064038801d008a02045e78525019a2b1c0af8497047a2f8461a86fb0a164c1a8ffd1ff049e2b1a8ffc071003a02040af823d0a4e179a850c325280e27fc3cb804507ee302c3a6803f00860c4c18c82d905ca107c5af88e306ae10044ec8a8114721d8c3f98bbd0be62f3c49380cd186a125c56349b1974601141fb8c0b111243ac59f888313624282875c041008643aa850cb1900f600fc00b80710086011441d87e110420c4c0778af3068a4282875c35d28f1430e020804521d60de48ff49b1864a2c64a0389ff0f4e306440a8797008a0fdc60590c328ea26c2a03c465280e229c61a49b18e9a51ec57987f5068a0b6c3b1832914722a044d8547b808200fc021831306320b64172841f16be238c200835506ae2cfca3cc3e1072d51d62f5874d00f6005c038804513b2277c5408a5d1472282c3b187bf0fe62ef42f98bcf01de16fc3999088a18727fc58c8797008a0fdc605874d00f600fc00b807100860c9442b888b1192501c59f827715e60c4c18c82d905ca107c5af88e306ae10044ec8a8114721d8c3f98bbd0be603bc8448745218551c613b8f289eb30adc7ac4e6b9cd601baa35c9270e9230d436c942aa8d301bc73580b8a8cb249c9fa8c34a8c30f9c23983bca8b70b942228316a8a3176c2e58834a80f116c2328c35271b207c48a4fd187ce3ed623e84d68703107c222838116be271447182df1f5f2a044ec84009f2b00fc02188371f131f8418949ff911227fa7b7cc5308013d9640e87929e371c4ca1549ff93fe30d45adc81f106d2cde30586c90c7d291e411883693ff2cdc46dc3e7115a23421fbc75307ed1dd646f82d905ca2d7c235890d06ae2a0c9a584008b0f291c5378a0887ef221c3d68774864b0c941fb858711ce249c61a4587925a0fde1928041007e010c0228b5b0f4e1e5c1fb858711d2239c46d886d0fd21f9c3ee88eb10b251cc2f583131e3617cc2d586b913fe1fc448f8af717563c1c7b249ff8e9a2fd461a8b5f18322bcc5e782dd114220443fa86df0abe27fc53b8a07148a2a0c2df8787121a0324193829906762c6278dc7a70f2e1d3447488e711b621ac43088eb1e361fcc7b78bf5186a2d7c60c8af30ab60b7445088110f9e294c52a8a6f14ba291c51387850a0a156c03d85fd0d765154a298be1158e1c447bec6870ce13dbe3f98041008601143cb88e710da21ac42c863f0c7a1ae446683971e2e3d9643f874d11ce236c787843304ee23cc73287649ec3297451e4f1b9782247c5de4f17923e2bda787c91f16893c1e1f38396864b1f74192883a9e0320443c2494194d625040374a13942601ba77ccc4908d63162748c44d0729399651d8a6f14f129860be808e92d729c44b5469794ee298442a432587ee0c945ad85871cca1a5a73fcd8d196e10a46534d8d885610cc69d469790c221646c688d310fe1fc43d387b90e9a1a5a4b0ca7312c11a5e47387e90fba39fc02880551e820cec49683e70d2d39fe1f5808e9ccb161c1fb8b5b064a36343dc879701ea044c08a810f0bf6399439f87371e2d39967328fd10e8a3c6a732ce911cfe1d147324e918eb621ac3f48859006e3d847808e9101263c3c275863d03b6052418a8f07052e0bec25d8ef9016a0afc4a5c94b271a0d4a787cf01006e21fc3f8875b0e9a236c3f48f0f0ec6140c51d803114de29e4479841f05f612ec18a80b50522252c77c8a73057e26f41a94f6190fe1fc43ad874d11b61fa47b28763147629bc53c88f3083e0c543a2841f10da21647d785030c6200c414883991ec13d9643587e910b213ac31e81db02920c547b0c8e711d61d1448f8f6f1f2a0bec7a5ccb5085232fa7a2c06f016a39aea2f893e9b1b1e9c3dc875b117623346c68113022a043c2fb85fb0d0e39aa756c2c5278139ae07a807311d2239c38b85291cd63a14a308f891eea3f0478f8ead006e024c162804f02e63d1476f81f51ec20c6c18f8f4b1ead3d861a880cf138628c44ae4f4b809e0acc01893c10a0614bc7da4f459e8a0c8418f8fa7076a3d5a7a2c2c501ea3a7a6c6c8cd0f7221b4430868f1b1a023a7a0c91f18493cbe08d81509cd7239c7358efd8db61b7436f8e129cd723a44738d5b926a38ac3718e18926b1b943748e0e864b2d6c3d387b90f2e0fdc2c3886d10c21f7442c883b1ab6234c6c68325126a39ac430885911a623a447381150bee1a1c38b852928c251446f6493590c2216446989350bee39aa49ac86110b2234c3439406864b24d423d83249d3f0d441eb868b93a626fa192c86110b2234c43688db11ce23a47b08d8d0d160c940878e6b8d1e023a345c74d1a7234a469886df102222844868a8714ba2924343868f1a4a023ca2585f71a3d0c96430885911a624d443688e711d23634735849d064a1a2c74f808f0bee3bf418f94751ee93bf647488e728ea3ab274fc86d10c23cba345c86110b2234c34594070bee023c0c48e9e8d171a2c04781151d3f3a7c18f87331e013a7e3998e909cd723a4473886b10c21f9c3ee88eb076a0acc23e8031005200b40da8e9f0e3a1494735867b280d3a7e2fb808f0d16))) (q (ReplayFast.packedGroup 6 0x26d6020803f0032005c0f481df0f971a9c0da45b78fe21d3444088dd007e01145b285b7163e0b7c1ab84010aae27645408a3914ea1d8c47986b90aea16ac5e0477591122342356c7cb0cb22d34580842905be0d5c200881513b2277c5408a5d147229d452a876311e61f3c35c85750aae16ac5b64659925a09d2325c65910e916de5b28b1f05be0d5c2008815121109d602283f718161d344ff87970f4e306413a885b10e21f943ed86ad0c962cfc44185b70ec24e0c5798c350fea09dc45088110eca28e45408a4308f61e1c14c83388c9701040218f068b6f2c64356827510b616dc8758b3f0c961dd2356c275008a0fdc60583250d5a1d845798ba310c61f6c3f2887110b6010c9fa90eb186a2cfc13b842d1e5211642438f2d083a119c0ce8ac68d5b2e8c13a89ff0f2e01141fb8c0b1632199c59f86ad15e61d7e13b89b48d5b1f9401f8043062509d64ff87a718321e5c02283f7181601040218275177a208c3b08af30d5a4e0c61a875f14c6204445088df0fea1d34441876514722a044ec8a4308f61e1c14c833905b20bac5af8357084e10042368f888ebf0104021827714c51ab602283f718162ef43b0882313fe1e9c60c8325179e1d7c5d18af30fea1e5c3a68883085a1d9451c8a3d115a4fd43568a8114ba30d44ec8a431396237c45088110f0e0a645fa833905b20bac9ac8b5e97eb121c5af84c106ae0dfa5e7cbcf177b09d45de85b78ebe0f9c4568b1900fe01c44ff87a700360acc5fa8797008a0fdc605874d11063dbc1de835506ca2d7c47182df0b6e2bcc3fa84270eca28e454089d9080211a47c4c257158d3dbe58c807b007e005c038804308e6132423e8b5f063203ac57984272482492418f909697eb01141fb8c0b007e010c45683e717ea0ef41ae8b3f04ee0d245794bf5808200fc02184c906320e445798277167d2ef613a8bf5008a0fdc60589ff0f2e2c645d1874d064a501c3338b3f136a2bcc441803f00861f2c5af88e305be0d5c210840113b22a0451c87650fe62ef418983190fd607542d54bf58cce01141fb8c0b167e09dc579832516322e8ca0389ff0f4e306440a82750e9a010401f80430f962d7c47182df06ae108420089df14ba295418983190fd607542d58bbd0fe61f3c2ad8bf51e032224305863e8f9700fc021945a84eb09d43e58d6988f60f9c26b4a218082010c52449ab86fe21de51e8a5d13951f2e5d1827510460c9445694648d5b22b45d18af30fea1e5c3a6887721d62cfc441842d0eca28e451d8a8114de28844d582ff05b21f2c3e682dd0fda2d7c1b28d69090e107443a8c35031a1ab40ce85ff17ea2b1c37c86a090ef22b43fa87970e9a217c43b888b11961d9459f8a39147610b45408a6f148626ac17f87c505ba2d7c6b48487186a0ef445082990f0d2f3e3b08af3008a0fdc60582770ebd1d8601f804305c20c4a13ac04100862c6413a87610eea298e59f8a4987e211341c84775808a0fdc605888313fe1e5c3a683e70b6e136426b8af3083e116c23f84730fea0b6c61a8b5f0eca237c1ab8f6f14811d863af804507ee302c4ff8797163209d45d189b515e6220c1929407008622243ba83c709821d824dac8830e9a1fd41a282db085a1d9417f89b1947629bc4d54775807e010c189831928f60b9420f89d916be2a041ab89c506fd1d868ea84c3248d09d613a864b0ebf2cfc333c88b21d5192e02283f7181609dc57985b7808600fc1a4c44f063109d613a804507ee302c4d887610ebe00fc021888921d62cfc13b8af3069226d21c0c7e110750d268758b3f115a03241928b191746501c4ff87a71832205403f807100360acc3cb804507ee302c3a6803f008620c4a3d83130632277c4ee82d90fd60b9420f8a5d14de2d7c5248a5514c6238c3e783490702192c48a8c3511421dd478086d90b6e14142f48bce8c9721cc1728ba316320ec43338ac709360334a158bcf0be61c245de855b17e90d268758b3f05ca2d7c1ab88e3115a2c645d194070f4e306440a8797119a0d2448a8c3511421dd478088550db2192c28285ff0ce22f821a4cb5f06ae238c5d18b19073a0d2443a8ac7093617fc066942b10aa2f3c452870f17c109d6444804507ee302c01f804321d62cfc13b8af304ea26d67c4883a8f0748643a0921a870343ac59f88ad11a649dc1de4349873a47fc2ff887484eb01141fb8c0b136222248758b3f04ee2bcc13a88ad0ec21d7c1928b191746501c4ff87a7183220543a6807b008200fc00b8071008617aca3d8313063227644ef89dd05b20b945408a5d14de2d7c51989b514aa298c471832906561f3c1a484c50702234c33e878301de17cc5de857528d51e0e841837920a5199e16c8815092e430c61a884b0eea3c0436c864b0a0a19ec5f04381a1d62cfc5af835715e622b458c8ba3280e1e9c60c8a9b007e00d41e388cd0702199c806921b0aee05c429c94688ccf2d7c1ab88e317462c6403d801700e20e7443a85ff23fe2154075849b114a1e0ca158be10cce422a4d8cb19174601fc03889ff0f4e006c1598045003a02044d890a11076478c410831f179e149495985b3256149de03e801900e221d41e085ff0cb605848ffc48921860b7c5af50c38912125c5af8c3511c610841ab88a126e54286861804507ee302c8758b3f110642828f1d1e3098a49da850c0451632) (q (ReplayFast.packedGroup 6 0x244e47389129237239c48d532d91ce4cb2148c04305211ace47486b28d6323a4358441d91d6107235bc8e90d6d1abe47486ae8d6b23a435a48f991ca23e2138c75904e113a63ab84e881df014407740f380a203ca3cac7550f290586029816081e3014407840eb80a203aa076c05101d9031e01f80c68eef1d4c3bb477b8ea61dea3c9c7550f251e463aa8790851f010c147429780860a5a149c04305250a5602182948a070114281441591d6105220bc8eb082d10664758418883723ac20d47798ea61de23bec7530ef923f647288fc91f7239447d48f791ca23da47ac8e511e9498e0289262a493237492450f591ba43d2a1fc8e9287d276e02189da87ef1ff41fb476190061d82a26c8e928994fce02a93f2a74301149d05465885624caa19d4330f9d24ce0c8937d267900564998014a8b703ac053945981521fb2a20c5270eae139c43a540790ea04bc9a453db8fca0bc4177887526e7184c30a8032a6b34d64907874124214d663a3874525c54d263f287e3015e4f8294bd29723f613048f652978986131494b533983d2078c04f80c6a56320443c34a0d91be205c2df890d26722832931c10f0b8e498a954c5c325071394292527790b6218c4675263815203b292ac2eb090e0cf2925c05100aa0cea531c7550562298a924c8e111c63692923c8870f5a233a920c7f504ee0bfa8ffc365091219e28f1c6ed0dbe322287ac8e111be391a876c8ab10421d543d394589edf3dbc02b8672a1d71d643f282930625430e2ac85ed0b7d4286444946ea11313042629208a07b22844518e30964b0fac5924e118dd21b947085019915619d442e88d29f5f22ac4448f958d0e234a74bc02b0ada3a5a7c4c6870ce53dbe45586730cea139c29248d98dd21b7c70b48d791ae215c46c4f178ada03940574f0f8a8e15342744f0182fe05f44694bcf904215842f24b599112182c43a4b2587d2023a56ccded0a16375a549c8ad0f720fa44684a49a3c243cc1bc920893ff43bc82985b321d9276e03b80230525276684491390402464232cd197227e080484845b7904217cc41d434991121a344674347904217dc41d427590421edc2fa883480e30c94021804104ea19640388349068e107c4ed83f107210d1e32c8041008629242db83250cb201c44118349270609d402283f707ce11ec26884d703aa095c1a389d916b2303c2368aba93b327fc48f82dd10fe1fe446e8041008a2d14566827706ae2f3c54089d9080e06447808bfa868f0d1c3fc88dd10fe27fc78782dd04ee0d5c7d78bce8b6f196403893830ec23c5c13a434985d611d41b293da80e31964020804314920c9413a85b70d4e3c3c19285b70d4e09d402283f700e20d1e48f8c0e80e30c9413a865900e216dc1a486a715b209d419286a70cb20d1c4ff846b08d25104566434785b609dc3a682750ff2220419286a70cb2276c24e88dd008200fc01a8043008a22ec80c90f524c627fc1ab8ad313b22a0451c89a7138a29d45e7876505fe0dfc47987df058e14ec1a3816f0d7216049e085ab15252b6648f8b1e93ff247c5b243498d4e0d222dbc2750cb201c42db89db807e010c20f831913b62c942198ad88b6f01c42db89ff08fe3c3a796c16f278127fe02283f708b622b423f891f13fd24ee49d89d893ff303c13b89fe8b6f01c42db88ff069300fc02183491e2d2ef642e865b11a516de2db847f168916de22d847f008a0fdc6078af71f2a2e543cb85b7184101c6038807f00362ef2783c74d147227143b2837f0f2e0f1c4684bf58eaa298a5dec8ad06ca51841598ad58f4e222446d46a7914e4e3232cc6a704ea0c9432c8bbd15a92f3e3a68a390eca1e5c41b4bbd9046229c9fa4af18d7e3ce24d6c9cb0d5b29744d646a784ea2bc435686a704ea01141fb83250cb2220443188dd171a2c045a687f108522ef44798a7515022764569845b08d64e345d54bbd90de216c02080450d7218fa356c659064a1a9c4318a550d5a2eaa353c2750d4e2bc6333892d16512b4e16f934894c71e9c4548f648d4f1a9c356c91f04e91a9e19286a7115a1ab432c8baa8d5b01f403d942b271a08b413046a784ea01141fb86a7125a2e32353c8ad04ea0dbc020803f00e2006c021807f064a1ab45ca82b314c6116435388ff177a10cc13b9249124249045808b4d08d60c7c0ef9255212e08cc24d46a78fe21d34020803f0032005c0218ad3086609dc8ec9249098a2eac0f481df28564e34353823703692b4e00d801705e6237457b8ad915ba2b4c578881f084a0b7c1ab845d102a1fb420085571211298e52a891f14c52ef64908adc972b1e9c563c81d106d298e3f8888111ba010401f804317562c7c57b842f05b60d1413b82ff23aa49244d784b113de492c53f840f11e61ae40f04a5589164e3251ec2c9278127fe3f8874d1102237458f8b6505be0d5c20089d9150228e44e2876506fe1e5c1e387748d5b09d43f8874d115a220446e803f008a0c94356938d147a2eac580881913fe2d3421482df06ae11ac20089d913be2a0452e8a7514aa23cc3e786b90aae16ac5b685790aea40f251ec8ad271a28f47ca87a712423082505ca5d141528f621788ad271a27fc4908b1f16ca11747ca87970b6d27fe1b282e5088a1052356c2751f2a1e9c356892d17291ab67ca879708b609d43f8874d1102237401f80450d59) (ReplayFast.packedGroup 6 0x11a416f8a8caa8b0f84469554387ce3ebaaa0c35d07c20e4aa9fc2e1067954f617087ecaa770644203553984ee0dfaa91c48b06ca22cca918914aa6f22241f388d2aa6b0a341cc553388824ecaa8bc4412a2d54c60a493a6aa5f157c40d85c0aa5b072420e552b8ab6514aa94d3fd0fd9549e45a8874a9bb209ca6e5525912a4d8234cc7c70d31546644087f92a31548e3f0841d03921052a90c09d0065547e4548794a9b711d4a6d53c98fee4f22a8ec88b07e2234aa8dc8b50f25546621988f2aa2f0d7c20b537590364dd2a8ac897029218f2a89c2f10831536e17594da8653033440d8328aa230314407950f85c20c524f3c9e712c604d2a1cd43904a15436066881b2185542e3f58314aa13157c066881b0b7d513e9be84028367157ca2941b1836606c4209944eaa0f021c1305505912e052431d55038c7618e44498502aa031f3435054ff89ea18daa7ec43f062953ee3458352a9f3147401954f786be0e52a56c44529590c2e18587eca9eb0a34404877ca9e71594a6b54f185ba0d5c20354ef88460b7420254ed8c7e06242a68690a9d70b9420a54e98aca1b3435a54e786be21d2509ca130be1539605380f2a9c70b949d954e185de0bc4a0054df830e023aa6ec5210bbd536e21b93b2a9b322bc4128912a9af203c06285a8a84310eca1054d58a0a1942a69c60b0c6d53460d493eaa99f09ac14754cd83521ad2a65c10f0679532626f8522a98f1b14305949d247614042aa8691030a18faa24c14906c2512431f54c5943a297aa61c6090c6d530617680d9067952fe09293b0a97b13b44f6806ea977201444688f4a97321ec3b154b7a1d6178aa5ac93714bd52ce05280eaa963222434688d2a95f142c93454ad85ca106aa55c4410835292e2af8601148a292c9f68cf7143a1a842e082010ca952a615e8940a94f0bac20a54a5a7921a724f1c46d13c6288aa51c2771e0d521605280f2a477201ca4251e7a3ce1e0491d54a18c1214043698636a93f25144e18350a7934f24479549d8c161b142808636a937222c1ca549982a625ac49e5497901623d2a4ac0a501d9524e4028906a9231aec2ad8a4ca91f1b14a46c60b0d5d519635d9464a91720b4996548986ae1022a43c807112652162809360950317b45405483821e03c2a40ca0b144d51fe41593f8a8fb1b5c40588faa8f71974348547990161b5c47a54698c021afca32c55b0d3151862af8698a8b7156c34e5455928a270c1a9544b8c221abaa16c7f111e54fd616f8408a7a7229c9e5c82b12254f1650484790ca14dd616d8a3a8bc31f7c2f0536d89be149a9abc9370d31005600a893c9e0f220c7835345806e51a29a1c8e926894d0647193d2a66f23849e5533388d24d0a995c8dd26e94ac616e9464a1d70144a2d4f2f8ea643aa74bc01f1d2d3c6e795936c9b1b23a49994bbd914a512a5acc05726812b4e4759336951b238c9ab4a8190264caa53bc74f256129ce2188d8c94e321945de4a6f91d22d6252ac8e714a929ae47393f494d3238c5694a6780963cba52ec8e71e35296e401831894af0d94a304a4d91c25152320c03b0c81290e02993c480030afc000440591c610123b1c74d0ec51e163a7878484f700ec13d427d807609f213cc03b04f113be01e84ee89db00f427644f1807a13c205ac037016902de01b80b6817300dc05c41538096054a0a8c04b02a1053e025814e826b00e409a40cf8092033a069c04901a5034602480d081ab012406a429d809a0a7214fc04d053d0a6e026829a827300e409c44f3807a13ca13fc03b04fd0a8602682a0826f00e409b4133807204ca287c04f0a1d144602785108a1b013c2864513809e144a3c3c74f0f0d26a653b89a8946f2a0452b49fb9502290a4d0ca5b1341265652d8994929f296c4a749c194b627024adca5b12b527ce52d89fa93df29ac4f9499f94d6267a4b7ca6b12dd258e5358962939b27bc4e649af93de26ba4c1c9ef1305287651b8a1c940b28dc5024981946e260251dca5d2859272653789c893eb29bc51d49ed93da27d2518c9ed149928564f68a1493fb27b44fe49e9946227a24e1ca311385268e51889a2932f28c44cb4a6594622a324f8ca7313e1279653989e492ef29cc4bb401594e200524f5ca7113d5266e538899a90ab29a442a4a5f94ce215252cca6510a9295e52f88548f9f29643e74a5394ae1f3a4a3ca530f9d01be4a3806e928b2514037493f927e01ba49ec93d00dd278e4f189ef28eb2a2c4864a238df211b40c8840310a6237c20287cd109a1f144868a8314ee288c350440191c61002204c8e30811100e4718402880f238c20348f391ba23ca486c8df12191a76470869c8d432384350469991c21a6234dc8e10d351d963a687648ecf1d343b3528380ae4a0a954c057255151be40183469e1f1d5c78746a791ce1a9a9c6c8e727193d963aa8f64979f17cc5e745b7900216daa0bc80f282d0c964728324a79b015c9e64d7591d635d2a35c2e127ed24664738918a8132394a04542b91ce50aa9fcc8e727f14ec602993b0a8172394a0553f18ea64fc29dec05727794f7e47493dea77323a49dc53b391d64eca2e9c0570ba54eae16593aaa737044c9cd537b91ce4dea159c0550565149e02b85268a57015c295452580ae1492291c0570a4514a602b8528a65f015c997491791ce245a48ac8e71229)))) (q (q (ReplayFast.packedGroup 6 0x5152b69c04f00963b52b68c86310de1d543ab86770cea172429256cf81be1792b66c86310e21d543ac82b3092a0efa7e2cfc50e861cf47e74fc59f8e1ce47e256c3ad7a5b0ab65c7530eb20b4c14956c98b9e56eab63c6db0c021a6a9d0d69d27415b1603d808502263cbab61cf130e823c52b60c7550eae197429356bf822620ea4f6c31f13d95af63a287471f8916562ca96bb8a96140ab5cc2d5106d5ade11183bead6b3c647c284bf1ee15ace1cd8338ad63044c2fe43f990c6216c2a983f8ad5f0b4414956adad5a3c0c2608efead5b130c2628f5a9fa73efc7e986491db95aae42d88f4ad5328ac6298402ad4f223447e56a5834e068c01956a390561c5499656a18fa21f6419e4c0791821d74603466f8cd619bc43a4b8f96562b7c13b8b8ead3f099c147569d911e51e2ad1c6012b455a6e1b288b7077d5a661b582ef08295a5e3be82d326c15a5681d925f05f24a9ab49c8010bf604442d45691821a52ca124c05300a20922b47c1af27d206bcb46841ca7d321cc9f4568d8fd60bbc1788d8cad171594357568985a20a5aaafc81d0f4e20d2aa5c63d0b3e18ea221c7ff0886552a9e4c6092abd20fea3486bf279120f641f87d110792ef63a78bbcad0f2214a045685841a4212b41c17b02c15a0643986a30d524cd420e53e98d6e15c49f45561915a5582b3fc5590b7559f62758762acf71e9c46d556191d65582ae3c2e305ce571ab3cc56527bd4d3e449934eacef1c440af8672aceb04041a580b528be26f2b39c365082959c63d1881d106959be40f93f8acdb28ec52c566b8ec6160cb34ca05147d599e1698296accb219430688cf2cc7153c2815661832255d2b2fc8e711665782b2ec2dd0801596e28083f6acb322dc43a565789ea13a291dc6d30a0248ec31c863f0aaa59563048690aca706243dac11504c11ece40385a30b564d8408987b50f66023a18cc319062a0a0c1738032aca3182c3649504ac9f22b41f09330ac9b06a4a1f564b8a0218fab24c12702fe058432d83b12c89591e3dc8071011d049e09381292c8b23244628874ac8708040685641864e0a6ab1fc0f9096a07bc128563d86f209e2b1dc129024e21d2b1cc829067158de014810d04460ab407545ad82fe19940b045a5823604d22d0c5ad0fae16922c9c5a10b261fb2b1ac36b05de106ab19c1352c630f3cb17c9d712cd25a629784dd026625a4276562d8f020a72b15c0290062140c0638893050a58a64048776ac4f000c05b5625863603aab11c0ff006e012c08d95d5abaa24fab10c7d90fd616a2b0fc187021a510ab0ec83310621fb2b0dc8cd0aaa1eecb0c877c8ed3153c4008768ac332334b0bc7fd0f7558564fe89728bcf04c431e45e18bc2179a8bcc04f009645e2af5c825123527b64a289c3069d263eaf5898e92a727b44a9561381121a42b08c61b10e9583e0418690ac1b053c008829aac1725a409956098c161b240cf86b0ac0f1524294548f8aca523ab02c85710ca18eab01c7d10fbe16a2b00c6d30c7554f6407953c92d327b44b455ff83121a42afec535128157ee1ae95ae937322e40af89b90cf157e645b882905621e4aafbc7d70fd60c42afac5910b3a1fb2af9c05502f20a9c04743c3858200ec025816912850eee1e18867077557c60b8811b0c92054aaf7c691111222a443a462b8c3a18ac43a55ed8b9603ba3b4c7690a0557ae4cd829cabd3042cad355e7825621d2af2c827116e1e4aaf1c11b026557861ae8874abbf09ac14949978eda0a4a036c5cb0a5101ae035806700da09e44cb896712a2577609a800b0169576e1d683a110e95766abb8132abaf047409955d592c204caae9c99b131d57464cb896681a3024c06855cf9b861b046fa55cd9b7e1b046f85583826a560c0a855cb810617f2ae4c3690065571e1b18032ab8b217c1df55c3925237d2ae0cdcb1246373a068c0d12b7a255aadfc11f032e05444b78978ab7b517c05b55bb813a042c07655b990e2218c1e055b78ad61c2c35b55b5912e0524ad9c395073256c61688290ab5f22b41de5443808a510aad6cd55199a109c6c955ab9a8a108c65955a9885a108465e55a7813a031aad2cccb08563642ad1c89f0d021b6c32855a1823e053aacfc0fb01f247caacec18307160feaacdc09b01a1566608380fd2101565e4b7814eab2b0ae41505593830e0982ac8cfbb1ea61e047eb558fab1e33b42128cbaab1f10c42118db0ab1b4dcc33a536d825e00ca73fc54326d93296132827894e739fc5398425085e32929c0c46905be4de49c08404ab1710ec528558991d60d949af557386ca55caac3c10d01e1561641382af0f29560e4b0896cab0311bcabfc819121955f61009086aaf7260c507557985d654caabbc94f12c955d61ab8421080555ce243957185d61072223c80d088e23daaa2c8ad2a8954b61b284872a5955be15883c4aadb04940b0556b88c60b6c194552d85d654b4a53549b87c2526aab4c2e5088a1052ab3c8b309162452ab2c2df2679558e40688f6aac30d9443a554591165512aafc89710e955761b284730829556e1398764aab3209c45a85210f21555e13b88830ec955563e68408aaa711cc1f3843b09a55546426890caa9f10a4534549b86ba526aaa6c43929d5552e44888f694d722cc4168a6a913b2274a36554986ce0aca99dc3db06ba225c226933aaa8f) (q (ReplayFast.packedGroup 6 0x224ca6349e38df2278a797c7d31e5d60763ff981cafdb05bcbf64b3980a62ce2b90c16f2e411e2e167878aae97150cba5572382d65c8ab7ec2b72df95ae640196b8b05305b409940d181ee0342b0fc2d52c3d58b615e962cac7b0b04b1e56198aaa5862a86c6eb2a1954de4569536af230b4cbc858078b9e601abffc5492ffd5fd616997f4932f0b4c4cb582783125d622cec10b0b395d960bc9764ae8b153cba24ca5856e3292b62c7d32d895c163e99704ae2708d4b8955fb87c257ea5dec813177959c63fe9670ab0b22dcac2559f81fa567aaccc1092b3160962279510a93b224ca4e4a77914229da533c16514cd29764588a5c94af22b452b4a5591662952c05c10b30155ba608596e8ad47125cb5155eb915e57aaa7ac89529e953262a194c8a553151495443258faa0c929dec54327794eae02193aab04720bc0748340b04307d40fc90acb03f122cb3957dd86c65f72a84c6f72a11607622b88fab037229ca15581984aa094c04758178aca1b34359581588a25022c09c7ad110e236ac08c8b70f29511e32f82b1288d603e281802b018d603625d8352af23153cbc846358c4a18d443a580b813a56ec41780eab01308bca4a58078476520ac02c04b02d62502a92c28f2a4a0a42c01c2bd0eba09ee132827a92a7221c3bb44ef92a613bac00c2ed06665162bffc78d0a495ff608785cf2ff708d4a4a57f9904220e4bfbc7d70bc95fd63b78292afe70b24bf8c17712815fbe401883889db00f44f78941001213b2bf6c37902715fae2628250afd313141a9570b83de5c2abf3c7d10fc20c42bf2c0250a055f8e4e0898aafc3043c07757a982265ea2056c0ad01561fb2befc8932f555f761b08032afb7044c0f457d980620a42bebc5cf2fab043c2fe57d390421584be8c8010fd9160e3fb855b0d7e160a59cc17b16715f3e458938ca9cf23aca7357cd834a06849f057cb8ab2160abe4c85d10ca234abe3c5450a491bf637e8c8518fe1bbc64546fd8dfa384c37b8e2a8dfb1bf43798e18ac1f1144a05433f810e583a19bc33f0fc20cdabe2c4892a2d5f0e69b865f1ca95a9e40296a6af831acc35a86110e3d55361b284732a995efe1428270af6f0d9423997b6a94f0d94a5357bd821a5252bddc6110e0a1ababdcc3db26615ede1f383beaf6b20743c857b390ca217446757b18d6a088435757af8e0e512abd6c70d122d578e0b295e2af571ff43bb57a98b32031abd3c5232e92149aaf3c12d2bcd5e9604997a4a69f201c9a75797864e5e5abd2c0f7016d5e8e1b4812eaf430c143f6579f84ca0a6abcec547011d5b2611d96c8af3715142e58522ae6356ec9319730af33173c08780ecaf2f1e0415057938a8e062432e9792af2b17ec28155a78aaa569abc9d5ef0a4d569e0c495a6acb300b415983692cb11e2e3c5882305655e463b787baaf1f1524293578d8aaa1a42b70d6e104a15e2e09a93bb04a15e2642b83ad07295e1e2cc85fcaf0b046c0b2896302655e0e081857d016d5e0604a80b6aeff22c4387972aaefb0b54047577b8d925de630586b4a707062408682612eb2173c07893830e3d5dde2aa855110795dd638c871b10565dce4598914aee3086cab656ed82ca5bb2bb7c7ad0ffa20dabb6d63b02c15bb608d813312be25acb76576b84a250dc1eb576987620edc43a57678a8e148abb2c12104720582bb1c3a7073a21d2bb0c2d327155d7e30586b0959b2b44566808eaebb20ac996575b85aa0feabacc5510d2157f602795fcaeaf0064010808eae8f005c00f808e846308c4ba355dda8be5772baac16f06ee4e5cba9d62f02715d462c080b6ae9f020c0439654948b154408a85fc89c3138428146978d2e29143c4574d85aa1eeaba5c4df1cfe148cba4c8270f25028e0b695d68143028405187ecae8f1984b9b57458ede140aba1c327019d5a7e165969eae830804acd55d580725752b9fc03902e214f4aea573d846652cab9dc80310755ce644788f8ae6f05fcab657358c1219eaad3c03f0222023a2cec59d2b4d5cce2e397318ba21fb2b97c52f09ba1434b96c4ed13e227e2b95c82b12355ca6210845d14d151fe387947eae4f17542ed87ecae4b08c4ab657238c9205422c8c1130b22028c0635721823a0de409a571f80621474159571d85760f3ab8dc5490f1a4a0a3b6c76d0735268e0bf866102c1251602685350f0225144d1829e8cd319a40948160ae3314a429580872e2f00ac07757158bb2148aa83c1892a0e57fa13ec2b704ca09f2b89c5d929295c463048687111218f2b87c5fd2e1b20042d5570b8136033a406c80d10b65c2622b88f69ef35c247af84bf1ef15c2625a84b91eb55c1e05293e0ae0b1f9418a570387c25abab78c05300aa56e275cd6f11e4e3de41bd8eb8ae0315f408180b8adff0ddc0b78134addf0594b76c11b029d3f36b768fb70a6e3f327acd6ef1eb23cf2b7ec37b19495bee08596f9813a03aab7bc043007e0c5ab7ac0ff2de7025405a56f1ade23aec1ba8eb2ade30ddc1bc8f28addf0b0c15e8f22addb14fc29d8faaabbb2584aee56eb871a5aba74ac04d00923a52b74c09d01dd5b062a396c0adcf28ec4ef8406adcb021404183faadc7022c04683faadc326144b5814eadbf1d4c3aa82d50f76022c1fd56af8ea61d64b5756dda6de2712b6dc5cb0a495b663ae8f0cadaf059c0a856d5820a) (ReplayFast.packedGroup 6 0x154c2fe5967831a53a2cb2c2573279658e47182dd30eb1564c3a59618fea294acafc6b9297565762348a68936326c49205849916e6122cadc357070565661e384d6b2af09dcaab995590ee0e0ab6ec35705ba09dc20396dd0705654e236965ca7bb11f49ee5951a83a1fac19e48f98ffe6522448c89111f1653e9d583bab29b03241a0594ba6de28e2c76c8b331d91f1e0c888e32a8e1f244ee87c70d416526448845511ed651e1768340b06f10ecc1b59458f4620dac4bc82311d22004c4b594387ca097426b58b18abe62c2ca0c8b3327f245448b882b0e3164f622784d4b27722cc9c658598e166162c9cd353037a4d42c9bc7e106295a2e366968aa6c31ff49b0593590060c4ac99c2ad077964c643995c90ade1adac97c4f709d1610ec2098430d5d64b60d385710d6d64ae1568338b253200c18a59278f32555a3c4c8110f11649622683db09a5648e0d4958ab2430d5c16f8406b23f1b34c1f591d85c258e2c8dc11d2c6564660f181e9013e06d23bbc77731a2023ac1cc74f3071645e08680ecb22b22ccc89c47f271955962349564b22306a4a56590f8d9e6072c86c8b90c22057c3838674ab930d9cae4590b90120b84411883b106e0c543d796b0a773067c9dc56f78fd615bc2b896f7006559be382966eb21322c443a46b38ad61acac83c7ff11e91ace38586b2a7731c1c9dc59058d5e072435b57bbaf761f7c9fc584b82f2612aab5c3452ad5640e3d19558a6d7124c9b5590181d20cdac7fc8b71ec963f616582b2a72723a44119392a7cb4f94a30566d8fea59b2c7dc5fb273163e61238243014a03baa0fc823283d5f160ce97c4b1ef06640975833904660cac7ac5490ce563ce06281e4b1e3239c4169392b1df1c249e557ad9166125cbd658ed8e26245a98bc50b262d63ae42d88f6b1d306a499a53f98e0a4fe2c73c8b3092e4e32b30c45f2cc163960ce9572b1c7114ca8858e18e1a067cc0b58978aca1b34a74944d0c2e1864c4b87ecb10320042f99880a43b42ec8b581f52439637e2f998dd8ac2169ac6dc5f30ac2535ac6cc4970e264cb2329c14b0ca5635e0c48260b1ab0d740a283df0729634e4128790893322c441687130931634602280430ef9126624c891ab19f01cc01958cd88ba3132c65c2e12a7e0ce4add8267062563263a788130abe28ea30ac15d0c2a04bac63c8b707796316af481deb1871e8cafc489d8e9e2272c60c7fd10713d7645c8f5c8357218c1b2848930a606b479581ab27c14f6e45c93dab17f1f8c43a5849904e1e42c18d7dd10e9174ec1885d3308123561b39849055a09a43ef8338911722b444583e111a94a6e8fb929ab17b00fc02081e0a9570d7ca5558bb835e614ac5cc35f091962de4548790b16b080486758b3933e0a7ac58c81b147562be02a80570f2962b63f58312b1570a6cc54c9a112e1629e04682b2b14b118c19451f7a3ee4ab2c51c2670781628613382b2b13f122c21f477990121de2c4ec4a7097e4872c4dc11d026962263a79888b1330d9cc2455759ac655d2c4bc2ed05d200caaa0c88b2a816256249956ea3ef12a48fb5893818a5884a0a58918e9e204c51d588f8c2221d2c46c15f0485622e24995baa06320bc2b587eca05f40c42bd902e8f8f1f1ca365889914a51b2c43c9f5128d1f264718a25145651b462987c9081162160c893409497142c5258bbcb10720b424a932ca13f07f484f58818ac216a2a9ad53518ba1174625587f805e06d2c3ed5e7036961ee62e8423188154d622f84631a15225644a9534a0674b5c2be9032a72320049c858798ab21622c3bd1f92312081489858758ff628eac39c283062d61c68429135041e4852c37d091227e083c91e50b7a16e45940fe9060a16f07e40fa90b6b04360849049133041e420ac10d82122b607f482f586da31648241029132a9c7434c879820f20a510fe21f94e2ad1b07f482e557185d610629f4d68d27d2106a247c48f2ae161ae51b8a38b0d342d490981f522c5529e24394a6b0cf015c28f8032b0cb0d949ee91ff059a0acaa5bc7e10fca1faca5b586382fe0582b1cc2b12c7155be45b956eb0c3014c0288246b0bf043c122585d805603b23bbd857011a153c3bb53f1a7e20aca3bbc28f0eed616eb4693e9083961660748244b0af1df4b4b828eb0ab293c3c4585386ca122420e541d905e5072246c2eb091a1072c28c2b130620f141de802f309f05f40b0584d81be1782c25c12102c1612617482ad04e1174eafc865f0a924f342e986b4b08f1fc443f8764b08b6104b5286b10d661864c21c5710065610630b856f0d5d60fe2b280c5101e16aac1ed34b081160ee40182e5062160e616f88152dcf238cb73442d885a0d1416d9240b06f559c3f0981eb06b208c170880306720e6c188583385c2200c3f658318cbe57e4c17c5490a455016401856b280960b61b2841ab057203c18a54a58ab61afca52565d86ae109cb2e57939106277c4ee8f6113921d9445e837e8d2f1d3c34b56478f6e591a3d9c8870f6557be3aa95ee836323ac0d85665ad825e4a4a2c2bd1289187630e9664ac6705bcb19523b912648ea525c6f714954f6e47593daa883015ca2053378ab64cda999c8e326656036163980cafe71504bf95797857a5e5ab2cd3f32cb1590e07b9642ac47059cb11563f82e658fab0dc2d52c3557ce02095f2a98f))) (q (ReplayFast.packedGroup 6 0x13e431f53d790264f5ad3ec43b294d69ee21d9672b4f313e4c2b5a77863603340799082b4eb027c019588f91d2623ad39c19f0d6969c6236870112196236383988cb4df090c0528246b4db225c0218041072d689e1ae9a26a8af515c2035a6b8e624be2ce5c561339569a615f834b137e264c4a0800704f1698e4719a62a863207ca185a67b22a31bad32c1912a76214c34d5a638dee06442af9a4513be289cd3195468bdf11a437585ef34bf093cd3059c38e9a1fccce190c28bdf11a40c8855f34c217bc4ef8a2734bd698e42986a08bdf0934066881b0abe11a416f88e3278e282cd2883290656542415c85ef2da969860c8855f26f225f49f6934b34bf1a8442993f4b4bb10ac6675a5b902a1e12d28c74d34a1543e401950eb4b31f442ef590d9256373abdec21d2f7938663758e18a79f48e4ac390cc96b364349e7854716b1695e2358c4ab4ab24746375a538602040417f5a518fea4dd2d27c51b0bbd50dea1b83ceb49b1564cd85a4ba60207ec8675a49ad4a53a2d23c46908095ebe2b286cd2f5d49fe95290b5063e49faac2d99b0a425374ac2815d27f9691616f98b0b48724b463647c98f921a82d20c7bb107968fe40197e71075554646f88170ab228ec4ef8a872aa21002d1ec99513a96156c2a8654b47711ec2685a2f88fa68ba525c8a5149568e623f8914b46f1bcca345a35823a5e2e0b6978aa9f3209c15785e50bbe0394a7c5333a8264dbc9995a3390464e42d18c56b0d6d68be12b99248f13013c0268788b45b06dc26c5a2b9076154c3dd5a299002507ad13c3db27b9689644488d2b4471eb441e5a21903e5dbad0fc5470a4d68761748338b43715ac38486aeb43313d4c8f5a17889e50526d7c44f306936b631b81cf0c79363ed0b8daf3432363c48f8dacb433685c4938dae9b5b583c6d6594188fe6502d0bd9151b1e24b46d687ff322a363c49689071b595176401945cb42b17cc38c5a138d0e1c62c3ec0ad30f9684612e825f0996591c4685a0f804e0582d06c125341702940da577d8aa65df2d04c70d3035681e44788f4b40b1c549e955b78c16067cadb5a03833e50fa242c4850d4d680624b8918b3ff05541f283beb02b2214c0a59fd8f2e555aca8c7fd0ac214042f986d30b454dae1749030937309b41e0467982be22e4388882f01d2124c9b5824732a219e415682a713725634055c0ab067926e60c4808f0a8e15442f0467989261c444dc86793046146c17695c8b2a303a4417811532a167ee30486870ce967e63ff88011b2d58364b7899f2c1967de04980ceb3eb12c426292aeb3e71ffccf8c88511e967be3a292feb3db259409a59eb8ac217cc2d159c5a91e1d4ca638657293952d647094910c0252d2c74d9c50d9e63a2cf4c14933cf225c1cc5979aa3210cc13b997914f1679622095c7829253de44b94f6a9eb18043779460912b1bbc41f428d88a60524a7a828d112a13e4ae359e382365752cf0c55b1475677e21484251aad67765018582b24f1fd4c93541f91d6507a818c8e920614e464749390a70708ac9c1599591466652a93c8e92a4d53ce36694f2b23b11ecc8e478991421e22c6fc80131bd06ae3f281aaaaaf1fd4aab561f80a2587ace2c6cf089206a420d885f338a2b4ace9d38b011e01442f0544990be5122beec25733a50a364048453029253d41468317112a13e405d97dc93571fd4aab82771355676e4008836b03b1b54c0e59d98f46521acebd50d33ab33dc4f059d389021352ce8c5510bf9673ea5a8a4cb39b113c67859cb8be6177ace4c45128f9671e2138cf0b1a7207cb9d54d5915e5364c6986d929a9634640298d087df50543f083eeb07b0b64c1e537181d24dc2be5c5ed2f9567163eb88fcb3871564a1955838236560ace0c2df080163ce0cf98f2b33722d4ccd59bf89be140aaaad34b27da5552cdec803148d66ee41085e2b3730cfc2fe59b7909e5192c3ac81730e959fe2f6967e99a31af43608cd0b07f1404c1f57e3afc60942a94c8212a5166d6364975eaaab555435059b18e9a1fcccd859b38a0618facd8c8e310320b7c51d59afb2f22772cd6c54d0c7d4f96ccb86f527c9586616a9618b35717cca1759a989d618fa9dcc6c92771669e1709424b34b314c54589e1126e1804378890d0f861a82cd1c8230675668636f9464b33f190cadf599d8ffe241accdc5210cf5666637d8dd0b2db2084cb65997902e1bd44865995902e1bec486598f9032663acc9c2e1067566463eb87df106d663e40b8d1eb31b0e340f447918f5222d440e85198a321e42cc5c0bd0ace16a227bc80727ce13dc01941578106055acc4c0cd0e0242f227bc4f70b45661e066952e83631aac0d859858ad61abacc1c2df3289549e3aa9526b3034dbc534597f903a22d43d18790afeb200c41b43ef9002113c1f797f5106d65f62a996b0b28b1004a2b88f2a6ab2074ca243ef900620dcb9d8553089e03142fd83ef14b64d5426c597b8fbe0ceabfac6cd018a5054c1f8a5b05c65fd2cbcc9c906fd65de4009970b1e71b34c7959758e9e20549ea43ef87de0fb404785fb107565ce2a9974cb2e3011401f85aaaa4f1844a9358f98f321fd4cab56b985a25f9cb5c415782ae0964c7c596f88a25ce234cca7914ea51b4a098698b2db17cca185855b0aa286a359c19f0d6565aeadd97fd0b5165163fe9944b2d3) (q (ReplayFast.packedGroup 6 0x168c3a58ce1083e5bc43a9843b09ae116c6af8dab04ee555c77b89f514f21cfca8c4d5f91021fe41ab82dd2cba65144ef8f612aae6be2670c74b09b2168cd8787531ca2555c51c936f087636d4716965c8e971d2c6c1844d09b11d2e2d1874b09b133767b88f3905f23a025a1c2c1058a3c923a5c4d7089a10ec6a382dd168e1d546be8b4516861d4c6bc87f9083e5bc43ed886f0fa61d643ab847b08fa20ec67d8c57102a1d2c6af85f31ace17bcd248d728e971d4c6bc887f168a23743a586c111e629ec51d855b1ae61b24d7345a389b2168c227844d1969168e26c843b339a38b426c844f1102237426c841f2de26c3c3f1874b0ea61f4c3aa8ce715ee33ac65f87f13636328c40a954f05be277cd538f6114761ae43b19ae709d615d46708cd50abe168c2f98cdcb63711ec26b5a978abe6a5ad8cce8f1d3612d474e43d187a21f6c3e99b0d05a66b521e8c3d10d171f6c3e9883a87a3010cb78885b362e0f4408a81890d166b2c46d5b1790c6216c46943d187a21d4c3ac885b11b65b2cd429b03889613621e8db0f07a25bc4431885b11a209cc3a987592d966a14b568de91bea1fc443f984713ea29e4d81841f0e7e23cad81c55110e2216c1ca8185362d0f4645d80432de21d4c3ac8f211e065b2c3dc9a8506de3bfcb5682f5058a0f44d8c831b27e656e2345c0430aa25bc44318871022a062404782cb36060ef21e8cf031dfe0f44345834cb63315440bf8b39011e3c0c77f80f529f60f42d8bc0430fca1f4c18a82890226023a16bc2a705ad51c63f287d306223de46ab9471199d6c562cc8502b6271d543ab86650a4d6be63a98c0f0d721af4d7c5b1198421e646165b0f8f2e6c363ed87d3106d51c621994708bcf2ebc5d5979507c2355cb8187f1078e1f943e98a7b14060e1466796c506262c9405885f50bf2373cae793691b850e1653c89c910fe21bc42d843304ee179c1c25b0b808a5e52d84c6b935ce6bd2bcac7530eae152cbca8b24b60f24b45d756d9adb23bdad82c1cb036e4d22d81dadf07816c0645294b4b5ff1aec7235afdb5f633c42138f28b1d71f4cc755afb9ca209dc6785af9b5ce38f2d7bc3792c653a46438885b1d216bd635e86c11c016a563f187d335296b9e3ac875735cd6bce4318871077e56e423d9ae8b5e30d5c214837eb5df1f4c42d81d103a623f2d76c08100f2218c437887110d2216c0e781bd280d6bae13b8f3cb5d30b3c9f9421f90c621bc438886910b6089410f9406b5cf5a94a2656b790c621c413082292d6d6b9636d8de0b5c707040a081d726913de67bc8f051e0612cc77f5ae1876a0cf2d6fc22504c126b61ab888305ba09dc92089ad06fd6b7679c875d1f616b6e437885b35b3153431d5829801660a2b83c1252e0d49761bb837924b914663d48518b5af30b44948c34b5ab20ecd69c55335256196c3287470e8a4c82c32d2370e8248caae1c7d90fc220da92ac16d04a112364119254803750d4246801b30c9508ea119467924e24bc4968e58a847508c6f8891f1be5508e49195c2835b0bc40d698529b6f156c2af8db6a3ff1544a33448d8912508c8ff82cd06ca067420e848d0fb22e52246c48d35060acad68c031055e1492bfbc7d12fed63b624498ecab131824ac4401b833a006abe2cbab125630b200dc07d00f600fc00d801d008a02048ff848928460b341b2815f091a105c20e82b335a21f643f087eb099a5f140ea83fb21da5c3cc5b97ff10716b4603d801735726b42c32d1ff0912508c16688b906ca3cac0af97c5033a5b8cb72848d083a6194c0c82f135a303bc1205acf8d0e233a9afd5c926bd6b36540858717796b2e3db87b9011d6b2699390cf0b664c72d63c91f16c56b06458861135816aae2b59aaab5536674d545ac5849e1962a22c82100ae01442b09444b5532d8cd54892d322a2d42d54c91f16d122be41288af315d525e4429496a83b151c2a885dea6e35074d549370b58748fc3c0922eb16f1e9cc5b576180865d82c32c15f0e221224c299a8305e261949b9999ab583014c02b867ab57f22e41b38874b57b1ca490c558991125622d5dc8ad14dd6ae63888242af3b015cbce59718fd61f64cb84c87b572321c3768e44b5731b7c3708c969d3f0b1474f594d85326532d5bca8326962a144e48a870d5a3d843fa82dd06ae109cb2e888304ee555c17f837f34a60e0c2308767356b14ec1638f2c92775ca449d842cb5671804c445ab1a826213ca3059ff88fa67faa89c0eb2966544ad57c1ef21796ab630586c934356aae41585e8b34b10ecaae55278de21804cd2955508122a0c3e2890c94331ffc50c4b5996b2549c9ef857132616aa62a28526b54f0d5c4409944b54b228c37f890ca7af22949eb5aa381921702c18c89711d21f8c2b89830b17f23a4c5f86b6b54322844865a9f90ca1aa44895a9da89a23a435886b50ad615bc2b8871f2b9222cc43a5a9b855e6042d4cc56d01ca17a2d4bc6f70d396a5605e85aab48f213c421884910a24caa2c5c2df348d16162c587bf0b096a4e3aa87530f756a4653d9a8f9ec2555ad46c7f310fe1afc47959618e9a238c16e9960b5171d343f9855914a5659623e99648f271e543c984e5305d6a2627c8893350f1ff4c2b59af86ae553c2148881335d6a161698290b5070dac177841cb503158cd1450afa15e482c0fa915cb4ff) (ReplayFast.packedGroup 6 0x218c43888690eaa216c04380f5021e5104d96893eae2707acd9a8f0d020a07b449f8eeb2ffa3eacb899b2ab66b132c1305b338c861d543ab86470c9e3eb4d0f8fa8b663564c7865b2f809a0af449f5a3d809a012c7a683a91da50f561ea9a3d04f16cb67d59b2b8a623ea2d94c52d29fa14d4d93db131f516c260db812136116c960e88f8cb6470f1c14c814b2b716c86b7596af1d7a0dbc0b68134b61f51047d45b0980a64d22d82c2bb05356bee0cd93e0b5d73ecc48d890b92160e12bf1c1052fc60d2ad70ccc70f365152d6fc7db0fca6b84d745ad581f2041474c5a8d80826c12670c7db0fa63384d748836b4570104d714ce199c21f4c523942f319f0b3cd694ce187ce11ec26b84d108a23382745d8cf03da07bc74559c780a201541a059778fb61f4c41d81152c8d6516d368b44b19f3b241008e8eb0a701043ac8757014a048c01957cd812a59d2a27c1910dc21af4a27579585ba6512783d36f1e0d2be657c8db5338e360ab6fc7451f595afeb5f8f109faf14d42998fd68b2b1d4c3ab8594ad7f3bec3c08f20a9fb14ec2a08faca9571f944389adea8e308a4ac94ee59dca3bfaa33cf530e8a3bea7bbcf370e8a3bda7a5c9af06013cf6aab994b2cb93a1e3ed87d3106e20ecb5685e785aa6b4a1c2d99d070912363e987db10690f4673b857f1f550e1643787530eaa216c1e89b0d05aa3a1c1c2848d0f762bc4ace9470891b12347438df50ea637a45d58baf361a0f443ed87d307c20facd6588cd1aae20ecb6285fb0bce3d2c66743859d0e12341e88f3d07c2355cd8688cd17562ebc1f59acb2e0637d43a98de9078e1f6c3f287d310760c44bca85fb199e0e147a5db092a313cf6a118e8787a26c3416a87db0fa60f9cd6a4af99e9610cc2158d46891b519c4968c39091a0f443ed87d3361a5afc9c44af18ea61d5416a854f0f75123624e9423091a12741e89b0f0ea61f4cb8183e907c20fac5788af905ea1164d7d84311f3a3ca43db93891cea09dc5a44af987a21234b8183e115e212743f287d306260f441f09b0f0fa62be422c8cf1271229cc7ce4af1893a1f6c3f287d315e20c4c22c8cf114e63d7c41d84c5022a3c12578c49d05ea11644969afa891b0f44d8787db0fa612345788e87106e23342628ee58e8a3db2743c087093a1f943a987d30eaa5b94ba68e871e7a53f43f28ee529553cf604287530eb20bd41488f3d05f23dda578caf107a26c3cb6f97cd319e0d14c2958cf8fb61d4c3e987551eee0b54d1558539a7224ac69b57cd87a26c3c3a9970307c20facbe68b1f164634bc67d9acb35d55f361e883eb07d26c3c3a983452f9a3ddc3db8e74af9b0f441f09b0f0fa61d7c1a28b4927123ddab6fc7e50fa65b7c021831315ed5b7e24681ab2dbe093c62156df888a5c12578c86310e2121cab98f2b15e25f34763c76115ed2bc64318871090e3cacab983d10fc61f943a9952d2a6606a4be699772d5e2d1461a8c0f17f62f0413b8af0891b218c4388ec7090e55cca538f2b038212340dd83d1361e21bc3a987d30eaa216c79082d527121eec2a794718aaa18f29c4c3eb2c8d12363ed87d3351a12329b6c11510753b1e9b687e510e251c420d8ec71cc63c1417d8efe9d8f06840d2985307a26c3c438885b2dbe6c347639388b0a71d643ab807b319d51c69b6849d07a26c3c3f2887108826c840dd841d30a60e94b6f807b00e651c2b6fc49d030e1d4c3e99b0d05aa5b7c3db96471cea2d243af8b22b6430f4422096af3567398c77b82f91dfd4db624e83d1361e1f6c3f288710fa64db4222844115f22bdc77281ab083a310c1d294711e423b2477096df04020facd658e8f351b043c41d547190c621bc438886910b60734a03810d2b254db643887e508361f4c18a8ee595f22bdcbe64ec78ea61d5402197032f9a01e4ba6474b85220e2418a43d18e965ab41e845a3863e3bea1e8c3d110e2216c2d18149072d3a367638e8d03ea3b82765c2cf0565168e2d18d5717561d4c6f483d10e9651c4b789a8d26da116466781ab2f9a09dc6388ef71d9607b4772536d90de1f9443887d30eb21d5c18981d7017607149b65a8d8b46355c6fa88dd0ea637a443f8bab0eaa37bc1e8874b28e2107cb7887e50fa61d643ab9b210626031422281dd0176370c6ca9ae700660d5c6f0815d351a3764d598a78b643168c6ab8bab0ea637a41e8874b28e25bc43ed87d308b2333c0d597cd04ee31c4ab98ef71dca07bc0f98e931e76601c41d547190e21d4c42d83931ef237a4a388df4b63f1554d495b1d8a625752d7ec87110b611640e68396b5f71d4c6fa8cf11b0636d42119afb1e516be66788db5084637d2d6fd7cd0835684619d849ab39b021404482609abf021c0429a928e97168cb7888630fb621c43e9883b022a33843a583c102f66b7a3a5c7d30fb620dc41d855310c61d4c3aa885b0e960b3c0c488d30f753386b788d5e8b475bc443188710b4667342648ce0b39b67341e887e510e21d4c3e9885b072655741888d8335fa36d2ce6c5a32de2218c438825d339a1d2c1de59cd8b460f44b7888630fca1f4c42d84c934220c44ce69a49925233bace6c85b10e20e4c6bc8eb90866072c716cf291ebe0be47384d79925236026afc86310e233861df83bd02f61d2e3ed87530fa61d5441d88370aa6045416796470f75168e1e89b0f09b2))))) (q (q (q (ReplayFast.packedGroup 6 0xe43a9875907360a547a682f513d9299e4ad8fab365a17644b289d700a60a6c7bf816f00721d4c3ac8f6714ce3cc402197071dd6047409a836f06ee0e6cb6582951f1a3d347db82f506126cbc73b945f2751299e2ec89651ece256c7d59b2d13ae014c14d8f7f02de00e41bc9721026a3bac00280112e0e24fc01f89911cee0be413c45d992b63eacd96895b1f56275c14d8f7f02de00e43ed87d31286013c7d485d90a9220e22ecc03912b63eac4eb829b1efe05bc4a180491d42013c7d487550eae1494d8985d91f5a1ca47d949d78a5a14f42989b271f59256e14d8f671efe13044ad8eeb023a0a6c7bf89d706de3324b1949d792b63bac08e829b1efe332453389d71e1a3d9c25f963293af53f4798895b1dd6047414d8f7f02de299c09a8965129e3d9c4eb8e7705f24ea24ebcf6712b63bac08e829b1efe05bc533813512ce275c14d8f7f02de07449cb8f8ca9fb256c775811d05363dfc0b78a67026a259c4eb8965129e33243a987592d960a547b38fb705ea4ea473b83091f1a12cc45e83d8a753025408080b494cf256c775829b1efe33240b781310072218c437887110d21d4c3aa87590eae216c1bc83771e623e3402182932d96276c14a839b06123d9c0468fb705ea3d3473b8101009a5bcc4a689412bfa6ca47d496db280d256e4ad94fd1e19256e4ad81051ecd256e14d8f7f09860a6c7bf8cc90ea61d644ad836f06f20ddc7988f8d0086276c14a839b06120bd47a68e7714ce02d404893e1024a6c8c7694a67929a25444e18a6699930b147b3495b85363dfc0b7895b04a207ac664894d137e4ea414d813110e2216c1cb8f311efe05bc4378f672b6201ac73b8ad7838e18fa035c03905f202d4aee8ad7001a01ac49f55b18fca1f4c18981c506214ea63a987591ece4ea414a839b05ea5b147a6834b06360c7ca598ea0a7530a6c0988f7f02de00e443887530eb2216c1ca83cf2c662754002800b0236250c0e28ed3365239dc7db80b505ea6a12664c29b1efe05bc4e983ce92b70a6c7bf816f00721d4c3aa89871312262c4b089d31382256c7988f67058a299c1b7813507b2001445d88bd12823edc29693a894cf0a6c7bf8f67058a05bc01c87530eaa1d643ab96cb052a0e6c1498fb705ea3d3404695fd06963ea418f85250b963a824adc98913a605bc1608379079d0a6e14d945f12c21a2c4ad8f672be23c340b6970b199256c44c48a671f6e5904b6f55b1893a0414b8182512b623e7cb128e77038e5c4aad8c1ff03f63eccbfe8ea099933d9caf88f0d020a05b44ad868b0bd60a6ca2f80390fca1d4c3e984c52e261ae40e381c9199239dc18a95b1198e02e405a95dd110615743f9966aae271cfc7d84cc99ece0b1c0829a3d0fca1d4c3e98755038e072473b8f8d062a56c425c9ae11991299e7b382c72be23c34082816d347a00e44b78a6712815c2e7b395f11e1a05b434580392e15299ed948a66ae1726fc08287450e663eb47d996412d823edc7d482c72bf95c0e089810f1cee3a84ad880930169589608295b1016a002c0499b211d423cc4b9e82bf06360d2aaf8c95b29fb04c4437885b2be1256e14d945f1dd6256c73b8f67020256c4b79495b9dd60474d1e829b12c25c2c786816d026a0dbcb578f3112b65c0c15f8f6692b71a2c3aa87570a5a019ca7e96411f6e6ca429a8ed314ce3ea44b8852512b616bc2e597411d4153f6089803f1f5a53f4b1285331f6e05f47d482d527155c2e7b3970b364a047414d8961026a0dbc1bd96af1e615c2e0c3868b022600fc14d899102e205947d68ed30aa24e6459c8f4d05a23cc40e88f8d05ee5bf2b81cf671e1a05b47758039020a25044ac97031d425c2c18f83211e9a0e8c7cf570380723c340b681051dd600fc345813110de21c43ac875700a20274019812f2d923ecc0f984c5287156c63a9875905ea0be4ad88f30addf0f44b32c1c91f610a6e098886f10b625b414d83a907463b4c7cf96ef03ee080c7868eeb2be306f431f4a679da61d543ab852d2be25894b208fb70a6a3ea429285270b92172c3218fb31d42083c533564185aa2334d6956258a5a218c43888690eaa216c7d685332da26c3aaf8c7530eaa3eac29e8fcd1f5a2334ba6443f84460982150c91507090a6e7a688630fb657c41d28f9f05366baa14fc22f29650a6e1d28f9f133a21bc43888690ea61d543ab829b00d205b40b88f0d1f5a599411389a31f52009c14f8fb7119a1554ba6429faf2e1e0475082a1021a589214dc3a51f3e267401c87530eb25c4cd9597031f6e6ca4d97829b04ca3cc402196af05a20a441c4843f1f1a0a7c75080fb1ecd0a7e02987550eae5c1c77583ff1b1e1e047d485d90cda14aa14dd641053e0a6c7508781063608ec07885d91f515c0eb8983a51f3e05f4029804d133a5c0c798826505360c747b3570385aa010cb81808f35a614b47d5893f365b04247b35713ae266cae15c8f66ae2703d404383a51f3e01344ce87530eaa24fcd948fb72e9a5c0c4668f311f5a099429e96411f56043c75055f19e9a01344ce896d0072218c43888690eaa216c76983c502ca046cb7781530c863d9c15c9b331f6657c4b89808701ea6caca20893f1d423ea418f85092b295c4e0f59713366a3a840fa8f0cabe3059408d81530c86218c43888690eaa216c045818b28823eb4af88fa8b657) (q (ReplayFast.packedGroup 6 0xc54b208137350a3ae24abc0c90a0a3a443a987570a9e140c2b988630eaa034c4ae89571386517c05b8f09022a39dc7368ce12b26098404490a10f75338624e835119c20ae47344f358c5a39f2784c7530eae153c2818eb58fb61f8c1ccc5e31cf6167c3f187e510e21d4c3ac885b29ae06e4d7781d103966a1420d83991f223b047868f349d230c6cd748e911ea20c7c7b54e9186366ba473b8e91006e39a418f8e6c9d233d8c08a831b35d2258c0248f3f06423d247b38f43058a3c247a9862d03123ad413097ed1d225b2c7914f67822a3dfa7b1c11500920c7c1938f631ece3d6c7bfc4cb2b253d9e4b187570ea6153c28187e50eb20aec7848f6d0c5a062475b82612fda685cd428f249e1314ccbf84f038ea61d5c789854b0b2a39dc2818e630ae600dc04980f7016e25344a4895501a60c6c7819ae91df60c7c77f4f0392c6012479085351e623c543168eb12bc63b247848f0302de0b244a04f0987523bec19383a51e113cc629a899f009221bc42d867d2fe618ec78196eb1dee0b0cc028ec9074a0ea478497971df5336e00885eb0e76336c78c86272d853aee3a987570a9e1b4c2814cdb8e76336c0084eb39f9e192476d4d3f885623ca66dc7e30a0a1f6c06485eb0bc603f402480450fca21c43a987590eae3cc47698627037a07540e780af08363d3428186d500f202342a79aed00660464b828cb990e21d4c3ac82912b6a32e466d8f291e6e34fcb9f8eb907523d6266dcf0d1f263e74161973e9973397475d8eb305fa34fc66d842919713d3606486d31da53cc63f187e510e21d4c3ac885b0372074cd7781d10396106c7cb8ec31dd6535cad987530eb20a5479c8f0d86f634fe69f8d65085632aa775c86f0ea61d5c42d9ad90a053b4e3f187530fa61d5c2d4850300f26b6c75ec14135193a8633087189cef1d4c3ab854b362924d61c2886310de1d549de867b1dfa24d2664cfc90b663efa322cfd3199219143238ed499933eec3278ed8995b05ecbb84bef80a60494a7e49ed8b6a16e47dc41358a8e6c4a008c0111d7a04d47d689ed039e1d1478649ed826a3f321e8c86310de08f602980570ced04d64f68f0d047a0f443308ed3026a5c4a4f6c9ed00aa3d3403b8079047a0f443308ed3026a3ec4b608fa900223af43f1886f0fa61d5442d81b7039a1ad447e8bef0d0e1e04d498fb6957f334466949ed847a0f443308ed31f3e04d40088ebd008227b40a4814127c26a5455f8cac93db04d47d8823d0c86004475e81cd0382075c7868eeb1cee059c4f680ff023e02540a795bf12da1aecade4cad9f1a3b4c09a8fb110c61f9443887530fa63dfc1e0839b1ece0c4479882f706ea32a435d8cac957f004475e885b2dd61d54b0d9b0c847b004475e94371f560f44a1b96c11f5233247a6885b00223af411e984b030a56e4b7587552c363edc3c08ed300f201440398abf0d223a840fa83e736612fbe5f786bd18393eae0a080111d7a08f4c258ed3026a3ec41e8873f0e763c347d59383351933260088ebd047a612c76983d100aa3e7ca1b8185199150de0088ebd047a612c76981351f9b21bc42d8636826b004475e81c302693e7e0088ebd00821d643ab9ae72d4a04d60e78eeb1e1a27b409a4cc9b096218c3ed871b19920e8c48a4cc990c6216cb66808d059e2344348423d87a2004475e80410fc621bc3f287530eaa1d6442d8cc900a605e409082272e4a08f411d93e11e1a3bac0d68f9f1d4202bc0ec81d701763e341ff84a31b1e052431b82952d823cc47d48fcd07523dfc0b9963f05820dd4a1b4fcd90c621c43aa885b1e9a0ef43c0961b1f6d33267698fcd19923baa7e6c3d100223af4020886310e2048c0cd82371e564f82664c3d100223af402087e510e2063466481cb039a08ac1168f8d08363e7c1ff814135524d227d9c0512a41332678681eb2e2604d60b3811f00223af40ed81d91f1a39dc09a96f52b2e2532533c1852eb127b60088ebd03da07d4775829b1d41275e09093e093ab05a4d8283d7134326844ea495b90c621bc38e8717047619da2ecc7d32d550f467d983d11f62004475e87d310b6256c2ec88fc92b71f8c3e983d113ae16ac73b8fb31f62256c775869510de1abc0088ebd0ea61d640a489ed052a3cc43938f0d039a3e3417e8cd119bd27b61e880111d7a3ec44eb8fb32e0a17660e685d893af3ecc1e88fb100223af40e585d892b7004475e83d11f623ecc0db85d98e4e3c321e8cfb300223af40e787331e190a6e0289852826b0bec7b3401180220a6c6648f7e8023256c7d5829b1efe05bc0088ed30236176473b89d7026a6cb41e849d785363dfc3a9875906de0de41bb8f311f1a0c2414a45d980223b4c08d804b12b63eac14d8f7f02de00e43a9875902060f4409a836f06f23cc4b6582951ece3f3417a84c128a90f4608d804b1f560a6c7bf816f00721d543ab895f12ca25ac4a1852d0a623ea4293864302a500464ad8fab05363dfc0b7803900a6275c2ec8965365a299c7508049127e517c4c889ed1e620de4b9081351dd60464008827929fa39dcbd282fd07a259947c654fd8eb21d5c01f9a7493db256c7d59b2d0072275c14d8f7f02de299c7508049127e517c2ec896500a604c443887590eae216c02189ed06de0e5409a8119023a00cc775809f1cee5bbcbd249ed85363d9c0248f7f02de) (ReplayFast.packedGroup 6 0x134423d80f081a7153c3f1886f0ea61f4c3ab885b01a5087e4918e2281a7140cb0086d301a503f675287371d51035607881e709920ce2035ce891cb63a6c74c8e9302de5fb41bc81012aee01aa069c1cb0b51034600880d101a6004406480d507321d542d793bd13da3324064886f0ea61d5c42d80fd0c761b4c0de86c903a6140cd7682270e321d542d793bd10de218c33b83d1019201140ae9348826f0ae417d831f2ce903f63aa85af277a27b466480450fc61d4c3e987570a9a189c28185a9037221bc43885af0fc61ad407e812f0fa616a408887530eb21d5ccc594d703a200ccada821f026e1c7210fc86310e208b479541378312218c43882611e561d6403b87530526132c2418eb90c2a2bf206ac011008a218c3f1886f0ea61d5c42d854b0b2a045473b850301aa18ec0c48137289a5ec40dd826135ce19144ab938d072a0e1209bc86f0b2a216c31d821f0a9616bc0c48755277a218c09b86d9126a19ecc0d8690826f21bc2ca885b0c76087c2a581150b5e06243a987570a0639dc3aa93bd008a0a84341826103d604dc0f38221142104de03b87530eb204dc1498453052104de437885b0c7604540c4826100aa218c438895d2c823d6409b822d078904de0248edd0b3e3efc7628fdf01ee14d409b495d822a062413081eb12ba08b4508cedd2dda3b124aec87110b60e5c0dd80770fca1074797895c933f0594ac1495d90b6641cd7e468380aa218c438864507890e5603b88710ea61f4c3ac885b11fa0e541498eb90d05255e3ed87d32c8220da341c91f168119163ed87e510e21d4c3e9875910b6132426599db062a0e549259a851d722bf412b8615819a2a92150c86f10b618ec0c480c9008a218c4388869011e501c150879d04c10a863ed87d307c66bcc41b421f8a9604540c48e770b2a011459c821f0462086c0dd8261322a0f8c1c286e91ee63b147c397551f31087e02987530eae140c2b987550b5e4ef406480450fc621bc43886b5269203f42cf97a5129225544ba861501ee024c2d780fd0192014c9a481190312216c348981b35960e1415081eb043e67dc3748ef31f4a11ac0ca459f9cf216e474142a191b6098207ec2271d4103560088e7701920114d8480110c5a1d542d793bd1cee165406a86450fc621bc35788630cee03243a987591d7a07340a4807717ae2f64b82829316661b7457382771e7503563168755277a21bc43186770b2a1f6c3f181b70d6a1c5c38c822d1229034e3aa85af277a3c442d985b91e263c743a987570a96140c2b98e771cc65e944a689630b2a21bc42d80d31d6218ec0f095e304623b22069ca1f1cee398c07b80370a96165402287530eb218b40a48f150a66034c7648649300a05ac15a8683052622ec77b9a9305863c82069c149133e398c07b803701921d4c3ac805335c65c1414a8f311dee3c84d6f8eff1df60afc18f979e81a300443a987550eae03540698f11277a150c281857301fa165473b85c91e32398c78e80d1041e3b24d8987211e2903f63a987570a86140c3aa8e7f277a03243ed87e31e261794b60866d1e2a3b2407e859f0e6a3c6207ec5730fc61f4c73185a92f4a18c44a697851d61034e00887530eae03f42a58e770a0615cc4ab8e7901ee024cbd2894912aa034c4a6896301a207ac08a80c912ba3b54029817b1d7a3afc15082611f42132c2648f811f1e05bc1bb813892bb5e944a689632c86578c77681b71d7d255e3a987570a96140c3aa890b8be64ef23cec19935f503f606480110fb61f8c43787530eaa1d5c42d80fd0a9e140c3ce93bd0732255c2f2479d802203f406487e30fb6178c3a987570a9e140c3f288710eb2216c75d839929ae3b4c75f9a8503720744d778f33270e3e3c20d8f0c81fb03241cc890b01921f6c3f1886f0fca21c43a9875512ba178c7e18ebf1972074c7758573037203140e89aef0d6a3bb47c7841b0f3a03f470f8d8f085633623cece1b19ae10ac6cd40fd807214fc07e80490f3a17c45098a1102ca05c44aa8ed51f76566c0f582091d423efa65cc0c912ba3afc3f187db0bc6242c07e8049008a1d4c3ab8e7901263d342818eeb00f202342a68fbb02e26bb40de81d526923bb4a5581190daa575c65c896505ea253c05a495d8fb61f8c43787530eaa1d5c42d93bd0a8617942818957ad825802485c0c90fb61f8c43787530eaa1d5c42d8fb9277a150c73f85e50a065b0433685731dae0e64760954b2bc639ec4b2894f2f4903560088cdb01aa3c0a1ccc1cb039e3b4a06ac0d5091a1f6c3a987570a96676c28142a190c61f6c22d846f054104de0b299e281ab141406a80f701f60e6473b8e6c81ab1d4c3ab854f0a0615cc282886f0fca1f4c3ac885b026e25344ac97a50732165408a8e771cda242c06980d5013607ac7308957093a06dc0dd863b062a39c4b209a851d724e3c733495790de216c13081b7031218ea485c31b063e6ba473443998ea61d5c2a7850301923ad209bc7530eae153c28185730a0a03243ed87e3026e07ac068839903d625bc4b187570ea6153c28188630fb61f8c43785951cee5ec42f989571cc2257472f8225044e246c739890b1d052576af1811f1cba5c8c79a495790c61f6c10d82211d06244c49a413792c61d4c28280c910de1f943e9875910b6255c005809301363c242ca8e771cc206dc0dd863b1cba))) (q (ReplayFast.packedGroup 6 0x8147398e830b9e09840e780f109066b9c38e49358e9639e400884eb0fc6193c3248e831cfa173c2a886292e1d242e4c889d1079d02de0318067016d1d2e2e586458eaa1d5cbe340b7816e05422a6c4dd0a190e56c55814e816f25c44f9850c80d30414083886f10e26b545088f6b00a2027401f93e100d2052c05b8f71038e076409740b794226b5402886b9007e02749f0806b802213ac437885b028218fa034cecd2d921ccc7b94011802201ac0348a111cee2522034c06b0c8a05b400880690c4e25544858f712fd6242c00880690c4e01ac3168eeb0ae619144ad8e810e963bc402280b71db6014c11897071fb207f475440b7802201a4313890b0a9a3f741ca895b1d021914035962303f214d405b454d92160044034862700d618b477585730c8a256c740874b1de21f4c3f185a912aa05b412596412d6a4edc3998fd92ffa08c475481f51db50e5600880690c4e242c7b887d30c5a3bac3f1895b0b520b0c4a896411fb90b0e15a82c705920b0c1ca8f5a816f256c322801100d2189c3168eeb0ae601ac05b874b1d065b0473c40b780d60044034862d0c4e256c05b896d0fa63bac3f185a90c8a15cc3aa89350a9a046caf181f512ca5b5c4a786432f4a39fc73c454d802201a42a6895d1f7e6c4c76e495dad823b541188eec92b7004473b806b00d2189c48587471f8d25564c380b7802201a4322806b12c2028c313862d1dd615cc05b95e312aa39dc4ad8bef1dae1cf476d495b802201a4313806b1dde1cf47784955802201a4313806b1d02398472f872704623a0a05bd45f12c260a405b4951856a004403486270c5a3bac2a682c505723e2c7a185fb352601543479442929301ac08381051ed524d603480110eaa252406a89351dd9252675196c11d5524d63aa80d52ffa3efa485c73f00d51d2e07f80a32aee5e02322c01100d2189c316806b0e7e3b0a30ac5311285165629a8942872b1f943a987d30eb23c943a596ae80d3004403485952d7a01aa150c11d2ba908ae3ed87e50eaa1d6416682b327320e8ca6540d380a6275a05cc88332ad01a6035801100d239dc7e2406980d601a47b687391ee101a6069806b00d200442a787d30ea61d5c28187e30b52284443795052d96216c31d81410ae6051c0228759054202e40298033012202dc4a889c3072a5b2c125822b05f23dda1cadb0b15e108ae1259b171d0e0d4a05cc011008a01a42a787530eae140c437885b0c76051ca8296cb0fa61f8c2d482a101a601ac50885730eaa5b443418e7f04563cdc17c80b912a2270cbf442a196860afc15c8f2731f63c8a115c22b05f21ce479c422bada64d14299895481a72574035406980d600441ca8e771422004402283951cee21bc42d854b0c7605044f680d30eae1d64029803301221d4c281857300d61d54115806902ea0a847528e7d2dd60ea406a80b71e6e3d4cac8894d04ca62ca115c011008a0e54437885b0c76051c0a089ed01a6014cd73950500d6242c32287570eb200440228053006602443a9854b0a0615cc437885b0c7639dc03588630fb61f943aa9349021e03540478935056a08acc258671300e57cc19c422b8ea608ec30a839b045625240278fbb12ab1ce47de461590c621c41de96eb045618544a4c93f28be02dc73e872d1d05242e0298011028239dc035824b008a218c4378755074a0ed4485934901aa5d9433885cf300e12544ad490b853607047578ea51cb63a6cd8c8e950a8200dc4608a3c81a700441ca854b10de216c31d81410eae1d6402289ed00a600cc04887530a0615cc0a395051cee01ac3aa80c934565c1414a80d31292242c49a4949845603e4024895d2f4a25344a4894112aa05d415083a507523e8c7a981fb2e85034e02987db056a3d64069808f076a53024f6c011072a152c437885b0c7605040a395050ea61d5c2818e77008a1f943ac89ed0192287c14a89db35c660aa50fc06b0eaa00442a596d11cfe24d434196d31cee25740088e77045601ac07c87530eae152c2818573008a1f6c3ac80932f4a25344a4894112aa0ad47ac80d300aa0c6c019808f019e53040fa8b4307463b3a4f6c39510de216c31d8141028e27b2322c29b0c89284eb82829493db01ac0088e770a961d54b688e7f126a2574322806b01fe00dc3aa80110a965b4473f96d30ea61d5c28185731cee01143ac8051021e00cc0478091056a27b2508c10501fe39b24f6c683127e517c05b895d9cfa1ce474049359fae3eec2a08fc28d0705d40b38ed88c8b3a9439c8ea88c2b013c0268f4e87333acc7de43959f8a01aa150c17502e63e0a115c03b006e399a069c2b527e63d62068c2c52c6501ae068801100d63a3c06987530eae152c281810f1cee16540288045045618b40f085f30f3a5252115c0d30b2a089e78c87371e29088616a93ae81fb0e3cb6540d39e265b0c313873b1e3101ae00880d300d66c3206ac5cb277901ae34596410c4e18b4775854d1cee04540c4804510c621bc3f288710ea61f4c3aa885b01fa609c3dd9791319e17cc03b82b5072e0c4c03593bd35ce035433d822b0e3a09849bd80f081ab1f6c3f282232e0e035413040fdac82153408a93a103121f4cb78964681a70044d8680d30b2a0884b0f80fc84431d5c3a9854f0a0621bc42d85950c76060408a88630eaa234c3dd85f300ee3af4b5b81cd04ae) (q (ReplayFast.packedGroup 6 0x223c5a28c3515ce25c45e08ad70d7e2fea4b8c38515c61af45fd401d94d600744b88bc115fa6b5a578c07d008201140408af095fb01f4020804501021b44578c6392caa18fa4b8ca6b12e230d400e8aeb80fa0104022808115d6182434886d50c712bae02080450daa18fa4b8ca6b15ae2fec00e86bf15ce2d144b883db2f892b9e535801d0086303c763951914f63d84aab87972bf26c42021c043008a224c3bec7fd0ef92b8e362997127212b5e5358aa515ae30d2552c60b008201144478aa495af29ac00e892918590076020804511122cdc5358bfb008a0104b888be5003a2f04a48893714fa289c7b08a250d76199c5a288ad0c02238444483851d8e0fdc5319519181e308461a88832aae622447287ff0f2e0d5447a9611119d00765358667168a2fec02280412e222f9436d803f003a010c040934f181e3b1cc6f8a6304ee2f4c2918717295e308255cc74d28ed2aae17d924e954b1b1c31f4a3d925e2aaa3e6d4530f9a699250fc7f7294928461048201228127e6849820520b527ce8eb837b23f527b6439863e93af463cabe913693875aa434d49b1901e0c4a4c6c92f175525ce0b990fe92e32d141ae994492d324bc5a6495d905a559a4adc7f92f29255644488ce92a303a44178493067a0cdc3f582b126e125260cf93de9237555c21389b0883322e444b835d311d0d2e1ed9a6c84532234c68421d80aa01443f587df0681071e0e386f90e022f120e3cab10dea2ae202cc91b1002246c8bc87fd129208748be804d2296071c48d87fd2756451402c8fff0afa2b8c17c9150843b01348a581c712361ff49d5914500b23ffc8bc8545106666fc8a8918722ea0be43ae8aea838f200c48d40599236200c0e3916522f2012483680592dd2172c8be810b2df2246c3ec87d11dbe3b74af4859323061cf48a08229043a45b4897841907fe45441a58ada838f45e4024906d00b25ba42e5895080b301644aa8ffe80b3071c17a8059009241b4026914b066245b48a8800500be0be48a2969f06de0e241c7915b21ba129cb194955838e0bd402c804920da255448d41c780b2246c024906d038e3ffc085809d061e256c06341c7809a452c024906d066245b48a884af22a20c6c001805f2ce90166026914b009241b4198916d22a20c6c001805f22ca12841a580592cea3ffa02cc1c7228201348a5804920da45441a5833122da128418d891b00b2016c02e806112b657a418681cb228a43741bd9a6892b7200448d41c7809a452c024906d22a20d2c198916d0942071a1a5c91b009241b4026914b05ea0bdc17d91451ffe4eac40395e8838f0124836804d22960cc48b69151063645e4001805b00ba017c1a589c3131a59d41288fff03d607c4add912f0b96071c8be873d230525562ce895183ba07448be91830e7a45024a4d175126b150ccdf491b809241b4026914b22f23b7c76e8935010e2524196833301c2246c3f6494992a201248368935021e0214043804d229645e476f8edd2e4e6b44159878f12912546024906d126a043c042804d229645e43f0826d056625263c68838926b01348a591791dbe01248368935129225443c6945092a345e4026914b126a3b7c024906d12923b74b93826d0bb6172c15982cf10712526077802b0052029c05493ad314e149249ac04920da01348a591791dbe3b7419683332e4e1fb4b8d883692375c6cafc92828d2b043c2a285cb2e2e1492327d63d2ba25c822cfc50d1a32117c686450d88da119c67e415383da059cb70412f8c3e18bc43a4103b10e555a05bc069002213ac437885b016e040c76481d3039618fa081c0b7025e01a40e58eff01f63a3c0a08102825f02dc00884eb10de216c56b80b700d221bc438812f0206054c7708e8b00d25bb4758415390de02dc00884eb10b6074c31f4151802213ac437885b0c79040e01f87590eae3eca05bc069002213ac437885b016e04040818dad1dfd040e0a880b7020604047b5415181ea004427587e30aa205440a98a450da65c3a0a9c011016e040407b8e990e963da426e8ecd00ce16bc2e78f730c9e1434b9789f90b0225847b895e30c523ada0a8c0b7020201a477f40b7816e39e402b8e5f00d2398c031801109d621bc3aa875710b6054402081cf036e3a04730863702825b042a393e11d06149c0488695040a667a0a8c86f002213ac42d80b71cf2054474196c10c79054605b8e791cbe018c431886f0eaa1d5c36c81530c8619d42a3852527960e1472e811b2bc6257c4b586ed02a1054e00884eb10c621bc43888690eaa216ca2085470c7902de72f801110c621bc28284dd126a397408d89490db2193c33d859f1236054c72d820f0b7202da0a9c64f00221374031806701ea52542d7850d13fa25cc0a9491b8b3e193c36c801109ba218c437887110b63984c5f8205016e1b74640459f8c9e1b6400884dd0a0a01a473188630fb607ac05b859f1cb608a448d86e9070925264ad8e8300d2398c4a88e5b126a018c4a485731cbe397408d8969002125262e7801109d621bc42d8a450c7924d672f894912aa03d449a895b9cf604247364949929239ec0348e63039e1cec74049499292255672d895181f639b24a4c0691cc6004426e8e5f01ea0a6c730811f129202dc2d781cf002213ac3f1886f0fa6216c2d58a450c6d252614d8e6100a2060402081eb0406) (ReplayFast.packedGroup 6 0x1f443eb85e2838f2b1457981c733e630e20e3cac517aa071c5e185ed15a2014436090c9019a2c8c4118af1a85e1f6492541c795e62bc40e34af3958a30c4579892918712bce50c81c6958b249c48f8923158a30accb78b9e958b247c4918ac50dda071c02b99f317a2205c4fd8c1d11422bcca178b1d019a56045438a0b21862bc45df4af3838e1f5c3058ae70e3e1aba562cacb33e62b12578c60b2d162b9c38f4aeda02648cc2be922495cf015c0298687115619da56ecff90afe45c2563c1fb03ee41b2558c7352469071e38e807500e62ac413081c717fe2f5436e8ac70d761af45e199c91871071e03980751562098438e81c700ae0154029891f124665bc5e88c2b158e2fd439d8c1d26263e242858be295631c7457381c715da2b745584aed80a2014c56b93270e8e61ba573cbff17aa1b7456ecac715af1cfc39d9234958f015c0289ac895834adc91784bf25a52aeea489481150117762ee85d70fd90e5e44b839695675b941304aa598b61b0462e466982fa19a4aed49c386ba270a550c8170dd218042af93e50ca21cd42dd4a9b8f562b1a54bc2fb27512a4693180f101da17f405388232fa1298637486dd191528f600b977c938722e49e449b589ba14bc27849718b9603b24b4c3e92b5d254e30488ab1ef9246e45c86710cee057c38e47858a16568a2c3c7850b0e16ea422c01710ca233cbe482d529bd20961dd9549077d1beeb1096030b420c4c3b797ee8d971bec3808c808d3f222431d466781fe5e02223c0a51d2d0bfe4558889359d0a8621382dd06ae09dc44187f514f629e453a8f610d5a27249b7934705fe694cd788383080e14ec162816f05410d2e441842705ba246c4d584a71e7908a608795ec843706f40dd8125043632b4b4880a5021a529c07693530369020652d831504d20a4a03dd41326de1a7a038c1cd03820902022c7fd0f5a254a00ec01700a6298200bc01d069601c40228017173501c6333801c802f24a400b4045925a005e00b801d0696199c5d1892f184d010e4408429330501063f585a6803b00740208b29002e24b459f401d80820074021804512522e6a022c92d0087007400b8c27008224bc5d1401d8082005c021801d008a0fdc03d8c351632302c5d186a700e2200c579893b09162d7a03ed65d04ee3c1a03dc041002e01f403d8aed3036639c0388a551006116413089b480ff2fd43d388ad0d4e0e8c4684041802e010c03e807b008a01fc040822900820fdc0388801100664542238c3515ee39d45e088dd05b615d440a88892cf63082223c043003a645458f4229808664545a24041b22a010c00b9ad6807f00fc3a0874521dd00fe889874721e100d64599a38802f502c22a8451002e112401f89690d9e0104c73803f0dae11240408017045201fc01a87bb008222cc228841f088e20aca3f93cb122a28f436c845b1089111e03d80810bfa20f201fc017088d00d602088250892114400b822929b2350c36c845b092e25a401f947f27f22a5c00e8035153500fe0208d43092e22cc224801708a2107c01f98ef0d9500fe4b480411a86116ca6c86d90e3200fc4228a3c807f00fc02298de92d325a45ae4845908a2cf45608bdd17e22ee41ab81910c021aec4e14845952221144978b6c908b0b7c2ad86bb154267044b889e1108a4d5a550c85306ae4d040c88aa092e367046b19465109e156c4b886bb28a62aca51ec229003a2c4458a8afb15fe2c245868b070e9a21ec1ab89708d9701046a1849708b6536436c88250892114400b801d0d964fe454b8a3d153724bc5804a3d92d208a401ac03515762e345e39a5f17d500d651e8a91006a24bc5ba4a91925e2e1201ac0350bde69841278a90952f08a400e8035162a2a5c6028b5d17962b042f78bf08d971ffc03d80411a86125ca6c882501021c6436585fd1075006640d80cd3385005e224804131ce114403e807b04c2006400b8a21036a1b54c5e4a21910a1b3cc83498d910654e24b8c89f2969111e4478af08083010c0208c2d2c1e2632020c043008223e45a2404180860104b078baa8083010c5528bfb2d3a2f0402280412e222f94a488a2b18a6289c35688850452303c00e8b1f2e5210b45b2844715ed1f3e3ff8b5a8af31ffc41d4043924e247c2bc8ba312e201c43ec804316be2b9caae40438af2247c022804112e25c445f086e5114601c44018af31246010c605801d163220645d18a9b006a11ac4869ab714422cfa2bcd60f0af25a745b645798452583c5c6857915ba1fd400e8b0105b61d343ff881911be01040228923173667c435c8aa52e222e145be855b27aa29322bcd60f12464d8c5cd45778afe4aca2bac4330fee1d3413b8579268e15d4a8c8a7b0d5a15dc51d45758aea16047a587ce8af310cc3fb8a39148227d49f789af14f20c042bc95188aef15dc18049fb903a62da3c3d0f3222e1d0c88c47618876135200ec01d333a247c56b8b37003a2b5c5318c19102201c43ec876115e6208c02280412e222f844518667167e22244938ba308f6236c3cb83392aae0a6451c89fb0f0d2cde02283f718152cce454880b8f4e233a365c80b007e01142b286cb0b550d2e1ae834a95fb1bc441f4aeb80965262573c44908762e8a571c2eb2ae60d94a0882b1116e608c78d4ad7803a25c44478aea92e3248c48f8c26803b29ac411801d112e)))) (q (q (ReplayFast.packedGroup 6 0x2dec402891f2f762ea22c2c8ab151e00f400886b90b0a2e8435e86c117062dac3088a6f0aca222434397790c6e069c27a8e788b0b1ae4cf941b18b0a2e2c0d886b90d9e223440246cf940a2dac35c8a8f007a004452089cd292e2e8443f86bd170650fc305964d0346069c5a5891f0d9e2ea459388a71ade29ba502c6b90d822016cf98ba083632e2c0d88b6b0b121b46cce8ba08b131fcc4468a3f123e28145d485891d8e229c36841b18da606c4a4b8ba083632a3c01e8011111a28e448f936f1752229c400981b0d4e207c22d8805170650fc5379391031a06c41aa82d908122d2a402d41329ea16dc5b9458591f22e842c29a2117511b465c198ef16e51616caf99f3100a00dc01e86c70da22e0c5b5860133422aec5138b73140616142f587ad281923e6d108891923e2ea22c4c7f70b11223601d803d0fe23b0a3f7ce6517c1162601b803d0ab61afc2c446cf807600e4214995a87931fbc5f68c1f182e1b3c1e4996f17250f263f78bed183e305c367888d16760f2447c488d983e305c3f78bed0d9e223444848f9983e305c3f78bed0d9e2234b538c01152a3a546c7803b007a00e41ab842106fa272c7b09347321e2bba446ca950fde2fb460f8c171d2a363c367803b007a00e420f845508ae2cec577835707920df44e58f61268e23e21e4cc1f182e0f24cf98c128fdf1fbc35c8c1f182e5ce460f8c17111a115459d488d8fde1ae460f8c17111a220c47c488d883e307c60b803b007222341c183570892363a446c7ef0d72307c60b89cb1ec2223447cd4bb1801223660f8c17007a4d1c22b8aee8fdf307c60b803b007a00e45148d8f11f22cec1ab87ef176a22346008883303a51f4577841f140365549a3488d983e305c3f78bb50dae5a9c2808037007a00e482181d722191fbe47c8b3b183e305c01b803d0ab61fbc2c48a0113ea1d9ca498c008ecf00ec01e88830ecd1fbe60f8c170fde1fcc3fd8c0115de2234b844a29983e305cc0e8c1f182e112457788f91676307c60b8037007a1b54514947d2d4e1fbc5da8c010ab61624b34934691f3307c47c8c16983f24b448f8b93322a307a763c037007a61e2761c87f0ecd34f6761842f084a34f2761cd8508523522760c11f04060652735c101057239ac9d44ebfadfa0dec4ca89650b4908ae452850b10261bbc2af8601278a16ea00bc01704551e7600b879c81a7005c0694ebb802e47fa75bc01729553ad600b9ae69d67005cd654eb1802e60c2757c01730313aae00b979c9d4b005c9af4ea3802e616a5acc01716b13a8600b9a9c9d37005ca684e99802e561233cc0170cf13a5e00b94f89d2b005cc74428d802e0a32749c01733a53a4600b952887df005c1f744f7802e13da744c0172d1d39f600b93e88363005c0d84e79802e572273bc017308539d600b99309ce7005c9ed4e69802e625a0d5c0170355398600b98669cbf005cc224e5d802e5a9218cc0170631396e00b94e08f67005c3d94d9b802e56326c6c01726e535be00b94489a87005c99c4d3f802e501a670c01726912c9600b8b2499b7005c6b74cd9802e4cd266bc0172685332600b93ea9973005c9fe4c5b802e4f9a61ac017280130b600b93e0984f005c6c64c21802e4e6260cc017271500ce00b8032811f005c0474c0f802e4dda2bbcc0f0aee4aec2be92b48aef16042bb4c0fa056409c2bd9024981715f47fe4c0590ce234a5fdc07504c12fc617d945497df0bec17b8fe297d70bec17b901c97cb21bccd4801097c321fca164bdd91ce6422436c01710da0db41b582e52a512cde18d81eb29062cda5e9c169029d185602786149567061c5594153823e054a2bac8dd0ae9010e1ab804293ab0aec4ea4bcb88526a9a5e3c8a32a4d2f162349a609783224cce24bb991c269125d5c88132f102e63fa80b8967f1fa459f450d88de14324d6c42713592e8e3fc8d3e97370434a3847938fbe1e4a5c6c759357d2e1640b9a709497204c5254b29884e2ca22d2c1650b492df608e96fe92e3043c4b8454d8a5e1532571c48715c52dd615b979e8a33207428c4b6d8eae6a025b2c70935552d7e44b98d496bb225ca734b5b912e597a1c9c897072501660258058969b1c14d604997912e265a5a2c47b054e0cda21cc43930751f1e23487c6968721f4c7c4235846a65aa34cc8e10d312cfe3ec94b6967b22dcc284b3991be61d24d5c88313552cde23799889653220cb6e4b1f8fae5bda58cc8e131612c56c4e91f6962322dca23461d90ba1872586c6cd307d2c26091817902c2070c0e09353294e06d23b6c76d0f1a51023b6c8970ed918560838614886310c4c3d8c6e88632c24212843118792c2662c842b187d286e50d8c710dd6373a50dc6ed0dd2318a05fc0170a02183ca0093e7017e16aa0d6c017111206ac0d6819d2ac26a0ca0046558c021954a978a0b14352c1e1e283bd0252613a568c01703525a04c2d41c780a2015c0e385e115a21c6c2b599ba95a706a45694aff923e2fe2573c88511f92b460e38ad100a2015c562860915ce2bfa580c1ef20d52bfe48f8923340e30aa579c6090d0e1a7a568cad11042071a568c05100ae071c56285e10bc615842b58bc30e362ffc35d8ad118722bcc57dc05700a622ac3438af78c1219da579c92918612b4647d8ad100ea01cc010801f00a2014c2248451036a0984d628bae958b) (q (ReplayFast.packedGroup 6 0x1b7c2008a631a1611cc4fd85050f4e16bccb68a291a3a228c30086bb29224c0451285c908f24bec3a086508f8b15142e597d488eb10e428c87a9111a298c4938d1688731ea42008519111a1f0c36f8a890ece28fc6988d8f0872249c6f6443985d6208c23a94db06725dbc6bd839b1c9210e4674955704ee1e5c93299db0d76381a3d4c519111a1b7c54487671032243444c88a3124e2a3c4e6903c8803146444686df15121d9c2009995124e1b3c4e68e308d9f22b4547440188021464456888d0dbe2a243b38e1f0f4e298ccc7890d124e228c52044018a32223454489e10dbe1b3c2008819121a249c42688a33382551c6eb841f19060f9c26944018a3222342008a63124e2b5468b44018d9e146444686df15121d9c4f0903d1a6224343e289271bda0f9c23d84d1083e10045118357192268bc6bd46cf8a32223436f8a890ece27848768c1d0d9e34c433c8c911446107c4938ded07ce68ea367c519111a1b7c544876713c220644868927109a37b4ce0954707ce107c2698c908a331b7c5448923111a247c28c8db111fe1d9c72986cf0f52508c486884d13c24cec6bf965d19da64742278d352a8e272a28cc88d11fe1b7c5448923123e1d9c72986cf2846224471a88b50a3230ac3e18693003611cc43585af0e3a4c0435d87370e761cfc70492ff25fa487c0c485fb011d21ae44686df1512248c48f86cf11fe1d9c729942313c228fc50247a99032205c43546cf8dbe2a243b38923111a247c72987c311fe190c4519995121a388c40c94231a6a1b3c70486bb2bf20ac432f847b0f520cdc28e9715260122363e1892313c223d4493888c91eb1f0ccb7488d8ffe23d444b88fb33e6112422b888d1b211f0e36a86df1512248c3b387c31552247c7294aa98dbe2a2449187c313c223fc55488a3332a243440c891f284634d47118ae3323a4cec6d88ced2cba35fa554c6df1512248c3e189e1147e23fc48f942326aa393435c8a050abe665c40b884b28c2289c5058aa91a6a0ac432f847b066e1414d514aa98abe237cd288ced2a9a36c4cd886d31c11281671a86091c4621acc8195590dae206472687970e22243464a884d2a8e36c4aa6933b19da555c6bf47c3940a1f0c54ac8a9124e247c547c7a71483222417f88d107ce375a3e1ca050d721b7c54488a30c0224343e18a4d144a11e445489fb0f4e222428288cf0cfa1942514cd1f21da3492502c6df15121d9c50288a3121a2064493891f1a6237b460e8d6907ce2224456858511a1281648f86df15121d9c7188927139b550c6f644d384ae134a4e5cc9504ae11f426a44d388fa134a446cd532cba332a435ce351a6a5044711476790226a82367c8011a6a66ac7114157979e5becc40413d8db204f4a6c86d9027a22cc36e86e12796680463d413d8dba1b8436f86db0db204f47198c25192638840af81571bde11f422a86cf07c60f941f3808f1caa1454b3b85550aa224a4a078e568d9f11f40af88b9184a4f74439867b0a3639e412b9a6e88ab037c12d824682af04f436f8157125a395a143c28727e1055e367813d0db61b7c71986e11926006c6c7815f11721b74710831b02ae2084b43976f1c96115422b8d7d127633aa22ac35d07c211543b383c082af04f436f81568ecf0e4c2e1c2cb3141055e4978e54827b1b3c09e86df0dba1b6477e86e118fe055c6e785c310d624bc71245c382ae373c4968e2682af006c6cf82df02be2f5445b831b344e11f46b3815706ae170c40e85191122023c12d8247021e59c470e85791c4e1af4214945717c1170e0c68766827b1b7c37086db0db222441c2856d190a04f428e8517116e209cc5785c312a2023c0aa888d33fe11f412c9a6f1cf122361c2856d111925462fb96ce91f30284063489185561eacc7f488d9bb224b44978e391c6e21ae3ff8b94900b066c78b45c3904e04f42e187d7107504f61c2856d116e209cc57984935366044d4c82cf100a1e9c3d187a91c6e38bcce58dfd0d76156c4468569197239e409e984d10d63a4a09ec15b0bee023c09e98f6911b672c6fe87f310f61e5cd4c85e90bbe037c2f5808f2cd613ac2748e7910d767fc4978dd8900b209cd4c9a9b116e62bc61a476784ae090a2b6c8b7104e62bc9fd85212ab20abc36b886b1b1a15b4a6e85e9014e587236bd55927f60b3c1578521116e209cc578e990ce2666c0ae817f19723aec2f446cf8dba1b8436f86db0db21b3c45b86d7104e62bc3b38d27189a4fec290815f055e6a646c6867a8ecf197ca08851d12a2321236bc6dd0dc21b7c77e8c7f17aa3484249815f0cbe0ac4414956f0a3e39e407199468d9f34cc7198c25192619e4710458991c267822c2c25f04ba3aca1bec7ad106906c61e48b9903622dec2c286cf0b122e8436b9687110a2394455803d00222dac30486871f5e0df443a9247070e272c5c58b271ec21fcc3b3437d883e22ac01e8011007600e43048faf10ea0f1c1c3835506fa2c9a2c4c6cf100a16243668b6a8b13162447c8b8a900b2e0c0d88b7b115622344028b6a8d9f06c45bd86cf170667cc5d089cd16d62236448981b34422e2c44686d91472504c47388e111562a3c3a7803d0022200440f947f14ba68845b98aa91716204c2af946128a61fc49f785ff16960b64444887519b61fb24e6d9f3174222ac402c58917161a1c92346cf8362) (ReplayFast.packedGroup 6 0x18da732c17102ea05dc8734e4b804e056c0754e41a01e0be48ed40ab814a02aa3b7c76f2fb25d1271ec1130a965e1a719c10f00a2062c51e4e31ac765a0a717c45f28a60644aba4e2b8c1615ac710c6c90d5d28460f78a109c3f41c48c481f52241052e0a5865903da07d483e4e1da44616048084e138e8e445a700d1af21c60de48ce4d9f8e2e2e4c97e4d7d8482090c07487169af747243a391949ae746ec8de857d200535b63a2874724d5359e6b392050e82480a6b3c7470e8a4b526adcd5b1ace35b41bc91170afe446a6b6d2dd0afe4b626b3d26f0afe49d26adcff1206a0de48104d33821a135a693c05300aa0eea690c055059e023a675c26b052901f61ab842700f9339e1f384d8991708dc38d4beb97d6322a672d69515572aac17b82fd20592aae555902099c71d1c66dc745264521de4c68877268d331e17e875d1551329e45599fa9917496417c9036990b0be481c4bef97de425c17c8fe699034b841ff91c698f731ec37686e70dc238aa63dcc7b19161b6c6424c7b8dca1b7c6404c1f915663d44674c178fb21f44ce34c13807a00ec01b901a98030bec61e4bedad3e0ce25e7c7f529452ed6399872b24352ea637586e71c252e665cc8c7f0dc632125ccc6ed0dd21b9463b4b939dfa356a3c1c7830e8a1d1c97c4b8b8dd21b7c3768c78970744bc0fa907e96f70cbc93187ec96e733cc2378c4e96d7156c35d869c96974e141a7425b84b2096c7594b3babf64eac3e14aef8ade15c40194ae386c20a42554cae319ce2aa44918ce295532aa46638ae319ce605448f8ce495c764546638aa9b33a24b46724aa1912e0f844684a77905e4d9a44ec56f1d61210631b84eb0021202e24586a68f870d741f0839686970d5c1a547bda20e0de492f462185a60b541cb43738bee0384562883a827b186c31085ff0da61b5436490f50f86202c4208373027a1ef444e8e0d1b6a5244512849d28460fdc7289545147e360a44ec92d02791ef609e87c30d921b544968e46827b0dcc420880b0f861b2436a90f50c4217fc42e86d30d72227409e8e011bc2369c3fb933b1ae62204214835711e629e455c9889155104f644e83731082202c3e186c90daa43d430d85ff0da61ae409e89290f7a355ca9b8d808f7b24a499d8aa11be504f64408a771b3204f41ab87bd0f7e673a53bc88106de1fdc53b813d125254dc6d9480581760b9c4024abb9252382a554ce3d140a390253bcde11b2a677c36d883e913b1f0c36a8df5113a4cec6c1489d90821b543e186c91c8e1b4c7069491144a0dcc6da880b21ea186c31085ff10ba0d5c55c8e512a6e396443e889d140a395a1b9c7c30da61b5453b83731c1a2f0c72d99a5151f24b46e14a778f861b543648e4717fe396ccd28a9486e71f0c43288730daa0dcc61c8f2b08e66c1a1b9c8412922289451386ad0db654b440587c30d921b5487a86210c12188c43985ff1cb629dc69c8a8f1b0666946fa9423035a326438d824f06e60fdc7284373957210b467894ad088a06f490a837321e506b624481ac951f1b54311933b0882526ca114a779cb62104a48893714fa289c505952d0f86186c432885d0daa1ae44948a8f14ee1f0c30d8aa1925a5514a9b8d56951f24a43fb88812a3223cc496841f27a255746388df31a32333ca8688d3119e200c6e783eb28de591a420c7c30daa186c3048840827b22041ab842911e629e434c946d0e9e04f2520c9291c6d202e3e1861b0c121b5440588419c7224a471b892d2a6e3762405ca4110821f0c36986d50d92227c4058e451c16396436d883f284610cc2148cef2a9a36ca405c8a50f86186c432885d0daa2a3c4058e56951f1f0c30d886510ba2a3a54ac92d1bc12a3ea9b88cf114a1e9c4968dee94831f0c30d86090daa290471c8d83113e551472c4a418c12186c3e18865125224b45208d6d1c6e54746ec4a418f86186c432885d0daa22945208a77a8464cec6c04a41919e55143d38d7c8f87247c36a861b0f86551499d94228f871b5430d8923124e1f0c6bf95371aa91f0e36a86091246290454787c2948340f44518a951c691f0e36a86d310ba17fc43286090c42186c364892310e628a44938a4115422aa47218e351c9a51943fe93612d2e289c49b87970f5e1e8c52787c31ca629dc22d8abb0532388c1de83c5068e0072554c61b2a6d2a86493942307ee379a547c6d50da621742ff88650c12186c364892310e628a44938a410e9a220c54794231bae377c4679465296a1e5c513893706ae3d843e18d932aae116cab48ccc951f220c3a686c90daa1824514861b0bfe54dc7218e3518565194a5a893706ae1f0c6d8845b1cb669ea520ce092a6e370251fc357157128a637286df1c5128163d19360939b113c401993d106e097451e84d08a330ac428c49cbb35a18ea4acc2f709660dd465348fb85c65efa47ac8b9116e39fa251c11f02ce128c1ff943d04a1226607f8152911b0b4452d486b8ffe207c41a484d823a6bda3d4c41b2c6a21c41b68e908daf184438186d68d9f06a475143958ea6221c43a40cf86ba0e4a006c2b92c1a2564067800b001a0e5228cc82730221474074849306820bb41748e790066056cc4a447588d655fa21cc401143a33dc2858aa08803247c28c888d15121ea421c8475093a298c2008d1f332a1b3a200c7c3111a14643d4843908ea))) (q (ReplayFast.packedGroup 6 0x52a846c3f109b13e066ce84211ac93d8e7b1908c9edb08cca424f379f023db207ccf3701f13e067c0968d22a1423684692968b7316e48644fb79f6e61da807c57f0af6403a2f1c93509c2178a873d01b050a3dfa7f4cffb03ea3fa2872ca6b05653f867b395e31fc2455a694c6c10d7634a286fca732022355281ec809207926e617489b8a0f74b5c7d2926c9d1f113c0f44e8d8996234261dcc55187610ac6274e8b9d163a322d1c5a31d1d3cde0828f36a0d3189c2d34f4b83c6078406284589ddb3bb47a54f4387e20e4a32cc65920d207bc7a15069a0f607b48344885910a558a84ed09d234608048a6508d897a12dc8f55065977e1aec5fc4cdf99a61aec66f500ba016370268dcd1d0d7a346a488c9110fd941768af90b1040246ca3e3c6010f8d415603c80750d213f16add81e0998335246de8d851e7a33024eac31f13a927664ec8fc503de07b48324e1f85a6533a644ce1f20aa07bc0f6905c98e7322463a86bd18e54156840820122612c0608698d68cb344f484682012325052e82a814b1602196286cc4b109864a6286ad1d103da460a869c1f703f64182848d13f041a4242868d219227a080c8c950a386de5a7a84bc60b343500360b4800ca12b027c06349b985e60d9c4dc40418fb20102842c04b22ed41e63e987e30b552b8e57193a6a0e3316c7698ff092d325a414b4ae395c60e42833c28300653cfe0258f3ea0ab052c8965053895a4b2a7dbcfb703f207b48d35051811a584a821c18b2dc61a4281ec02905250c5e3e987e5062d40e63059841291e66ca812c7d72a153e463e899369eff30d481245479efe3e42185c5470a510c0e181830aa06f02a40795035a06a129c25f921ea06b4abc25491f8a05709a414a5027912669fa812c89334fe00ca810c3bf1cf213d44f6501daeae5d1c0da501b912658a2809c42f08663302416c82d067540465398421084e3332805c6bb1bbd35666ae86bd1ab1400e18697a09ff31f5cc56476391061d8ccc08a38987b30f42148c40997733b42148cba9fe300cc61a84e89bff1af43608dfe95b32b646e649f393e64394873837521d1028e92a93bb01453fb67f88fed22060de492c4ff19fda0ddc1ba90f69fdf05ccbb54feda4a243f41bd92c49f9300a47e44fe7889e133a7f2c039007a00dc7f74eef873e21d43f28eee9e7f013c79f4fe383da46ea7c8cf9121a605a4873400f8b02003a7f0d5e32fda450a7ecc039007600dc7f64fd783ee442a7e9c02b30fd3f362a3947a9ddf0cf49f94be590b62f924ebceef13ad27b642f89ec9f9300b40da4c898d761b046444fa19f4207b40f9917c9f8b41e40fa91289f7307f482c45698bc215a42934fa1a39a07e48954f7380963e82776c1051ee5275e4eb8eed20de083488f4f4b9e963dca7dbd12103e645427d9c1ed03ee07e48e04fb1a2b607cc8914f7f82da3dfa7d6c2bf058a475a7d5c18b2eb53d2e0848f4a801f13b47d5803d128225342c09751001e52f27d5c94d2c4d33ae67582950eb221d27d4c2f715513e96160837907b13e8e162837707b13e86027804d228d3e7e0258f9e93e727cc1bb837923b1267e324899e9f171cc43a192c099c71ccc6714f4f9f163d3a7cfc04920b525ce73289729f3b029411981b49f2305bc0b6816522653e36ba380c69f173e2c0f781ed209d3e2e869820120a53bbe7768eef03f607dc82c43ed85120fb41c84f898c7e272cbf2808e9f070f0c4b240f981f2420407b900a954322b45504f8183ea07e48524f7f82e6059c86a4f7d867e350a7bbc0510216023a7b9d59f2b32428a7b6d0812262083c8fc40f981fe03e47f24f6b88a6526a7b4cd8f1b0e2ef46c44a4b9b9a37b45258dde8f4b153c26f89350f4a14927b3d0ef21b207d482a4f6389764a5a7adc2c507b13d6641498ae9ea713640c4825f011d3d461ae839687b305bcba983d89e9f414486f81f521a13d36176945906753d2e07d908c9e9314c498d4f4383ea44aa79fc04920cd3cde07d81011fc13cd6273863e9e6712e4a1c4f3183fa07d486e4595809e165221fc17b021a10fa09cc4a702de58c409c4f2f900267aa793d6a1148d3c960bf86909e3b0f8c0474f0d83223bd2472c8eb11ca247c49183251b6138663708e1894c3298463f4f0991ce23a438d4225844a073c3a0873b0e5e4ca2112c225076204840bc93b11e12014c2f585ad039e196c786847f1e3a04bc3ac87e30fb60e1473b85df17161cec7ec4f1d8bd63c4e3ea94729e1b08941da83b1024205e49d881cb00a609840db810d19c204bc47587dd0fd2239cd084f09844a5a0a783d5f5018d3c0e3f686ab30f927a60bf8eaa8a271924b9196150a25259ec4d83ff12ce27a421a4e7386ca39ca45ac8b50ced3bf61ab842732b226aa77dc55b31093bce842918d040244d2777d127231e07d483b4eed9dda081c0f8820320b53bb64eb81ef03da418a006c31f001928464fc8a1103da07cc83649f99dda28444fc4eeda0de447c107919897df2fbc84e8fe505fa4252775d59304c206244694eddaef2684a76cc16f2ba93b5ecf981d52d0d3b5635d952a9da713d40194ecf905a2452766c19128264dbca80933c9d8f225c3aa88b72bc13b0e0c3811514791a6e30086f30d353aee170875310121fb2758d3ed336e4cfa751c0511d753a661828e9584d20a3a749c85f10e6) (q (ReplayFast.packedGroup 6 0x28a411b809f280a33240d7871f0f5128a687a872b0e6648da04fc237162a15ac04f82371452508a58ac237013e067c0f281e301821ad4a11886510ba5f2446796b90f6e4eba50dc2e3006523e699387432651027e50d8237154a182c47c809f291a508c34f81bf2049027e11b94230c16222431b8aa50d3e23a438f86ab266a60cc171849b013e06fc72e84f9162a296c4468292943708dc47c9145291a15ac50d90f4a28b182c38f882128de4514a114aa58c162a1689886b091f323e49084a298c161a7c0a3819f03ca5de40608a2891f308dc47487a911f22a1438f856b3066126c552873f0e6e486a552c50d154a479c2129534a3cf31843608c6ea28b200c34f81472c8e20da880c73b0e7e1cdc9184ab18e6e48ac478892723ce395a514c7df14512a1611b819f03ca03040f187a90e16182cbbc81470fbe508c514c80311123acc31b8e3d107123e63d4823711d223e4c79871e91f317ccbe987e12e7521b644494fe8f531c948a245cd8b9a2ac491c473d91d250a239cc7210e4e1c8c91845cd8e721cf49914237a6ae28a454288eb10da619487a871b0e2e173411b85f50bee44040f287a90fb21ff420d980f1d2521b6a0d8c7a8f53044c47c423791d60b94401886d0f5208dca755357945216dc5c9871721eb4ca43a2923c9453484447890f51b7628a42db8717228b1cdc39f9238a1eb448c35d8a29124e38342db87170e6e12f491c4a85a6ae2a147bd8db4a0cf524449b8400950b4d5c54290f526b928a651490671c7143d687a8ddf2247249c72350f5a1ea448c6fa8dd711461804a1198652a8a35541ab935b29ea52448a2535b944a2ae46f388ad248d45166e685f31b81448e2109423124e55146c14a85a6ae2a1489189271b692a169089357150a10844939af9013e360a833c6db2289027ea82814926b621cc307860d03d2679c04f9066950b2a14908c7370e7e4842542cddf1bae37d43728dbb21ea508c30088a32cb6379c54290df8292526a542d0df1aaa54441ab8d1715722a1423a5357a6ae24b448f8d94a6af4d249ab935da5d21d149095357923e677caa29422a6931af448f8a94a68b442c966837924cd4d0e849820d22814ce608799d0a66b200c9ff531b8e7a4c02988d5bb152216827dcc7331f714c3669b88151ca934a640e930c99530de417c8ca8962b2c546949206a61b5ddcd204e7b802216042bd8e7aa58b004427580c520f12a460878a90a537460cc5a91d09e0f044c783500ba58a4a6c4978c949b77402c35e86c11b754c26103820d22594a6e9628c6ea0a73fe418982e71fe134a658a90532535346e6948d1aa3172004cc58808a247364c35e8d8aa0e7448c83981f523154bee2aa855110714b8697081f703ea42ea970d16b03f641aa86ed15b2bd217a27ebcfd721b917a641085e8a05b041407f902ca5af390c4918e46a59f1544beb4fc3802214ec2978fc2a58b24a4d2152b5854e0eea959c47d07c6135a94ccea310754a5e382981aa4eb67d490f525180a2015c2f0524f855e00ca912c9272449492e0479225923e2e9a261d089253a130c8fc522388c2119462351ff8fae1f7c41d51f7923e31ba8edc46d1b25475e41180dd2a7d163e2c7883aa3ab580c41c495192a21f5c1a351d397c21fc45dc8a7aa3930fcc04751bba69a11d28d9c7f1155101f63fa807c9fa3095c7e842a194f60a84d4751a3902e1fec16e965d2aa2314c4249474a33b159c07751978d0a1a24ba351958c2264127dcc72f24652e2ec378b8b230607d48674f0b90be0ef25c1c209210d28464fb851093f328444fc8b8303f23ee2771d3ab08a60e6a73ad92d1ce9386670c8f1f1dc6082c785518985ea11628c3c61126b90efe73c83bea2f347340f892fc90db21c44364b378b5e2cda583c873160d2d663838b58a16f42dcc38497382da25ca508c18d142145d647098c897531bb45d451718dee661a4a8c82112a10dce41183728d971bd43654ad78e4a2b5a5e2c6f717892f064748bc0a04f08bcd064fab8c1a409a3b7c8cd1f550fb622583ec856f0b4c3b7427b856e09ea8afc563325d456e41099ca9737132c5cd514d8b5e69da6b7c03b34d120264398d6e8df7202437d45879026161a3e6c6e10f990f5616083d487df113c1f74ee9a2d646fc10293009c3338640f981ff1dd138667d381f11de92e2e0fc81fd20d52986d25923c8b3f167c5c58e188b3f2e2c530450d8b3e143423484631b29427e957909f23dd452e45c973485470a8c19c5085809e42123f3c7d50fce16aa122c2410cc209128a3d1d30a6a47128a2ca291c8d40be8178ff934b1450e1dd8d2111b544c638d871f0ad65de2890c8932c9544568229327209a15f49864fad9f5a475416091eaa22748242599214a21b40d494e92cd095a4822817cff906261f842ef4e1d82e6059c8ad4aed9c3a2bb22bfd02f0afe16049675045a21a41142bd9048a21b15fc2c09308a2071f443ec8338a01f5a7ca6783bc9c3b403c70e501b9cf2631a083d01b020e041495e501ba3f2042491a428b8516406a880c19d03521c6a804c2f705f6402287fc433084e365a87cd10522020dd487c4aef95de5de2796c0391e5943f65718296a0f741ec88a50d5a1fa43540f981f9225943f68cb913f040a48f287bc10f296543be53995ac9f033e046e645b98b724c42876c6590e76) (ReplayFast.packedGroup 6 0x4a729adc15b2f453bf677e8f3c99b33364c5d4cb59b9e142c6f74cb19962248c65a4a41a6b6290471c4d799af2247ca084d799af2360a1bec7fd06f9371e5928a932142023a6e2c4e70a551bd66e386f50de237126e3d9991b8d50e625891f8a86f1d3c40a8588a85b00c42935429914a227c72a524f916e6124ba4851d249d506e4928e22a6eb1fe49ba53d78a16282c52785c1329a4f5a7acc889186a55826c0cd811102396277ec45b1df9194eaa2964f0cfa194a28cc8b71eb21462a08c9231afd503e490891d1b215036a06990d1c495036490891d1b952a6e54d808ea73f4e7c29451d3855e1e4a05fc80f017d29665dc8a589e571d348e94751900e3caa301c7510c0651b2a05c881143d3cae280889330ad06ae24483650356396c4568f2a9d1315c42b7821d006509260d782491d111d8e3f987628b0f142c2c3540786ae2f1aa02d42f0cbe0ac43e28336a8034f5c5de82990f2e440c5234d299a5220ea9a6c1850d214c861d48336a4af208cb9d51bb88d646ec53447b38a021eca88fc3e71a4d2ac623a934d26411ef63de92c886d7447c558427185de0dac1385017a02e15f492b5069ad262004834400d81f60032193c321064e49e29ffc7d70fbe20d29fec897274e219c46853f390ba219446853f1ad4250ba9c3d37b27ed3cd6d0f8e7f1e694d9ea588d210ee94d76bbb95fea54f4d749b3921ea23f4e1c96484bf254d0efe9b9918f0422447a09bcd27077d024e0498136a31300dc4a1893f12ca517cc4d96f306de46229f5c2c501f63b629d6cdbb125e4eb28dec4cb1565396e4449561187b0d9472d841c85a30bc4057408d85a20eea044c08d011230f25fdc07317f543468de90d0a6bf4c2485d916b040246fa984d30920fa080c8354c4f9bae36242148d4c94534d7c5148425085e313a918d5712a2541b661f8c6f08663142671cce324612a5e54b93d1040641b25bed2bd239a4b9c824911716fa4b629b8c74526e13aee75d82e12d654dde162967499c7338c9bb523199c648e43979230a7d30b4c87e53e7a7ce692467853e79246247c6764bf1858a2fc23d8c101058a252a3d7c7b10f5e023a0cbc003000a065a2f4c5e90f4e510290ed21d239d4bae91c81f125fd2a5e10393d092970bec4a58a96a43b4b04825911925d64b6c5becb7d2aee2a5a61ecc212f4d15a62b4921d2ff115a641085e52ff21e9c2b44c3b987a30ea9f2c09d2df60ab401953e1822a564a9edd9072845431e0278049218d4f564448daca6bb4d9c9ae53d1a17a4704100916ca78b47448c182031dd14ebe97f91810406473a9d6cdff1c861aec70453a5a9924e94b8653a98f4e3b2a8eac80123a94e864569028a733153c690538f86ba4e9a9c5c02b2f354e1e25c84b5253903461bb80d0a70b4e140f89aaea70b47040fd907ea6cf4d9c7d9912f03fe449a463c8cb118e21d29c1cf912fdd4dee3ec87e110714dde3a0872b24694dce102820b226d4dc63a09192a37b46f40f881ed22d146f68de81f722554d9e0f881ed22d941860f781ed20c10a061408270a6bf3144637842918b130f661e842708663172970cf3120ad4a8e85e916d03ea487a90ec5490bc1424697090912439496e23e86b1099d322e1ed994f019d3216042829287c722b4bdb42fd85fa496c64292a2813f1ce41f18c8b0f521c6c0f28717013e134c08985f50d614d768cc820322814d6e48f89231c694d5e2fa85f7275d322e39c83e31915337e49a96711cfd322e64584d5013d33466688cdea64311ac9fa4ed3901e4094a0a85ab05ce0b8c769530f9006296c18a888d05c60a4a926c54b09c14846908935ca46f152c2d552338c161a7a1cac8ad072914d64568824813314d498740978132025c51d5029912e578280fc36707810bf680f902905fa493280fc2fb05ee407a915c3e711ad479e1568f1aa367152c2a284e89e3b1fe48d94c0f8bea17dc60784d88d630f9478e43e387c6680ca47871f0be61ea21f1c6b1013e1ce43d483e32ef216440f243e389b2067c38f85f50bee350c1f193aea393472462e846f1a1547262369a56a28b1f6419d46b1813e451430586af0d6217347159025037e38f431c514589aa1ea426c96b9228a11f438f5145a8de17d41f2808ea203598cb5d8838813f027c420c85b10de21027e7c7451f9d23e63a688e306ae61ac9a340ef8be603ba2e6c5cd11f13d8e3729ae48c9344fc9168649246d28fe4718a3e813f5ce404f4a2998ba108462a47a9a202619239cc7a914510fd644494d2846f39fca92409f813e3a6c11b43f387ea472204fc73914521ce4c32942307e6027c11b8f63228a067c0f281e30b22044c0c186b51d665eca8a2c71f0bea17dc59243f38e724d7439c83f3145123e68a288f90e5a1cc49905145a46e48f4394923287e71ce41f99864a227612c0a543f3846e027c877889707e61c7c0cf81e503c6164408981450d6a2194a118eb3119d0fce2f985f50bee350c0a2808f28461ee41f988d69563444c8fc4739846e3a6c55845cd8e721732558cab10f5143d62fd85f9011d2ac69089101013e08dc87a8ab1033e07940f1859102261ad442e886528463d8c46787b704412ac690891010e3e10c42f985f50bee17246a19423049e48447b189fb0442060c6108ab0a1eb59448774b158116572a04fc237013e3324a0281af0e3e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x70c00b88710ea61d64d42868b0bce633c26c83930a7343bc29c486985aa56723f7c1db02a305443e9885b12ae23da0a8c151002e218c3ed886f10e221a43e9885b12b606f40e98f250fdd256ed86895702a2005c3a987550aaa6a4cba6808520a21b4c00b84d9290251fca114957802e054443187db10de21c443487d310b63c940ee81c90fdf1b4c69f92cf10750c5e4929a5481a7419435e86c11761005e06980172de1061e215895a802f1a2c4ab8017002213ac437885b1b59034e0c3801701a60c5c0c488630fa6216c47b997711a1061e00b868b022a1f6c3e98187147a20da341c6831f311cce7cb8f8509663dc2341c0110ea63f7c7418cc71e75034e00b80d3083707345f24317862e49da189c7e50ea61f4c1898cdd15510c5e00b868b10c6216c76188d281fb3dc47aa831f1d51034e0ea801781fa218c438885b002e1a0c18b80d3072623443a987591f9d034e07e83171ef2005c00884eb0d0641e43e98ae710c61f94438885b11a21364b65831117ca06fc20d9a9521de034c7828ee7016e054c76846838da6005a2f4c7e50fa60c4400884eb0ea63e5c7b88fdd1e726b747d440178fb61f4c41b85e901fa1f4c42d88f7002e2334b5684d90c521a1c3418dbb0e660524b65473382621f9443887d307260c4439946838d06005a399c7e30fca1d4ca268eb515a60634d548b91165a2ca457046839e321a0c7b845e98fa61f6c2f488368deb0bdc17d8e668bd303f43e9885b11ee005c00884eb0fca21c43a988cd2d5a13649d396cb1d720c446a48b2d1aaa35445f297110d923adc539887f1a9a353c7828733107d0fe62a8801109d61f8cb87933900e668aa07ec7db0fa620dc1fc801109d61bd407e81d720f103f637a80fd07f21f4ccf885e90fca075c18987ef19c3334439f9ab28fdf0fe40e0944c8deb0fe45f245e987f23dc400b86871e321f6c3e985e9106e1a0e00887550eae687c7de852f009e01a445d803d119a3e140b98eac8c8b0e3c14a45e99e3213147b843f983b60c5c43187e510e21f4c42d88d107f23c540ee839706261b54c8a952308b1168e3f7984687f30c5cb56886310b6234400b868b0d0e154445d87db0fc621c443487d31e2a1ee42d184d70d1e1b2494c86450bd22e4c1fc464588fa1c6a2d1d99d10c6216c18b88d1002e1a2c34383850f723c54b56855111761f6c3f1887110d21f4c34786c92532168c2f486f507f1168e1c287170bee492a1fccf871e763e947624317802e2334d864017b62e089c0a881c3044e0544b6181d92dd6076c18b87e510e2106c0c18011007a218c3e9885b119e0fe447b82d5002e3bfc772853928ce3c8c0268e6b19c228f49ab813f0242043c32290ef0d063a2c7dd849d1e66168a735c04d002200f4029805100ae1a0c7458fbb1e663b8473190091cd5168e2d1949e99c328f40878ce08a73004401e8f931dce52947388f291ebe3d1c29c82f9009a39aa77bc31700221d4c77b4fcfa58a6a12113c2270e7e3f3a77fc0691dfe040473144918e32124438b4fbb9f760042877d0ef14e656a4ad554a59e0a05d47c94eef96a22cb42148ba69d930e8c77746838d063b2278ac7530eb25b2c2299a849def3bdc7828e63198e3c82764cf1502d63b22791c2bf05723c8a998d7770d21322e99880cf077622dcc7e4bdb8f022f6a143cc8b07b61ff444b8c8b019e5ee41dd88b7050d528ea4c8c319252247c61854999872525e4918c2aa9270be46b754818fb61f4c41b996910753c963ed87d31e4951de3ed87d328ee20daa3ec07900ee6a4aa3dc7db0fa620dc26b94778bce20ea941c5652505509e30594ed2821177640f88011e1253942ee5395a3fe66ea784c8210b9e20ea2bacf090ae9163e400858f0fd944ce3fe93aa8ed31ff440087692d7620f2792c6611e49420e4948db2a0e730d431d444b8896508a82fc8e9272940de38e91870e3d24464758413122117763f685dd206d15d638d94270e3d0c8e19185749e4b4bec79241efa0e607bc8418201226507be0f781ed20bd51d648f8e22a6e30eecb4d82b2a07b40f44918929193135ee9b88d7a9d2300a400f802705ce3a4283ad12503ea41d22cdc59b2d6151ce41e961710753eee29785391f7551c61bc8d6ea8b322fc0bb8e9ea8af20ec41e881d0f755146a81854f0c713d2629f853d1e9140f664a891f192d3aee38c97cf0e39307e40f88210e3922d645c83c0908b5c1452d8ebb01d640f487546739d765a7a290c5211169192e45586730c9619d402b8c1f1089512630497351d5619d23d2d7110f4a254aa23cd17123e3462a21c2eb27ed385637486df1c29168e2d18efea4cb499495682f9207d0e063ec8380a8832084bfb883aa33f51048cf8d34a883248c4948d38a7bf391436e8e24a6a359e49ef9351250747fc8fad9693321467e48f8d36a33b1fc45e546778cee24d431b50d78f1a3b2a288c4dd0a5e5cb428845b98b7246b26cdc16f02d2435a187c307061e1fb2331c67300ae366a325c85710ba19d22dcd12d20fa4694006919e8b6b198c32545b18b7216c42da90c4a1e31ca48fa4e6582362baa4b9c9731cca43c22d3d3bd233a169c0439282a33b63748ce85a6a1e348140b7817321e1443e01c803d221d15b63aa856ca53b4a7425584c1255d50f624886a6a823182c31d4081901e020294ed2cd095e) (q (ReplayFast.packedGroup 6 0x34af3495b801a5c9a4abc00d2e61252e00697628cdf00343374913801a4f2247ec00d2c7523e6006953c91ef00345ad48cb801a5582093c00d024d21d6006964890e30034b0e4593801a164a437c00d2c8918ae006862a90db0034afa4863801a43aa42dc00d14dd213600693be8caf003432b4841801a4e72406c00d24511fb600687ec9013003443a47e585be5222331c15d0cc51f8e15c96d48fb7394c2858e348fa7208cbf747b1801a1354bb184d88f3b0034a5f976c8edb292c6eb4317862e31b44908c948eb311bc68a475785720afc921475588da11bc68446ff9c1e1bfc63c475386ba0f023a5cc97125631c2233c46723b51cce440887f1aa11c9e4918e568deb46448c9857d20011bbe7fa913d0afa44e2345d1290afa3fca341d2e129c5195669b84691b650fe61da999309350efe95383f9077e3ecc89346459fae43ca310c1ff077d17a62f48621041607fc109906e8c4317a49c29199040e424a2f4c5e90c422e0c8c7462183e607f483b45e9a70a487a2f3c3db271d17662ef902f104e170a29cc85f180914be00688cb0cd1144e850936689bb4cbc9cf408985aa0222259d8812749034625980d0894701449f2448d831a2a5a21cc88311f1106e4398e7481fb1b4c07e43f983e64dca1e8c4b30f610e66306886c870b1c947dc4319898a4362035c3fd00d50c4e4328b0685870f9c8a142c1859a3b2215ec9cd2e750a6e02a8e9682730b1409c4295a0562fb2113c6ef0ca90616452985482a315243b6414383d6453209ac031351103f61b18808817712cc7d140b79a4e406a035c36f202101a62998512807b0b0442640178406128a008c8a50871003642d87d30fc600442758151001a005c5f28069039a06dc0e588fd289a16ac0694017801a05443e9885b002e106c47e401782a23ad400b800d007a01a400884eb10c61f8c3f287530fa61d643ab806b022a15445f281411d7a05240e681b7039600ccb8285ab2e1e0a549678f170d0631cca1586ed070901ae2468017801a00f40c4806902a2005c00884eb0fc61d4c3aa886f0aaa179cbc6974d05a62f940a481cd03965c1403585811cf639bc7338e6d1ce25c3c37a837528fe32c2035c151002213ac3f187d3007a00345f281cb0b56073475b885b11fa0524b828eb50bce0b4c0348d59157e43fc7164069807a6c340068151002e1d4c3aa85551ee25d345f28f85039a06dc0e58f970e663bc43d88e80808f04044a5403d82a22102006c151002e004427587530eaa1d64006807700aa015ca3e803d1e325afc7908c032db20a444068c1d0d824b145db403d8e7e003400b8399007a190c82a403d802e51f402b8fc300a602dc02a804702a2004401e8edb1eaa3ef47ee8167057a13743c08a11127900360a8801109d60034d4a806b185900360a887530eb201a43cb8be5029202ec09a800d14263bda006c011001a02ec09a8e630b02005c113815117ca03f4533864307f268ac2d7874b2e5e3c4209ac0bb01fa054475a800d00d22f9411380110fa6216c39381350b02050c74188fd259e68aa09ac00d0e4e02ec07e806902a22f940a481411d6a1e5c11387530fa61d6442d813511fa3adc0f2970519a235643ce829b052a1a0c87f89a318e63a740fa8ed0826b005c0a88be514ce190c00883f9345616bc2e7874b2e5e3efa05dc017044e0544006806917ca03f453386430aa21d643ab81410066052475a87d310b65ac40eb80bb0b5e23f475b8cd10286356409a90ff0e4e3c120a1c0170ea61d5436086bb1c860f4471f413590b605443e988fd00225cbc6ac90ff1f1e5b047cc40fd80d21e5c2464069801a01a439f8f2080d3005c113815117ca1a2c533800d10de179ccb482d30bb23a1c9a98dbb0a72113c0eb8ce0801b05441138be5030a00343a987590eae01a40a0814903ae00cc2f480bb052901a60a88e810022089c5f28185001a3f7429d8f1900d200f43a987591ee20b0c07e96eb1f0a5ad40b9813505963d54026945517e20bd43228f96826b05445f287530fa61d643ab82930522050c1c7831881fb054400884eb35ba0c4a006c1511e3201a400b8011007a13ac3a9875510de15542f38f712e9a348415a82d31f0a5ad47aa8173009a0034a2a949f0c42337418d80fd1e5e5ba2006c151002214bc29b8fbd1f8e5b043a5813517163aa40068eda8c4305447aa804d1ee2004401e9455293e0bd466e95e901f9179e00b9b1e87a31e6471d422782a2089a1ccc3d1002e51f402b805500a605443aa8fdd1eaa3ef41cc8bda8a73005c2f384d88727095c38e415182a2005ca3e9b0c82a30e4c0a887d310b6076c47b439382a2073cd8686210fca1f4c0a881db062a1d643a99a85002e3adc0e187db10e251dc41d84d90726633c31485388c4307640a8c7d310b6256c47b9b0d12b621c43f287d30c420c543ac8753350a679c00b815110c61f6c489947712ad18860e9862092b7075431049579d7235e2437c0171abd18860a888630fb61f4c489868b0c4220dc3e9885b11ee005c2f384d9284518863ed87d3106e054434587db10c6244c1c2801710e21e5cd69862110de51ec22d843b089e11444918385002e1d4c48f93e71af236c479e8e4c90df054400b87db10c6244c3f7d99d284505460a881db31d605440e781510c5205443f78eb7361a1f943e981d9062a) (ReplayFast.packedGroup 6 0x43bc77785068fc70b84a8795bb27ed1f062178db5084237d236ac42f1b0512e6171950f104656ec401999304ce0c42211c019125a100e00c89271b0500666aa8d3b0806006403d8d4f1aaa1c24c0d84b88033108c6ab881f21de01ec6a78b2d00323524283c59714cd00666aa8019097324a401a40199a96108c6ab807b1a9e355446e8d3b3442606c6a886d90e1a28a45358cf505be0062212c94b11a5108e48f8d5480f734ec6aa807b0807247ccef407ba1de355403d842511e228a469d8d4b164e2cac49480353442100c2f78d5080f71a4c69d8d5521de108c51486bd123e24a46ab803500f6239c415947f100651bc453981b11123adc55f8eeb1e12052a22bc6d331b510966aa891f31ce355a211cd55123e24a46ab9a0500690d6e1859607119d0416c0d85b70e3101ee01a991500f6353c36a892d1ae101ee65986b90322645403d9a97145624dc6298a7d06b6107cb4386b903226a5c5158c53126e29f41ad8983144e282c9e383fd21de0bd421182df178a04148b8824f049a141c0278b2708d2033440d83290fc60caa211c6b903226a5c5158c53126e29f41ad83fd21de115c201c191352e28ac629893714fa0d6c20f842519ea66f4a88950f31a61edcb58435b8322229cab28423267a100c1ad87c1108e23cc22bca6b19f1108e22d845f1d9e33d21adc90708ae221203dd91519661ae46a5835b00f629d4d108d6117c21b546b2435b883e108c2128cab110a3592082c6f703220b7c2348bc510365424066832922e25594aa381050a620cac10c84b906b60ae40b38b2715d532ce369947f03d665046a98ebd1e8e0644453882b122a116ca3f86b90daa35ac5a096c71456314ca778cb3100651bc13a4f478daa355275ecd530d7223b40c888a71056245422d93d30db20ff46bf855b0fee4dfc8778425100651bc59682749aff24b46a44d538daa35c4a3f81eb32823af222bc41f08ae241e202858b05ba29ac64d443d831a4e0201ac0351afe10f4483403591da35e4496881f006a354a79dc6430d26650277fc3b71dfd3ce6105820522b93cce3649779036e18e2794d1c109924662792d1c322de080485f4f239ac63b52790c1e303ce3c6608882609e2f396c5ed80ec8cef182433b4f15a356455410090a88ceb0e8433a48fd91fa196cc314dfdae765fd42a9996904be37f2788c71930353c1e449803309f26a1a5fdc22d17f53c1602694a89e07079431981de9e031ad438e4eff876204ba77bc1672b413bc62a490d70f1a50b2773c5cf15213b962a98d208b2b0b242ca4ee1adf6498c52595e88787046c1e1837933d9371e0ac88b90d1219d213ac889115a09d46e34edf8e7645f276dc74325b53b4e398872d25a913ee27d85a09da31b4c7694ecda02e4962209c14b2122104c80e4ec98dfe338a3e3c6f30f8d3b169b68eea9d7b24b46a74eb9903e20ea746c5851d193ade7808bec9d6b23749ba4ea9912e39cc21b955c9d4b0d94a564e9d889a0fc444b88db2a8a2a4c3db8f5299b3605c366903695a722ac56941af835e3362748c47d07ce095c7f34e8b884e11ac8d14dfd889e5cec26c930f018a5ac2403c7a31eca5a7cbd547e78c12224c8908501100e521cb4b814729861554047865d0186457c3f385ab0ace2c1a6fdd84900ae493a6fcd69f320136e66dc99151b7237ecc0a8df9124637f26fdcdfb1d1664546dc47cd8d7a1f32745c91f1bf936e66dc8e911b723a74745444988925a1a74ec6d533e53a5e44488ca9d2324b46fd4e8b925e37e272dd4e51cb603ca743c8ab11120f96304880884b32244a17847b0cbe58e4158940505da0cdc87a897104b20f94d8d4e838c021bcc7664e819b62248c6da4e7b87b6322a18cc3191cf612ac25791ea9cf70c648fe84c123dd39d65a88ba708562b8250dc19f2ebd064e0c98ed8816f1ac423e82ab016d165ea1f81a334320b9c50d458d8b2e16343f64e71b4ba365263bc3810675226676f8f1f03da3bd237fc55527fe507218bc8ed062d1bf622685e68df340ec8dc916511324852310d5fb0b8655021dfd2a70c420efa365c6fd0d961bfa378c5c307811b2e37e86cb0de21be463b4ce7889e339a420c803108139be65c9a4f006510becef8d95085e351a736d2571cd7292c931946a9ccf109c8d14e63888253da72dc0a90fd938fe3a7881514a51d2e16f954710a216222c3c8a50b0d0c5e18b874a9c770b14a7d83d68dff1b2c37f4e31a9060cd45bd4e2d821e5252707d9dd144d36b60c8937e9abf473c45f91ae801b003482f4911801a244269fc00d1d21163e006858e8aeb00342ba45dd801a17722dac00d0b690c3e006830e9a6f00347ac4ce1801a396a463c00d118d33760069768998f00349d04cb1801a4daa64bc00d34651cf6006873c98f3003499a4c2d801a40a2602c00d26212fc60068f0697db0034bb64be5801a400a181c00d06052f760068f0297b700347a64b7b801a2dea5dbc00d1c6119a60068668938700344e14bb1801a68a2548c00d15212e0e00695da96bb00345ee412f801a04ba20cc00d08312d6e0069aba960f00347524ae7801a5622569c00d311d2afe006987c95530034a0f4a97801a4e4a056c00d015929ce00698f094df00348184a67801a4e42525c00d306528f600698008c6b003431a4a13801a2d72050c00d014128460069732939b))) (q (ReplayFast.packedGroup 6 0x1ffe61c98e715951f2e5d3846116c5071e012993b038e23b4398d11f2945071e476892d1711011e4948bde804b00940e3804708fe260a2bcc6bf1b59141e3a6874f1805140e5358b04808f009449681c708fe116c0238a5516a1011e40f88a731a60df45c88ae1107a1e5c79e8047165911264968b96838f009448f8025360e140c224805713f6309441e87970af22f0c02b80510da61f2c0e3850704ae2b5a2bcdacd15f62fa2281cc31004b0094281999d141d140e23f999d004a528a23bcb6308ee2b2a012c449004a140cc0a8c390af21f443f08823163a1ffc57a82db0e611ffed11844f32520c444ed83f13606095c0e981c68e6360542bc8823163a015c4fd8c1d0e9e116c3748767150e3d845279a23107a30343cb87f5177a555c58c8be3168210645fc457980ae27ecc0a8c1d0e9e116cb9d8af515e22c7416d86e90ece2a1c59c8bbf100220ea281c025333a0d2e5cf8ba6804b207c1be80250af23032012c8a7004a011e02a80530e61009623f881f0af22e9c40f85791682295440f837d13b601d4039802500ee01e41a5879710d650c441a8b630a062efc40180471f1a2bd422c82771d990d2e75c87ff10062d8c1a58af4889325fc59b893917aa207c1be8bc918ee2f443ff9949089260549b1886b16622d4c5bc8ae50f2e0d2a63bcb37127231dc5ea4cabb0361c64496848516f131de23f8c4f925a2de249cd99d12712f7616d9436974324b45cfc92718712e265d3891f175d2cde028805727291d2e60e8c0d17c62b2c3f99491144e28ac6298a6b09162c745b188150e952c7e5fc892d171129ce5df892d16e125fecce897f1306283e61589d7925e2e9a4c1c929125a2e7a4bfc47f294524e648f8bd0920f208c63b47218e423072416d5d316e91f2e57d882c88ef0144029825708ee0674120423d8c1208f22d9d099250a16cc943402180aa014419b401f8042007c3e54885912e252c067482d8da651140e39a030e2d1d4e02b805517aa3094413951e8e6b113cc49473187c21d4a390c05700aa191e40e98108b6315ac35781bd346116360d499b48a5b1b74a3045078b626b2225cd86d1f6207e40f691ae8847382471a94911c851086a4888e10ab60b6ccba40c78226031a194d2bb06524af2201d14f2586191c95f432b8e521cd496143298e424ae20a1c73121e1011e5a084211ddd006600c814321de107c023842116821b241958a29049e0ca440f9aad1f02100c416975f2ef23574382842319f2543cadd999315d657da211c6eb0c162d0447182df10360334ce18d7711263a82201c6eb0d922d040c68423291e397c6ae84b9080633e2211c18d0dd62d0440188e90d560034525859719f23574201d50d2af64de2195c0192f5a100a194c0470032249c2c6424d903e299a023c019028643bc4748d5506ae260c5148047031a09342b58a4b1a2e11a49fa8c531516050c23480190d926ab49a9858d189e2064d52424d808e00645d390ef083e241c6e080c51f22141a023c42300322e9c8778803083e25fc41680471046543c0609969106d011e211898312fe107c8778019174e050c4168b150f6a37045148f810dd635541ab8ba51742238c68b948305be11a4442881b019a5434ce18a0f1416379c49c8a8706520cac15c804713ae207cd108df127f22c5487782f5189e5d64340908f1fd60934b6a852d2d61275e68b881b1452163424d9aa50ece2cdc4eb8c4f1bda19b4cbf497f803235548778803104225fa483c9831452050c00c8d5506ae43bc20f89071f01260e2119609083e43bc00c8ba7033e1c2c41686c92ef21facc9480c123e9108e87798d30845241e5d388e9031a068c4428d17149612e458f4885aa1a11a4503934b27e9108e8778019028623a42c688850ad6200c211873d1a7e2084525842106ae0b8c5d38d17120e28a4376897f031a2ac445188a1189e1b5c6f6497f8032050c2108ba70ad643bc3648cd6920f15ac0cf870b184d221600c8143110a10842014885a1de00640a1925727c60064877814329e622144838d17277216347c086e9102e313ccca8a8714166934b3f8de72ce22b62483ca2900321634376846721de53cc7c08907100622142ac89272846495caaf8d171bda03344508a0c920f17b4442c0190286370421084228b1b1f046c14143803235146c989830032364c4428143096f1c14a154143a1de634c65580190b1a207c8778803120e2c543da8d93145222141278d9d16c623a425b892f28564e346d886c90c1622240a18bdd1d41050e17082e71a16252c0a1458da1de00646558907145236743758d93049e2d8c20f88e9323e0314a79882d14e63e442c6818d1a1654d416c80cd042a25fc9e384bb314922164538884995700646559aad1b6932ae00c8f7a964f027c50dc1b72465260e49387c0920f00646c98f7b1b6a1c34c0d8885925e36c2416c6cd0aca203c0628f9119ad006649680190852247c217882d0e12606c4948d90905b221469e87f7123e10bc00c8429103e43bc40188dd1b0e17b436086c9120e20b43868a1a905b361c40f90ef1006107c51486eb1306543cadd8311105a2baec85839a9307361c4748cfd1cb6033486490cf162a1c140068f210f6a444a483cd870ab23bbc87782d90fd60b8466b8cfd033e521440d8a292a1a03345038ea7267d221648f842f103e) (q (ReplayFast.packedGroup 6 0x60540e3801f123e2f8a02bc0570e4100860108b1c838f007c02b80d315f6525a069c91f003d032e369950480af583c011d99d0045011e37286df17ad009602b89fa8047489400fc0230cfa007ccce94a3174254dc5d7401f9166667433e80d301961cdc02381c710ba007c10e85b2803f66742d98025333a1a4c11594452856171411e88e7119e21c41a59915125a2dc45c8887f003d0d2e16c999d115e1ffc60e8c0d29221fcc513943708a1071e33e999d01a60dc41a581c686e3141c1a5c81f122a239c4448424847b034c5f1892d322a2e02115d42b01a6639c38c40d3916208f2023c02500e601e4cce80470bfa1b4c1a5943f291e5eb45a687370e8a034c49684150a0d034e33e805700a62f8c0e38a1b0c91032e45d8929038d011ecce84488047009403980790046011ccce80cb0bfa6ab406940cb8046011c115999d004a17cc065834b97f224a41b840cb804a008c023822b0be615cccce873f2f5a5934a1f834b0d862f445658b63145a28bc5328477169a2f8c4578c1d0a162a6440f8a6705b250fc0c6948f00ae015402880531176229c353965b1262216c22d8c0d093a0d542048bfb13be422c89d91e5149e032c0a68bbd0f363c121a5c7250e7e23c4496818d2f5a6674c8a83c5155e0d2c9c08502845722bc01285eb0d761af43ff969d183a51145e8822b0ea5011e0118025008e1aec209404797fe6674a518c3915f61b0437994451785008e012807500e6015c028805300ee01e4011999d008e528c5d08c390c462ffc57d888913f60c945d78f410c161b245f488a50de65114359856b1c562b3489886d9031a06a45b487490e6243145ad933b058619341aa8b4908b610a49954749911201d4039805700aa014c03b917f229245dc3c091850f5a23347c481c134591cc644485eb03ea08343a488db16b628d4438835530791bce012807300f217f42c1da030e3e523a023d99d00ae01444578047183a2fe45b28b4d2f5a1b245e88be31596142c86280cd08a329ac58e4047b33a00940398079008e17f4224daad322a2c7a023c0250be61b4c457807500ae01e4494892d06e22d34c70948f082a011c3488c15262e2f3220acb4d115e015c02880530d4e64545fd83c508922abc5c0850b218a45dc0fa922c86e32c7c5f9848515f63c42011c371004a01cc03c999d0c4622bc011875b10f621fc6158afb0d4e2f8c3e585fd0ffe5a8c3a54023b33a00942f5807300f2008c39885730ab617f4a3f96a308a1008ecce80250046105443c8881176629cc5dd8583165d188ecce94a3174230e45d7887f110230445a485838f5a05241f8844d27f90dc601285eb06e2160c2098c110ab66674a518c3915f60fdc5f484eb1c1e29322c1c0250bd601cc03c86230ae6156c2fe947f2d46667420a845197c62b2c3798a4d282628cc3a4824f08a11056283857300e601e42fe947f0bd668845ec892d0ab629345138a030b0613ac1fb84148c4700942f5807300f21cc401185fd28fe24a46dc86231775008e45780250bd617cc0118c03179224a41158c0915f62f62011c6d300ea008c28083f7130648ec0a48751342e03143f5970c8e631ffcb4e8c0d0a020fdc23bc47718550dc6012837108261cc43a987cb0fff66745df47cb915e00942f5969d183a08aca228bd08ea7009403980790ea61f2ca3f88b10bfa5a749c68c2b08fe275a3e5cdb92d3a2f8a3a9cafb111236e4a3c8be28e631a4c01287310ea62bec6dc892d1702606c2429a148ea7260c023847f2f9d1cc628380250bd6188e32188ed0d26188ca2296a3328229ca311d81b0c8622bc3498cab0e3208ac2428448882717ac02b8bc32d3a528c61c85f315f627ec7a08bd504562fa21b8c75b0e9a00942f5807300f215cc3f985fd0b5e66743908afb11120c94209875318722fa430086db114a5244a5a883f266e504c1aa80b114661d241258371115a20221b8c41f027a07a40a4861f1692276c1b89270882701cc01280790ae617f4cce872127a6171436c86a700ae27ecb5188a7064a222457d875b0e9a1d2c496801f322a2e04209883f18f2295473a4413925a1a4c03a807300a2014c03b807917f611245578b8108262294a5a861b06aa202200fc92d00e6009403c85730bfa4f4c2e286d90d4e015c4fd96a3114e0c944448afb0fe61d3434985eb00ea01440298077119e20cc438991517f611245578b810826180445294b5107e007c99b8355083e02c4404862303bd1c86a5184770b6730ac283d915130511de497892908a364545d34415b22a2e421e2cc4f17a10d2e4968b50803f244400f421d914e491a0e3cbe30d0230aa012c02532760d2c0e38025078a30c4028805717aa66ec10e8b230ad62ffca228bc30fee1fac2ab92510db2208446e89fb06fa1d4c2838c11102a21fc57d8be9114a20fc3009469083e289c5128a3b28da0b7c1aa841516d10f1648f834b804a0d2c1e299151a4e0f9ca4c43c580aa014c228940910ae217c1e2434bb33a64ec1a541c7804a015402881c70e6211dccce8337163911decce8721174e11dc5f197cf173d11de23b85b300ae014428590b9063e4aaa398c025333a645439845b380ae015402885b288ef1f2c010999d163a11dcc8a8c3888ef11bc23584768f971f2ccce8b1d174e119423187fe8f97087460b8aa9333a2e9c5b187cb08be) (ReplayFast.packedGroup 6 0x1d5642b8f0a8cab1d5432a4b31966245948dc820325bd2cc679c91b104224492597c0c514b524e60628938965b1a1c593c8e71d0e1a9c1ce8538942317445bd851314212c964558f9496471554690490b84f60c7c5a5464194225ba215dc2bb04ca0dd44858640963f5bec0ef4b1d82664eec92a4b19939a06d24d0d71d13422dd23b5c76b35090fce0c583f30d2123d647a974a962b0ecc1dc812e960f47dc6384b0598ce1af46374affa7a22bee57d8209040a418a57dd077041e449a21bc8890cd23eba177d4db086e0bba57ac8a90f4e1dd2428c8b706d22022414d4c3277a2bda1a0c8290562197c3ce83410a3e038c20448439d8e57e432f879d0a32139cc1747c988da399a37bc4690abe1bdc0c89a63109e210c42488510f912bc606299a715df0e6c572c2e132692b86d0b8ce70b0a570a3e0ce251252389a36ac7c10da92b460af9ab885d72ec45b682eb2ae6208c2438567034264ac0194777889e68fcbf397f51bfa16143bb4acbb52254621b6c4eb268d09be307836d101102b6c0d98e7015a1c245688da4815b29acc73881f114e239c5658d9733f22b446d28a6710b650fc056826f0b2e0bca26ec88900fe13741b383690d392b2ec73981b114e4e344738ae11b46367438c8acb0eea2224305894a95c3639cc0d88a7271a239c3828a9a95a3606c34988a7271a239c54d8a6b0f9e2b442db8d9695a351fc6d188e1344236a4a48855b0fe624dc444807f1b1e38fc16d8acd1979078ec8c89cd03c5187631d861d0c712b2e3cb87a7359a363a54cc929125a3642412c81331220b649eb42a5854a24bc67e47cf8f9e667468547cf92520a9668482a51a1a1f3c48f8d0a8f9f34241528d0d302a249c67e448587ce22b419288891f5e3adcb3d8a9310490a961528d0128fe12143e78d0b125a645467e4485b442341c54c8d051a060a946808797090a33fca488a271ec22b2c6799557193a2b364018275a8de09d2565ca991a0a52445138f611112688468386db114e239c1ae88091596342c43f883f308e24b420f82731e8633f2565d9f3155f186caa24485b0361c5408242a58b5e2a6447386a7303666746858a9b090a0a9254dc8890e3218244a58fae95336824c0d8c47153633f412786a715321c2468092971a06229c444885b00fe0e746c7835b0a16480426091f0953711fc3534a998d4e3b5c23f8d0b054b24b467e4281854a0a02544c3fd0a1a633451a4a7790ae5712539c50d244628d2532c2e330e506e652d95f703721ad252bc22b236528d62868ef918e128ce58a87b4811b0b2c046472986ba225cc25978917d9015602a920524061ca49044a2fafea154cb9d43dd87ba0a240674a2d917230b2514c2e1092629da50dc17b0f69283e220847692631ac4d8d479d82be6252177c89711d66694ac5847312622d7c177879d1cf51eae1c088af2b850aa640e87ab0552546a4edd02d23f2040480a48d78a7a150498a45138fc21f64087886287c7295c1f3847307c6135c1f388ad022a144a1f1d55307c60f9c239836513b632b4343858511ad276e1c0841c93af109c8dd44f989f200ca47cc08f11f1275645d900a8023004459347e780221f9a4c1c0111d1925fe0088f069273004476841af802206ba13ac01104e924c60088ea89223004474e45978022165a12cc01104b102de00880b691b7004473748af80223b0a44ec01120e521ae0088d368fff004454d47b380221eca3e5c01118791ebe0088ce08f3700443d7478180224d5a1f9c01107e51dde0088c0e813f004404f4753802243d2358c0110d611d2e008925a8e9300448c547458022414a20dc01108351cc60088aee8e43004487346f380224082367c0111fe11b0e0088f7e8d3b0044838425b8022096a2c2c0110b0919e600886ce857b004415e40bf802202fa326c01115a106b600881ac84430044110464980224e22311c0111d651716008889c8b670044757450780222c1a281c01116b113de0088ea088ef004474d4451802219e2146c01105190fbe00883ee8893004427b4415802239f2209c0110eed10260088e78878b004473b4371802239ca1acc0111cd10d2e0088e5e85870044ad3423d80223972115c0111b1903f600880fc843b004459241c78022335a0a1c0111991034e0088cb8811f004462d4079802230d203bc011184d00ce008803280eb004404740739f164ae202bcf8b257901567698edb25b1014e02992ff0e864bf2029c72d34d50146476836f110224b479d8c61201620fc4058a28808f5b1c34e855b1b7100968fc814323e5008e106912e804307e4843401f903e1fb2008c1c7003e08ac02380210046014402981c70456007c47f801103d61c6c11e846d00ee0ff403a807900e640749e889f90996015cc0a88bb093a015448f819117c641fc5e391a1225e469c8d7835913a900460118057302a008406980111595008600f822b0046015cc0a8afe8023008c12b801f043a228c1158057302a00940e388ff0c02034c60e8021288a1c5c5e8986108b60042010c23d0046015cc0a801f177e519449b8a89080211d422d8020847b008c02b9815003e6b1c011805700aa295a115c01f123e015c0119815045615ac00f821d0dca228c03a807300a601e4444977b031a06a45b18b5b05860d5423d8ab1163908ae00f81c711fe1bca10ec02300ae)))) (q (q (ReplayFast.packedGroup 6 0x1b2418b860b111e1c14363888909ee0c5c363888f0d92050c26e8c608287223c355818d062e286463786c7344231a443f87f10e9a229c42d83550d4e116c0a18c5911ba207c364909718c623a42ac86c1030e30fc4018a4b001a312416c881b12124fd226ec1a7114e216c382909710021372363ca192015050e18b8a1918de050c35386c682871b2430594cd111e0c5c4878a190d921aac4ea814318da102c42d488f862e2864637981b0d8f24a4636431793ce0c5c63786c7111e4f6a18bc31713cf288458349d99ec252e24c1c2ed17b628f419e497386ce64ca488cd39019a389a3acc7591be521d657d82110426082c82c4863842608448354831a0fa083c89647cd8a1a2a2462f467590e619d23d9c7d122891e26980820f21751dde19b980b0671196692e925306f64b1a08dc11b0cb11a0e172992883f3538c798904f03f21a0a38ac35d33cd1ba69f38d79084e2d42331daf535fe383200fc8e7003d014e029921b357a487a32cc9e70869161690b8fe322cd1216257943887c7009c01688b90cc50f6614a8bc087a7514c6b1953a87930b7421586e103224df43e68407126e211c53e8ba2868f596ca6342d7b44200d214ac5650f661a3ca4e425bb09655b40ef421593ea2724aab88bd131907be48b8715327d045e01f825b104635a423d981307ce2444ca18585052a20f49158f2705ae3a8a01fc3e7115a1dd43bb8ad50f72161401f8833106100fe1f3981512222e442c284d70f720d1cc8a8fd116da0c9445d849d007e1a1c43a821503de43b40e2811716b107be77681c903b6189c64481ef0cb23d3c4ec82c50e8e14dc7cf8f2c807f1ea46b381c903b635ec4b9803f313658bc1e9421587ce2e442c284d7068e3f4419288bb093a0854c25887512e61ea46b3803f03920f4c6bd89d112c2626a10ac777172e0f8cc0a891117223f4406491ff07ce1614c099667322a0d1c5b68b3711761274234841f079206340e081c90b160e144f08981042a1cfc3a3907a87935dec63d871b1f6e12e456b90d5058a0f640ed8b52868f0f9c57a83470eee2e5c1f1981517223f44c09991507ce22b445d849d090a47241e48da9197a363c62e88a10dda56045438f611672555a1e4c41f14d20b7c4ef89dd18a63d843568a4f15161e241e48e49191a1bb43b343c99392107c1e488a10ece28fc36c91e30dda1ba42ff99050ad631f21e4c88306ae0f2467487f504ee3cf49a39241131a694cd5a83828f131e2460d4485993236d47288cf108d2222403e43478eee2e5c1f1891117223f4420f9813322a0f9c4568f1d15aa2224a9b868f0eea121454989830f2e116c1a38801123e218c021954f06ae1b049b78cd5179e3812431cdab197e36643608aca8eef0f9c3bb8af5162d1dde4888b9f10c6116c4018b953026605458d8d2d0eee2b8468e4b1b923e113cc8a8e91189a0f8c3e7842906ae0f9c26c84d108b6513c6958ae10b0a20f4ae1922b0e7a291258bc3e312222e7cc099915302a22ec7e88ba10f9e34b458b8b1b1a6234e46508c4b1022228437691c9356e24325d0d813322a2e8448f8d2e97433f444888b9f07c61f3cc8a88ad123e328c444848508b601f25cfd915302a33e448f8cfa8eef60543bb891119f11ddec0a99151a7234c43f998130ae60f9c4568e9118961ddc59cc7970ee91dde441836f0dda1d9c5438f610eca09cc3bb486387ce113c268425b864a11eccde8d6904b639b2418d537172e24445c8831b0d1e0d1a2dcc0f11042218a1a3c325115a0f9c1f198151fa2135cbbb8687173e604c22d991500ea22241a3835b0e3e16e415983af005218ac5ad880901e63f242cf861f1e7e27e48878b388b736454c0a8fd10d0e5ddc03a83470e3e03d419288ad07ce135c5cf849d078220c4b7d80c3038a07744fc841b18e616e42cf923d02a6460a418d91507c63f44343977700ea0d1c38f83e7115a1dd44449813064a2e840e094850392045c81c8831157d2e8634388ad2eee22241ad832507ce0f8cc0a8fd109ae2e7c7b983c1322a1c7c03a80f530260a5c22d841b0b3e2e840ed862d18262ce44fc90d51d462b5a5d0cf7311120a5c26b845b302a127445d85471fb207843138b3913f23edc25c8ea31d5a48843a38fa0967322ec59c8ba1174e315c62f807d191d2e9e48f876718aa3174d5b8c8c9743310c48f8c40973f21d43ba4b97889e2e461f388ad09b216143ba4b89a4fa4a8418f90b097034a24957831f21791cae5c092fd0e564be25c0c7410e5e4bfa30bc61709d12dee2ac88e305be543440d943296f310ec2684b6d98ae247c62a4b49818a2d22578d8e315e10f0e0b483c28b4f1a542d347498bf62db21b1c3630e912d2e4498b4a8683124c1a0484386ba210a539c8ff14e50226042808891af158cb2b45338a66235a289c7e90a250a06171828084df23ac1374b7383da3bda422c6091b8d0bbea1a82ee8757409442242c187560b025b8c4c128b1169eb7485a696db04448344b6980924faa3a4c6d30e912d9657187ad27f92d8e5b1873f0e76483a5b1d2130e8e4b925acc68d0d1e01d25a9ce1321e51f063e0892328e92d46740891f21052d36b4c94a726e12d2e27f879b26c12d26407808f246e535a5a0cb4116e611ac6224b4188da11bc3e747278e4e394a59ccc91123e324a59bcd45123e351a42bc6090625) (q (ReplayFast.packedGroup 6 0xbd401d91e900ca03d409c830906360cc40749215243e12841a689bf137a258c4f2843507fe4664c0481bf22821694879401da3f203ec84989db1e3e004c00e99bd027100761b791f901f6424c4ed8f1f018a3b84401803b23d2004c07a91e1017a0b340348c21003a022490a8307038a1904198824280d317d42a596e90ef20cc4c1a81c50752090a033c75b0eba4934913403b80ce00ec0099ac313b60274114882313b60274009803b358608a43bf92a91e3e292c2ce88368077276c0318f1f01aa00ec904816b2dd2171c8fc816505ea2f9418791e100d248520b2d6e90b8e02740b2416ba3f20c6c01d920901aa276c04e829900ca3c7c0b58bf106720bd40c18957061a478405e8265131e09e20c1c233047207ac8cc9141023e5654c548bd282d70c6c01d9209002648fc0318065065e4434aca899b139e22f41eb403b81aa0a648fc89db013a004c01d91e1273620da09cc09d27365ba411486410b8e0c1486e40d593b63c7c3e887e110461902036c54500d9004e4ed8013020e3c7c2c88139243e47e407d9093013a03540b54139820e004c2c891f901f6424c04e813902d75ba40b2c22921b904e678f8107002647e407d909308b6018c032831b02ca05f48f48485027247845ba899d133625844dd834d05ee48540e281d72332575c879413988b6154c7bb816b02720f7c904417d813a0ccc1968bf082733ddc8fc845b02d60dbc0a2813921e505aeb4f8e992849059616782d505a647a4904910d23c202f44d040d5813a0cd41978bf0817b478490483751492075c90a40138026019e84980fb23f1004e17a810700c63c7c4ed80672dd217442e38be5061e4784009921523f20b3c16a91e9241201a61b582ba80273c7c4ed810700ce5ba42e885c7061e48545f291e1013a08a491796fb03d60bd42a980f51eee02240349141002638cc1109239133e43ca009c9db020e019cb7485d11e3e171c5f2830f05ea154c7bb85af23c20274114922f242a022400991f900c64e5c9044067820e3c7c17080670b8e21c2033c9db018a276ccbe81068027019c03289cf13a227dc4c88279194a098c00991e90a1e1dfc765408986f60dd48798183241101a690a806301ea08e414f817d02f2487c8cc920913e643cc24f8966807747a413280fb2126276c04e810700ca03d478f923f0076489cbd482f5017a022418d831d04525ba4b7d921f245e6b0c2d785d10b8e07acb9e8239061e46648a09215023e3afc03490f30c5a48e205ec9db020e03ec849809d2f520bd42cc854b00ce3c7c4ce89a5132227f413d875b2d7624d427084db245e6b0c28785af14965ba2044d62d053a48bc3bf80d4807748fc8f480fb2126276c03180670eba00ec04482f505ee57a490a81d7038a15cc8799199023a582c2794089a47e20b4c01403ba47e1d7429d91e9057e0c6c18f9093017a600c4cc899114621e843cf877f35861a544de88bb020e47a418e921f247e00ec29d80bd30062644d97816524720afc1a9849d011105960b583a5228102f617c81d92029022627591e9057e09cc78f818b01120fec05e87150c3e2212044d23f0112485417b980c811347a491f92270eba14ec15f803b01120d3cc01890b06360c744cc89911326424c90f8a31365e25341d2879f22821dfcd6181650d2a43cc91a81d72e024052044c2bf244e47a491f875d00760be480a81d916ea02240eb90f2811348fc29d89a514621e7cd61804d133624f44ce89f102ca13c48a084db0cca0eb404441d985ea0c6c18f90932dd265b4af440bda47e1d7429d803b1e3e0dbc44b8387071609f48798999132228c4d97879f02ca1dfcd6191410b6a3cd430d8b828147062c466978c8137196c5164017888648d497e80170962014200bc09b002e076c53e40178136110c91a92fd239a4b9c051904901fe025400b917d017a336a051c09b03b229f204dd2fd0146110c24e809b088648d488b8985020e495204dd60f239a4b9c1ff9117023a12744ba89eb032a026c8658b1f06365084238891f18b9028e24e8443239a48d488b8a7d03ba412407f80a294fb2b5c99340bd9f960484c2585ad336a1824314862f0c5a2e34993960f18e6168405e869c8cd307043344a4da6521d04993405780ae47e210ac2dd06ae1d3446f8215128d28f608a88710ad665a2510c47d04ae2b4250cc3371e4e3b949f849e7a19a1cdc86749d59d121ada487ce1527bd242694186b6888745e491a43f3a64e1d1c91e42ef85de110c52a83f2911f23ac931810f155216e23cecb83048d19a60e1809e87e70fcca11449189aa0142193c32721360c7485242f185e200ca218cf631ba21b7c6ec43f387c2571a1a0c71709221a9a0a1c623107904161a0879d0cbe0ba417683691cc10146028891f333a31ba028cc7107e6050c633999d18de402c5828889114e6884c0d88cf166631a436c879718d61d3443f810518c2156c5938c65107e293402888a5083e289c62894b51ec205241aa984704e6679a082c8e7303622244539a250cd22ccc08286d328fe20a21f9d99d0286319c637900b123e1a34343868f18e23194453881f3442606c36d8c690e3221fc21885f70be6188c028877507e63142218c14318ce1a1c63286db2e761a1c6328c6f0286319c2db883d18c2233441f906d33ca10c2363c4090c690c5e3048b5c8287) (ReplayFast.packedGroup 6 0x20221a6c17f05310d1e5da99ef243d0c160e8814a85e329cc3e642958e3a167c9804275b5060bc420e42339bd668846f140678d8a0a52021c453271d00fe494892d05be0ff4021803f11ce22cc40f98e7322a50ac9c680510db2116c1198ddd0d7a064418283470792107c477889719962d7c033880307ba51bc55f807504c217d441a85551af508ce01f88b3271a116ca1586d931ce24b4c8a805111ce010c16f831b3442071c1a38d4f06ae09d44018232868f0ff44768305085201ea182c6bd126509d61fe88ed21de24a4496944f3382353c6628b8705ee376a0e3c8b3271a639c473889711ee0d741f0954500fe09d430f8346807f010c496891f05be0c6c1fe88ed038e00fca118051093628d46f082cd0d7a24cc20f842f15421e9c310403f838e010c494891f05be0c6c476803f207a391464384690d7a4ac44998cef11de4cec1a641c7923e010c494831b038e00fc72286bd185e11f416f88ed060a38dcd1382571af210a4c9e93e70ff2546453d8a7505424dbc727992126aa063472a8a2122ea3892182c6bd1252247c617847d07fa23b430086db04ae68bcc9e8d791b022be49f38357107e54647058699054250a4cec8e4e838f010c496891f1bc21af41828dd9086223b4a1181c706ba0f8455081492a621e5c3d68397083e518c13985a2838f23b4a1183fd1aae1b54440883f1b86596c2db81c6860b010c496891f1bc21af44769423064a22b41fe831d13861a1c38886d5248e071e6e78f2b28c5010e4768043038e0c14a1183c5833e0dee3648b5b06d20d9c39843478de20e5a182c1c7008624a448f831b007e0c14d018e0a860b071c23e831b007e010c1828929123e0b7c1fe88ed0fee095cd17993d1af2360457c93e706ae23cc53d8a7913920d1c1e3837b131a4d54727437b833e24a448f88dd1caa4c343a78a3b0aae5dea1a3c2571f69071e47680430636247c4968305038e00fc81e933b08d224a448f82df11da35e46c083571796061c3fb83d719dd071e16f831b07fa23b4a11849b146a22b40e38d5717961fc46f488870f5a01144688273078e66ba0e3c8ad11d2225c20c8eb72c9d010e1828929125a22ccc739915271a63bc028845b038e0dec1c383fd11da0064d238042838f22cc9c6845b28561b64c8a892d31ce014440f93f931de0c14474892906360ff44768565100217741c381c7068e23b41fe801932ce24b416f858b13be314c5058a7f17c235446e48bcb103603349c087bf0e8e16fa0e3c01900a223a442e86a90d46071c22c90b5236e03341008dcb1d6e458a1bdc8b3271a116cc8a82df1b7e68841bd83878c1623da021c7f716f6010c6a5437b9a9246746de4305925224b448f88ed0d721b0447883c510060e1c182881f06f6071c2b8856f060d0dee476891f125a24a436088f1078a0e1c18286a708b6045cc7380510d72425c40f9a210e7e1c940c69a9f270223dc1bd8dc8860b045c35c95cf31b66864d01948f11120c1438f4387870e508c1ebc3ef1c150e1ec8a8386878b1cfc39286b9078a0f5cc739915212e0144ae68dcb087a50fa1ebc2df27ce508c6178e0b267650fcd018335006a063481e8e4f06ae101c23482f6878b1ae408b83c52b9e16dca1f9a031b9e06349c08050878b1a9c22d811731ce606cbdd9a21115a0ff43058b5b111223dc1ce84f711a21e5c26e8cc086f723c4494892d0fe20d341bd8a69338200d41aa8b5a86f7645435c88ed13be3d841bd8387ab9a165c126437b96b60d3e459938d28565eec84b98e710fe1fc442f887306ce0e7427b807f11a20d6c11e86ab0f2e59f430b434d925a247c16f88ed10060d346ab942317961ae435e95cf1bc2165cd01948f343222241828574869b24a448f82df063623b401f8d7917961b0435e8e0b07de391219ad34f290e0f645868e1e864f1d3cd80431f833e5dea13dc27b19d50c760af8ca6861f14640828716861309dc3fa888313be277435689c92482694c4c6838302de3a7a183c40916b50c165699187034e102217bcf3d04ee1fd444182dd084e0d5c4ef89dd1ec21ab44e493472482694c4c683830a760b1479642cf8e9e20442c442cd8dc21bb46f042bf8c02227c3a794c50f090aee0af810508a220a2152c15f105109e645c83e48227020c0898278853b1274230846505490a664568bec84ff1c043e4427d8afe40cc968427bad12599c9f94279aada612c0f04275915a0e9475b8a7119b909964a583a3073a23ec03c423384ea2a6a110c83d0a921e3416797ff28e600c43c54209915a1092102c46d310907ee23681d98322501a0c1cee5066d05f61ed9a3a82d7227c43e83570f8d05960e681d50c7504e616d82df196d041e439836702560f12077cb590d3d03560a49515027a18e205ec553022a01d2044c35710fa51b2034c0c51361019e6ee8d910dee372a032cf4b29ae03142d085670ac61b1a031c3271701008e2468aff004641fa01dd09f0076084c0ff9080807742940fd91f8803b0814104906a8027041c01d91e913b603d478f91f901f6424c04e8013018e05f407740139006276c8fc80fb21263c7c00e86410026570a00ec06923c200744ed80c510060bd48fc80fb212600ec8f48013247e018c0328f1f065a292c188806703ae071413f90f3233226544b2989a80d300748fc80fb2126276c78f80c51dc2))) (q (ReplayFast.packedGroup 6 0xfca4c8c49d08b21304964493f8d922a92189d573090e529c0e081a506260ab444e492b8d822752116c3e133c9000649f822d13220002490c1490d92225c30589cb2ca20d745af841916b61a423b5c92b124236ca16bc59110f20b5a30ac83d0ed620ea03dc07b1a9d0ae615c861493eb683c07649c985f2193a418c02901520c0c147401da5360074418495988de55cc48548d588f639b2403d9d50b751e2e36f86e50f150b2613b89f51392555c9a3898d07060b2429d8ed88fe33c8c546479b8866109c3e4475f8ebe1e6c71b475f8ebe36845358d23007e1fc23afc7f10ebe1e6cc1b8e368f37247c3f8475f925a3752357c893100d14cea1f81a701f902667a480990a664c92210c7fb0841168e3ec96388b23220443f8d408b1318441a588d50d5d023e04785aa8517097412f8b4b0f360a2c03a45778e220c72225c44b1b32247c2c8444b8b2264544968d8488833914494863a85df1104177427d952a18ea0aec02f004e057409b420fb0362e4a0e5c20f010e0604348820f022a043412f8255064a612c0a481cd036e22ec31481110c5a168430f80f5010a47fc41e838134465de4466886f0396577c225857704fa13044f9805115c216245f78201236e25648cd458982d238ea225c83d0f4e1e5cd1191ff151e606c76e99bb343e00c4872890708962bd449689f324fe343a225c9610b3216242d1875f08952bd68098d7e95c345ec6059172882f0d9420b420f83022b841074a8f95ea247c5474af592c2249c34a43d1a55e470496683d120812b86317848488ef11dc00c420fb04e083a56cc8ad06550f2635e83c8841f050c9984021841e00824c1c8230ffa260a0dfc1bf2f5218e256ac62d0cd115562aa818b00e92b4e93185cf1e012b4612b8acb94ba1fba564c389331902be17680ae80cb66740324727b33a1c9a374d99d0dd12446cce8910957f66745a847c1b33a1f02056d99d01591b56cce86d4884766742114019b33a006203dd99d00f52abecce958e843f667410f4467b33a119a3b6d99d0ed91f6ecce87da9553667496b4a9bb33a402a544d99d207929fecce944694fb66748cf4a73b33a35e2538d99d27c52906cce8a4094af667461d4a3bb33a4eb2518d99d27cd2846cce91889403667466849fdb33a43ba4f9d99d1b7527c6cce8ad893d7667468d4663b33a198a4f2d99d19752756cce8d5880d7667403549d1b33a6be24e7d99d15f11926cce8648937b6674d3349bbb33a663a4d8d99d23c52696cce924891b3667446c49a1b33a38424cfd99d15912676cce8c28933766746f34999b33a30da4cad99d17ed264ecce8e50931f66746194967b33a33324b0d99d1b81255ecce8ba4927b6674698490bb33a345a47dd99d190523c6cce8d2491df66746ce48edb33a31f2442d99d1ac9220ecce8c4a90e766747264871b33a33b242fd99d1c1120b6cce8e228fe3667471a47cdb33a32523e4d99d1b611e86cce8b608f3f6674721478bb33a38a23c2d99d1be11dfecce8dec8ef3667464c4777b33a31723aed99d19211cb6cce8d348e53667472c4725b33a364a391d99d1b991c56cce8d1e8e03667469c46f1b33a38e2373d99d1bad1b1ecce8db48d53667472b46a3b33a37d234cd99d1c4d1a56cce8e0c8cb366746784641b33a385a31dd99d1c8d1886cce8dde88b3667422c4619b33a360a309d99d18a9179ecce8d708bbb66746aa45b5b33a37da2d1d99d1a391676cce8c748b3366746ae4591b33a365a2c5d99d1c0d1626cce8cd28aff66746504565b33a31022a0d99d191914fecce8d2c8947667470d444bb33a380a116c1011e89026629f8541013107ce1169592821766740f583bf0216077cc2581f312323864a11868703be05e409093b11e06112c469410bb33a17a40f596fb2ae207cc05e83bf1c32159473690ee813b5bec153810b00ea0ab4add980b013a058425180d314ae236a2b2d80b013a5bec5af872902ba28b4309822b094668720f9d99d123202f470c85e9077e07ac528992509a20f9c2b296fb03e61ba22b2c1df02f2112e1d0827883e70b843bb83a91fcd02f605e81f303fe082c8c641f3a41607cc8d8428382ba184435b88d513a902f605e92de84f33c0c13c825a817b46e40f892148143010c050844b017a66742f39422817b0a0c05e882301421f84225838d3096322c0e582ef3606126a0e5c1cb325102f622582890aca179c2bf81812e7602f4bfa457f8aca0f6c22584d88acb0284cce80432845112ecce80a10086112a050d91508a62d7c05087b531a5028614188b311ee627c473881f08a6028440188970292182c55f81de8143207c4738803014201e2021c3e10292010a2b1d99d2b1e37c22a2c36731450a061b382808a1f062459144f38cb243e2278c6c5291e1f9ca6344db8abe546453d8a7535623ad2250c73b093f1d04974448d915a4284311832a890b2a4c5ac4471b33a39c4d7c433b8676622c19c4461855a407a221cfc513f110f6cce941a886b667437686e71c7110becce892d22451096cce892d124e32621f2c8ad155e30b20e3ca6b038d01ce22f86e11df5015e13b88831401009601280570e5a01ca1efc19902824d6a1eec7fb17b90f665088e308693121493a432b8eea0d2410e432986520cac95f872325810f5e65a8dd8872f1fac3ef85710ade64ac2048e890c32) (q (ReplayFast.packedGroup 6 0x19ac337827114261dc475282968a27013494791e900b208e4027928d01d6009c2d685e684eb0ff40998059009a09d42899289234247a420b84ad895a49e213ac10d044603ac015802706ca09d2289c05902666a0c1d482190a26435c2e3910d0876172c91a91f90baa176c420883932da1ff456f95e916de24d49d590150afa39022e3c13304326a0c28990d70b96176c20f83fd1c5601646ba951708765a7c1d4910d170e255c59585c7082e3804a0581db03ae47545b7441780b601740f884168b8f499cc608b8e8a2704cc1fe8059009e471c97b85130bb2171c91745d9821a088c59f83650839171e02c805b00ba013c0f893b512ee261c12884a907524b4a289c04f25ee04cc8e383fd00b2016c02e836507521074969851303d6088c91784a9082f4ed4a1d82508433016410c843f00b204cc2e38417074a0daa2e3c2190266171ca0188eb00b201340278aad021655ccb7d81df1e065d9466e83b50cd64a322e3c219043710fc02c421994a204ce7158059019206341179027043604cc22d83a5081e0dac239804b170e2ab44ab821912fa4fb4cf28b2b0b8e2b7ca0b8b6f0d7e516a2e3c9570866502c2db8b6e8267171c02c822f1c56049410d90270266176c2d685d1039217322e8c0a5024a08bcb4c88db2ada020ca53829e8267016471581250436409c026804f251a0ea456085d101a65a64133813324d2070402792d32222398c1bc8b2a8ba3013c02c822f009a4a3495b8e2b04360ea456085c7204e177c3f0882f104e602c2e185d9208e669493482f915bd171e02c822f1c56029410d902711d6001402f804d009e172c2e885c721ee4a341968b0906620ea4886953322224b4c3399af724d123ee33288ed8bce4a3a42ad10d099e2d3c556846d17592066025804d009e20645898b0b1022061240cc04b009a013c23588191b1e06145aa46bb969e2c0c2358bac8cdb2d045a34669800a017c88592cd268a58ca32ec05b00ba018480a91f91492524c8f045e78e864a422e7c5c90cda1c5a21ed5c1281a10f434c45998cc6165649389f284ef17744b38277133515364c9865904ee1862287c5990d76179a1f9c051033e18821ddc43b157d0e1601f8abe86a71d3492089af10a90ad63bc8e2b18f50a561c283f2831320842fa8ec8826710ec813411d8f5e1324be781bb03aa1ebc12b811d3272461cbe08a4523fd04763d7868704ae2a243d782570d0e075421d81d104be06243428075052a04740998663056a620423483530d7a19a438043538cd234aa099c43b02650ad66d386bd0d8d04ce2368abe823b097c0c487af0d0a01d415a8609037607440ea81cd0d0e095c32181f30266198432e835315124c2408e8ad321c2401489691a5238a472c01c816f020214c4732411da10a080c984914f1ffa436c8bb8ad3020205bc08e9b1d22f50d4e8d6915904062a22099c25f03121ebc34280750376074421d81d5039a1a1c12b849d03e60eec287854d02664b741a991ac8a9b06ec0ea92c306a64692287d11b06a643821ddd04d200a0d4e1058a88826705bc01c82b502020d4c4df89632bae578c09997ed233644b400282d30cca451c4a0435382020ad41a88a8908d22afa14ac25f03121ebc3428075056a06ec0e881d5039a1a1c26482570c8612740f9824b0776143c47692cb052a46fc884903f255a05bc54485af0ada047401c810102663ba44af89650cca27dc4e092f50a9a0d4c2ca92f124ca5e44981450f8ae662042cf8f29259a442c9579041023a05bc08095d92f010eee12f87af037607440ea86870992095c0f986611d76620454485cf0a1e0eea476c6630fb3248c3ec45cf907a173c792935f1e2a22f43eccdff0f3e1aec42f43d187a24b7a3e8c1f309a10a8e3ec87d10545220e87d8377250113ce27992a5220a3d6c96347af822e4d723bccba9173107ce0f981150aa208743bc81f30aa22b44aff477983e604540c485510d621ed21b8c3712ce507ce0f9883c8aab24b4238446594e21f3c36384650e4907ce16a8555119a028c0f997cf04be1fba2bdcadd0b0215ec7fd432b822a220a0f9c32b099607cc1f087ee83e7132c3bc81f303126804130477984aa0cac44b8b9b09960f841ce83a70746541cba78a1312260c5c3ee87e934210cae265876f0656045441e432b89960624130876f074e125c19584cb0fdd1dae3bc876b0d8e24943e447798e4a503c6ca44bdad321ebc0d2886a896315043bc44a5897a12c425284bd095e47b2252c4a5097b23b447d84bd253d23ee26288eda3de12ec905400182020bec01b800091070434a2047e7b2461fba3e6c7eb32f51dde95284c1258d1d7635884d68cd3208c23d82a7168a440ca1287e91e2d184ed2982c880231b2434f8a85038200422cec1b70cd1159636987e68a83645454d89bd0b3a1d7447d871911da1ddcd1081c714d61504309888312762b342b2475db22a1d7459687cc91f7606c54648edb06e0144405892f0f9916762ce98371536202c2cec59d291e50fc36284dd15191d7649780508b3b6ab4476966f11f61b8c2ce85ed0ab2182c40f8a8d152a1594bfa87970f4e161c3ae4a958d4e116cd108541114e22243bb807d11ee184a546d915153523b64768a8d123e31fa546c8ed125a645402849d59de6418483a47898f1245aa4e5d183260207dc91e43f395ae) (ReplayFast.packedGroup 6 0xf402691e9005a4a2400395bb2046001402d805d013a46840f88417133e09441ff8985130e4a044ba945f032e199c35f9293163a076c87d409d805a013400395bb20460c6c02c800300be5254813808324f255b4b3a858905f60724940403d809a47a40169289000e013c946805907fa00f420b91a1024a38b42d688ec807b013401684ad251100b6243804d005a47a493c80072b76408c18d804f251a3d5c02c8003098a00f404e91a1292a0e94043808324f64f34ab6937708f628b417a82fb08b24a0204ec04d23d2131418d805f2f9a0bd417d82f92502491423d845906de0e241c7927b323643ea01ec04d005a47a493c84c500b2409c8d0847b02b100b602c847b087d001e02d805d00c2017c026804f1c5604cc01680071eae4a348d085db0b964a3c01e831b01d20274944832f24f2256c07391e9016e267c55b8aa7019e4a04214842b125a5f346b780e51539039e0268747251d02de02680071eae013c946803d1c5600b409991a10bb6172c94780e9013a4a24197895b24f20c6c02580c923d2085c4c080b716ae039c94084c90435039e4ca805b00ba018402f804d085210ac49697cd1ade2ba4072d023061a491205bc04d251206443d0892d169e120c2008b66813b013422d809d0f422d5c55381f123d2033c940927906720b8435e8adb25260bec0e99022813b01341ff9281016e267c55b809d019f01340ea86bd252502de22d846d0322522c5fe403d809e0134003928d0bb604cc8d0802d1c56016401e9289016e47a411180cf044a11a40c88b0e816f013400381e1250200f4944804f251a176c09991a1005a38ac02c81f10432039c11280df01ca5a8c35d815502be113405b8139103211ac0c240b7abca147428b80b71831089654f846b265a2b3a073c0e708ba5a8c54f421983e22a9c20b96a301cd07860268007007a4a24027928d0bb604cc8d0802d00b20ffc3d0892d019e105c8f440cf8f9e088c553846f265a2d9a01ec04d000e013c94685cb251e04cc8d08f57005a016411c96fb07620e9493d803d093612740678219044a078210cc05f009a43ec441991a83c35d94781866e819f0134264809d8e8e47a201ec04d000e01641d2927b047204cc8d0802d1c5611fc0ac843f23d212fc93c400780b20ed402c800701d2037c072809d2d4600f204ec5c302aa056c04e403d805a001c07481d9007a033c7a881e101ce113435d41e1800e0164111804f25ee487c2e581e125f907661d48058807b01641d4800701ca037c0748059044600b4715804f007a076497b92cd24ce487c2e592fd03c24b7c25a8375099e01ea0f0c1db2635076602c81790242057c04e8139103206142358b550c022d5a0c2cb0f0c022c2a09cc9a5009a013c4cc8bfd168e2f9c5b38b21184622041ab8601102a229434b40e7853a2d9c22e8b20807b001c02c815f000e037c0748059044607ac0168133009e055405e85cb1de200f4755910d0cd24acc35d403d800a016c02a803d23823804871919909525e2a01ec05500a6039c01e927323c21d0c93740e780b6017c8799119223a12a44608fee807b00f41bc829d168d02f68e392f725a644449179269095200f204ec2ab055e37ec03a80d30aa60a6a003c02d026638ac02c800707520ee4b95809d3096039c7a8813905625bec0a880bd05ea077c22782f123824b34933864f221504e602c984b03b206145fe8b4702722d9a0c2c04b009a013c0f08d8f16aa2d5c40886010309078623691c1268a064459a41d9934a01340278aa7133e2ad455b8acf15462af41ab88810c02228c4088696817b00b402c809d30960ea40738f510266443426b845913fa02f4028413983223802073c059013a612c1dc83a9005a38ac13382cb01ce04e407082b103b25a7c44b81e1221a1bf40ac41e180b2013c0bd8bb70faa3f04bb0823683b3016407383a903c213440168e2b03b1078602c8e2b005a0ea4073844f03b34a740accb4f170e0644028413980b204cc016809d30960ee4b9583a91c565bec0a8910d03be04e42278453146a2d3c5c38051175a2dfc0ec8b2a82730164c2581df02725a7a0a8c10d1c965a0a09cc41f00b2612c88681e1089a1ae451a8b4f170e255c0288b03027224ca073c059013a0ee41d98133009e471c77a85db0b96054441c97ef2265027602c809d0b96176c1d483b902ba15b40ac88db01ce3b2c41e41cd800e016c02e92af259a4bfc8209267260a0be446083d11c760f5481a81cd2689056602c809d0cca172c1d483b92e560ecc01681332c6e099c4b9801700a6036e02c866b0cca3c4c2e680550cde28b4319866d0f0e29241bc874324e5027602c83a9077205740ac809d0266013c8e392f7256e411c06d80292c6e099c4b980eb245e49a408781f105f240bc54e40db809e01641d483b902ba4b4c97b8133238e15b4b95802d01a6036c42e822b0cb6039c98c82f11d964f0c98f88c10caa2b0a06dc04f25ee01641d492d3256e129c7e0856d07720ecc3388a2d025e444401e92690b8620bc339402d826655cc10c805904ea0ed401684c9087d00b602c827504725bec10c840d11d604cc026804f251a408c2ed85cb0baa256c28980850106036c93c83a5009a4684027928d08160164003927b04e200b409090fb06062724922430391d60c0c731828e84e323ac9d8816111b6))))) (q (q (q (ReplayFast.packedGroup 6 0xb4b7a400b893a5bec005900720822dcc1ff811f12da054c4bb80f5032a0244075400b82ce127407f93b7130a261c4b5945f029e002c05a802d85ea0a1c52b4025894a1242007c4a509220014013802509aa003a013d4852eba13541784025a966021404390f7290a0294b7d92af20824bf401b80251c56682a012d21f22da059c44b836f005e048c09688510a0e1914b2c85270b4a4a2497b82b912c9003e00280092966020c04296fb094a029400c89fd00f63f4cd058fc91f22296c2048123025a4cb41498645146a0ddc966839507f500268b292df03ee4852002d6fb0012521414f9027094a020c12d84192efe13540024009adf6077c0bc800904f20e8426740098216001e2528050800b006451a92de80070164003802d007a003c0258003016e561ca7283b50766107400480050216133c55640098fba3e9c70c8225154d00160168059007a001c00183b501e600a40788085056657aca419587016e005c1d994e5083a290c02580090cfa013c3a18053245e19ac3c780db1d8e20c2001c04b001e002433e802d000e00f4add805906360ccc19883b9055a000c0ae800501da645c1158033021e19c42728027009a23aca538a13038219cc32e80550cfa00943a18787209201b4937404d804e000c004867d00b200b41dc82ad000a08ac338804b0662057401984e5000e00f4c8b804d310621548ca9026804f000c0048059005a00140258331007a001c076810f322e003cab98283002e009c6998158804f1d0c8cc4005805a01641dc80030562002433e800700560014bff97c7107900163048670800700b415882a700b20ee4198831b0096003c003803d2b760014001805f009e612c02d802b004e02942959683256e444482392d326ee58cc05e82f506de403a02dc03d005a0ac40048007009e03b4c8b8087021e14a49898743245d013601682b1066200f4003804f25ee0134294852b010e6172026c02d000e013c19892f71f4e0164199804b001219f401e95bb0cd628b4026802b014a02a4bff867303990136003803d009e4bdc004867d322e25c4029404b83b200b2007c02d00b20ea40168007007a01640079587076a4432007c04b005900260168007007a01640648009001e4b041d492db094e12fc97f8331279d003e016805907520164003802d007a003c0278ac12b0e012e198929c801f199418583b50766016a004c03d005a001c02c804f009a0ed41d983a90772003c02580090cca0c2c02dcb3d1485002601e8059009e3f0488892d3001223f44044009809e001c01e95bb208e01640bf802d00120014001805b00c2017cb19837924d20b2cb4f839b1d460bd43ad8773262602d4983857d09dd012e0908b150b5a3f02007c059005a0ee41d98007007a56ec02d805d00c2017c0278fd52632412c04e984b009618d4319930b001e4ca204ec02d00b20ea496d8007007a56ec82592c1076a0134002800300b6017c06491192c660de4939969f05ea59d405a831b28be02dcac393cf130e473c975925480db016c02e806105f251c2026c897007a00b40038059009e0ed41d983a9077201340258a43056237141858fd51859013644b8fc12632213404d9862809719947ea866e807b012c06e802d0636016411c822300b6017402783a902aa0a9c886803d245e47e490489e9183248e4026923e807b0164016804b05620a9c0af815501ba01b404e8059047200b4025822307524434156815b01c60ccc196831b045e07ac0278fc1238e4bdc95b803d0b2623e443684492756105c05e81d71901027602c8239005a012c11183a9221a0c6c0f5805b00ba017c027809d208e4b4c95b82512fc6262417a82f913a649a485183ce813b016402580dd005a055415382b102be01b660c806d107901364608e9e8097016411c822303d600b4003805b00be013c02683a902be012c97b92cd2e321e3481a8fef117a4c12025c02d00b20ea404e804d000e08e4111822f014e443402540a7809e471c96984a91606105c2359a011759027602c8239005a0ea411184d6809b01641118007005a013c9178239243e013402583a909ad012e11c804b009e03245818b7702be5c645bf95eb0d762eb412488a3044e2e1a026c059044608e401683a9221900b60038059005a01341119586809b013402c91e9014e08e4cfa809c814f0164003802d2906029c52140b7845e5212053c04d23d2016402788fb2519027602c805b00ba07ac128898728be057c0268007005a5ba4811804f251a000ca64928b2f064a3c9c58228805b013493c804d063600b404e8059093a088c8f4805b03d60174128898b1382017c1a8409d809a013c9468007013a53249458059005a08e4944822323d208bc8d081eb014e67d402d805d00c2017c4ab8b7716fe2cac20b825107fe22044c2898912ea065c44a84ec814f02740268059005a08e411191e9045e468400398b9014e67d444b836f009a013c94694c925164a240f58f5700b2016cd1a8b4f21f60ffc9408843075a57ec1c7830b2c0e49ec922877b2522301c94a40a7805a016411798b906de013411c9289044647a48d081eb00b6029cd1a8b4f21f60ffc940835d07160ef2053c04d00b200b411c9289044612b48f4409d80b2057c016403d80ba017caf482f52fc500b6003802d007a645c0539424807b013401691e933ea) (q (ReplayFast.packedGroup 6 0xf9c53e41e1a216438c1039056813342b49668207235d000e0bd816106d200bcc2587b504c210fc04380f52ff24e1c3bc8523000602640f0956905e24abc8e093052216410497f9383058e05c450841e1a6f61074178845913fa4b7a010c1e10042418c0fe9136804721d4011422b805a31ec38d821b84364a8a114ca4b0f9a498c3e942278c1e5e8a112c2252a9a1fba112c2e5088a607a109c747240d028e416950d10bd007e41e88c511921e9c3dc9a231176028c8ff83812eee635c0e582c30e9206f479a945d33762d949f480bb3036007c353871910b605741d787b304261cec3bb84f281771c7c3bc903919ca280496192dd25da02ec88d4005800a3874904402783d6525419f810f290a56ec3bc871f10460df422d81eb06925cec41e838101460ce426b93ab004e2aac111cccf123e259a10cc1eb0ef21c7c10c821b958e4d0a10cc1eb0e3e1de4951409d8da60314c15893905c60b9cb108141113a079c0f481992ca5023e36980c5101e02749a7850102820a14047421788fa64920ffc5f70bea0e9c358821d27961fba0b9c3bf048600b20b4d0af21a607fa002c17302d200140b78f1f22823bfc8794213a5422e247f68beb193508363c48863219e08348c141ffad0a44d20fac83307b1078601081ff0426416a0efc6e10c75026e42c809a839b454c8d48201214d05e623d8178806f3fa401b81f52182160486440378af645ea016c037039a00b20ecc28b1fcd0736c8a803683570b8492b8a97147a66f20cec5fb232d053622696510d92052402887af1ef901461f888972a62423443384d11f5e053201bc03700a1065e0d48ea4832b115c369871d1fb506162cb8a66806f24b401b417985c223a4525882327ee1cf44018e6b107256ecc658397132e64d20bbc56b2ef50046305801082eb227403c814109f218da01bc175006e12c20bac541084905b674a969f2849059e0a489fc82bb107c364847682b721e4440803482b3220416b41538066147434e415182a250d4485415182a2249ca1e870082a324bc396414fa2a2469c10090a4829b132c3d788d2827306dc56a4113822a044a099c44f165d04b641086fe82430ba4c9540a7814e523a08fc8932941046e1118150821724ac287407b803201ea010c2110041041e369833481ff219c33a406780ce13c2078c1070835022e0458b4a81db183446b40eb8ade185a001c003218d039e7c883aa81cb1fdc2bc40db91121872067c8b926c902fe2278938817b06a449f40b78a3a1e52054c6d90569029e362861111d2225ca8285330cad02769a78285017e448204dc86111a50256413981081231d34b3640839c4206d2036d677123501864dd890c80bf226c451875e80bb42ac8ab81f52405016e4398923132501561c28a7c809f127c972404d809e0132029d0b730420ddc0fc404f8f3600d2026c9e50069012e2b18aaf2b49010637b890a804f00f400780270d4e1a8a013c00f007a010435382f106ca009c35e8b5b1bc1009e020800f0d4e29fc01e805105e20d94ab48ccf064a009c6ab951914f6012c0268a8f0b6e1c740d4864d29d1013650586ad05b654346e788212ede37a4191924080971a9c1b29569199e0c940138d571102014433c827d059a136c6e785b7151e20fc5738dd88083003c01e86a7064a39b466788230636014445d976f1bd201046ca82dd004e355c1ab8309080e54ec0c6837b1bc1009e44b80268083208c456976f064a55ccabc81a5111221ac13d9898807b003c01b846f08da23fc48f8923007a1e1453e9a7d157d00f6007803708da239448f846f11fe045c3928a7f12b2208c73683652ede55e40d2886b055a25a4c4c403791fe0144016c1171511003e0078927005a00dc212845f08c600f449686c7004a22b41b281a515ce479c435403d925a1c0201bc6a7005b1274c9d87ee804f22b4b27954501363ada012c6c72ae61c02007c00f005a1a9c0129573104612bc2558927125a1b1cbb78993004e19644d686192c9e55141f08b3b02be072c18c4025805a003c35381ab004900b60ce8927001e639c25784ab004a208c49686c72ede264c0138659135a186459d81c121bd009e92b99bd23ae2bc45149968804b12744968464801f639c24e87ee8017650463d40098e824872003c6d3318900160b9817724710006b7d800111d61f543f488e91d0a3e9c7cd8005000e409c77a83ff1eea0c54600400791d63e9c4738f9b05e25bec43087e90faa5ee418a8a56800b00047d388eb004e3862000d6fb000a544c0428083021e0094085948509aa0004b398b4d0fc21742000d75d021602940c68683094a5a641fe8003000e0dbc44b93b306be1f843f585d10bbe0024000838d0c8a002c1f083710eb2003c0168d190d4637643fc867903422b246f080330d721a6c28e84df144e37bc0208bdd1b8500b6237891d1215003e64f846f199d002e820921f255e45b40b682fb02350006004836f02161294cf38ce50246327c667803311b611bcb8f84df1986410495792fd22da499c979814d0eae14dc000400782160294b4c886b07f50016002800f0216001c08596fb093a1be40058013243e40548cc9141012a0ffc08f8ec112f225ec4b7894f17a65bcc90482f507b6295a005d6fb093a1be408581df001644bc7ff80ff03ca00b44c3825102ea18a48c0402da8be) (ReplayFast.packedGroup 6 0x116c535882b2ace00b4497879f0ebe1cb430082df0b6e28ec08c855b00e61fc4717841f00960d5401a80a133d105a60ae8031125a05bc496802d049e05a40ae892f14d620b45e2872c82e720b4066872c82df24bc3cf416994aa057424e80ac82bb0574018981b165a1c620aec02d093a093c566815d1016071c4fe845930361c3cd1086a7114e239c4448eb7152609ec89a91d902d217d42fb821d091905a64449359241e2d8c5ac86290c36189c07a90e912964834af191fb0a6e3e0a0aec49d1016071c56689fd08b2606c38786a70062229c473802d02d2222475b8eeb0bee043441e93952f1e139c7e9894b02b902ae4e680ab036905a63d389fb0b9220f20b0d50933aa551a03dc92d085201ea0aec1cd09824272097d05d0e8246d48b082012165046642f892f12c101be9ac973b08b1017602e8929125a345202ec03f01590086010821a806322cc018404f836e509a018c03111ce182c4498809096e5eb4d10942b0d92224c30584f706d20d9c0d386ab047a05d43618f0f269900de364860b0b8a0d840a497791f5608f2018c81f070e00c4a1587050e1a1c24016804f0d9204640d481a3034e1aac01b8801049a13740c28235322a057422c81e900de017424a897302d208f44d184f50c710176179836704da0f044d1805c80df410c02ec1bf070100de364804f28561c24018803700ba01bcc698e3d1d1d01be40f838728561c24386802d006204640c681a9006e13ac47386ab00ba292c40181a3034e203416c815d00de207c9c697f508b61e5c056840513be3d84505812f125224b401f8d14825f04bc051872c825f24bc4cd89610fe652e2056ca990f9224bc392406f870e057440f942b00620464355870d00ba200c0d181a7101a0b6438488e714961b240d48705006e5324275818d005a1b64353885b13f65cecbfa845b0bd61e5c03789df14f6101422580ad0d821fdc2c888f280df293c0378f69125a02b2037ca4f14163d84353845b00de04a4127812f1b72162c5de85b4825f04bc9c08559127a161c478412f910a1c543b184a282531b9c3bf872315022582037c34f125a00fc689405d870e00c402786c92856046401b81a700ba07a4bd4991502ba2d8a02ec387006250ac08c81a9322a116201bd42b0e1200c436486390e0a182c31f8889067e674402781192ff608c44f686ab0e1a00b436c8387006e3c3c2748691031608841e04037867e674482881a92ece34a44018d43212a0a5c22c938d098e017403787470e7e3d9c01b92bb24da32a47f4406f8a8e3f9479f8eed15da48847d6806f128628544b28fe10be21cec4ff91df078644fa02ec05d0e76084a08cc6c90e0a182c40f943f2ef61f5c2b791010c7e18e444492fb067e41449d19456809f50ac38687050062207c30586c9009e645491988891602594c31f8119023706ec00f404f903e013c48a4119a87e5dec3eb856f2201013e01886c928561c1440f935d0c16013ca1f977b0fae15bca288836809f50ac3868387103e46f4384870500621b249ae8639299206a40d181a7195a013c126818513721a72027c1bb28561c14384870d070e4d74c8a86c91466057402784a10e6e4b8a03fc02d03d256ec85b403182361b24018834b0d561c140a3823d070e0464d5681c1322a05740d381410c164844317862d1e1e1b3c348807f06b500c6c8a838702ba1b2408c811b0382069c4738031081204bc908411baf5a05043648119070e5deccda87310ae215bc382991502ba102442d984b0fae00b440f809913aa046c43488368237207c4ea81d72ace15147fc8458823306040db97ad2ef6644c3da91fe82034c8412040e7804600b2017c11d0fa1008e0b9802f0045026e017817280c739fc2ef915b09c100be086802d123200bcb29806303aa073c0e995930fde67349188b310a72026c9d380e713f9018e016802f2ca6043448c8063275e1cdc9e24063aca6564c3f7864b00c500be580802f005a1cac1088203239a1d048e7402f821a00bc0c08260805f2464086802d020200bc0ea9231166204648b6872f22d10466016850d07fe208c92b876b06fa2cec4fe402f805a00bc76f93c4805f246408698d72b261fbc80c97c9005d0406897872f225503ee459942a81a350bc2dc4099a4c647fa031c6d92f9231ec2d88778805f1b6463d99850ef1002e268849d09ae5a0c65687af0252002c0318117005d018e26b817b195a5a0c094800b0f5e134408689f5023668c418d81d103aa045c268802d077616dc031803d0cc611040c891d080c74abc97f92cd208204045b8400b8ef268c4005402f995a612c0168099005e07840b7803900c6012410392af25fe03ec16288bf278219fc3af406383aa279a001c3a507520cdc031800307ce246453e4003874a24643f783a5123205ec78c81f302c204a41b48cad07c20c944638002805f00bc1d283ad122e07f2017ccad20fe612c87191a702f6058408c802f235e03443da8261045e47340438523238e14c45b440d18f5e127465691a7235e612c871816f20fe03ec0bd81610232092c06891b91e52357c1908e9e845f05ec0b08129195a612c87191a71dea0da408c802f0f6a09842f080870a4e034441395ef237217940ea85612a0507f66568ef502f605840948369074a0ea40f98b83066e018c44b81fd1e32000c4638ab283fb))) (q (ReplayFast.packedGroup 6 0x1662ad807b01c90126310803f1a2100e624b802d02ba12542458031009200e4056805912521b9c2ee816b121500e62458497092a057401c845b014202b445988e7185a17fc1ae803102ba012401680630dc2064449486e712ce242c44f82dd00fe03ec38c85b7009627cc02387fb08423bec9998a250efe107c51c847929aa1e8ccf487972ab6266a03fc6e703221b84423887b2aaa031c4cd8a1700966764ca889f12b45018e01880599252188201cc03900931e1468a803f1b2100e634089290dcd000ece6802d046e0d04c0d8c7b005200e4ac98111021a000c02481d5037a58d41f0981b051e33941114049a5864134867801d041a06ec976809307464a4a014c115005100e61a0981b005a22ec02c826101ea043401c984b039e167400e403998f6018c994911b25ba4b0c99390cf007205c4162853d00924f0202cc341303631ec45d816302f6060402c80632652446c96e92c3264e00e4084853d1d59018e0ea81bd03a600260048b7c80a719641a28700805300040138a3304c21b4c0c095932f921a7a013c0531112009c1a0981b00021b2c465981b111200b44758865027a027c20f840f00c601fc4fc862503ae00a40fa88ce805300a42d0804a80c722241d288d280a7009c1a0981b111200b44758e9710ca1f2c0298e2d00c5014e01380010682606c02940639d6e0862013c88911960004013880b0e36014e09e85cc805318e40eb9114804f202c0138c7b0e3617cc2fb802d000222ec014803b13f23cdc0ff840f0b3a6084029836b1eb607e201dc3a5091900a663d871b005a08dc2f4803b2886042c25e81c914c1009e2fb888f10662b62000c23711d6009c03186a7035a00b4444868f0d1a0d3438d8c7b0b6e039c0d081a5025a08ac00090f7111e3a8c3e2926306920a8c4f986cf0c4e272a000c5b72bd2012c410837d005244540e4800101c2050a031c48900c5077e4cd8de91bb6077c6e942438bba355c6a68d4f03bf1ccc57e412daca62c042b4410b93e628041a289ea80c7009c03185f701e72224242401f91d622241a6802d003e27e2031c027104208dc1be81df303616dc096804b18f600a40319115027a3a5a031d5e9288100a6410893513f6018a013c23711d606b401688890d1e0d341a0820f004e090c0148f1904c207ccb298b01039620f4d1191ff33ca1e9c46296672c0e1d24168826f021600740ea86272c6a1b3a014c1ad0682083c013824311d622241a6868d005a22ec17789f92b762a447db883d13b623143b780050972130c12480f306ca00a49d483c084930c6c74f4243803e121c7b6401f881e1044c0d88eb003e046c243823991120744549861f027a5f6c5ac411bb0360a5409e886f1079007eb29801e804f0d040d688eb11120d3401680e7004e0084b29811a804f06b44758889069a0d04c0d80e7041e00b4bde8e2d004e367c3a3921e80ff00b403f840f0885042e02586b91ab6042a11bc2e5088a5174112880303b312343248ad883631b34a1f8399034e0c1a0b4c9df02623d841b68638808b1af40b49a21008a36546ab8ccf2d3e22041ab87f905ba0f24a8c8bf5030e00b453d8def08b645d46fc8dce82d329ac6ca8bad1aae333c6f482a12a3104a634989571176298c0d882f506de2a1c5419ab714164d2c4cd99532cba0114443802d07e6116c6fc850306b204a207cc44f05161364145844f1126022ca2e87e905ce099426a40c785be11a43f8408b81161ac2027c7031c55005699d8619112607ac37887290c161b2449f8067031a068c0d3804f0ffa05a41e383cd07960054bef9361027250443618721067e09a46a185753322641200ac0670ffa012c474933b0c3221f43638357113e238c4c789990f2e1e8c354874f359a1a64410856b1c561fb416c81d913be277452786030112181441d8f0909b207bcd8d80c701f2107c32c897f0e021fec1319a5b307214242ae801483b30d5ca44840708b607644e7416980ce1ff402588930d9207ac49f804f034e068c0c688e90e52186443e86c706ae10d4378889f0d02263c11b88c314da4d2c4e382390f461aa4d668699104215ac71587ed05b25224203845b08d2273c0b487008473224cbef936104e604e41bf8721139d08de3fe893f034e068c03386c911261e5cbef9361027213fca0886c30d220cfc13182692c56099c0b1818b0aea276c93d88f5128a4b4a11ac0d50292222c1f082b71ea108c637394910c41086e2ac855b0c810106392872300821882025c231046a258410d8695009608c410d98e70d2908d6118821b322a1a52118c92d046208d410d8117157508d6c8a82318462112c11a803f1a1d08d610d8a6b1b8508c652a821b037e370a10dc91f11fe2a3c08b821a845f1e4412b847d09a6057c3a582410182043cb38930e8437248c42f4213904251ca108c83b107a1ff4b3342019166207c48a848b13f907f640085a883df113c26c41e191d2292a0efd77509161c6a0e8c8cb09350736400942e837f669421d847309a21eac26a41b588b61d8422d8b79099a1eacaae4185805a26c40ef417590460fe4a35416f887a27c43ed89250de2142c35441699496175ca3540a186ba028422999e8800f3e74003415d925a012a0abc02d3096070c0e789f882331b4c0ab404b893a05740b4882b2ace02b424e815d02d222ccc77947f03de) (q (ReplayFast.packedGroup 6 0x6094bfa925728ba65a2006c91f00620114d3e800d022e2afa006c823008a003418d81eb00ca012c0e699db0bf617e423d893132861ac40178ee509a21d5442b816480cb00c416e8357125210cc3fc888111ba1b04a8c818714f629d4505936f015a53c410580650bda15642de98910a0a045cbe140658062045c3e04045801a011402580310d82546453a941314f6280c7b087f903d61fbc496891f1b9e2eb4be584eb07ee37a4aab82a10f2e365417f80bd1bb268dc13e4045806200340f587ef125a24a448f82eb0062208c21982f506de0c6c6ca804506ae0b7413e8cd9031a53c4bb783091bd100360068065025901a634381b080cb003401881171461005e99392e70392075400b400d82b200c41b7809b334e00340f5941705c2325c2cf814b00d203dc4118803282a1c7408683b7204e00c4a0b88030da606541ec8064829700c41708c97269101a601881eb05c2325c2cf871d334e505c034941501ee200c411810d02960554a4a8fc91909055641182e11132163c86a414b900607ac0a58154821b04340ea8fdb1e2d055601881eb11321fbc1ec837c829756ec0e48e2d0df5026e170809b28d60034a0a8069011e3b8a00ec01d171607244fc401d8376075400e409b806207ac1988e6d11d21c747898e2d029610fc04d414b806207ac474871d1c3100360ac836f00961b040aa815d05c264a44018823001a03dc41d97f5021e65a2006c0311006208c17081eb06620ed40a581c903762e2c006871c829700c40f5814b03aa27e438e86a503c1052e0f5814b1466495a0aec031104607ac17095bb067605d40ae81dd038a0c120aec80305c22bac1884159889e07ac23d87e282ab69f411b812d806224b448f8cce8217012c3e295e92089042623d8dae81fb00c4539405988f6224c99d87fd1046016419e942501ba038c15382ad082601e409a897f02aa051c20498f680b3224c17682e934f2016401940fb912623a43fe847b130603ec3f582e105d25decd3c823c81f700c4411860b0d9223a43f6833d284a15bc1568507006608f41a581412f4608ec49f40f79046664a036c031078a298c456849311121a1c3048451057601b49de971127aa076c25240e580621fba05ac89707c22c92059c62315b1025e0a48b3a801f116c0074063806205247b582348073224c0964031903e00c401c405980f20f7a018c031093a0164016810915950176d458cf72cfd016601881eb02b900c6c8a803080831e7c0d9882c806300c4a3f805c8063016402580970062010411b89670ff60174c76802d0c42238410d872313e6018c059890b05b6543450393ed267e213c29640b392ba0102031c041012e1c8c40d895d1215010653580970e4a1c8c02c804b0bda00c4031805d01f602cc02081588167242c01886210ff61fcc4b3899b051a17741ab8161021600b204bc0630062039403180971252372a04bc92900b2012c01889f3016a280c3fb93690dba025c6db805d0c1222c40318b9d1bca1d3443f80f71b2208dcc768a13199600b401a82011d6a02cca8c8a1f1a2a29e40c6818f091e0d5416440f780b2018c05a80971bca21fc3a6804b006227cc50187f726d202c436e805d1772345424c802d03220f2450f8ccb083e543a05ac059009601740318a2712522b2c52a802d1daa364204bc05d11260c5c3fe875b00b236dc02587f711ba18244588063006227cc5018a0b1252372c36e85ed2f964da42758a050efa08cc135874f102616ec04b85bf136a03dc4f7894d016a0bd4cb198571426364202ec06301f60174373405980b2018e596806280b303ec0b1805900bb24a43af405982c603f4112805d013a22c436980c500b2023c40088e709322bc457282e114960e6c2b3822933460b4c60283d9322e577c31587a882c703f4112808f0e46266c0b1849515e1058e39280fb0dce1b444ab80310c42242c2f78159959600b204ec89708a6027207ec57301f600c447381590c421c8c37386dd02c6266c07e890b138600c4310855f11c2259c3fa874d05b6206c99f8a0727de28e437387850bba4d1cc93851114ba45c401640fd8e46257424c878502c6266c43d88b10da600c4473872502e2107c0b38201112e03f4ce681e282e3126401680310c4206444b382dd02c6266c3fa86090abe255c0b589a702e2277c4ee89e122ea24dc3bf86a10552214c30380fd0bba09dc30940fd8c1222c4473891301960d8c0ce80fc82e300c4310819129e223dc2ee416b8322504c9b786a110a654ea0acc92902b1058e30486d31126521c9a79121062e052470f415981f600c43af8ddd19962b2c01683c914aa36420a1c5eb318104b63d18a0529925ed207dd9150c8603ea01cd9150071042e40f991531b21b9a01cc0392ee50426c0d871300c503ee4598039271903964948ddc81c327f422c92c8815b597410394f0813f06345b54093805a0084b9b85e880ff126c22c846105223d4203dc07f0dea01ec10186ee80ff434403f809303e21a2a049c5850afa3fda03fc1f703da35ca03dd217201a15f490c406380721a9a02cc5f909f50126a6484b30bf21682023c5fb0da61ea201cc03108b6122c24b849502ba00b401c981b038e1b6438c85b7009627cc023981b0db2071c01887251b1636240ac883f159a27f2023c04b009206440238a2b18a601642ee87e51215) (ReplayFast.packedGroup 6 0x97c03a902509fa16aa029c25d00a50146062844f00a20202029c13b03d1014602980470d72014403787d902a901be22980c5101e29940378145027e04cc5a4838d051232bc03a406f901e031422983ed1d1e097412f80750e6a409491b405180a6114c028405380a602740254053808e15cc2ca8154808f114c490403f91b2069436e8092805706ec0a54005925a0012011c6e7124e02ca008d067033a1882004c6d301864752003c3eb07d222b4466862300120c941f586230f6e1eb43d388cd07d222b4444800701b6008c00883c50b661ea43c082a501e9008e001832b0e71004646688890a5e19dc00880f2800f0c941f586230f6e1eb43d388cd07c222b4444813d0d9208244658b83000e008c0709775183e17dca378af713fa01bc49a93d480470c944448ca70006039c41084471631001e1928889027a2e0c466820907d6188c3db83e90b66001c12380df0005001e1f487b70b660c94444813d1706232c466820907d6188c011863d03860904beb80dd000e1e0a011c325027a231c1cf88891706232c46682090d921eb445689350c622bdc011990101e9008e45683e907d6233431180090f6e001c19287ad1112036c09e86c90412231c5c1863d06d2598c270893500562bdc01185b3068e1e0c2fb80f4804700b4bba80830045002644488010da61d4c02380c32c0609547624007838a24b40e2800582c2247c01f80d88007001436980e50012001c67188ad00060014192895532d2043c4568889027a6894104879c806300c402941cf8062077a0e5c0310b0500560188014838f00c41c9400b8062002a0c2c031030905be018816e802300c400840a9806202a20e2c03108c906f601887e6837700c42aa41b38062173a012c0310049016e018805a836300c42a641ab80620eea02ac03100a90696018827c827300c409c41a180620c3a0cec031085d035601880d4832b00c4487418f806210c20c3c0310e4d060601886e882ff00c4488417b80622afa0bac0310f8105c601886d482cf00c466c416580622aa20b1c031206d05860188a7e82bb00c453e4159806229020abc031146105560188662829f00c46be413d806204f20a5c03113a104be018891a825b00c44e741278062518a08dc0310e3d04560188998822700c44c9410d8062393a07fc0311c8903de0188e5481eb00c438b40f380621c6a070c0310e3903660188d94818300c46ec40bd80621ca205dc0310e0102ce01886f0815f00c436340ab80621aa2052c0310d45024e018869880ff00c432c4077806218ea01dc0310c3100860188d56803f00c4667401d911222b446740138cf6169c12340098006582401880e5115a001c00181eb000a0c940048085063a2e4c00088890da604f431483e50c4e012c40483f706ce0da4aef801313fa116400e8b8309861ef412140138182004a00ec9fd08b24594b769106802722244018745172a0d6a004c0f301c9001e00180b301c9000e0188005000e06f401680e5002607540e781d3003a039c00f859f0012673435c88bb107a0e04d11814f0f2e1edc3d39929000607ccc6b90fd15c603d4672982d13fa03844c88d9b1c75000e018802d01ca3dbc09784bb00061db448f8470801300c40728013000e00140ea81cf037a074c00e80e7003e167c5808b9b0011007e0188325082a126c456949b104606ac10891ff31321adc03b885d015e03647754007800a1b24018801319c6007400280e5064a04f44448ca70c4e18a401383f7003e046c0e88867073a0ebc92b8a9306d2241c03f8006803f338c01683250042039c052883d118a2c6200ec0050da6004c00280e5064a00740e7817b107a22243d28298803b004c072832519c62224343834c80270394009868701ca004c0028325003a00c445588d3119e03fc09e88c6803b2224072401380620074009802d000a039419288890da604f45198209004238b4073401d81ca0c9444488ad1d6d004e0728325002622241a64013aca6039419285511522024c00281570b3600b435c801d216e00c4b2986c90472009ca87949b13f9001601880e5064a02f401680ab0e720a542a88a9101761de4049803b1e6e001446695c333225234013849b0746668a002c02d17161cfc00987390126608484480050062024c45d8e9f0636007c24d403b822600ea05dc0e5021a02ae05e80e5015602ec9f08a1b2ca6406205dc03101ca02ac05e91ff2896167c34380ba815700c405e80e5064a1de40558a1b2d0620f409380bb949a1cec39b93228157039445680f7006202f43bc80e501560fac0f993e11e3229348ff81fd0b3102ae07288ad01560004d1240ab81ca22b405e99cd064a04b441184610156222401880e52ede673445d8eeb11a6021c08a811103965cec41d861500fe200405d40ab904629dc05580e6825b00c4456849b0a6a29dc3d388d0821b1a1c39c40f781e2216a05ec0e5017a200407b85fb03b103de14a825503b102f607280bd052a02ce1298255016502f60728889017a1edc346854b2f6618da05ec0312c1203942fe8255021e1ce4343820f0b321ce43438889064a48f496184c5017a5d9c294860d11522fd43d3881d05821dd205ec03113f64c741eb891f13e1026e3059a03063e15bccc894512eee66e48ff406580620904122817f0e2e5e34bac93ff063d011641182e1089e)))) (q (q (ReplayFast.packedGroup 6 0xa405d801301561e9c0724013804a02bc16f8013005a56dc03b8009016616dc0259491144e1084a1b807f0fe60a340894029802600b4adb8077001202cc99d85b70096524451284790db6180428c84930156229432980e480274cec0728025015e07ac00480a100fe0b7499d802b0152029422f835d029202cc3e18b5b04e601dc30081911d0601cc9a089a700961efc18086d301626202004c60900124cec07286870196018a004c009002600a4016857701c900a600980a5007600240278077004a02bcb3089df13c23d8449b80271daa012a013c6d332a23cbc22b811309d64d1c03f40138012013c03b80130d0a00fc01680270052115c025403f9172057c12b871108fa11548a59a6f0d62146c09b4029804a02bc03f82dd025a00ec1ab8009009e01dc013953b0096277cca8996d1ec267f408940138076045c05e887d0012013c03b8609004a02bc009802d0322009c025995132da115c08981b10f2e01fc00b87f532961d92013c025015e064401d83571daa031c51580bb18a611ec00b80f91b5d005e01d80af00fe04b4a7840138e22033a004c009014a4cec0498609004a02bc01380170096004c016803f0052224c03385650ea201dc7e48f0d171900a600480a52676009401486890d0a024c0138017009600fc03f88010076045c05e80af0226014c08e8057015622443a9945680af1e6477e40538012029401486890d0a024c01380170096004c012933b007e01fc09681b102261fd402e803b015e015c029405d804a02bc16e802d267600ec05880c32b760c0403a8b45134e02ec9b7995c80af1b4c1ab88b90f2e599c79e80b91356497c22d813101c2058c33081a7078e1bca029c6d30d124cec01d8117017a009405791d50ea6224405587991e7a4bbc930845b0cc2023201fc6d3011e113c0628133017e4c3c1cd80528027024c013801700960024052933b04ae11f4009808f089e03149878fe68027024c01f8027002e012cbd780770abe200401486890012029499d803b1172009405788e300fe00c416e8013103a2244cec8753022620d43fa87970205004e00480a501265ebc03b855f007e017401280af00fe0b7445c933b006211f412b815f100200ec08b80bd0c12238c05580130aca015a02ec025015e01fc16e88b9267600c401d8117017a238c08280ab00b2015e08987f5310e649a01fc813103602ac08280ba804f1b743758077277200b200bc0930bda15cc01486850d120024052933b022e00940138813103602ac05d98c3020a647423d82b10cbe24d40969639066e3f343f48a910216005a013c009014a4cec0498025015e238c01f807f01f2044c08480bb05be009cce19a8b005a032449b93b902be095c23e8077013e090201fc0930ab200a401280af0012029499d803b06ae22e417a82dd084e1fec01f90c3019200c4cb196e713be0634b2e80ad08b600b412b824480631d34018403f8ff6009405782dd05ea15644718a0719ee4cfcd4580318e9e044c35780aa805300940578009014a4cec01d835701261824471802900ee04bc2af86dd0a0a00c40258155007e01fc09682dd0ff60f4c01680cf00ae59fc7588a0680af204c40d80ab034202ea01fd33b004a02bc47180f90226042405d82df10360172018c0290012029499d80250da600c420f812d127203141f18141038e3a3a018c6d3012600a403b86dd0abe18240978009014a00c403f844f0e6a01449768939036603840cc80d88063047c08988010da60094057933b00760d5c08b80bd006213ac31c8131028e2d0c05c80ab0f2e20744488753106900c616e835710ee4d1c02b83c7147204c40b5941927ba00b2014c009014a4cec01d8025015e1b240148107287e0fbc089818d00fe04b4594816929e100a69dc802d0d920024052933b0076024c45c8025015e012c01380bb104603ec0bc847b022601fc0968121069600a440980ab162257e432f851f2cc63a4a014c2dd0e9a1bac47199c332c6277c05640278dd60094057933b00760d5c47182df1036033406d99c3025a03e408940098126182401280af093a009c3438029017600c4a82803b02e20d5c00480692772012c06d802c801300a405d8025015e182401386870062541401d972913be282c57981471112530c049881b093a01dc097803f0abe14149de85430b7659fc44887a700ea17ac004804a8063024c01480bb1036009c343849d0c12009405786d30d92012c0318077025e00fc2ad85ed0076141440397288053009c3438025015e01b401680290d721b4c364804b00ee156c7178063007500a6531806d0d0e222430488b9298620a49de8953025e23a421b4027893a0392012c02515ce037a012c1bf014a23ac0598025046e037c4568889035a000401388cb176e03cc09e83130062100c1948155023200a2012c1bf014a0d941fe858d0d92182cc8881a916b61b6450781af0d6a01fc0bb9573004a00ec01685570126206c0bf956b136626dc4d48cf7085a1704089935502dd037e0df80e481b711a4ceb99c0810711bc04140d98282089a04ec19f311a61644d04083836a11b43e7408192461e7a037c5ed1419014622786b9018a01444468133059602fc029c0c5089e050474781e70256049445a83c10f5e5812028c0c5089e1ae405f805100a601bc0f4812303c901be40780c5089e) (q (ReplayFast.packedGroup 6 0x2014422914b2892146c14096b92fea10247658f5c802300440114043802e00440048711124e1b9a00bc00f002e00a2008c00f0c8600a401c800f001200440078009124e1884004800f007e190c01489270dca228ca488601144e289423c86510a0a03944fd877f008608dcc72815107ba259a021c5dd104207143928a2900d628fcbb781ce807f03940048927007e116c55087ad0086025a01fc00f007e02d4014403f801e02d43108009080224dc11880398b6e012a001c0e1000500de4938008801f0024493800e804b005c02980e4802f009c072400f91d2005c305800f009e009444b844d014e594401b81f30f6100de023965102921134a98839109b2219c01b93e9148a20f2007c017022e005c007803f0b6e00e201fc017001e072c01cc0fd008e0532012c00f002e045c07e401781ca003c2ee88e90c16331a007c01701ca005c0128725001e002401386e711461b944eb81610e4a1a4c004837b14c604a41f9877f08ce1d9a013c2ff000e3eba012c1a906f5005e08b8017005a003cc918039004e11ec00486ed124605ec0ae899d32a6275c17b8024804f648c004802d0dda009c01f817b02ba275c450805f0dae061a01fc027328600e4c918009005a1bb401f883d0f2e00240bd815d1e7a275c012c05b1142009201fc009005a1bb40bd815d007e275c02588a1100217e42fd87ff030d00fe01d8174804f650cc91802d001200fc013804b02ea09fc0bd403f904600e4c91800b107a20ec3cb87fd00b63cf40bd400bb28623a42fa85f712621ac403a8a1932724ad4773800a8073648c004802d006311b40bd40279046059c0e699db1c5a17ec0c14017801e00240cf8257022e50d400b845b09ae62340138039134200c4d01804a806300c4004803b82f63a2c0ae403984ae1c2c0c489510d6100c6004871508d623ba013c19f04ae623426b943500120d64c2c8101013a012c06481750012205c2ac90c3141233dc9ec817b02b26584a00805b004b4d540c3401784ae067c004801709020d64c2c84d70096040406480dd26a2017c4d0821f0ab201ba00bd43504ae067c004847d311a017ccda86d90e160184541934b2cba05ea00ac9230011003e007801502ae65940724015878a003e1b7800f11d2002401686ed002a045c4b38803032e006439291bb02c2208c92b8e6d05c2292c54b99bd2ede154c1ec8a6f0f9a5ac4577401580121bb4491815701ca08941f780130f921cb41ab847515622a1c0c68a0b02ee028a009c80305c229bc022400f8012228c45089031202004c007802d0012248c47488df02ae03940ac8187044a0fbc46a93550dae1f24025872d00b605d40b982df3385004e00488a11146067c009815701ca05640c3844f045d004e00488a1001f045c4b3877f10062e52004c015002600ec0048025015e005c05e8117115a2224052802910422b34bb7807f0226003c03e4017801202cc00a8077004a02bc009803b06ae238c43e80170156009c15f8092804f004c01d887d001202cc44f801500ee180401280af11c60d5c00b80ab0e9e28dc51c8027064e012a00bc013007621f400480b3113e005403b8601004a02bc1ab88e3002e63fc32387a30a0a044c3a68a5f143a568a00bc8b7002600ec43e80090166227c00a80770c020094057835711c6045415880bb05be1f1c016803f0072201403f812d00621abc0d88a370112044c51c89a7138a27743fa843906a6555cd29898d0706005c29d8343032500e600480b3113e00940578013007621f400a807706ae0ac405d82df116e180447180930072157c40d811307362ae4048805713ba01fc02597290266029201fc0090166227c01280af002600ec43e801500ee0d5c15880bb0f8e00b4157807907be009405782b101760b7c15788b7002600ec43e80090166227c00a80770c020d5c4718033007e024c2af881b0072044c048805700fe012c36980ed018a012202bc8e30e9a1fcc52c403f8066004c01d887d001202cc44f801500ee180401280af06ae238c0a980d31bf6147402587970f461b3c08984eb0e9a1fccc3594b8802b004c01d8025015e1b2401f809302ee1acc0c681a3034e00b402e8057002a02f46fd82b1055e054c3cb90d70f4602ec11e804b01d6044c23487e509d61fcc4ec89de80bb017400ac01500af1b2401f80930d6600b44108013007600940578117115a2224bb78acd014a044c03f845f00f90056364803f01261acc0168177031a20843058009004a02f42db80e50096005408987f300ae113c51797f50f765d3416981b903dd015e0898025015e004c01d835700ad017601f80930d921acc0bb81a7034638ac41080130076002401280af116e02546fd80b70b921e5c3d1840902263c6c22d8f3d2e7601fa02bc12d03625e4c00b403f801216bc02980bd007e02ac02b88b70c161b24072811b04ae11f4d39819f09ae026c26a85710f2647fc2e983a92fc201c202bc8b70d920d2c8e9948c80a71b245ad83c5023603c201fc5af0012072c45d803f022600240598799359a012a01fc013007600240598025015e019c025803f00fe03e4072403f8ab2142c409874f0d920d5c47182dd084e1fecb738a53128e063467b93d9336a5de45de86d90fbe1e5c0a185ba8027004c1ae933b001203945ad802981ea000a009d33b00262a840724013a676) (ReplayFast.packedGroup 5 0x5cec00085b70d9204f400880f3286a08fc2f180d5000d00469fd83a90a41003e26c84d51042045cbbb818b0d22003c41e883b2c320e8c9fd400faeee1364004c5f70d61001e48f812c8003005400780090102001c0168001001200440258017080224dc76a8022802f001c0168001001206d40184011802e001c016800100122004008845b0106135426881cd115e291a008c00f000e00040088185005a0074011c1bf02f500760048401126e16dc0c883fd0012248c0ba8041102e157c02886a1009a212c4f14017801e001c0c2802d0002002420f844f002e100449b801d1daa288c0258c531246055c2db8a8b05ba20b42af8b851096081200ec1ab0001005e003800908b600f2008d33b0001001e0008257042e000423e994304ae4acc00887530096003c00394350012236400a993d0046248c4168035007621c2008c007003a000412b847d09ae50d4004800f11b2004400a993d09aa107c01180170116021c09a852511261ff441d87dd00520cfcba788b902be141c33d80d703360192014cce301ea22e40af8af680470074000825708fa64f426b92b3002a001c007816d00b2626401187d710025a8488180e301ba0ea403c86b12eee00a41108ce3025e03d2014c0e30f8a46cc09780330332053a011ca4732e650ba00ec00104ae11f426a841f327a00540088009001e001c46c943526aa005c00dc5a304b1005e0bd80fd001226ec00b87150e5a15fc29f855f0fea085200bc00908d646ec534884913be05d40ab805b0fea2ee200ac117000100460008117001e0592003c001001e001c00481170101001e0008257000e1c444a881890022116c3ae401180121b7c2db804b080224dc5b5818d1441001e00480010b6e012c00a800720ce045c3af4007802a001cd178000800f003c004878b000216dc025825708b606d44828117327a03f40c0815708461f248dd87fb05ba289c0ae82cf0a32061a000c00101c9000e013802880030004001867d0039000e000867d115a001cd124001807e003c0048011005a061400180370c42177400b80e5000216dc4f99329027a222401386e703f6232c392400181ca00dc0078011000600b42db804b0d0e188400486e70002119c8334017801e004407980170d0e039200bc011001e00dc0018821007e005c04285f728de259c072976f04ee0a5c9358d6d0e764774938811103aa0bf200bc011001e03cc00b80e5064a10da00bc011001e03cc001801701ca22ac57b85150439005e008800f01e63ebc0724011807e003c004801700860044493856d08a2057c45c801b1042002431085dd0e4a242c3bf86df114246ec20f89fd28de))) (q (ReplayFast.packedGroup 4 0x1c000891f022e05d4494800b286a01540bd80452fba12040ab844d09ae056c07e83c70026582407f401386ae0b743fc86bd17462eac53d810d22ea00469aa80f6801f002c003811700021b644948175032a1b8c37581bd02b200b402a86111292067c240890930be47fa005c257001300b4003811700020024006800f01f900260df811700aa0002003c00704ae00b40df825f04ba208408b80011252247c02a817b0012116c01782bd1432055c04c83c901fe23a400580d1107a440c9cc8f328013045c0df800100aa24a40048035001f11340be4009822e001c12b802d037e05ec0008055123e24a42db804b0fee1b042148bcb06ae0b74a278157002603fa003c0010b6e012c3fb86c1022e001c20f844d089e056c4798a7526de003c26b80110012004408b84d7107a0b5410980070876000400d80548023001c21d8821022e00042fa883d107615245628011005a03a402a40118bea5ddc00884d7000e1ea40e481dd107a153c1c0843b0b6e012c4108117000201ec1d4833900a90046003844d022e113c00085b700961fdc20f86c102b623cc53a936f001f116c0d580fd2cba055a003c0011042045c26c800f000e17d4517935907b606fc026891d0259001e26c8009001e136426a87a919c64d6408b882110761ff441e82d50f76) (q (ReplayFast.packedGroup 3 0x4d4c09c84e30bee002c4448a9301dd003600380030b6e4d4c09c8821107a20ec66f876906e6183407287b901dd002636080388007001c00580030016002400380011042009c0c7891f034a0304566976f003e049c43f85b7009620fc0158433045a0082005c00701c900264968000800f003c0058007022e000446e8929123e05d400681bf00aa05ec411804502ae1fe421580092fba120422684d702b603f41e38357002603fc383819f02b20d6402586c10ab223cc5d58a7b021a2094008400d837e00540168001123e24a4007800b000e045c02a817b008a00340ab803508560f2422680ff242a1cfc36492ec802b) (ReplayFast.packedGroup 2 0xe000401280028003000c36480090002001c001817703520012004c00326a6001c00080090016003471580e50c16067c01681a7035223a41fa8889069a18fc0db81c102920064c34979916c500360bb80028017000c0bb80030346069c006800b0ed232c4019400b8006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40270 : (runProg 6 (evenMask 217) (s40270,get4 s40270 0) p40270).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H4_R1_H2_R1_H4_R1.H3 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z159 := (m.upC 3 1 [2, 1] (by decide))
  have Z160 := (m.upC 3 1 [2, 7] (by decide))
  have Z161 := (m.upC 3 1 [2, 11] (by decide))
  have Z162 := (m.upC 3 1 [2, 19] (by decide))
  have Z163 := (m.upC 3 1 [2, 35] (by decide))
  have Z164 := (m.upC 3 1 [1, 7] (by decide))
  have Z165 := (m.upC 3 1 [1, 11] (by decide))
  have Z166 := (m.upC 3 1 [1, 19] (by decide))
  have Z167 := (m.upC 3 1 [1, 35] (by decide))
  have Z168 := (m.upC 3 1 [7, 11] (by decide))
  have Z169 := (m.upC 3 1 [7, 19] (by decide))
  have Z170 := (m.upC 3 1 [7, 35] (by decide))
  have Z171 := (m.upC 3 1 [11, 19] (by decide))
  have Z172 := (m.upC 3 1 [11, 35] (by decide))
  have Z173 := (m.upC 3 1 [19, 35] (by decide))
  have Z174 := (m.lowC 3 1 [2, 1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.sepC 4 (by decide))
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z244 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z309 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z311 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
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
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z371 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z378 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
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
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z735 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z741 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z750 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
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
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1138 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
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
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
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
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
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
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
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
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2442 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2457 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2460 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2470 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2473 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2580 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2604 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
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
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3217 := (m.upC 62 0 [63, 58, 46] (by decide))
  have Z3218 := (m.upC 62 0 [63, 58, 30] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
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
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3922 := (m.poolC true [31] [1, 2] 0 1 (by decide))
  have Z3923 := (m.poolC true [31] [1, 2] 1 0 (by decide))
  have Z3927 := (m.poolC true [37] [1, 2] 1 0 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z3963 := (m.poolC true [59] [1, 2] 1 0 (by decide))
  have Z3966 := (m.poolC true [61] [1, 2] 0 1 (by decide))
  have Z3967 := (m.poolC true [61] [1, 2] 1 0 (by decide))
  have Z4051 := (m.poolC true [14, 21] [2] 0 0 (by decide))
  have Z4055 := (m.poolC true [14, 22] [2] 0 0 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4059 := (m.poolC true [14, 25] [2] 0 0 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4067 := (m.poolC true [14, 28] [2] 0 0 (by decide))
  have Z4069 := (m.poolC true [14, 31] [1] 0 0 (by decide))
  have Z4070 := (m.poolC true [14, 31] [1] 1 0 (by decide))
  have Z4071 := (m.poolC true [14, 31] [2] 0 0 (by decide))
  have Z4072 := (m.poolC true [14, 31] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4086 := (m.poolC true [14, 42] [1] 1 0 (by decide))
  have Z4087 := (m.poolC true [14, 42] [2] 0 0 (by decide))
  have Z4091 := (m.poolC true [14, 44] [2] 0 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4103 := (m.poolC true [14, 50] [2] 0 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4110 := (m.poolC true [14, 59] [1] 1 0 (by decide))
  have Z4111 := (m.poolC true [14, 59] [2] 0 0 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4115 := (m.poolC true [14, 61] [2] 0 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4119 := (m.poolC true [14, 62] [2] 0 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4127 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4135 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4139 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4140 := (m.poolC true [21, 31] [2] 0 1 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4156 := (m.poolC true [21, 42] [2] 0 1 (by decide))
  have Z4159 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4192 := (m.poolC true [22, 25] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4202 := (m.poolC true [22, 31] [1] 1 0 (by decide))
  have Z4203 := (m.poolC true [22, 31] [2] 0 0 (by decide))
  have Z4204 := (m.poolC true [22, 31] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4219 := (m.poolC true [22, 42] [2] 0 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4223 := (m.poolC true [22, 44] [2] 0 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4235 := (m.poolC true [22, 50] [2] 0 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4247 := (m.poolC true [22, 61] [2] 0 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4251 := (m.poolC true [22, 62] [2] 0 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4261 := (m.poolC true [25, 31] [1] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [1] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [2] 0 1 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4280 := (m.poolC true [25, 42] [2] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [2] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4369 := (m.poolC true [28, 31] [1] 0 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [2] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4387 := (m.poolC true [28, 42] [2] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [2] 0 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 61] [2] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4421 := (m.poolC true [31, 37] [1] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 37] [1] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 37] [2] 0 1 (by decide))
  have Z4425 := (m.poolC true [31, 38] [1] 0 0 (by decide))
  have Z4426 := (m.poolC true [31, 38] [1] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 38] [2] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 38] [2] 0 1 (by decide))
  have Z4433 := (m.poolC true [31, 42] [1] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [1] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [2] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [2] 0 1 (by decide))
  have Z4437 := (m.poolC true [31, 44] [1] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [1] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [2] 0 1 (by decide))
  have Z4445 := (m.poolC true [31, 49] [1] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [2] 0 1 (by decide))
  have Z4449 := (m.poolC true [31, 50] [1] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [1] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [2] 0 1 (by decide))
  have Z4457 := (m.poolC true [31, 59] [1] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 59] [1] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 59] [2] 0 1 (by decide))
  have Z4461 := (m.poolC true [31, 61] [1] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 61] [2] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4465 := (m.poolC true [31, 62] [1] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 61] [2] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 61] [2] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [2] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [14, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [14, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [14, 31, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [21, 38, 50] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 38, 49] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 38, 49] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5972 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5980 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5996 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6012 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6020 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6044 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6052 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6068 := (m.poolC false [6, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6085 := (m.poolC false [6, 45] [48] 0 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6092 := (m.poolC false [6, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 29] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 29] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6552 := (m.poolC false [29, 43] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6560 := (m.poolC false [29, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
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
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [6, 30, 34] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  intro h48 h64 h78 h88 h91 h106 h112 h120
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u27 := (R u91 Z1341 91)
  have u42 := (R u106 Z2136 106)
  have u53 := Z2719
  have u117 := Z2720
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s40270 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R u120 (R u117 Z2782 117) 120),Z6764,(R u1 Z4 1)⟩,⟨Z716,Z3674,Z7437,Z716⟩,⟨Z1469,Z4673,Z1469,Z1469⟩,⟨(R u57 Z2095 57),Z5686,(R u57 Z2095 57),(R u57 Z2095 57)⟩⟩,⟨⟨(R u68 Z167 68),(R u57 Z2953 57),(R Z6934 u88 88),(R u68 Z167 68)⟩,⟨Z891,Z3881,Z7594,Z891⟩,⟨Z1587,Z5021,Z1587,Z1587⟩,⟨(R u48 Z2248 48),Z6014,(R u48 Z2248 48),(R u48 Z2248 48)⟩⟩,⟨⟨(R u4 Z346 4),(R u64 Z3216 64),Z7124,(R u4 Z346 4)⟩,⟨Z1101,Z4202,Z7791,Z1101⟩,⟨(R u106 Z1755 106),Z5224,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨Z2421,(R Z6304 u88 88),Z2421,Z2421⟩⟩,⟨⟨(R u68 Z583 68),Z3465,Z7284,(R u68 Z583 68)⟩,⟨Z1311,Z4436,Z1311,Z1311⟩,⟨Z1942,Z5416,Z1942,Z1942⟩,⟨Z2623,Z6506,Z2623,Z2623⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u120 (R u117 Z2835 117) 120),Z6803,(R u65 Z25 65)⟩,⟨Z735,Z3733,Z7461,Z735⟩,⟨Z1501,Z4706,Z1501,Z1501⟩,⟨(R u106 Z2167 106),Z5746,(R u106 Z2167 106),(R u106 Z2167 106)⟩⟩,⟨⟨(R u65 Z207 65),(R u57 Z3010 57),(R Z6974 u88 88),(R u65 Z207 65)⟩,⟨(R Z942 u27 27),Z4058,(R Z7646 u88 88),(R Z942 u27 27)⟩,⟨Z1608,Z5071,Z1608,Z1608⟩,⟨Z2321,Z6070,Z2321,Z2321⟩⟩,⟨⟨(R u65 Z415 65),(R u64 Z3268 64),(R Z7176 u88 88),(R u65 Z415 65)⟩,⟨Z1137,Z4251,Z7833,Z1137⟩,⟨Z1808,Z5267,Z1808,Z1808⟩,⟨(R u48 Z2455 48),Z6342,(R u48 Z2455 48),(R u48 Z2455 48)⟩⟩,⟨⟨(R u78 Z631 78),Z3503,Z7329,(R u78 Z631 78)⟩,⟨(R u91 Z1370 91),Z4461,(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨Z1970,Z5556,Z1970,Z1970⟩,⟨(R Z2692 u56 56),Z6574,(R Z2692 u56 56),(R Z2692 u56 56)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R u57 Z2914 57),Z6853,(R u68 (R u65 Z63 65) 68)⟩,⟨Z752,Z3783,Z7491,Z752⟩,⟨(R u78 Z1532 78),Z4919,(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨(R u106 Z2188 106),Z5831,(R u106 Z2188 106),(R u106 Z2188 106)⟩⟩,⟨⟨(R u78 Z268 78),Z3072,Z7010,(R u78 Z268 78)⟩,⟨(R u4 Z984 4),Z4110,(R Z7679 u88 88),(R u4 Z984 4)⟩,⟨(R u64 Z1624 64),Z5115,(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨(R u48 Z2362 48),Z6146,(R u48 Z2362 48),(R u48 Z2362 48)⟩⟩,⟨⟨(R u106 (R u78 Z473 78) 106),Z3353,Z7199,(R u106 (R u78 Z473 78) 106)⟩,⟨Z1181,Z4308,Z1181,Z1181⟩,⟨(R u4 Z1838 4),Z5334,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u64 (R u48 Z2471 48) 64),(R Z6404 u88 88),(R u64 (R u48 Z2471 48) 64),(R u64 (R u48 Z2471 48) 64)⟩⟩,⟨⟨(R u78 Z684 78),Z3548,Z7367,(R u78 Z684 78)⟩,⟨(R u91 Z1391 91),Z4510,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2003,Z5596,Z2003,Z2003⟩,⟨(R u53 Z2725 53),Z6644,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),(R u121 Z2935 121),Z6907,(R u4 Z147 4)⟩,⟨(R Z809 u112 112),Z3835,Z7529,(R Z809 u112 112)⟩,⟨Z1557,Z4979,Z1557,Z1557⟩,⟨Z2222,Z5966,Z2222,Z2222⟩⟩,⟨⟨Z317,(R u57 (R u53 Z3122 53) 57),Z7064,Z317⟩,⟨(R u117 Z1053 117),Z4140,Z7751,(R u117 Z1053 117)⟩,⟨(R u65 Z1692 65),Z5171,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u48 Z2405 48),Z6234,(R u48 Z2405 48),(R u48 Z2405 48)⟩⟩,⟨⟨Z541,Z3413,Z7252,Z541⟩,⟨(R u121 Z1270 121),Z4415,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u117 Z1900 117),Z5367,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z2580,(R Z6456 u88 88),Z2580,Z2580⟩⟩,⟨⟨(R u78 Z700 78),Z3595,Z7408,(R u78 Z700 78)⟩,⟨(R u91 Z1424 91),Z4614,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2025,Z5631,Z2025,Z2025⟩,⟨(R u117 Z2745 117),Z6716,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R u117 Z2786 117),Z6779,(R u1 Z11 1)⟩,⟨Z720,Z3683,Z7441,Z720⟩,⟨Z1473,Z4684,Z1473,Z1473⟩,⟨(R u121 (R u106 Z2112 106) 121),Z5705,(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩⟩,⟨⟨(R u68 Z171 68),(R u121 (R u106 Z2975 106) 121),Z6938,(R u68 Z171 68)⟩,⟨Z901,Z3885,Z7602,Z901⟩,⟨(R u91 Z1591 91),Z5034,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u106 Z2272 106),Z6030,(R u106 Z2272 106),(R u106 Z2272 106)⟩⟩,⟨⟨(R u4 Z353 4),(R u64 Z3220 64),Z7141,(R u4 Z353 4)⟩,⟨Z1119,Z4218,Z7805,Z1119⟩,⟨Z1773,Z5232,Z1773,Z1773⟩,⟨Z2441,Z6314,Z2441,Z2441⟩⟩,⟨⟨(R u68 Z590 68),Z3471,(R Z7295 u88 88),(R u68 Z590 68)⟩,⟨Z1325,Z4440,Z1325,Z1325⟩,⟨Z1949,Z5512,Z1949,Z1949⟩,⟨Z2639,Z6524,Z2639,Z2639⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u117 Z2845 117),(R Z6824 u88 88),(R u65 Z29 65)⟩,⟨Z739,Z3739,Z7468,Z739⟩,⟨Z1507,Z4723,Z1507,Z1507⟩,⟨(R u106 Z2175 106),Z5794,(R u106 Z2175 106),(R u106 Z2175 106)⟩⟩,⟨⟨(R u65 Z214 65),(R u121 Z3027 121),Z6983,(R u65 Z214 65)⟩,⟨Z950,Z4069,(R Z7652 u88 88),Z950⟩,⟨Z1612,Z5076,Z1612,Z1612⟩,⟨Z2334,Z6086,Z2334,Z2334⟩⟩,⟨⟨(R u65 Z428 65),(R u64 (R u48 Z3276 48) 64),Z7180,(R u65 Z428 65)⟩,⟨Z1153,Z4262,Z7843,Z1153⟩,⟨Z1816,Z5290,Z1816,Z1816⟩,⟨(R u48 Z2459 48),Z6362,(R u48 Z2459 48),(R u48 Z2459 48)⟩⟩,⟨⟨(R u78 Z635 78),Z3528,Z7343,(R u78 Z635 78)⟩,⟨(R u91 Z1375 91),Z4465,(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨Z1974,Z5575,Z1974,Z1974⟩,⟨(R u120 Z2698 120),Z6602,(R u120 Z2698 120),(R u120 Z2698 120)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R u57 Z2920 57),Z6871,(R u4 (R u1 Z89 1) 4)⟩,⟨Z757,Z3789,(R Z7502 u88 88),Z757⟩,⟨(R u78 Z1536 78),Z4924,(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨Z2198,Z5855,Z2198,Z2198⟩⟩,⟨⟨Z281,Z3092,Z7023,Z281⟩,⟨(R u4 Z990 4),Z4115,Z7694,(R u4 Z990 4)⟩,⟨Z1635,Z5122,Z1635,Z1635⟩,⟨(R u106 (R u78 Z2381 78) 106),Z6174,(R u106 (R u78 Z2381 78) 106),(R u106 (R u78 Z2381 78) 106)⟩⟩,⟨⟨(R u106 (R u78 Z485 78) 106),Z3372,Z7223,(R u106 (R u78 Z485 78) 106)⟩,⟨Z1190,Z4312,Z1190,Z1190⟩,⟨(R u68 Z1854 68),Z5340,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u48 Z2476 48),Z6414,(R u48 Z2476 48),(R u48 Z2476 48)⟩⟩,⟨⟨(R u78 Z688 78),Z3566,Z7383,(R u78 Z688 78)⟩,⟨Z1407,Z4532,Z1407,Z1407⟩,⟨Z2008,Z5602,Z2008,Z2008⟩,⟨(R u53 Z2732 53),Z6662,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),(R u121 Z2939 121),Z6911,(R u4 Z155 4)⟩,⟨(R u65 Z843 65),Z3841,Z7549,(R u65 Z843 65)⟩,⟨Z1567,Z4985,Z1567,Z1567⟩,⟨Z2228,Z5978,Z2228,Z2228⟩⟩,⟨⟨Z327,(R u121 (R u117 Z3148 117) 121),Z7072,Z327⟩,⟨(R u117 Z1062 117),Z4159,Z7759,(R u117 Z1062 117)⟩,⟨Z1706,Z5185,Z1706,Z1706⟩,⟨(R u48 Z2409 48),Z6260,(R u48 Z2409 48),(R u48 Z2409 48)⟩⟩,⟨⟨(R u4 Z554 4),Z3420,Z7259,(R u4 Z554 4)⟩,⟨(R u121 (R u91 Z1277 91) 121),Z4420,(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R u117 Z1909 117),Z5387,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨Z2598,(R Z6466 u88 88),Z2598,Z2598⟩⟩,⟨⟨(R u78 Z704 78),Z3603,Z7420,(R u78 Z704 78)⟩,⟨(R u91 Z1429 91),Z4620,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2029,Z5642,Z2029,Z2029⟩,⟨(R u117 Z2750 117),Z6725,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u53 Z2817 53),Z6787,(R u1 Z15 1)⟩,⟨Z724,Z3689,Z7448,Z724⟩,⟨Z1485,Z4692,Z1485,Z1485⟩,⟨(R u121 Z2121 121),Z5723,(R u121 Z2121 121),(R u121 Z2121 121)⟩⟩,⟨⟨Z175,(R u121 Z2979 121),Z6942,Z175⟩,⟨Z913,Z3923,Z7624,Z913⟩,⟨Z1595,Z5049,Z1595,Z1595⟩,⟨(R Z2293 u112 112),Z6044,(R Z2293 u112 112),(R Z2293 u112 112)⟩⟩,⟨⟨(R u68 Z371 68),Z3257,Z7155,(R u68 Z371 68)⟩,⟨(R Z1124 u88 88),Z4230,Z7819,(R Z1124 u88 88)⟩,⟨Z1789,Z5239,Z1789,Z1789⟩,⟨Z2445,Z6322,Z2445,Z2445⟩⟩,⟨⟨Z615,Z3489,Z7299,Z615⟩,⟨Z1335,Z4448,Z1335,Z1335⟩,⟨Z1954,Z5518,Z1954,Z1954⟩,⟨Z2660,Z6546,Z2660,Z2660⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u120 Z2891 120),Z6833,(R u65 Z33 65)⟩,⟨Z744,Z3756,Z7474,Z744⟩,⟨Z1515,Z4728,Z1515,Z1515⟩,⟨(R u106 Z2180 106),Z5809,(R u106 Z2180 106),(R u106 Z2180 106)⟩⟩,⟨⟨Z228,(R u121 Z3037 121),Z6995,Z228⟩,⟨(R u91 Z961 91),Z4080,(R Z7660 u88 88),(R u91 Z961 91)⟩,⟨(R u64 Z1616 64),Z5085,(R u64 Z1616 64),(R u64 Z1616 64)⟩,⟨Z2344,Z6110,Z2344,Z2344⟩⟩,⟨⟨Z440,(R u64 (R Z3286 u56 56) 64),(R Z7190 u88 88),Z440⟩,⟨Z1172,Z4272,Z1172,Z1172⟩,⟨(R u4 Z1825 4),Z5305,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u48 Z2463 48),Z6370,(R u48 Z2463 48),(R u48 Z2463 48)⟩⟩,⟨⟨Z644,Z3536,Z7353,Z644⟩,⟨(R u91 Z1379 91),Z4484,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z1982,Z5584,Z1982,Z1982⟩,⟨(R u120 Z2705 120),Z6614,(R u120 Z2705 120),(R u120 Z2705 120)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R u57 Z2927 57),Z6885,(R u68 (R u65 Z115 65) 68)⟩,⟨(R Z779 u14 14),Z3803,Z7516,(R Z779 u14 14)⟩,⟨(R u78 Z1542 78),Z4939,(R u78 Z1542 78),(R u78 Z1542 78)⟩,⟨Z2210,Z5862,Z2210,Z2210⟩⟩,⟨⟨Z303,(R Z3100 u128 128),Z7037,Z303⟩,⟨(R u68 Z1010 68),Z4120,Z7708,(R u68 Z1010 68)⟩,⟨(R (R Z1654 u88 88) u128 128),Z5130,(R (R Z1654 u88 88) u128 128),(R (R Z1654 u88 88) u128 128)⟩,⟨(R u106 Z2391 106),Z6194,(R u106 Z2391 106),(R u106 Z2391 106)⟩⟩,⟨⟨Z515,Z3378,(R Z7235 u88 88),Z515⟩,⟨(R Z1207 u56 56),Z4372,(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨(R u68 Z1862 68),Z5346,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6426,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩⟩,⟨⟨(R u78 Z692 78),Z3582,Z7392,(R u78 Z692 78)⟩,⟨(R Z1416 u27 27),Z4548,(R Z1416 u27 27),(R Z1416 u27 27)⟩,⟨Z2013,Z5617,Z2013,Z2013⟩,⟨(R u117 Z2737 117),Z6676,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),(R u121 Z2943 121),(R Z6920 u88 88),(R u68 Z159 68)⟩,⟨Z859,Z3866,Z7557,Z859⟩,⟨Z1577,Z4990,Z1577,Z1577⟩,⟨Z2236,Z5990,Z2236,Z2236⟩⟩,⟨⟨Z332,(R u64 Z3174 64),Z7077,Z332⟩,⟨(R u117 Z1069 117),Z4170,Z7772,(R u117 Z1069 117)⟩,⟨(R Z1736 u42 42),Z5192,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2413,Z6278,Z2413,Z2413⟩⟩,⟨⟨(R u4 Z561 4),Z3427,Z7266,(R u4 Z561 4)⟩,⟨Z1293,Z4424,Z1293,Z1293⟩,⟨(R u117 Z1917 117),Z5395,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨Z2604,(R Z6478 u88 88),Z2604,Z2604⟩⟩,⟨⟨Z708,Z3633,(R Z7427 u88 88),Z708⟩,⟨Z1433,Z4638,Z1433,Z1433⟩,⟨(R Z2053 u56 56),Z5650,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u53 Z2758 53),Z6745,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u53 Z2821 53),Z6797,(R u65 Z21 65)⟩,⟨Z731,Z3719,Z7455,Z731⟩,⟨Z1497,Z4702,Z1497,Z1497⟩,⟨(R u121 Z2128 121),Z5731,(R u121 Z2128 121),(R u121 Z2128 121)⟩⟩,⟨⟨(R u1 Z182 1),Z2999,Z6962,(R u1 Z182 1)⟩,⟨Z917,Z3966,(R Z7634 u88 88),Z917⟩,⟨Z1599,Z5056,Z1599,Z1599⟩,⟨Z2316,(R Z6054 u88 88),Z2316,Z2316⟩⟩,⟨⟨Z387,(R Z3261 u128 128),Z7164,Z387⟩,⟨(R Z1128 u88 88),Z4246,Z7824,(R Z1128 u88 88)⟩,⟨Z1799,Z5246,Z1799,Z1799⟩,⟨(R Z2449 u112 112),Z6334,(R Z2449 u112 112),(R Z2449 u112 112)⟩⟩,⟨⟨(R u78 Z626 78),Z3496,Z7304,(R u78 Z626 78)⟩,⟨Z1339,Z4457,Z1339,Z1339⟩,⟨Z1963,Z5531,Z1963,Z1963⟩,⟨Z2668,Z6558,Z2668,Z2668⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R u120 (R Z2908 u88 88) 120),Z6843,(R u4 (R u1 Z37 1) 4)⟩,⟨Z748,Z3775,Z7480,Z748⟩,⟨Z1528,Z4732,Z1528,Z1528⟩,⟨(R u106 Z2184 106),Z5816,(R u106 Z2184 106),(R u106 Z2184 106)⟩⟩,⟨⟨(R Z254 u14 14),(R u121 (R u91 Z3041 91) 121),Z7002,(R Z254 u14 14)⟩,⟨(R u4 Z976 4),Z4092,(R Z7673 u88 88),(R u4 Z976 4)⟩,⟨Z1620,Z5104,Z1620,Z1620⟩,⟨Z2348,Z6126,Z2348,Z2348⟩⟩,⟨⟨(R (R Z466 u14 14) u42 42),Z3339,Z7194,(R (R Z466 u14 14) u42 42)⟩,⟨(R Z1177 u88 88),Z4292,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u4 Z1833 4),Z5312,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u48 Z2467 48),Z6386,(R u48 Z2467 48),(R u48 Z2467 48)⟩⟩,⟨⟨(R u78 Z680 78),Z3543,Z7359,(R u78 Z680 78)⟩,⟨(R u91 Z1387 91),Z4502,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z1995,Z5589,Z1995,Z1995⟩,⟨(R u120 Z2710 120),Z6630,(R u120 Z2710 120),(R u120 Z2710 120)⟩⟩⟩,⟨⟨⟨(R u4 Z143 4),(R u121 Z2931 121),Z6901,(R u4 Z143 4)⟩,⟨Z790,Z3809,Z7525,Z790⟩,⟨Z1548,Z4966,Z1548,Z1548⟩,⟨Z2217,Z5872,Z2217,Z2217⟩⟩,⟨⟨Z310,(R Z3104 u128 128),Z7047,Z310⟩,⟨Z1023,Z4134,Z7720,Z1023⟩,⟨(R (R Z1658 u88 88) u128 128),Z5143,(R (R Z1658 u88 88) u128 128),(R (R Z1658 u88 88) u128 128)⟩,⟨Z2401,Z6214,Z2401,Z2401⟩⟩,⟨⟨(R u91 Z529 91),Z3385,Z7244,(R u91 Z529 91)⟩,⟨(R u57 Z1253 57),Z4398,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u53 Z1874 53),Z5355,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6442,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R u78 Z696 78),Z3589,Z7401,(R u78 Z696 78)⟩,⟨Z1420,Z4600,Z1420,Z1420⟩,⟨Z2021,Z5624,Z2021,Z2021⟩,⟨(R u117 Z2741 117),Z6690,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),(R u57 Z2947 57),Z6924,(R u68 Z163 68)⟩,⟨Z885,Z3876,(R Z7575 u88 88),Z885⟩,⟨Z1583,Z5004,Z1583,Z1583⟩,⟨Z2240,Z6002,Z2240,Z2240⟩⟩,⟨⟨(R u4 Z339 4),(R Z3207 u128 128),Z7091,(R u4 Z339 4)⟩,⟨Z1088,Z4188,Z7782,Z1088⟩,⟨(R u106 Z1746 106),Z5206,(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨Z2417,Z6296,Z2417,Z2417⟩⟩,⟨⟨(R u68 Z574 68),Z3445,Z7275,(R u68 Z574 68)⟩,⟨Z1302,Z4428,Z1302,Z1302⟩,⟨Z1933,Z5407,Z1933,Z1933⟩,⟨Z2609,Z6494,Z2609,Z2609⟩⟩,⟨⟨Z712,Z3644,(R Z7431 u88 88),Z712⟩,⟨Z1439,Z4644,Z1439,Z1439⟩,⟨(R u120 Z2068 120),Z5677,(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R u53 Z2762 53),Z6756,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R u120 (R u117 Z2783 117) 120),Z6770,(R u1 Z8 1)⟩,⟨Z717,Z3675,Z7438,Z717⟩,⟨Z1470,Z4676,Z1470,Z1470⟩,⟨(R u57 Z2097 57),Z5696,(R u57 Z2097 57),(R u57 Z2097 57)⟩⟩,⟨⟨(R u68 Z168 68),(R u57 Z2955 57),Z6935,(R u68 Z168 68)⟩,⟨Z895,Z3882,Z7597,Z895⟩,⟨Z1588,Z5027,Z1588,Z1588⟩,⟨(R Z2266 u42 42),Z6018,(R Z2266 u42 42),(R Z2266 u42 42)⟩⟩,⟨⟨(R u4 Z347 4),(R u64 Z3217 64),Z7131,(R u4 Z347 4)⟩,⟨Z1107,Z4203,Z7792,Z1107⟩,⟨Z1761,Z5226,Z1761,Z1761⟩,⟨Z2438,Z6306,Z2438,Z2438⟩⟩,⟨⟨(R u68 Z586 68),Z3467,Z7287,(R u68 Z586 68)⟩,⟨Z1313,Z4437,Z1313,Z1313⟩,⟨Z1945,Z5417,Z1945,Z1945⟩,⟨Z2633,Z6514,Z2633,Z2633⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u120 (R u117 Z2836 117) 120),Z6815,(R u65 Z26 65)⟩,⟨Z736,Z3735,Z7462,Z736⟩,⟨Z1502,Z4707,Z1502,Z1502⟩,⟨(R u106 Z2169 106),Z5750,(R u106 Z2169 106),(R u106 Z2169 106)⟩⟩,⟨⟨(R u65 Z208 65),(R u57 Z3011 57),(R Z6976 u88 88),(R u65 Z208 65)⟩,⟨Z944,Z4059,(R Z7647 u88 88),Z944⟩,⟨Z1609,Z5072,Z1609,Z1609⟩,⟨Z2322,Z6074,Z2322,Z2322⟩⟩,⟨⟨(R u65 Z418 65),(R u64 (R u48 Z3270 48) 64),Z7177,(R u65 Z418 65)⟩,⟨Z1138,Z4252,Z7834,Z1138⟩,⟨Z1813,Z5282,Z1813,Z1813⟩,⟨(R u48 Z2456 48),Z6350,(R u48 Z2456 48),(R u48 Z2456 48)⟩⟩,⟨⟨(R u78 Z632 78),Z3505,(R Z7333 u88 88),(R u78 Z632 78)⟩,⟨(R u91 Z1372 91),Z4462,(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨Z1971,Z5557,Z1971,Z1971⟩,⟨(R u120 Z2693 120),Z6582,(R u120 Z2693 120),(R u120 Z2693 120)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R u57 Z2916 57),Z6859,(R u68 (R u65 Z64 65) 68)⟩,⟨Z754,Z3784,Z7492,Z754⟩,⟨Z1533,Z4920,Z1533,Z1533⟩,⟨Z2189,Z5835,Z2189,Z2189⟩⟩,⟨⟨(R u78 Z269 78),Z3076,Z7011,(R u78 Z269 78)⟩,⟨(R u4 Z986 4),Z4111,(R Z7682 u88 88),(R u4 Z986 4)⟩,⟨(R u64 Z1625 64),Z5118,(R u64 Z1625 64),(R u64 Z1625 64)⟩,⟨(R (R Z2373 u14 14) u42 42),Z6154,(R (R Z2373 u14 14) u42 42),(R (R Z2373 u14 14) u42 42)⟩⟩,⟨⟨(R u106 Z476 106),Z3355,Z7209,(R u106 Z476 106)⟩,⟨Z1183,Z4309,Z1183,Z1183⟩,⟨(R u68 Z1848 68),Z5337,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u48 Z2472 48),Z6406,(R u48 Z2472 48),(R u48 Z2472 48)⟩⟩,⟨⟨(R u78 Z685 78),Z3550,Z7368,(R u78 Z685 78)⟩,⟨(R u91 Z1392 91),Z4512,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2004,Z5597,Z2004,Z2004⟩,⟨(R u53 Z2728 53),Z6646,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),(R u121 Z2936 121),Z6908,(R u4 Z152 4)⟩,⟨Z811,Z3837,Z7531,Z811⟩,⟨Z1561,Z4980,Z1561,Z1561⟩,⟨Z2223,Z5970,Z2223,Z2223⟩⟩,⟨⟨Z321,(R u57 (R u53 Z3123 53) 57),Z7065,Z321⟩,⟨(R u117 Z1056 117),Z4143,Z7754,(R u117 Z1056 117)⟩,⟨(R u65 Z1694 65),Z5180,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u48 Z2406 48),Z6236,(R u48 Z2406 48),(R u48 Z2406 48)⟩⟩,⟨⟨Z546,Z3415,Z7253,Z546⟩,⟨(R u121 Z1271 121),Z4416,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u117 Z1903 117),Z5370,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2581,(R Z6458 u88 88),Z2581,Z2581⟩⟩,⟨⟨(R u78 Z701 78),Z3596,Z7415,(R u78 Z701 78)⟩,⟨(R u91 Z1425 91),Z4616,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2026,Z5638,Z2026,Z2026⟩,⟨(R u117 Z2747 117),Z6717,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u117 Z2787 117),(R Z6781 u88 88),(R u1 Z12 1)⟩,⟨Z721,Z3684,Z7444,Z721⟩,⟨Z1474,Z4686,Z1474,Z1474⟩,⟨(R u121 (R u106 Z2115 106) 121),Z5706,(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩⟩,⟨⟨(R u68 Z172 68),(R u121 Z2976 121),Z6939,(R u68 Z172 68)⟩,⟨Z903,Z3886,Z7609,Z903⟩,⟨(R u91 Z1592 91),Z5035,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2278,Z6034,Z2278,Z2278⟩⟩,⟨⟨(R u68 Z361 68),(R u64 Z3221 64),Z7142,(R u68 Z361 68)⟩,⟨Z1120,Z4219,Z7809,Z1120⟩,⟨Z1782,Z5233,Z1782,Z1782⟩,⟨Z2442,Z6316,Z2442,Z2442⟩⟩,⟨⟨(R u68 Z592 68),Z3472,Z7296,(R u68 Z592 68)⟩,⟨Z1326,Z4445,Z1326,Z1326⟩,⟨Z1950,Z5513,Z1950,Z1950⟩,⟨Z2646,Z6526,Z2646,Z2646⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u117 Z2846 117),(R Z6825 u88 88),(R u65 Z30 65)⟩,⟨Z740,Z3741,Z7469,Z740⟩,⟨Z1509,Z4724,Z1509,Z1509⟩,⟨(R u106 Z2176 106),Z5795,(R u106 Z2176 106),(R u106 Z2176 106)⟩⟩,⟨⟨(R u65 Z218 65),(R u121 Z3028 121),Z6986,(R u65 Z218 65)⟩,⟨(R u91 Z952 91),Z4070,(R Z7653 u88 88),(R u91 Z952 91)⟩,⟨(R u64 Z1613 64),Z5077,(R u64 Z1613 64),(R u64 Z1613 64)⟩,⟨Z2336,Z6090,Z2336,Z2336⟩⟩,⟨⟨(R u65 Z430 65),(R u64 Z3277 64),Z7182,(R u65 Z430 65)⟩,⟨Z1155,Z4263,Z1155,Z1155⟩,⟨Z1817,Z5291,Z1817,Z1817⟩,⟨(R u64 (R u48 Z2460 48) 64),Z6364,(R u64 (R u48 Z2460 48) 64),(R u64 (R u48 Z2460 48) 64)⟩⟩,⟨⟨Z637,Z3530,Z7344,Z637⟩,⟨(R u91 Z1376 91),Z4466,(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨Z1975,Z5576,Z1975,Z1975⟩,⟨(R u120 Z2699 120),Z6606,(R u120 Z2699 120),(R u120 Z2699 120)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R u57 Z2921 57),Z6875,(R u4 (R u1 Z90 1) 4)⟩,⟨Z758,Z3791,(R Z7503 u88 88),Z758⟩,⟨Z1537,Z4935,Z1537,Z1537⟩,⟨Z2200,Z5856,Z2200,Z2200⟩⟩,⟨⟨Z290,Z3093,Z7024,Z290⟩,⟨(R u68 Z999 68),Z4116,Z7701,(R u68 Z999 68)⟩,⟨Z1638,Z5124,Z1638,Z1638⟩,⟨Z2382,Z6178,Z2382,Z2382⟩⟩,⟨⟨Z493,Z3373,Z7224,Z493⟩,⟨Z1203,Z4369,Z1203,Z1203⟩,⟨(R u68 Z1857 68),Z5341,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2507,Z6416,Z2507,Z2507⟩⟩,⟨⟨(R u78 Z689 78),Z3568,Z7384,(R u78 Z689 78)⟩,⟨Z1409,Z4542,Z1409,Z1409⟩,⟨Z2010,Z5605,Z2010,Z2010⟩,⟨(R u53 Z2734 53),Z6664,(R u53 Z2734 53),(R u53 Z2734 53)⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),(R u121 Z2940 121),Z6913,(R u4 Z156 4)⟩,⟨(R u65 Z845 65),Z3854,Z7552,(R u65 Z845 65)⟩,⟨Z1568,Z4986,Z1568,Z1568⟩,⟨Z2230,Z5980,Z2230,Z2230⟩⟩,⟨⟨Z328,(R u121 (R u117 Z3149 117) 121),Z7074,Z328⟩,⟨(R u117 Z1064 117),Z4167,Z7760,(R u117 Z1064 117)⟩,⟨Z1712,Z5186,Z1712,Z1712⟩,⟨(R u48 Z2410 48),Z6262,(R u48 Z2410 48),(R u48 Z2410 48)⟩⟩,⟨⟨(R u4 Z555 4),Z3422,Z7261,(R u4 Z555 4)⟩,⟨(R u121 Z1279 121),Z4421,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u117 Z1911 117),Z5388,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨Z2599,(R Z6470 u88 88),Z2599,Z2599⟩⟩,⟨⟨Z705,Z3606,(R Z7423 u88 88),Z705⟩,⟨(R u91 Z1430 91),Z4626,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2030,Z5644,Z2030,Z2030⟩,⟨(R u117 Z2751 117),Z6726,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R u53 Z2818 53),Z6789,(R u1 Z17 1)⟩,⟨Z725,Z3691,Z7449,Z725⟩,⟨Z1487,Z4697,Z1487,Z1487⟩,⟨(R u121 Z2123 121),Z5724,(R u121 Z2123 121),(R u121 Z2123 121)⟩⟩,⟨⟨(R u1 Z176 1),(R u121 (R u106 Z2980 106) 121),Z6943,(R u1 Z176 1)⟩,⟨Z914,Z3927,Z7627,Z914⟩,⟨(R u91 Z1596 91),Z5050,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2295,Z6046,Z2295,Z2295⟩⟩,⟨⟨(R u68 Z373 68),(R Z3258 u128 128),Z7158,(R u68 Z373 68)⟩,⟨(R Z1125 u88 88),Z4235,Z7820,(R Z1125 u88 88)⟩,⟨Z1790,Z5241,Z1790,Z1790⟩,⟨Z2446,Z6326,Z2446,Z2446⟩⟩,⟨⟨Z618,Z3491,Z7301,Z618⟩,⟨Z1336,Z4449,Z1336,Z1336⟩,⟨Z1959,Z5519,Z1959,Z1959⟩,⟨Z2661,Z6550,Z2661,Z2661⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u120 Z2897 120),Z6835,(R u65 Z34 65)⟩,⟨Z745,Z3758,Z7475,Z745⟩,⟨Z1518,Z4729,Z1518,Z1518⟩,⟨(R u106 Z2181 106),Z5810,(R u106 Z2181 106),(R u106 Z2181 106)⟩⟩,⟨⟨Z244,(R u121 (R u91 Z3038 91) 121),Z6996,Z244⟩,⟨Z966,Z4086,(R Z7661 u88 88),Z966⟩,⟨Z1617,Z5086,Z1617,Z1617⟩,⟨Z2345,Z6114,Z2345,Z2345⟩⟩,⟨⟨(R (R Z462 u14 14) u42 42),Z3317,Z7191,(R (R Z462 u14 14) u42 42)⟩,⟨Z1174,Z4280,Z1174,Z1174⟩,⟨(R u4 Z1827 4),Z5306,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u64 (R u48 Z2464 48) 64),Z6374,(R u64 (R u48 Z2464 48) 64),(R u64 (R u48 Z2464 48) 64)⟩⟩,⟨⟨Z645,Z3538,Z7356,Z645⟩,⟨(R u91 Z1381 91),Z4492,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z1984,Z5585,Z1984,Z1984⟩,⟨Z2706,Z6618,Z2706,Z2706⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R u57 Z2928 57),Z6886,(R u68 (R u65 Z116 65) 68)⟩,⟨(R u78 Z785 78),Z3805,Z7518,(R u78 Z785 78)⟩,⟨(R u78 Z1543 78),Z4949,(R u78 Z1543 78),(R u78 Z1543 78)⟩,⟨Z2212,Z5866,Z2212,Z2212⟩⟩,⟨⟨Z304,(R Z3101 u128 128),Z7038,Z304⟩,⟨(R u68 Z1012 68),Z4122,Z7715,(R u68 Z1012 68)⟩,⟨(R Z1655 u128 128),Z5136,(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨(R u106 (R u78 Z2392 78) 106),Z6202,(R u106 (R u78 Z2392 78) 106),(R u106 (R u78 Z2392 78) 106)⟩⟩,⟨⟨(R Z517 u27 27),Z3380,Z7238,(R Z517 u27 27)⟩,⟨(R Z1208 u56 56),Z4380,(R Z1208 u56 56),(R Z1208 u56 56)⟩,⟨(R u68 Z1863 68),Z5349,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6430,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨(R u78 Z693 78),Z3583,Z7393,(R u78 Z693 78)⟩,⟨(R Z1417 u27 27),Z4550,(R Z1417 u27 27),(R Z1417 u27 27)⟩,⟨Z2014,Z5619,Z2014,Z2014⟩,⟨(R u117 Z2738 117),Z6678,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),(R u121 Z2944 121),Z6921,(R u68 Z160 68)⟩,⟨Z864,Z3868,Z7558,Z864⟩,⟨(R u91 Z1580 91),Z4994,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2237,Z5994,Z2237,Z2237⟩⟩,⟨⟨Z333,Z3183,Z7079,Z333⟩,⟨Z1070,Z4182,Z7773,Z1070⟩,⟨(R Z1738 u42 42),Z5194,(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨Z2414,Z6282,Z2414,Z2414⟩⟩,⟨⟨(R u4 Z563 4),Z3430,Z7268,(R u4 Z563 4)⟩,⟨Z1294,Z4425,Z1294,Z1294⟩,⟨Z1924,Z5396,Z1924,Z1924⟩,⟨Z2606,(R Z6482 u88 88),Z2606,Z2606⟩⟩,⟨⟨Z709,Z3635,(R Z7428 u88 88),Z709⟩,⟨Z1435,Z4640,Z1435,Z1435⟩,⟨(R u120 Z2059 120),Z5651,(R u120 Z2059 120),(R u120 Z2059 120)⟩,⟨(R u53 Z2759 53),Z6748,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u53 Z2822 53),Z6798,(R u65 Z22 65)⟩,⟨Z732,Z3721,Z7456,Z732⟩,⟨Z1498,Z4703,Z1498,Z1498⟩,⟨(R u106 Z2163 106),Z5741,(R u106 Z2163 106),(R u106 Z2163 106)⟩⟩,⟨⟨(R u1 Z186 1),(R u57 Z3000 57),Z6968,(R u1 Z186 1)⟩,⟨(R Z938 u27 27),Z3967,(R Z7639 u88 88),(R Z938 u27 27)⟩,⟨Z1603,Z5057,Z1603,Z1603⟩,⟨Z2318,Z6058,Z2318,Z2318⟩⟩,⟨⟨(R u1 Z389 1),Z3263,Z7167,(R u1 Z389 1)⟩,⟨Z1129,Z4247,Z7825,Z1129⟩,⟨Z1802,Z5250,Z1802,Z1802⟩,⟨(R Z2450 u112 112),Z6336,(R Z2450 u112 112),(R Z2450 u112 112)⟩⟩,⟨⟨(R u78 Z627 78),Z3498,Z7316,(R u78 Z627 78)⟩,⟨Z1340,Z4458,Z1340,Z1340⟩,⟨Z1965,Z5536,Z1965,Z1965⟩,⟨Z2669,Z6560,Z2669,Z2669⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R (R u120 (R Z2909 u88 88) 120) u128 128),Z6845,(R u4 (R u1 Z38 1) 4)⟩,⟨Z749,Z3778,Z7481,Z749⟩,⟨(R u78 Z1529 78),Z4905,(R u78 Z1529 78),(R u78 Z1529 78)⟩,⟨(R u106 Z2185 106),Z5826,(R u106 Z2185 106),(R u106 Z2185 106)⟩⟩,⟨⟨(R u78 Z262 78),Z3052,Z7005,(R u78 Z262 78)⟩,⟨(R u4 Z978 4),Z4098,(R Z7674 u88 88),(R u4 Z978 4)⟩,⟨(R u64 Z1621 64),Z5112,(R u64 Z1621 64),(R u64 Z1621 64)⟩,⟨(R u48 Z2350 48),Z6130,(R u48 Z2350 48),(R u48 Z2350 48)⟩⟩,⟨⟨(R u78 Z467 78),Z3341,Z7195,(R u78 Z467 78)⟩,⟨(R Z1178 u88 88),Z4293,(R Z1178 u88 88),(R Z1178 u88 88)⟩,⟨(R u4 Z1834 4),Z5327,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u64 (R u48 Z2468 48) 64),Z6390,(R u64 (R u48 Z2468 48) 64),(R u64 (R u48 Z2468 48) 64)⟩⟩,⟨⟨(R u78 Z681 78),Z3545,Z7362,(R u78 Z681 78)⟩,⟨(R u91 Z1388 91),Z4504,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z1998,Z5590,Z1998,Z1998⟩,⟨Z2716,Z6634,Z2716,Z2716⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),(R u121 Z2932 121),Z6902,(R u4 Z144 4)⟩,⟨Z792,Z3823,Z7526,Z792⟩,⟨Z1553,Z4967,Z1553,Z1553⟩,⟨Z2219,Z5954,Z2219,Z2219⟩⟩,⟨⟨Z311,Z3105,Z7049,Z311⟩,⟨(R u53 Z1027 53),Z4135,Z7724,(R u53 Z1027 53)⟩,⟨Z1659,Z5146,Z1659,Z1659⟩,⟨(R u48 Z2402 48),Z6218,(R u48 Z2402 48),(R u48 Z2402 48)⟩⟩,⟨⟨(R u91 Z531 91),Z3386,Z7245,(R u91 Z531 91)⟩,⟨(R u57 Z1254 57),Z4400,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u53 Z1879 53),Z5360,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2560,(R Z6450 u88 88),Z2560,Z2560⟩⟩,⟨⟨(R u78 Z697 78),Z3591,Z7403,(R u78 Z697 78)⟩,⟨(R u91 Z1421 91),Z4604,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2022,Z5626,Z2022,Z2022⟩,⟨(R u117 Z2742 117),Z6692,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),(R u57 Z2948 57),Z6926,(R u68 Z164 68)⟩,⟨Z887,Z3877,Z7585,Z887⟩,⟨(R u91 Z1584 91),Z5007,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2241,Z6006,Z2241,Z2241⟩⟩,⟨⟨(R u4 Z340 4),(R Z3208 u128 128),Z7104,(R u4 Z340 4)⟩,⟨Z1090,Z4190,Z7783,Z1090⟩,⟨(R u106 Z1749 106),Z5207,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨Z2418,Z6298,Z2418,Z2418⟩⟩,⟨⟨(R u68 Z577 68),Z3446,Z7279,(R u68 Z577 68)⟩,⟨Z1305,Z4433,Z1305,Z1305⟩,⟨Z1935,Z5410,Z1935,Z1935⟩,⟨Z2610,Z6496,Z2610,Z2610⟩⟩,⟨⟨Z713,Z3647,Z7434,Z713⟩,⟨Z1446,Z4646,Z1446,Z1446⟩,⟨(R u120 Z2072 120),Z5678,(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R u53 Z2763 53),Z6758,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R u117 Z2784 117),Z6775,(R u1 Z9 1)⟩,⟨Z718,Z3677,Z7439,Z718⟩,⟨Z1471,Z4682,Z1471,Z1471⟩,⟨(R u57 Z2099 57),Z5697,(R u57 Z2099 57),(R u57 Z2099 57)⟩⟩,⟨⟨(R u68 Z169 68),(R u121 Z2973 121),Z6936,(R u68 Z169 68)⟩,⟨Z897,Z3883,Z7598,Z897⟩,⟨Z1589,Z5028,Z1589,Z1589⟩,⟨(R u106 Z2270 106),Z6020,(R u106 Z2270 106),(R u106 Z2270 106)⟩⟩,⟨⟨(R u4 Z351 4),(R u64 Z3218 64),Z7133,(R u4 Z351 4)⟩,⟨Z1108,Z4204,Z7794,Z1108⟩,⟨Z1765,Z5227,Z1765,Z1765⟩,⟨Z2439,Z6310,Z2439,Z2439⟩⟩,⟨⟨(R u68 Z587 68),Z3469,Z7288,(R u68 Z587 68)⟩,⟨Z1314,Z4438,Z1314,Z1314⟩,⟨Z1946,Z5509,Z1946,Z1946⟩,⟨Z2634,Z6518,Z2634,Z2634⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u117 Z2843 117),(R Z6821 u88 88),(R u65 Z27 65)⟩,⟨Z737,Z3737,Z7464,Z737⟩,⟨Z1504,Z4708,Z1504,Z1504⟩,⟨(R u106 Z2171 106),Z5751,(R u106 Z2171 106),(R u106 Z2171 106)⟩⟩,⟨⟨(R u65 Z212 65),(R u57 Z3013 57),(R Z6979 u88 88),(R u65 Z212 65)⟩,⟨(R u91 Z945 91),Z4060,(R Z7648 u88 88),(R u91 Z945 91)⟩,⟨(R u64 Z1610 64),Z5074,(R u64 Z1610 64),(R u64 Z1610 64)⟩,⟨Z2323,Z6082,Z2323,Z2323⟩⟩,⟨⟨(R u65 Z424 65),(R u64 Z3271 64),Z7178,(R u65 Z424 65)⟩,⟨Z1139,Z4258,Z7835,Z1139⟩,⟨Z1814,Z5283,Z1814,Z1814⟩,⟨(R u64 (R u48 Z2457 48) 64),(R Z6354 u88 88),(R u64 (R u48 Z2457 48) 64),(R u64 (R u48 Z2457 48) 64)⟩⟩,⟨⟨(R u78 Z633 78),Z3506,(R Z7339 u88 88),(R u78 Z633 78)⟩,⟨(R u91 Z1373 91),Z4463,(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨Z1972,Z5564,Z1972,Z1972⟩,⟨Z2694,Z6590,Z2694,Z2694⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R u57 Z2917 57),Z6860,(R u68 (R u65 Z65 65) 68)⟩,⟨Z755,Z3786,Z7498,Z755⟩,⟨(R u78 Z1534 78),Z4921,(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨Z2194,Z5836,Z2194,Z2194⟩⟩,⟨⟨(R u78 Z274 78),Z3086,Z7018,(R u78 Z274 78)⟩,⟨(R u4 Z987 4),Z4112,Z7691,(R u4 Z987 4)⟩,⟨(R u64 Z1626 64),Z5119,(R u64 Z1626 64),(R u64 Z1626 64)⟩,⟨(R u106 Z2379 106),Z6158,(R u106 Z2379 106),(R u106 Z2379 106)⟩⟩,⟨⟨(R u78 Z478 78),Z3357,Z7212,(R u78 Z478 78)⟩,⟨Z1184,Z4310,Z1184,Z1184⟩,⟨(R u68 Z1851 68),Z5338,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u64 (R u48 Z2473 48) 64),Z6408,(R u64 (R u48 Z2473 48) 64),(R u64 (R u48 Z2473 48) 64)⟩⟩,⟨⟨(R u78 Z686 78),Z3563,Z7379,(R u78 Z686 78)⟩,⟨(R u91 Z1393 91),Z4524,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2005,Z5599,Z2005,Z2005⟩,⟨(R u53 Z2729 53),Z6654,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),(R u121 Z2937 121),Z6909,(R u4 Z153 4)⟩,⟨(R u1 Z814 1),Z3839,Z7535,(R u1 Z814 1)⟩,⟨Z1562,Z4982,Z1562,Z1562⟩,⟨Z2224,Z5972,Z2224,Z2224⟩⟩,⟨⟨Z322,(R u121 (R u117 Z3136 117) 121),Z7068,Z322⟩,⟨(R u117 Z1058 117),Z4148,Z7755,(R u117 Z1058 117)⟩,⟨(R u65 Z1698 65),Z5181,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u48 Z2407 48),Z6238,(R u48 Z2407 48),(R u48 Z2407 48)⟩⟩,⟨⟨(R u4 Z548 4),Z3417,Z7254,(R u4 Z548 4)⟩,⟨(R u121 (R u91 Z1274 91) 121),Z4418,(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨(R u117 Z1905 117),Z5371,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2582,(R Z6460 u88 88),Z2582,Z2582⟩⟩,⟨⟨(R u78 Z702 78),Z3599,Z7416,(R u78 Z702 78)⟩,⟨(R u91 Z1426 91),Z4618,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2027,Z5640,Z2027,Z2027⟩,⟨(R u117 Z2748 117),(R Z6719 u88 88),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R u117 Z2788 117),Z6784,(R u1 Z13 1)⟩,⟨Z722,Z3686,Z7445,Z722⟩,⟨Z1475,Z4688,Z1475,Z1475⟩,⟨(R u121 (R u106 Z2117 106) 121),Z5707,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩⟩,⟨⟨(R u68 Z173 68),(R u121 Z2977 121),Z6940,(R u68 Z173 68)⟩,⟨Z908,Z3891,Z7615,Z908⟩,⟨Z1593,Z5045,Z1593,Z1593⟩,⟨(R u106 Z2282 106),Z6038,(R u106 Z2282 106),(R u106 Z2282 106)⟩⟩,⟨⟨(R u68 Z365 68),Z3237,Z7148,(R u68 Z365 68)⟩,⟨Z1121,Z4222,Z7812,Z1121⟩,⟨Z1787,Z5234,Z1787,Z1787⟩,⟨Z2443,Z6318,Z2443,Z2443⟩⟩,⟨⟨Z599,Z3473,Z7297,Z599⟩,⟨Z1328,Z4446,Z1328,Z1328⟩,⟨Z1951,Z5515,Z1951,Z1951⟩,⟨Z2649,Z6538,Z2649,Z2649⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u117 Z2847 117),(R Z6826 u88 88),(R u65 Z31 65)⟩,⟨Z741,Z3745,Z7470,Z741⟩,⟨Z1511,Z4726,Z1511,Z1511⟩,⟨(R u106 Z2177 106),Z5805,(R u106 Z2177 106),(R u106 Z2177 106)⟩⟩,⟨⟨(R u65 Z219 65),(R u121 (R u91 Z3029 91) 121),Z6989,(R u65 Z219 65)⟩,⟨(R u91 Z954 91),Z4071,(R Z7656 u88 88),(R u91 Z954 91)⟩,⟨Z1614,Z5080,Z1614,Z1614⟩,⟨Z2339,Z6092,Z2339,Z2339⟩⟩,⟨⟨(R u65 Z431 65),(R u64 (R u48 Z3280 48) 64),Z7184,(R u65 Z431 65)⟩,⟨Z1167,Z4264,Z1167,Z1167⟩,⟨Z1818,Z5301,Z1818,Z1818⟩,⟨(R u48 Z2461 48),Z6366,(R u48 Z2461 48),(R u48 Z2461 48)⟩⟩,⟨⟨Z639,Z3531,Z7349,Z639⟩,⟨(R u91 Z1377 91),Z4467,(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨Z1976,Z5579,Z1976,Z1976⟩,⟨(R u120 Z2703 120),Z6610,(R u120 Z2703 120),(R u120 Z2703 120)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R u57 Z2922 57),Z6878,(R u4 (R u1 Z91 1) 4)⟩,⟨(R u48 Z765 48),Z3800,(R Z7507 u88 88),(R u48 Z765 48)⟩,⟨(R u78 Z1538 78),Z4936,(R u78 Z1538 78),(R u78 Z1538 78)⟩,⟨Z2204,Z5860,Z2204,Z2204⟩⟩,⟨⟨Z301,Z3098,Z7028,Z301⟩,⟨(R u68 Z1004 68),Z4118,Z7702,(R u68 Z1004 68)⟩,⟨Z1644,Z5125,Z1644,Z1644⟩,⟨(R u78 Z2383 78),(R Z6186 u88 88),(R u78 Z2383 78),(R u78 Z2383 78)⟩⟩,⟨⟨Z500,Z3375,(R Z7228 u88 88),Z500⟩,⟨(R Z1204 u56 56),Z4370,(R Z1204 u56 56),(R Z1204 u56 56)⟩,⟨(R u68 Z1859 68),Z5343,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6418,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩⟩,⟨⟨(R u78 Z690 78),Z3570,Z7385,(R u78 Z690 78)⟩,⟨Z1410,Z4544,Z1410,Z1410⟩,⟨Z2011,Z5606,Z2011,Z2011⟩,⟨(R u53 Z2735 53),Z6666,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),(R u121 Z2941 121),Z6914,(R u4 Z157 4)⟩,⟨(R u65 Z849 65),Z3859,Z7553,(R u65 Z849 65)⟩,⟨Z1569,Z4988,Z1569,Z1569⟩,⟨Z2233,(R Z5982 u88 88),Z2233,Z2233⟩⟩,⟨⟨Z329,Z3158,Z7075,Z329⟩,⟨(R u117 Z1065 117),Z4168,Z7763,(R u117 Z1065 117)⟩,⟨(R Z1734 u42 42),Z5190,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u48 Z2411 48),Z6266,(R u48 Z2411 48),(R u48 Z2411 48)⟩⟩,⟨⟨(R u4 Z557 4),Z3424,Z7262,(R u4 Z557 4)⟩,⟨(R u121 Z1280 121),Z4422,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u117 Z1913 117),Z5389,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨Z2601,(R Z6474 u88 88),Z2601,Z2601⟩⟩,⟨⟨Z706,Z3613,(R Z7424 u88 88),Z706⟩,⟨Z1431,Z4629,Z1431,Z1431⟩,⟨(R u48 Z2032 48),Z5645,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R u117 Z2752 117),Z6734,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u53 Z2819 53),Z6790,(R u1 Z18 1)⟩,⟨Z729,Z3696,Z7450,Z729⟩,⟨Z1495,Z4700,Z1495,Z1495⟩,⟨(R u121 Z2125 121),Z5729,(R u121 Z2125 121),(R u121 Z2125 121)⟩⟩,⟨⟨(R u1 Z180 1),(R u121 Z2981 121),(R Z6947 u88 88),(R u1 Z180 1)⟩,⟨Z915,Z3954,Z7630,Z915⟩,⟨(R u91 Z1597 91),Z5054,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2299,Z6050,Z2299,Z2299⟩⟩,⟨⟨(R u68 Z378 68),(R Z3259 u128 128),Z7159,(R u68 Z378 68)⟩,⟨(R Z1126 u88 88),Z4242,Z7821,(R Z1126 u88 88)⟩,⟨Z1796,Z5244,Z1796,Z1796⟩,⟨Z2447,Z6330,Z2447,Z2447⟩⟩,⟨⟨(R Z620 u14 14),Z3493,Z7302,(R Z620 u14 14)⟩,⟨Z1337,Z4450,Z1337,Z1337⟩,⟨Z1961,Z5520,Z1961,Z1961⟩,⟨Z2665,Z6552,Z2665,Z2665⟩⟩⟩,⟨⟨⟨Z35,(R (R u120 Z2906 120) u128 128),Z6836,Z35⟩,⟨Z746,Z3759,Z7476,Z746⟩,⟨(R Z1521 u14 14),Z4730,(R Z1521 u14 14),(R Z1521 u14 14)⟩,⟨(R u106 Z2182 106),Z5814,(R u106 Z2182 106),(R u106 Z2182 106)⟩⟩,⟨⟨(R Z249 u14 14),(R u121 Z3039 121),Z6997,(R Z249 u14 14)⟩,⟨Z970,Z4087,(R Z7663 u88 88),Z970⟩,⟨Z1618,Z5087,Z1618,Z1618⟩,⟨Z2346,Z6118,Z2346,Z2346⟩⟩,⟨⟨(R Z464 u42 42),Z3331,Z7192,(R Z464 u42 42)⟩,⟨Z1175,Z4283,Z1175,Z1175⟩,⟨(R u4 Z1828 4),Z5310,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u48 Z2465 48),Z6378,(R u48 Z2465 48),(R u48 Z2465 48)⟩⟩,⟨⟨Z651,Z3540,Z7357,Z651⟩,⟨(R u91 Z1384 91),Z4493,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z1986,Z5586,Z1986,Z1986⟩,⟨Z2707,Z6620,Z2707,Z2707⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R u57 Z2929 57),Z6895,(R u68 (R u65 Z117 65) 68)⟩,⟨(R u78 Z786 78),Z3806,Z7522,(R u78 Z786 78)⟩,⟨(R u78 Z1545 78),Z4950,(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨Z2215,Z5867,Z2215,Z2215⟩⟩,⟨⟨Z306,Z3102,Z7042,Z306⟩,⟨(R u68 Z1016 68),Z4126,Z7718,(R u68 Z1016 68)⟩,⟨(R (R Z1656 u88 88) u128 128),Z5137,(R (R Z1656 u88 88) u128 128),(R (R Z1656 u88 88) u128 128)⟩,⟨(R u106 (R u78 Z2393 78) 106),Z6206,(R u106 (R u78 Z2393 78) 106),(R u106 (R u78 Z2393 78) 106)⟩⟩,⟨⟨(R u91 Z525 91),Z3382,Z7239,(R u91 Z525 91)⟩,⟨Z1235,Z4387,Z1235,Z1235⟩,⟨(R u68 Z1864 68),Z5350,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6434,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨(R u78 Z694 78),Z3585,(R Z7399 u88 88),(R u78 Z694 78)⟩,⟨(R Z1418 u27 27),Z4552,(R Z1418 u27 27),(R Z1418 u27 27)⟩,⟨Z2016,Z5622,Z2016,Z2016⟩,⟨(R u117 Z2739 117),Z6680,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),(R u121 Z2945 121),Z6922,(R u68 Z161 68)⟩,⟨Z879,Z3873,Z7561,Z879⟩,⟨Z1581,Z5000,Z1581,Z1581⟩,⟨Z2238,Z5996,Z2238,Z2238⟩⟩,⟨⟨Z334,(R Z3205 u128 128),Z7086,Z334⟩,⟨Z1076,Z4184,Z7778,Z1076⟩,⟨(R u106 Z1743 106),Z5195,(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨Z2415,Z6284,Z2415,Z2415⟩⟩,⟨⟨(R u4 Z564 4),Z3441,Z7269,(R u4 Z564 4)⟩,⟨Z1299,Z4426,Z1299,Z1299⟩,⟨Z1929,Z5405,Z1929,Z1929⟩,⟨Z2607,(R Z6484 u88 88),Z2607,Z2607⟩⟩,⟨⟨Z710,Z3641,(R Z7429 u88 88),Z710⟩,⟨Z1436,Z4642,Z1436,Z1436⟩,⟨(R u120 Z2062 120),Z5652,(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨(R u53 Z2760 53),Z6749,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u120 (R u117 Z2833 117) 120),Z6800,(R u65 Z23 65)⟩,⟨Z733,Z3722,Z7457,Z733⟩,⟨Z1499,Z4704,Z1499,Z1499⟩,⟨(R u106 Z2164 106),Z5742,(R u106 Z2164 106),(R u106 Z2164 106)⟩⟩,⟨⟨(R u65 Z202 65),(R u57 Z3001 57),(R Z6972 u88 88),(R u65 Z202 65)⟩,⟨Z940,Z4051,(R Z7640 u88 88),Z940⟩,⟨Z1606,Z5059,Z1606,Z1606⟩,⟨Z2319,Z6062,Z2319,Z2319⟩⟩,⟨⟨(R u1 Z392 1),(R u64 Z3265 64),Z7170,(R u1 Z392 1)⟩,⟨Z1134,Z4248,Z7827,Z1134⟩,⟨Z1803,Z5256,Z1803,Z1803⟩,⟨(R Z2451 u112 112),Z6338,(R Z2451 u112 112),(R Z2451 u112 112)⟩⟩,⟨⟨(R u78 Z628 78),Z3500,Z7317,(R u78 Z628 78)⟩,⟨(R u91 Z1368 91),Z4459,(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨Z1966,Z5540,Z1966,Z1966⟩,⟨Z2670,Z6562,Z2670,Z2670⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R (R u120 (R Z2910 u88 88) 120) u128 128),Z6848,(R u4 (R u1 Z39 1) 4)⟩,⟨Z750,Z3780,Z7483,Z750⟩,⟨Z1530,Z4907,Z1530,Z1530⟩,⟨(R u106 Z2186 106),Z5827,(R u106 Z2186 106),(R u106 Z2186 106)⟩⟩,⟨⟨(R u78 Z263 78),(R u64 Z3070 64),Z7006,(R u78 Z263 78)⟩,⟨(R u4 Z980 4),Z4103,(R Z7675 u88 88),(R u4 Z980 4)⟩,⟨(R u64 Z1622 64),Z5113,(R u64 Z1622 64),(R u64 Z1622 64)⟩,⟨(R u48 Z2351 48),Z6138,(R u48 Z2351 48),(R u48 Z2351 48)⟩⟩,⟨⟨(R u106 Z470 106),Z3351,Z7196,(R u106 Z470 106)⟩,⟨(R Z1179 u88 88),Z4302,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u4 Z1836 4),Z5328,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u48 Z2469 48),Z6394,(R u48 Z2469 48),(R u48 Z2469 48)⟩⟩,⟨⟨(R u78 Z682 78),Z3546,Z7364,(R u78 Z682 78)⟩,⟨(R u91 Z1389 91),Z4506,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z1999,Z5592,Z1999,Z1999⟩,⟨(R u53 Z2722 53),Z6638,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),(R u121 Z2933 121),(R Z6905 u88 88),(R u4 Z145 4)⟩,⟨(R u78 Z796 78),Z3830,Z7527,(R u78 Z796 78)⟩,⟨Z1555,Z4977,Z1555,Z1555⟩,⟨Z2220,Z5958,Z2220,Z2220⟩⟩,⟨⟨Z315,(R u57 (R u53 Z3110 53) 57),Z7050,Z315⟩,⟨(R u53 Z1032 53),Z4138,Z7727,(R u53 Z1032 53)⟩,⟨(R u1 Z1663 1),Z5147,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u48 Z2403 48),Z6222,(R u48 Z2403 48),(R u48 Z2403 48)⟩⟩,⟨⟨(R u91 Z535 91),Z3388,Z7248,(R u91 Z535 91)⟩,⟨(R u121 (R u91 Z1265 91) 121),Z4410,(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨(R u53 Z1881 53),Z5361,(R u53 Z1881 53),(R u53 Z1881 53)⟩,⟨Z2576,(R Z6452 u88 88),Z2576,Z2576⟩⟩,⟨⟨(R u78 Z698 78),Z3593,Z7406,(R u78 Z698 78)⟩,⟨(R u91 Z1422 91),Z4610,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2023,Z5629,Z2023,Z2023⟩,⟨(R u117 Z2743 117),Z6694,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),(R u57 Z2950 57),Z6928,(R u68 Z165 68)⟩,⟨Z888,Z3878,Z7591,Z888⟩,⟨(R u91 Z1585 91),Z5010,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2242,Z6010,Z2242,Z2242⟩⟩,⟨⟨(R u4 Z341 4),Z3209,Z7122,(R u4 Z341 4)⟩,⟨Z1093,Z4192,Z7784,Z1093⟩,⟨Z1750,Z5222,Z1750,Z1750⟩,⟨Z2419,Z6300,Z2419,Z2419⟩⟩,⟨⟨(R u68 Z580 68),Z3462,Z7280,(R u68 Z580 68)⟩,⟨Z1309,Z4434,Z1309,Z1309⟩,⟨Z1937,Z5411,Z1937,Z1937⟩,⟨Z2611,Z6500,Z2611,Z2611⟩⟩,⟨⟨Z714,Z3651,Z7435,Z714⟩,⟨Z1447,Z4647,Z1447,Z1447⟩,⟨(R Z2078 u112 112),Z5679,(R Z2078 u112 112),(R Z2078 u112 112)⟩,⟨(R u120 (R u117 Z2780 117) 120),Z6760,(R u120 (R u117 Z2780 117) 120),(R u120 (R u117 Z2780 117) 120)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R u117 Z2785 117),Z6776,(R u1 Z10 1)⟩,⟨Z719,Z3682,Z7440,Z719⟩,⟨Z1472,Z4683,Z1472,Z1472⟩,⟨(R u57 Z2102 57),Z5700,(R u57 Z2102 57),(R u57 Z2102 57)⟩⟩,⟨⟨(R u68 Z170 68),(R u121 Z2974 121),Z6937,(R u68 Z170 68)⟩,⟨Z899,Z3884,Z7599,Z899⟩,⟨(R u91 Z1590 91),Z5033,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u106 Z2271 106),Z6022,(R u106 Z2271 106),(R u106 Z2271 106)⟩⟩,⟨⟨(R u4 Z352 4),(R u64 Z3219 64),Z7134,(R u4 Z352 4)⟩,⟨Z1110,Z4206,Z7800,Z1110⟩,⟨Z1770,Z5229,Z1770,Z1770⟩,⟨Z2440,Z6312,Z2440,Z2440⟩⟩,⟨⟨(R u68 Z589 68),Z3470,Z7290,(R u68 Z589 68)⟩,⟨Z1315,Z4439,Z1315,Z1315⟩,⟨Z1948,Z5510,Z1948,Z1948⟩,⟨Z2635,Z6522,Z2635,Z2635⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u117 Z2844 117),(R Z6823 u88 88),(R u65 Z28 65)⟩,⟨Z738,Z3738,Z7465,Z738⟩,⟨Z1505,Z4722,Z1505,Z1505⟩,⟨(R u106 Z2173 106),Z5752,(R u106 Z2173 106),(R u106 Z2173 106)⟩⟩,⟨⟨(R u65 Z213 65),(R u121 Z3026 121),Z6982,(R u65 Z213 65)⟩,⟨(R u91 Z948 91),Z4067,(R Z7649 u88 88),(R u91 Z948 91)⟩,⟨Z1611,Z5075,Z1611,Z1611⟩,⟨Z2325,Z6085,Z2325,Z2325⟩⟩,⟨⟨(R u65 Z427 65),(R u64 (R u48 Z3274 48) 64),Z7179,(R u65 Z427 65)⟩,⟨Z1146,Z4261,Z7837,Z1146⟩,⟨Z1815,Z5284,Z1815,Z1815⟩,⟨(R u48 Z2458 48),Z6358,(R u48 Z2458 48),(R u48 Z2458 48)⟩⟩,⟨⟨(R u78 Z634 78),Z3527,(R Z7340 u88 88),(R u78 Z634 78)⟩,⟨(R u91 Z1374 91),Z4464,(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨Z1973,Z5565,Z1973,Z1973⟩,⟨(R u120 Z2697 120),Z6592,(R u120 Z2697 120),(R u120 Z2697 120)⟩⟩⟩,⟨⟨⟨Z88,(R u57 Z2918 57),Z6866,Z88⟩,⟨Z756,Z3787,(R Z7501 u88 88),Z756⟩,⟨Z1535,Z4923,Z1535,Z1535⟩,⟨Z2196,Z5837,Z2196,Z2196⟩⟩,⟨⟨Z277,Z3087,Z7019,Z277⟩,⟨(R u4 Z989 4),Z4114,Z7693,(R u4 Z989 4)⟩,⟨Z1633,Z5121,Z1633,Z1633⟩,⟨(R u106 Z2380 106),Z6170,(R u106 Z2380 106),(R u106 Z2380 106)⟩⟩,⟨⟨(R u106 (R u78 Z479 78) 106),Z3359,Z7220,(R u106 (R u78 Z479 78) 106)⟩,⟨Z1185,Z4311,Z1185,Z1185⟩,⟨(R u68 Z1853 68),Z5339,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u64 (R u48 Z2474 48) 64),Z6410,(R u64 (R u48 Z2474 48) 64),(R u64 (R u48 Z2474 48) 64)⟩⟩,⟨⟨(R u78 Z687 78),Z3564,Z7380,(R u78 Z687 78)⟩,⟨Z1394,Z4530,Z1394,Z1394⟩,⟨Z2007,Z5600,Z2007,Z2007⟩,⟨(R u53 Z2731 53),Z6658,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),(R u121 Z2938 121),Z6910,(R u4 Z154 4)⟩,⟨(R u65 Z840 65),Z3840,Z7536,(R u65 Z840 65)⟩,⟨Z1563,Z4983,Z1563,Z1563⟩,⟨Z2226,Z5974,Z2226,Z2226⟩⟩,⟨⟨Z323,(R u121 (R u117 Z3142 117) 121),Z7071,Z323⟩,⟨(R u117 Z1059 117),Z4156,Z7756,(R u117 Z1059 117)⟩,⟨(R u65 Z1700 65),Z5182,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u48 Z2408 48),Z6254,(R u48 Z2408 48),(R u48 Z2408 48)⟩⟩,⟨⟨(R u4 Z551 4),Z3418,Z7257,(R u4 Z551 4)⟩,⟨(R u121 (R u91 Z1276 91) 121),Z4419,(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R u117 Z1907 117),Z5372,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2585,(R Z6462 u88 88),Z2585,Z2585⟩⟩,⟨⟨(R u78 Z703 78),Z3601,Z7418,(R u78 Z703 78)⟩,⟨(R u91 Z1427 91),Z4619,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2028,Z5641,Z2028,Z2028⟩,⟨(R u117 Z2749 117),Z6721,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R u117 Z2789 117),Z6785,(R u1 Z14 1)⟩,⟨Z723,Z3688,Z7447,Z723⟩,⟨Z1476,Z4690,Z1476,Z1476⟩,⟨(R u121 (R u106 Z2119 106) 121),Z5717,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩⟩,⟨⟨(R u68 Z174 68),(R u121 (R u106 Z2978 106) 121),Z6941,(R u68 Z174 68)⟩,⟨Z911,Z3922,Z7620,Z911⟩,⟨Z1594,Z5046,Z1594,Z1594⟩,⟨(R u106 Z2284 106),Z6042,(R u106 Z2284 106),(R u106 Z2284 106)⟩⟩,⟨⟨(R u68 Z367 68),Z3256,Z7149,(R u68 Z367 68)⟩,⟨Z1122,Z4223,Z7818,Z1122⟩,⟨Z1788,Z5235,Z1788,Z1788⟩,⟨Z2444,Z6320,Z2444,Z2444⟩⟩,⟨⟨Z612,Z3488,Z7298,Z612⟩,⟨Z1331,Z4447,Z1331,Z1331⟩,⟨Z1952,Z5516,Z1952,Z1952⟩,⟨Z2658,Z6542,Z2658,Z2658⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u117 Z2848 117),Z6831,(R u65 Z32 65)⟩,⟨Z742,Z3747,Z7471,Z742⟩,⟨Z1513,Z4727,Z1513,Z1513⟩,⟨(R u106 Z2178 106),Z5806,(R u106 Z2178 106),(R u106 Z2178 106)⟩⟩,⟨⟨Z225,(R u121 Z3036 121),Z6992,Z225⟩,⟨(R u91 Z958 91),Z4072,(R Z7657 u88 88),(R u91 Z958 91)⟩,⟨(R u64 Z1615 64),Z5082,(R u64 Z1615 64),(R u64 Z1615 64)⟩,⟨Z2342,Z6094,Z2342,Z2342⟩⟩,⟨⟨Z436,(R u64 (R u48 Z3283 48) 64),Z7185,Z436⟩,⟨Z1169,Z4268,Z1169,Z1169⟩,⟨(R u4 Z1822 4),Z5302,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u64 (R u48 Z2462 48) 64),Z6368,(R u64 (R u48 Z2462 48) 64),(R u64 (R u48 Z2462 48) 64)⟩⟩,⟨⟨Z641,Z3534,Z7350,Z641⟩,⟨(R u91 Z1378 91),Z4468,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z1977,Z5580,Z1977,Z1977⟩,⟨(R u120 Z2704 120),Z6612,(R u120 Z2704 120),(R u120 Z2704 120)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R u57 Z2926 57),Z6884,(R u4 (R u1 Z92 1) 4)⟩,⟨(R u48 Z768 48),Z3801,(R Z7509 u88 88),(R u48 Z768 48)⟩,⟨(R u78 Z1540 78),Z4938,(R u78 Z1540 78),(R u78 Z1540 78)⟩,⟨Z2207,Z5861,Z2207,Z2207⟩⟩,⟨⟨Z302,(R Z3099 u128 128),Z7031,Z302⟩,⟨(R u68 Z1006 68),Z4119,Z7706,(R u68 Z1006 68)⟩,⟨(R Z1653 u88 88),Z5126,(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u78 Z2384 78),Z6190,(R u78 Z2384 78),(R u78 Z2384 78)⟩⟩,⟨⟨(R Z514 u27 27),Z3376,(R Z7234 u88 88),(R Z514 u27 27)⟩,⟨(R Z1205 u56 56),Z4371,(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R u68 Z1860 68),Z5344,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6422,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩⟩,⟨⟨(R u78 Z691 78),Z3581,Z7389,(R u78 Z691 78)⟩,⟨(R Z1415 u27 27),Z4546,(R Z1415 u27 27),(R Z1415 u27 27)⟩,⟨Z2012,Z5607,Z2012,Z2012⟩,⟨(R u53 Z2736 53),Z6674,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),(R u121 Z2942 121),Z6917,(R u4 Z158 4)⟩,⟨(R u65 Z854 65),Z3861,Z7554,(R u65 Z854 65)⟩,⟨Z1573,Z4989,Z1573,Z1573⟩,⟨Z2235,Z5986,Z2235,Z2235⟩⟩,⟨⟨Z330,(R u64 Z3173 64),Z7076,Z330⟩,⟨(R u117 Z1067 117),Z4169,Z7766,(R u117 Z1067 117)⟩,⟨Z1735,Z5191,Z1735,Z1735⟩,⟨Z2412,Z6270,Z2412,Z2412⟩⟩,⟨⟨(R u4 Z560 4),Z3425,Z7263,(R u4 Z560 4)⟩,⟨Z1288,Z4423,Z1288,Z1288⟩,⟨(R u117 Z1914 117),Z5394,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2602,(R Z6476 u88 88),Z2602,Z2602⟩⟩,⟨⟨Z707,Z3620,(R Z7425 u88 88),Z707⟩,⟨Z1432,Z4632,Z1432,Z1432⟩,⟨(R u48 Z2035 48),Z5646,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z2753,Z6740,Z2753,Z2753⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u53 Z2820 53),Z6796,(R u65 Z20 65)⟩,⟨Z730,Z3718,Z7453,Z730⟩,⟨Z1496,Z4701,Z1496,Z1496⟩,⟨(R u121 Z2126 121),Z5730,(R u121 Z2126 121),(R u121 Z2126 121)⟩⟩,⟨⟨(R u1 Z181 1),(R u121 (R u106 Z2982 106) 121),Z6949,(R u1 Z181 1)⟩,⟨Z916,Z3963,(R Z7633 u88 88),Z916⟩,⟨(R u91 Z1598 91),Z5055,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2306,Z6052,Z2306,Z2306⟩⟩,⟨⟨(R Z384 u88 88),(R Z3260 u128 128),Z7160,(R Z384 u88 88)⟩,⟨Z1127,Z4245,Z7823,Z1127⟩,⟨Z1797,Z5245,Z1797,Z1797⟩,⟨(R Z2448 u112 112),Z6332,(R Z2448 u112 112),(R Z2448 u112 112)⟩⟩,⟨⟨(R Z621 u14 14),Z3495,Z7303,(R Z621 u14 14)⟩,⟨Z1338,Z4452,Z1338,Z1338⟩,⟨Z1962,Z5530,Z1962,Z1962⟩,⟨Z2666,Z6554,Z2666,Z2666⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R (R u120 (R Z2907 u88 88) 120) u128 128),Z6842,(R u4 (R u1 Z36 1) 4)⟩,⟨Z747,Z3763,Z7479,Z747⟩,⟨Z1527,Z4731,Z1527,Z1527⟩,⟨(R u106 Z2183 106),Z5815,(R u106 Z2183 106),(R u106 Z2183 106)⟩⟩,⟨⟨(R Z250 u14 14),(R u121 (R u91 Z3040 91) 121),Z6998,(R Z250 u14 14)⟩,⟨(R u4 Z973 4),Z4091,(R Z7670 u88 88),(R u4 Z973 4)⟩,⟨(R u64 Z1619 64),Z5102,(R u64 Z1619 64),(R u64 Z1619 64)⟩,⟨Z2347,(R Z6122 u88 88),Z2347,Z2347⟩⟩,⟨⟨(R (R Z465 u14 14) u42 42),Z3337,Z7193,(R (R Z465 u14 14) u42 42)⟩,⟨(R Z1176 u88 88),Z4290,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R u4 Z1831 4),Z5311,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u64 (R u48 Z2466 48) 64),Z6382,(R u64 (R u48 Z2466 48) 64),(R u64 (R u48 Z2466 48) 64)⟩⟩,⟨⟨(R u78 Z679 78),Z3542,Z7358,(R u78 Z679 78)⟩,⟨(R u91 Z1386 91),Z4496,(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨Z1992,Z5587,Z1992,Z1992⟩,⟨(R u120 Z2709 120),Z6622,(R u120 Z2709 120),(R u120 Z2709 120)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R u121 Z2930 121),Z6898,(R u68 (R u65 Z118 65) 68)⟩,⟨(R u78 Z787 78),Z3808,Z7523,(R u78 Z787 78)⟩,⟨(R u78 Z1546 78),Z4951,(R u78 Z1546 78),(R u78 Z1546 78)⟩,⟨Z2216,Z5868,Z2216,Z2216⟩⟩,⟨⟨Z309,(R Z3103 u128 128),Z7043,Z309⟩,⟨(R Z1018 u88 88),Z4127,Z7719,(R Z1018 u88 88)⟩,⟨(R (R Z1657 u88 88) u128 128),Z5142,(R (R Z1657 u88 88) u128 128),(R (R Z1657 u88 88) u128 128)⟩,⟨(R u78 Z2394 78),Z6210,(R u78 Z2394 78),(R u78 Z2394 78)⟩⟩,⟨⟨Z526,Z3384,Z7242,Z526⟩,⟨(R u57 Z1242 57),Z4391,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z1871,Z5351,Z1871,Z1871⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6440,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R u78 Z695 78),Z3586,Z7400,(R u78 Z695 78)⟩,⟨(R Z1419 u27 27),Z4592,(R Z1419 u27 27),(R Z1419 u27 27)⟩,⟨Z2018,Z5623,Z2018,Z2018⟩,⟨(R u117 Z2740 117),Z6682,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z2946,Z6923,(R u68 Z162 68)⟩,⟨Z882,Z3875,(R Z7570 u88 88),Z882⟩,⟨Z1582,Z5003,Z1582,Z1582⟩,⟨Z2239,Z5998,Z2239,Z2239⟩⟩,⟨⟨(R u4 Z335 4),(R Z3206 u128 128),Z7089,(R u4 Z335 4)⟩,⟨Z1087,Z4186,Z7779,Z1087⟩,⟨Z1744,Z5205,Z1744,Z1744⟩,⟨Z2416,Z6294,Z2416,Z2416⟩⟩,⟨⟨(R u4 Z566 4),Z3443,Z7274,(R u4 Z566 4)⟩,⟨Z1300,Z4427,Z1300,Z1300⟩,⟨Z1931,Z5406,Z1931,Z1931⟩,⟨Z2608,(R Z6486 u88 88),Z2608,Z2608⟩⟩,⟨⟨Z711,Z3642,(R Z7430 u88 88),Z711⟩,⟨Z1438,Z4643,Z1438,Z1438⟩,⟨(R u120 Z2066 120),Z5661,(R u120 Z2066 120),(R u120 Z2066 120)⟩,⟨(R u53 Z2761 53),Z6755,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u120 (R u117 Z2834 117) 120),Z6801,(R u65 Z24 65)⟩,⟨Z734,Z3727,Z7458,Z734⟩,⟨Z1500,Z4705,Z1500,Z1500⟩,⟨(R u106 Z2166 106),Z5745,(R u106 Z2166 106),(R u106 Z2166 106)⟩⟩,⟨⟨(R u65 Z206 65),(R u57 Z3002 57),(R Z6973 u88 88),(R u65 Z206 65)⟩,⟨(R Z941 u27 27),Z4055,(R Z7643 u88 88),(R Z941 u27 27)⟩,⟨Z1607,Z5060,Z1607,Z1607⟩,⟨Z2320,Z6068,Z2320,Z2320⟩⟩,⟨⟨(R u1 Z398 1),(R u64 (R u48 Z3267 48) 64),Z7173,(R u1 Z398 1)⟩,⟨Z1135,Z4250,Z7830,Z1135⟩,⟨Z1805,Z5266,Z1805,Z1805⟩,⟨(R Z2452 u112 112),Z6340,(R Z2452 u112 112),(R Z2452 u112 112)⟩⟩,⟨⟨(R u78 Z629 78),Z3501,Z7328,(R u78 Z629 78)⟩,⟨(R u91 Z1369 91),Z4460,(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨Z1968,Z5541,Z1968,Z1968⟩,⟨(R Z2689 u56 56),Z6570,(R Z2689 u56 56),(R Z2689 u56 56)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R (R u120 (R Z2911 u88 88) 120) u128 128),Z6852,(R u68 (R u65 Z62 65) 68)⟩,⟨Z751,Z3782,Z7486,Z751⟩,⟨Z1531,Z4908,Z1531,Z1531⟩,⟨(R u106 Z2187 106),Z5830,(R u106 Z2187 106),(R u106 Z2187 106)⟩⟩,⟨⟨Z264,(R u64 Z3071 64),Z7007,Z264⟩,⟨(R u4 Z982 4),Z4104,(R Z7678 u88 88),(R u4 Z982 4)⟩,⟨Z1623,Z5114,Z1623,Z1623⟩,⟨Z2356,Z6142,Z2356,Z2356⟩⟩,⟨⟨(R u78 Z472 78),Z3352,Z7198,(R u78 Z472 78)⟩,⟨(R Z1180 u88 88),Z4306,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u4 Z1837 4),Z5329,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u64 (R u48 Z2470 48) 64),(R Z6402 u88 88),(R u64 (R u48 Z2470 48) 64),(R u64 (R u48 Z2470 48) 64)⟩⟩,⟨⟨(R u78 Z683 78),Z3547,Z7366,(R u78 Z683 78)⟩,⟨(R u91 Z1390 91),Z4508,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2001,Z5595,Z2001,Z2001⟩,⟨(R u53 Z2724 53),Z6642,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),(R u121 Z2934 121),Z6906,(R u4 Z146 4)⟩,⟨(R u78 Z798 78),Z3833,Z7528,(R u78 Z798 78)⟩,⟨Z1556,Z4978,Z1556,Z1556⟩,⟨Z2221,Z5962,Z2221,Z2221⟩⟩,⟨⟨Z316,(R u57 (R u53 Z3116 53) 57),Z7053,Z316⟩,⟨(R u53 Z1038 53),Z4139,Z7738,(R u53 Z1038 53)⟩,⟨(R u65 Z1689 65),Z5170,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u48 Z2404 48),Z6224,(R u48 Z2404 48),(R u48 Z2404 48)⟩⟩,⟨⟨(R u91 Z538 91),Z3412,Z7251,(R u91 Z538 91)⟩,⟨(R u121 Z1268 121),Z4414,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u53 Z1885 53),Z5362,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨Z2579,(R Z6454 u88 88),Z2579,Z2579⟩⟩,⟨⟨(R u78 Z699 78),Z3594,Z7407,(R u78 Z699 78)⟩,⟨(R u91 Z1423 91),Z4612,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2024,Z5630,Z2024,Z2024⟩,⟨(R u117 Z2744 117),Z6702,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),(R u57 Z2951 57),Z6929,(R u68 Z166 68)⟩,⟨Z890,Z3879,Z7593,Z890⟩,⟨(R u91 Z1586 91),Z5011,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u48 Z2247 48),Z6012,(R u48 Z2247 48),(R u48 Z2247 48)⟩⟩,⟨⟨(R u4 Z345 4),Z3211,Z7123,(R u4 Z345 4)⟩,⟨Z1098,Z4198,Z7788,Z1098⟩,⟨(R u106 Z1752 106),Z5223,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨Z2420,(R Z6302 u88 88),Z2420,Z2420⟩⟩,⟨⟨(R u68 Z581 68),Z3464,Z7283,(R u68 Z581 68)⟩,⟨Z1310,Z4435,Z1310,Z1310⟩,⟨Z1939,Z5415,Z1939,Z1939⟩,⟨Z2613,Z6502,Z2613,Z2613⟩⟩,⟨⟨Z715,Z3671,Z7436,Z715⟩,⟨Z1450,Z4648,Z1450,Z1450⟩,⟨Z2083,Z5684,Z2083,Z2083⟩,⟨(R u120 (R u117 Z2781 117) 120),Z6761,(R u120 (R u117 Z2781 117) 120),(R u120 (R u117 Z2781 117) 120)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40270 ok40270)
