import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H2_R1_H3_R1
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
private def s22060 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 8926461982) (lf 155653) (lf 155653)) (node (lf 88859811084653856798556166) (lf 1008906378532012084) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 7047028805) (lf 7010555459613533536270) (lf 7047028805) (lf 7047028805)) (lf 16040714415)) (node (node (lf 1006739467) (lf 8926462052) (lf 1006739467) (lf 1006739467)) (node (lf 26941189316623) (lf 8855365009061525962828) (lf 26941189316623) (lf 26941189316623)) (node (lf 131405666967695) (lf 6789122477532624715798) (lf 131405666967695) (lf 131405666967695)) (lf 991329)) (node (node (lf 10403094675) (lf 117655797940252) (lf 10403094675) (lf 10403094675)) (node (lf 8120639541) (lf 139646433460324) (lf 8120639541) (lf 8120639541)) (node (lf 15101272217) (lf 8117315077937450762272) (lf 15101272217) (lf 15101272217)) (lf 3457327)) (node (node (lf 51129237069845) (lf 8053882910) (lf 51129237069845) (lf 51129237069845)) (node (lf 69823216672799) (lf 6936768482219049484300) (lf 69823216672799) (lf 69823216672799)) (node (lf 1892455) (lf 8117414170323392626744) (lf 1892455) (lf 1892455)) (lf 3309929))) (node (node (node (lf 1204359) (lf 8926494772) (lf 1204359) (lf 1204359)) (node (lf 7046766629) (lf 131949717749812) (lf 7046766629) (lf 7046766629)) (node (lf 6107553867) (lf 5903633724897170210836) (lf 6107553867) (lf 6107553867)) (lf 1085498367650955440)) (node (node (lf 81000833945388945089052676) (lf 139647037456504) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 131403384938639) (lf 1144026463994839116) (lf 131403384938639) (lf 131403384938639)) (node (lf 101553901350691461298454544) (lf 7674692293861860409366) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 3244301)) (node (node (lf 118209782145171) (lf 139646433427484) (lf 118209782145171) (lf 118209782145171)) (node (lf 105016045559963) (lf 5534662810227242549260) (lf 105016045559963) (lf 105016045559963)) (node (lf 51133398229021) (lf 8560136014899087638560) (lf 51133398229021) (lf 51133398229021)) (lf 3350935)) (node (node (lf 85837127663780156267462668) (lf 819749698234925100) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 516129) (lf 7674737324360576057356) (lf 516129) (lf 516129)) (node (lf 132506789404841) (lf 8117504245614475083838) (lf 132506789404841) (lf 132506789404841)) (lf 3187075))) (node (node (node (lf 1613957) (lf 112159112527948) (lf 1613957) (lf 1613957)) (node (lf 3959808043) (lf 1080963974181027894) (lf 3959808043) (lf 3959808043)) (node (lf 100344827939109294114947084) (lf 6936768486617095995412) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 7986667575)) (node (node (lf 927820697673220230) (lf 95665833492508) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 1080961229026328744) (lf 981902374564741206) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 14832836805) (lf 8117306067439661121562) (lf 14832836805) (lf 14832836805)) (lf 3227927)) (node (node (lf 5973155865) (lf 8053489694) (lf 5973155865) (lf 5973155865)) (node (lf 33539064438813) (lf 5903633720499123699724) (lf 33539064438813) (lf 33539064438813)) (node (lf 17114554575) (lf 7674638258362913259556) (lf 17114554575) (lf 17114554575)) (lf 3457357)) (node (node (lf 18144022470681) (lf 1144008871808827436) (lf 18144022470681) (lf 18144022470681)) (node (lf 13356277955) (lf 5903633721598635327502) (lf 13356277955) (lf 13356277955)) (lf 1958091) (lf 102263507337244))) (node (node (node (lf 79791760605869320014184452) (lf 117656804851798) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 95119232770189) (lf 981886981670387770) (lf 95119232770189) (lf 95119232770189)) (node (lf 8117504253868195217548) (lf 8117450179329202356244) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 17114710206)) (node (node (lf 10805715087) (lf 1035930175722176540) (lf 10805715087) (lf 10805715087)) (node (lf 34638307581975) (lf 8855473103149164445786) (lf 34638307581975) (lf 34638307581975)) (node (lf 14564384967) (lf 7969840201240773361690) (lf 14564384967) (lf 14564384967)) (lf 3277089)) (node (node (lf 50029859659787) (lf 1144026463994478622) (lf 50029859659787) (lf 50029859659787)) (node (lf 1548460) (lf 6493974566855176880140) (lf 1548460) (lf 1548460)) (node (lf 6510288929) (lf 8560118009296671146032) (lf 6510288929) (lf 6510288929)) (lf 3342681)) (node (node (lf 2617548835) (lf 963865986091106350) (lf 2617548835) (lf 2617548835)) (node (lf 98530627489893313900199942) (lf 7674539167076483022862) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 7584210991) (lf 94566925828126)))) (node (node (node (node (lf 548871) (lf 1080958477495304236) (lf 548871) (lf 548871)) (node (lf 6715398561535624495238) (lf 1080966172666970164) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 13490512069) (lf 7010591488410552565774) (lf 13490512069) (lf 13490512069)) (lf 7583965233)) (node (node (lf 10403029131) (lf 126452763656294) (lf 10403029131) (lf 10403029131)) (node (lf 91277957943850287122169894) (lf 8855401037858544992332) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 16040714439) (lf 7305631311597431685142) (lf 16040714439) (lf 16040714439)) (lf 3416479)) (node (node (lf 83417800140907063963435012) (lf 119855089664028) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 12416630936) (lf 131949717815408) (lf 12416630936) (lf 12416630936)) (node (lf 12765696388745191374874) (lf 8117360113933724549152) (lf 12765696388745191374874) (lf 12765696388745191374874)) (lf 3408183)) (node (node (lf 18143888187405) (lf 126452159528990) (lf 18143888187405) (lf 18143888187405)) (node (lf 140200551866543) (lf 8560081960708442816524) (lf 140200551866543) (lf 140200551866543)) (node (lf 108203214782563297027211302) (lf 8117504242315940200504) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3457387))) (node (node (node (lf 1597579) (lf 963870384875814966) (lf 1597579) (lf 1597579)) (node (lf 11342766245) (lf 837769594302578742) (lf 11342766245) (lf 11342766245)) (node (lf 13893198019) (lf 8117243013746342936596) (lf 13893198019) (lf 13893198019)) (lf 811091)) (node (node (lf 774698310208405636) (lf 8053309468) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 1450033) (lf 963883578277150798) (lf 1450033) (lf 1450033)) (node (lf 132506252353743) (lf 8117423158830949711894) (lf 132506252353743) (lf 132506252353743)) (lf 3211535)) (node (node (lf 963870386017198214) (lf 94566321848350) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 104466222637210) (lf 6936615359831718608908) (lf 104466222637210) (lf 104466222637210)) (node (lf 15101305051) (lf 7969849211738563002400) (lf 15101305051) (lf 15101305051)) (lf 3178821)) (node (node (lf 18144022421519) (lf 9371864818334892130348) (lf 18144022421519) (lf 18144022421519)) (node (lf 4094042145) (lf 8560226075896518934540) (lf 4094042145) (lf 4094042145)) (lf 893027) (lf 3416479))) (node (node (node (lf 581639) (lf 1035941173053407310) (lf 581639) (lf 581639)) (node (lf 12550791339) (lf 1144014369366966326) (lf 12550791339) (lf 12550791339)) (node (lf 114912724082829) (lf 6936804515414115024916) (lf 114912724082829) (lf 114912724082829)) (lf 66527500640313)) (node (node (lf 1187857) (lf 131948911951900) (lf 1187857) (lf 1187857)) (node (lf 1080961228892078224) (lf 1008923972329013334) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 14564237461) (lf 7674638252865355120666) (lf 14564237461) (lf 14564237461)) (lf 3162395)) (node (node (lf 14563877015) (lf 100063611633694) (lf 14563877015) (lf 14563877015)) (node (lf 4094074909) (lf 7674521151578461880332) (lf 4094074909) (lf 4094074909)) (node (lf 139653010899158) (lf 8117360117232259432486) (lf 139653010899158) (lf 139653010899158)) (lf 3490127)) (node (node (lf 2214846489) (lf 819750797746552878) (lf 2214846489) (lf 2214846489)) (node (lf 55530236715075) (lf 7231799294908138962958) (lf 55530236715075) (lf 55530236715075)) (lf 1941613) (lf 119855693643804))) (node (node (node (lf 1187973) (lf 1080983766262743130) (lf 1187973) (lf 1187973)) (node (lf 130304812916909) (lf 1008908579166224442) (lf 130304812916909) (lf 130304812916909)) (node (lf 8707854109071898083468) (lf 8117540251321749930004) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 8523817073)) (node (node (lf 11879456909) (lf 1144016568389681180) (lf 11879456909) (lf 11879456909)) (node (lf 93696104730988573316399126) (lf 1080983765658763354) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 118761685827734) (lf 8117423161029972967450) (lf 118761685827734) (lf 118761685827734)) (lf 3309861)) (node (node (lf 120409073868947) (lf 113258019799070) (lf 120409073868947) (lf 120409073868947)) (node (lf 4228341791) (lf 7305631306099873546252) (lf 4228341791) (lf 4228341791)) (node (lf 15101304993) (lf 7674692308155511570480) (lf 15101304993) (lf 15101304993)) (lf 3473755)) (node (node (lf 55528894341157) (lf 8855446057362144362542) (lf 55528894341157) (lf 55528894341157)) (node (lf 7896134315035445444742) (lf 6789122473134578204686) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 8523735119) (lf 102263507337246)))) (node (node (node (node (lf 286739) (lf 963865986829303854) (lf 286739) (lf 286739)) (node (lf 8486322024707295297670) (lf 981902372551442484) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 14027399365) (lf 8117414147233648443406) (lf 14027399365) (lf 14027399365)) (lf 132507057856721)) (node (node (lf 11476787339) (lf 1144040758115811430) (lf 11476787339) (lf 11476787339)) (node (lf 105015240155307) (lf 8855419052257054507084) (lf 105015240155307) (lf 105015240155307)) (node (lf 8781587041621250719886) (lf 6936723451720333836310) (lf 8781587041621250719886) (lf 8781587041621250719886)) (lf 3178761)) (node (node (lf 10268876947) (lf 123153624596508) (lf 10268876947) (lf 10268876947)) (node (lf 1531963) (lf 828740403405979662) (lf 1531963) (lf 1531963)) (node (lf 14832853195) (lf 7674674284960909033504) (lf 14832853195) (lf 14832853195)) (lf 3522871)) (node (node (lf 51129505521677) (lf 8322482206) (lf 51129505521677) (lf 51129505521677)) (node (lf 139650796044470) (lf 7674674273965792755724) (lf 139650796044470) (lf 139650796044470)) (node (lf 130857454854342) (lf 7969849227131725791292) (lf 130857454854342) (lf 130857454854342)) (lf 3391859))) (node (node (node (lf 7158066364012550996100) (lf 1144014369836744758) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11879653541) (lf 918834387863830582) (lf 11879653541) (lf 11879653541)) (node (lf 14698504331) (lf 7010456383720266088468) (lf 14698504331) (lf 14698504331)) (lf 8523817079)) (node (node (lf 918828891648401540) (lf 837764092583575580) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 7583703085) (lf 8855446074954330406990) (lf 7583703085) (lf 7583703085)) (node (lf 132505178579089) (lf 6789122479731647971354) (lf 132505178579089) (lf 132505178579089)) (lf 3178773)) (node (node (lf 2214797335) (lf 981880382318559262) (lf 2214797335) (lf 2214797335)) (node (lf 1548349) (lf 5682263784414951669772) (lf 1548349) (lf 1548349)) (node (lf 123160135155916) (lf 8117459193125526880288) (lf 123160135155916) (lf 123160135155916)) (lf 3342661)) (node (node (lf 34636696870935) (lf 9371909854331165917228) (lf 34636696870935) (lf 34636696870935)) (node (lf 466993) (lf 5682263785514463297550) (lf 466993) (lf 466993)) (lf 909355) (lf 3539325))) (node (node (node (lf 1630343) (lf 113258758340686) (lf 1630343) (lf 1630343)) (node (lf 1417261) (lf 8855364999165921312826) (lf 1417261) (lf 1417261)) (node (lf 130306155323589) (lf 7969822183543728963604) (lf 130306155323589) (lf 130306155323589)) (lf 1007707)) (node (node (lf 5435957263) (lf 918834384642424860) (lf 5435957263) (lf 5435957263)) (node (lf 3691405347) (lf 1080981566635507798) (lf 3691405347) (lf 3691405347)) (node (lf 1810581) (lf 7305739400187512029210) (lf 1810581) (lf 1810581)) (lf 3522845)) (node (node (lf 12416458905) (lf 1080966172666970142) (lf 12416458905) (lf 12416458905)) (node (lf 8389107741) (lf 6493947545257412608012) (lf 8389107741) (lf 8389107741)) (node (lf 53332555800657) (lf 8117396146029278461990) (lf 53332555800657) (lf 53332555800657)) (lf 3342673)) (node (node (lf 87046200935750735069642768) (lf 9371783754641110941742) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 11953940559313576148996) (lf 8117243010447808053262) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 7315693613) (lf 131948911755269))) (node (node (node (lf 1253521) (lf 119855693922394) (lf 1253521) (lf 1253521)) (node (lf 6936768500368374268044) (lf 9371981919621785370682) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 12322920481182758551566) (lf 6936669408524805292054) (lf 12322920481182758551566) (lf 12322920481182758551566)) (lf 8389599345)) (node (node (lf 14027202705) (lf 1080976068271767580) (lf 14027202705) (lf 14027202705)) (node (lf 104465954168998) (lf 1144034160576266330) (lf 104465954168998) (lf 104465954168998)) (node (lf 12691900403601495359512) (lf 8117504225823265783834) (lf 12691900403601495359512) (lf 12691900403601495359512)) (lf 3260711)) (node (node (lf 119859250946186) (lf 117656066375710) (lf 119859250946186) (lf 119859250946186)) (node (lf 8523341879) (lf 8560009903114404757516) (lf 8523341879) (lf 8523341879)) (node (lf 123709890961617) (lf 8117423173124600873008) (lf 123709890961617) (lf 123709890961617)) (lf 3514795)) (node (node (lf 774711505958748292) (lf 1080959576134516782) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 8486466157489704943750) (lf 7305631307199385174030) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 17114734831) (lf 117656670355486)))) (node (node (node (node (lf 1138821) (lf 95666438111278) (lf 1138821) (lf 1138821)) (node (lf 3825541159) (lf 1144034160575987764) (lf 3825541159) (lf 3825541159)) (node (lf 15638077641) (lf 7969849201842958352398) (lf 15638077641) (lf 15638077641)) (lf 1085498367919587536)) (node (node (lf 1155085) (lf 1144046255673950320) (lf 1155085) (lf 1155085)) (node (lf 105015240155279) (lf 1008918474770874444) (lf 105015240155279) (lf 105015240155279)) (node (lf 44535523155985) (lf 7010591492808599076886) (lf 44535523155985) (lf 44535523155985)) (lf 3293449)) (node (node (lf 84022336846697872777953286) (lf 126452159528988) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 94905178124558541550600218) (lf 936845486160740400) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1810525) (lf 7231970441589584003104) (lf 1810525) (lf 1810525)) (lf 3440955)) (node (node (lf 51131384569877) (lf 783720901484331052) (lf 51131384569877) (lf 51131384569877)) (node (lf 4228358193) (lf 8560136003903971360780) (lf 4228358193) (lf 4228358193)) (node (lf 66527500755045) (lf 8117540273311982485564) (lf 66527500755045) (lf 66527500755045)) (lf 3252619))) (node (node (node (lf 565253) (lf 102263507877946) (lf 565253) (lf 565253)) (node (lf 15637815465) (lf 981884782647132214) (lf 15637815465) (lf 15637815465)) (node (lf 44535388872717) (lf 6936696429023057936404) (lf 44535388872717) (lf 44535388872717)) (lf 8523800663)) (node (node (lf 81605370651179753903570950) (lf 94566321848348) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 132503030849681) (lf 113258020143182) (lf 132503030849681) (lf 132503030849681)) (node (lf 8855378520966094717072) (lf 7305631313796454940698) (lf 8855378520966094717072) (lf 8855378520966094717072)) (lf 3293461)) (node (node (lf 3825410069) (lf 95665833492510) (lf 3825410069) (lf 3825410069)) (node (lf 8389107771) (lf 7010429357724455305228) (lf 8389107771) (lf 8389107771)) (node (lf 15101255887) (lf 8560280130087163756576) (lf 15101255887) (lf 15101255887)) (lf 3260743)) (node (node (lf 10551816850933027127310) (lf 1008900882584829996) (lf 10551816850933027127310) (lf 10551816850933027127310)) (node (lf 1597507) (lf 7010429358823966933006) (lf 1597507) (lf 1597507)) (lf 109412288176133264657432618) (lf 3506559))) (node (node (node (lf 598033) (lf 981902375571374166) (lf 598033) (lf 598033)) (node (lf 90673421238059478307651596) (lf 963872583160873018) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 121509793800333) (lf 7674692292762348781588) (lf 121509793800333) (lf 121509793800333)) (lf 14020088513050138345532)) (node (node (lf 3288604689) (lf 100063880069148) (lf 3288604689) (lf 3288604689)) (node (lf 1499191) (lf 1008926171352268890) (lf 1499191) (lf 1499191)) (node (lf 48934106488855) (lf 7010609509406131847194) (lf 48934106488855) (lf 48934106488855)) (lf 3522847)) (node (node (lf 32437673631771) (lf 981896874993221662) (lf 32437673631771) (lf 32437673631771)) (node (lf 68723570745373) (lf 7674539165976971395084) (lf 68723570745373) (lf 68723570745373)) (node (lf 53332555735073) (lf 6936804530807277813808) (lf 53332555735073) (lf 53332555735073)) (lf 3178841)) (node (node (lf 15033704592) (lf 8855364992568851546158) (lf 15033704592) (lf 15033704592)) (node (lf 918844288368394372) (lf 6936669404126758780942) (lf 918844288368394372) (lf 918844288368394372)) (lf 16175177933) (lf 8926494748))) (node (node (node (lf 1646745) (lf 123154228772960) (lf 1646745) (lf 1646745)) (node (lf 8707709974640019669132) (lf 102262903865402) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 114912858300559) (lf 7674539171474529533974) (lf 114912858300559) (lf 114912858300559)) (lf 1024113)) (node (node (lf 1812111379) (lf 1080977167783411740) (lf 1812111379) (lf 1812111379)) (node (lf 3825655861) (lf 123153624793184) (lf 3825655861) (lf 3825655861)) (node (lf 14564384921) (lf 6789140497428692369440) (lf 14564384921) (lf 14564384921)) (lf 3391789)) (node (node (lf 33537319477275) (lf 119855089664030) (lf 33537319477275) (lf 33537319477275)) (node (lf 34638576148511) (lf 8117306059743079727116) (lf 34638576148511) (lf 34638576148511)) (node (lf 843875) (lf 8560280138883256778800) (lf 843875) (lf 843875)) (lf 3424615)) (node (node (lf 1368103) (lf 1144009971320455214) (lf 1368103) (lf 1368103)) (node (lf 5973286983) (lf 6493992582353198022670) (lf 5973286983) (lf 5973286983)) (lf 16040911055) (lf 123154228576286))))) (node (node (node (node (node (lf 286725) (lf 9060679710) (lf 286725) (lf 286725)) (node (lf 88859811120682653817520134) (lf 100063611633716) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 5973352521) (lf 7674638246268285353998) (lf 5973352521) (lf 5973352521)) (lf 1974385)) (node (node (lf 1812045835) (lf 8926494820) (lf 1812045835) (lf 1812045835)) (node (lf 34637904994319) (lf 927853681478058060) (lf 34637904994319) (lf 34637904994319)) (node (lf 13893198023) (lf 6936696430122569564182) (lf 13893198023) (lf 13893198023)) (lf 925793)) (node (node (lf 10403111059) (lf 117656066375708) (lf 10403111059) (lf 10403111059)) (node (lf 94300641405253634983526424) (lf 1080990362460094566) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 1008925627905540248) (lf 6789194540624220913696) (lf 1008925627905540248) (lf 1008925627905540248)) (lf 3522863)) (node (node (lf 33537051025421) (lf 8322318366) (lf 33537051025421) (lf 33537051025421)) (node (lf 69823216607263) (lf 7231916387398939181068) (lf 69823216607263) (lf 69823216607263)) (node (lf 57731273252903) (lf 8560136028093227171896) (lf 57731273252903) (lf 57731273252903)) (lf 3359083))) (node (node (node (lf 1335431) (lf 139646903238708) (lf 1335431) (lf 1335431)) (node (lf 3825606697) (lf 8322482228) (lf 3825606697) (lf 3825606697)) (node (lf 13893214411) (lf 6789077440436839301140) (lf 13893214411) (lf 13893214411)) (lf 1085497268139327664)) (node (node (lf 81000834017446539126980612) (lf 139646903238780) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 8781442908838841073806) (lf 1144026463994871884) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 101553901350691461164236816) (lf 8117414151631694954518) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (lf 3260685)) (node (node (lf 819738705199775878) (lf 139646433460252) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 103916399583387) (lf 5682236762817187397644) (lf 103916399583387) (lf 103916399583387)) (node (lf 68725718605853) (lf 7231979448788838760480) (lf 68725718605853) (lf 68725718605853)) (lf 3408193)) (node (node (lf 18144022454295) (lf 819749698503360556) (lf 18144022454295) (lf 18144022454295)) (node (lf 4094107697) (lf 8117459182130410602508) (lf 4094107697) (lf 4094107697)) (node (lf 128108541313192) (lf 8117540274411494113342) (lf 128108541313192) (lf 128108541313192)) (lf 3219847))) (node (node (node (lf 122887) (lf 112159246745676) (lf 122887) (lf 122887)) (node (lf 11745468587) (lf 1080963974449463350) (lf 11745468587) (lf 11745468587)) (node (lf 100344827939107644646129676) (lf 7674638249566820237332) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 8121032793)) (node (node (lf 7600842263877932630150) (lf 102258474123292) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 8855234388183685070992) (lf 981902374833176662) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 1810649) (lf 8117315074638915878938) (lf 1810649) (lf 1810649)) (lf 3277079)) (node (node (lf 10268893333) (lf 8321925150) (lf 10268893333) (lf 10268893333)) (node (lf 68723570860077) (lf 6789077436038792790028) (lf 68723570860077) (lf 68723570860077)) (node (lf 17114521807) (lf 8117414159328276348964) (lf 17114521807) (lf 17114521807)) (lf 3408207)) (node (node (lf 18144022470673) (lf 819750793317351470) (lf 18144022470673) (lf 18144022470673)) (node (lf 13624713411) (lf 6789077437138304417806) (lf 13624713411) (lf 13624713411)) (lf 1958059) (lf 112159112134684))) (node (node (node (lf 1187975) (lf 117656670666838) (lf 1187975) (lf 1187975)) (node (lf 103915460059277) (lf 9371927876426256826426) (lf 103915460059277) (lf 103915460059277)) (node (lf 8707800064226900869260) (lf 8117459186528457113620) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 8523849849)) (node (node (lf 11879456911) (lf 1080966172666970140) (lf 11879456911) (lf 11879456911)) (node (lf 93696104730989123407855654) (lf 1035947769116541018) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 14564384919) (lf 8117414153830718210074) (lf 14564384919) (lf 14564384919)) (lf 3326241)) (node (node (lf 50031738740763) (lf 1035941170838618142) (lf 50031738740763) (lf 50031738740763)) (node (lf 1564735) (lf 6789122472035066576908) (lf 1564735) (lf 1564735)) (node (lf 6510223393) (lf 7010609521500759752752) (lf 6510223393) (lf 6510223393)) (lf 3359067)) (node (node (lf 11208532131) (lf 8855419035764380090414) (lf 11208532131) (lf 11208532131)) (node (lf 98531217785703672605851654) (lf 8117261024846317568014) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 8523735143) (lf 95666571690014)))) (node (node (node (node (lf 155659) (lf 94566926450732) (lf 155659) (lf 155659)) (node (lf 8486285992611741450374) (lf 102262634922036) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 14027399367) (lf 8117396132835138928654) (lf 14027399367) (lf 14027399367)) (lf 132507192074449)) (node (node (lf 11476770955) (lf 126452897874022) (lf 11476770955) (lf 11476770955)) (node (lf 91277957943850287122169870) (lf 963882478497087564) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 13893165199) (lf 7674566193072293806102) (lf 13893165199) (lf 13893165199)) (lf 3514795)) (node (node (lf 10182728842672787832836) (lf 1144034160575987740) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 101717040758936) (lf 1144046255204139120) (lf 101717040758936) (lf 101717040758936)) (node (lf 12765696388745191309338) (lf 6936804522011184791584) (lf 12765696388745191309338) (lf 12765696388745191309338)) (lf 3424567)) (node (node (lf 33537319477269) (lf 131949449314334) (lf 33537319477269) (lf 33537319477269)) (node (lf 140200551833775) (lf 6936804511016068513804) (lf 140200551833775) (lf 140200551833775)) (node (lf 131407277777095) (lf 8117540271112959230008) (lf 131407277777095) (lf 131407277777095)) (lf 3506539))) (node (node (node (lf 1335443) (lf 100064484589622) (lf 1335443) (lf 1335443)) (node (lf 11879653543) (lf 9371783759039157452854) (lf 11879653543) (lf 11879653543)) (node (lf 14698537163) (lf 5903651739295679725588) (lf 14698537163) (lf 14698537163)) (lf 811059)) (node (node (lf 918813498284261508) (lf 8321744924) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 3288719405) (lf 8855419053356566134862) (lf 3288719405) (lf 3288719405)) (node (lf 132505178595473) (lf 8117540252421261557782) (lf 132505178595473) (lf 132505178595473)) (lf 3244303)) (node (node (lf 963870385950048390) (lf 837765192095219742) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 855787295844155546) (lf 7010402336126691033100) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 123709890977997) (lf 8117423164328507850784) (lf 123709890977997) (lf 123709890977997)) (lf 3195205)) (node (node (lf 34636831121431) (lf 927836089292013612) (lf 34636831121431) (lf 34636831121431)) (node (lf 499761) (lf 8117540246923703418892) (lf 499761) (lf 499761)) (lf 1007725) (lf 3441021))) (node (node (node (lf 1171591) (lf 1080977169192976462) (lf 1171591) (lf 1171591)) (node (lf 11745452171) (lf 8486421110491804434490) (lf 11745452171) (lf 11745452171)) (node (lf 112713566560397) (lf 7010591491709087449108) (lf 112713566560397) (lf 112713566560397)) (lf 13872496543862660726840)) (node (node (lf 1140973581) (lf 8053489692) (lf 1140973581) (lf 1140973581)) (node (lf 3691421747) (lf 117656066490454) (lf 3691421747) (lf 3691421747)) (node (lf 1777813) (lf 8117360110635189665818) (lf 1777813) (lf 1777813)) (lf 3244315)) (node (node (lf 10805780629) (lf 100063880069150) (lf 10805780629) (lf 10805780629)) (node (lf 8389107765) (lf 7969669056758351577100) (lf 8389107765) (lf 8389107765)) (node (lf 139653010899150) (lf 8560081975002093977638) (lf 139653010899150) (lf 139653010899150)) (lf 3539279)) (node (node (lf 2214846481) (lf 819750798014988334) (lf 2214846481) (lf 2214846481)) (node (lf 55530505183301) (lf 7305586271203111387150) (lf 55530505183301) (lf 55530505183301)) (lf 7584194637) (lf 123154228576284))) (node (node (node (lf 1253509) (lf 1080983766396960858) (lf 1253509) (lf 1253509)) (node (lf 130304007577741) (lf 102262903701562) (lf 130304007577741) (lf 130304007577741)) (node (lf 1695823) (lf 8560262109091584475156) (lf 1695823) (lf 1695823)) (lf 1040505)) (node (node (lf 14026940557) (lf 927853678659469340) (lf 14026940557) (lf 14026940557)) (node (lf 105015777091751) (lf 9372026973210245202010) (lf 105015777091751) (lf 105015777091751)) (node (lf 1777753) (lf 8117450182627737239578) (lf 1777753) (lf 1777753)) (lf 3162407)) (node (node (lf 102264984453258) (lf 981902372551442462) (lf 102264984453258) (lf 102264984453258)) (node (lf 8523341883) (lf 7674566187574735667212) (lf 8523341883) (lf 8523341883)) (node (lf 15101272273) (lf 7969840213335401267248) (lf 15101272273) (lf 15101272273)) (lf 3490139)) (node (node (lf 88253503491431971867082756) (lf 1008901982096457774) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 8486430125394151096454) (lf 6936696425724523053070) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 8523735087) (lf 112159112134686)))) (node (node (node (node (lf 548883) (lf 1035923580867362862) (lf 548883) (lf 548883)) (node (lf 1384489) (lf 117655797940276) (lf 1384489) (lf 1384489)) (node (lf 14564270277) (lf 7231979438893234110478) (lf 14564270277) (lf 14564270277)) (lf 132507057856689)) (node (node (lf 13624270987) (lf 131949449314309) (lf 13624270987) (lf 13624270987)) (node (lf 97318524510351) (lf 981896877006602316) (lf 97318524510351) (lf 97318524510351)) (node (lf 1712209) (lf 8117315072439892623382) (lf 1712209) (lf 1712209)) (lf 3211529)) (node (node (lf 83572884127876) (lf 8053882908) (lf 83572884127876) (lf 83572884127876)) (node (lf 34638576115755) (lf 828740405016592398) (lf 34638576115755) (lf 34638576115755)) (node (lf 14832853147) (lf 7969822190140798730272) (lf 14832853147) (lf 14832853147)) (lf 3309881)) (node (node (lf 51131384602653) (lf 139646433427486) (lf 51131384602653) (lf 51131384602653)) (node (lf 139650796044462) (lf 8117396131735627300876) (lf 139650796044462) (lf 139650796044462)) (node (lf 130857454854310) (lf 8117423179721670639676) (lf 130857454854310) (lf 130857454854310)) (lf 3424627))) (node (node (node (lf 106501) (lf 963872583764852794) (lf 106501) (lf 106501)) (node (lf 12416524453) (lf 927841586850152502) (lf 12416524453) (lf 12416524453)) (node (lf 8043708269824413548682) (lf 7674539170375017906196) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 8121147479)) (node (node (lf 43432789811215) (lf 963864884028997660) (lf 43432789811215) (lf 43432789811215)) (node (lf 91882494582086001678942224) (lf 1008919574282502222) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 132506252353737) (lf 6936696432321592819738) (lf 132506252353737) (lf 132506252353737)) (lf 3195157)) (node (node (lf 3825410071) (lf 1035923578652311582) (lf 3825410071) (lf 3825410071)) (node (lf 4094124085) (lf 5903624713299868942348) (lf 4094124085) (lf 4094124085)) (node (lf 15101288663) (lf 7969930276531855818784) (lf 15101288663) (lf 15101288663)) (lf 3162439)) (node (node (lf 34636696870927) (lf 981879284820557868) (lf 34636696870927) (lf 34636696870927)) (node (lf 466977) (lf 5903624714399380570126) (lf 466977) (lf 466977)) (lf 811083) (lf 3383707))) (node (node (node (lf 598023) (lf 113258624155726) (lf 598023) (lf 598023)) (node (lf 26941055082509) (lf 8486466146488078221370) (lf 26941055082509) (lf 26941055082509)) (node (lf 114912724033677) (lf 8117396136133673811988) (lf 114912724033677) (lf 114912724033677)) (lf 1007675)) (node (node (lf 2214731789) (lf 927841584031383580) (lf 2214731789) (lf 2214731789)) (node (lf 31339638464533) (lf 117656066654294) (lf 31339638464533) (lf 31339638464533)) (node (lf 1613973) (lf 7969822186842263846938) (lf 1613973) (lf 1613973)) (lf 3408159)) (node (node (lf 14563942553) (lf 102262634922014) (lf 14563942553) (lf 14563942553)) (node (lf 33538661785629) (lf 6789095450437302304780) (lf 33538661785629) (lf 33538661785629)) (node (lf 6510321753) (lf 8560118003799113007142) (lf 6510321753) (lf 6510321753)) (lf 3424599)) (node (node (lf 10805772432) (lf 8855355985369596788782) (lf 10805772432) (lf 10805772432)) (node (lf 11953940561512800755716) (lf 5903651735997144842254) (lf 11953940561512800755716) (lf 11953940561512800755716)) (lf 8389501005) (lf 131950321729564))) (node (node (node (lf 1384593) (lf 119855828140122) (lf 1384593) (lf 1384593)) (node (lf 8707709976289488486564) (lf 1080966173204283450) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 12322920481182758518798) (lf 7010456384819777716246) (lf 12322920481182758518798) (lf 12322920481182758518798)) (lf 8389599329)) (node (node (lf 7674638256168252850316) (lf 112158239719452) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 104465954168982) (lf 1080987063925211232) (lf 104465954168982) (lf 104465954168982)) (node (lf 103972048137830297584074776) (lf 8560226083593100328986) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (lf 3309863)) (node (node (lf 981886983751221386) (lf 1144031961552699422) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 4228243487) (lf 6936714439023520940044) (lf 4228243487) (lf 4228243487)) (node (lf 123709890896033) (lf 7674728336952530599984) (lf 123709890896033) (lf 123709890896033)) (lf 3375461)) (node (node (lf 92370051022980) (lf 1080959576402952238) (lf 92370051022980) (lf 92370051022980)) (node (lf 1646665) (lf 7674566188674247294990) (lf 1646665) (lf 1646665)) (lf 16175194319) (lf 117656804573214)))) (node (node (node (node (lf 1204357) (lf 95666572329006) (lf 1204357) (lf 1204357)) (node (lf 7046766631) (lf 123153356161076) (lf 7046766631) (lf 7046766631)) (node (lf 15638143177) (lf 8117423154432903200782) (lf 15638143177) (lf 15638143177)) (lf 1085498367919587504)) (node (node (lf 24740957921293) (lf 8926494840) (lf 24740957921293) (lf 24740957921293)) (node (lf 131403519221903) (lf 1144026463994675276) (lf 131403519221903) (lf 131403519221903)) (node (lf 62128917192721) (lf 7969822184643240591382) (lf 62128917192721) (lf 62128917192721)) (lf 3326217)) (node (node (lf 84023517438318590189256710) (lf 131949449314332) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 94905178115550791936065562) (lf 936845487771353136) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 53332555817037) (lf 7674692299359418548256) (lf 53332555817037) (lf 53332555817037)) (lf 3473723)) (node (node (lf 51131384569869) (lf 94566321913900) (lf 51131384569869) (lf 51131384569869)) (node (lf 4228325425) (lf 7674701295563557027852) (lf 4228325425) (lf 4228325425)) (node (lf 57731273498697) (lf 8560262131081817030716) (lf 57731273498697) (lf 57731273498697)) (lf 3408249))) (node (node (node (lf 1155205) (lf 102263642095674) (lf 1155205) (lf 1155205)) (node (lf 15637881001) (lf 1008906380142968886) (lf 15637881001) (lf 15637881001)) (node (lf 51132727140365) (lf 7010483405318030360596) (lf 51132727140365) (lf 51132727140365)) (lf 8523800631)) (node (node (lf 81605370723237347941498886) (lf 918829986595848220) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 132503030833321) (lf 1144027563506466894) (lf 132503030833321) (lf 132503030833321)) (node (lf 8855446076609906933904) (lf 7674566195271317061658) (lf 8855446076609906933904) (lf 8855446076609906933904)) (lf 3326229)) (node (node (lf 5972893717) (lf 1144009971319816222) (lf 5972893717) (lf 5972893717)) (node (lf 33539064504365) (lf 7674512144379207122956) (lf 33539064504365) (lf 33539064504365)) (node (lf 17114603735) (lf 6789149506826970382372) (lf 17114603735) (lf 17114603735)) (lf 3293511)) (node (node (lf 10551816850933027094542) (lf 94566053871660) (lf 10551816850933027094542) (lf 10551816850933027094542)) (node (lf 4765294659) (lf 7674512145478718750734) (lf 4765294659) (lf 4765294659)) (lf 1958125) (lf 3539327))) (node (node (node (lf 335897) (lf 1035945571099918422) (lf 335897) (lf 335897)) (node (lf 90673421238057828838834188) (lf 8486484160886587736122) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 130305886822541) (lf 7969840197942238478356) (lf 130305886822541) (lf 130305886822541)) (lf 2089087)) (node (node (lf 5436088337) (lf 918836583665713180) (lf 5436088337) (lf 5436088337)) (node (lf 34638441930791) (lf 119854821310554) (lf 34638441930791) (lf 34638441930791)) (node (lf 12618104419557713788998) (lf 7231970438291049119770) (lf 12618104419557713788998) (lf 12618104419557713788998)) (lf 3178785)) (node (node (lf 50029859676187) (lf 1080976068271767582) (lf 50029859676187) (lf 50029859676187)) (node (lf 12685099180) (lf 7969687071156861091852) (lf 12685099180) (lf 12685099180)) (node (lf 6510321697) (lf 7010591507102250238000) (lf 6510321697) (lf 6510321697)) (lf 3211609)) (node (node (lf 123156108083344) (lf 927837189072076846) (lf 123156108083344) (lf 123156108083344)) (node (lf 1630279) (lf 7010456380421731205134) (lf 1630279) (lf 1630279)) (lf 16175177901) (lf 9060712476))) (node (node (node (lf 1646761) (lf 123154228805728) (lf 1646761) (lf 1646761)) (node (lf 8707709976289488437388) (lf 1144016568390189114) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14027448519) (lf 7969687076654419230742) (lf 14027448519) (lf 14027448519)) (lf 1024097)) (node (node (lf 3422724115) (lf 113257751363612) (lf 3422724115) (lf 3422724115)) (node (lf 66524279136309) (lf 1144037459111116896) (lf 66524279136309) (lf 66524279136309)) (node (lf 123709622509769) (lf 7010501426313609642016) (lf 123709622509769) (lf 123709622509769)) (lf 3457325)) (node (node (lf 51129505521691) (lf 1144034160575987742) (lf 51129505521691) (lf 51129505521691)) (node (lf 34638576082975) (lf 7674593209172499939340) (lf 34638576082975) (lf 34638576082975)) (node (lf 57731139018789) (lf 7010609525898806263864) (lf 57731139018789) (lf 57731139018789)) (lf 3457383)) (node (node (lf 30239724216359) (lf 927841584031383604) (lf 30239724216359) (lf 30239724216359)) (node (lf 7047028807) (lf 7674584203072756809742) (lf 7047028807) (lf 7047028807)) (lf 16040911023) (lf 126452897726494))))) (node (node (node (node (node (lf 548869) (lf 8926494750) (lf 548869) (lf 548869)) (node (lf 88859811120685952419553286) (lf 100063880069172) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 7047094345) (lf 8117360104038119899150) (lf 7047094345) (lf 7047094345)) (lf 7584161873)) (node (node (lf 1812062219) (lf 139646903238756) (lf 1812062219) (lf 1812062219)) (node (lf 34637770711055) (lf 927853681746493516) (lf 34637770711055) (lf 34637770711055)) (node (lf 113813078204559) (lf 7010483406417541988374) (lf 113813078204559) (lf 113813078204559)) (lf 3162371)) (node (node (lf 84672462880915) (lf 1080983764853276700) (lf 84672462880915) (lf 84672462880915)) (node (lf 101717040758936) (lf 1080990362728530022) (lf 101717040758936) (lf 101717040758936)) (node (lf 1794139) (lf 6936768493214165762080) (lf 1794139) (lf 1794139)) (lf 3309873)) (node (node (lf 51129237069837) (lf 1080990361923141662) (lf 51129237069837) (lf 51129237069837)) (node (lf 105015911309487) (lf 7674638245168773726220) (lf 105015911309487) (lf 105015911309487)) (node (lf 108203214782563847118798918) (lf 8117423177522647384120) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3391851))) (node (node (node (lf 1204363) (lf 837769595174993974) (lf 1204363) (lf 1204363)) (node (lf 7046832169) (lf 139646433427508) (lf 7046832169) (lf 7046832169)) (node (lf 14698520779) (lf 6936651393026784149524) (lf 14698520779) (lf 14698520779)) (lf 974931)) (node (node (lf 81000834017453136398098436) (lf 139647037456508) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 8781505959783715651726) (lf 8855401038958056620110) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 132505178595533) (lf 7674701301061115166742) (lf 132505178595533) (lf 132505178595533)) (lf 3293453)) (node (node (lf 963853893275631750) (lf 927836086473162782) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 105015911211163) (lf 5903597691702104670220) (lf 105015911211163) (lf 105015911211163)) (node (lf 68725987057693) (lf 7305766425083811184672) (lf 68725987057693) (lf 68725987057693)) (lf 3522881)) (node (node (lf 18144022454287) (lf 837764097012875308) (lf 18144022454287) (lf 18144022454287)) (node (lf 4094107681) (lf 7969930265536739541004) (lf 4094107681) (lf 4094107681)) (node (lf 1080992019110232232) (lf 8117540284307098763344) (lf 1080992019110232232) (lf 1080992019110232232)) (lf 3375485))) (node (node (node (lf 188423) (lf 1144026464464650316) (lf 188423) (lf 188423)) (node (lf 11611234467) (lf 100063880609846) (lf 11611234467) (lf 11611234467)) (node (lf 114912724082885) (lf 8117360107336654782484) (lf 114912724082885) (lf 114912724082885)) (lf 8121032761)) (node (node (lf 927837190414786694) (lf 112155286732828) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 1080961229026328720) (lf 9371927891819419615318) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 14832836757) (lf 6936768489915630878746) (lf 14832836757) (lf 14832836757)) (lf 3293463)) (node (node (lf 10805780631) (lf 837769590141796382) (lf 10805780631) (lf 10805780631)) (node (lf 68723570860061) (lf 6936651388628737638412) (lf 68723570860061) (lf 68723570860061)) (node (lf 1144037465285902542) (lf 6789194543922755797030) (lf 1144037465285902542) (lf 1144037465285902542)) (lf 3440975)) (node (node (lf 2214846493) (lf 95665565106222) (lf 2214846493) (lf 2214846493)) (node (lf 13624729795) (lf 6936651389728249266190) (lf 13624729795) (lf 13624729795)) (lf 1663147) (lf 113258757996572))) (node (node (node (lf 1253511) (lf 117656804884566) (lf 1253511) (lf 1253511)) (node (lf 103915728511141) (lf 8486511182484352008250) (lf 103915728511141) (lf 103915728511141)) (node (lf 8707854109071898132620) (lf 8117504222524730900500) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 8523849825)) (node (node (lf 14026940559) (lf 102262634922012) (lf 14026940559) (lf 14026940559)) (node (lf 93696104730989123407855638) (lf 1035947769384976474) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 119311441649815) (lf 7305766421785276301338) (lf 119311441649815) (lf 119311441649815)) (lf 3227941)) (node (node (lf 85231410240267290920763402) (lf 1080977167783411742) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 4228341815) (lf 6936696424625011425292) (lf 4228341815) (lf 4228341815)) (node (lf 15101305049) (lf 7231970450385677025328) (lf 15101305049) (lf 15101305049)) (lf 3391835)) (node (node (lf 11476967587) (lf 981880384332185646) (lf 11476967587) (lf 11476967587)) (node (lf 98531217821732469624815622) (lf 6125039686479826386958) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 7449927759) (lf 100064484048926)))) (node (node (node (node (lf 286731) (lf 94566926483500) (lf 286731) (lf 286731)) (node (lf 8486322021408760414342) (lf 102262903357492) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 14564270279) (lf 7010609502809062080526) (lf 14564270279) (lf 14564270279)) (lf 132507192074417)) (node (node (lf 13624254603) (lf 126452763689062) (lf 13624254603) (lf 13624254603)) (node (lf 91277957943850287122137102) (lf 963882478765523020) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 131405532684431) (lf 7969714098252183502870) (lf 131405532684431) (lf 131405532684431)) (lf 3547567)) (node (node (lf 10182836929063844724740) (lf 1080987063388209180) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 101717040758936) (lf 1144046255204171888) (lf 101717040758936) (lf 101717040758936)) (node (lf 104576584816600607743361050) (lf 7010591498306157215776) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 3473719)) (node (node (lf 51129505521685) (lf 131949717749790) (lf 51129505521685) (lf 51129505521685)) (node (lf 105015844192430) (lf 7010591487311040937996) (lf 105015844192430) (lf 105015844192430)) (node (lf 131407277777063) (lf 7305766440476973973564) (lf 131407277777063) (lf 131407277777063)) (lf 3285391))) (node (node (node (lf 1597587) (lf 100064484622390) (lf 1597587) (lf 1597587)) (node (lf 12416524455) (lf 8043699250522946633782) (lf 12416524455) (lf 12416524455)) (node (lf 13893197963) (lf 6789095454835348815892) (lf 13893197963) (lf 13893197963)) (lf 679987)) (node (node (lf 7527046280383705464964) (lf 139646432690204) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 3288719401) (lf 981897976518230094) (lf 3288719401) (lf 3288719401)) (node (lf 132505178579145) (lf 6125039693076896153626) (lf 132505178579145) (lf 132505178579145)) (lf 3260687)) (node (node (lf 1253401) (lf 927837185984806942) (lf 1253401) (lf 1253401)) (node (lf 103366643761306) (lf 7674485122781442850828) (lf 103366643761306) (lf 103366643761306)) (node (lf 14832853197) (lf 8560145022098342395936) (lf 14832853197) (lf 14832853197)) (lf 3227973)) (node (node (lf 34636831121423) (lf 927836089560449068) (lf 34636831121423) (lf 34636831121423)) (node (lf 499745) (lf 8560280119092047478796) (lf 499745) (lf 499745)) (lf 893003) (lf 3473789))) (node (node (node (lf 1237127) (lf 1080977169327194190) (lf 1237127) (lf 1237127)) (node (lf 12550758563) (lf 918836586618650682) (lf 12550758563) (lf 12550758563)) (node (lf 121509793849485) (lf 7305739396888977145876) (lf 121509793849485) (lf 121509793849485)) (lf 1024123)) (node (node (lf 2214731791) (lf 8321925148) (lf 2214731791) (lf 2214731791)) (node (lf 3959857203) (lf 8855473100950141190230) (lf 3959857203) (lf 3959857203)) (node (lf 1810629) (lf 8560081968405024210970) (lf 1810629) (lf 1810629)) (lf 3375389)) (node (node (lf 12416393365) (lf 1144014369366392862) (lf 12416393365) (lf 12416393365)) (node (lf 4094009373) (lf 8117243009348296425484) (lf 4094009373) (lf 4094009373)) (node (lf 139652608213198) (lf 6936804525309719674918) (lf 139652608213198) (lf 139652608213198)) (lf 3178833)) (node (node (lf 6509830175) (lf 837765196256067630) (lf 6509830175) (lf 6509830175)) (node (lf 11953832472922519257092) (lf 7674521152677973508110) (lf 11953832472922519257092) (lf 11953832472922519257092)) (lf 8389501029) (lf 123154362794012))) (node (node (node (lf 1384581) (lf 119855693889626) (lf 1384581) (lf 1384581)) (node (lf 130303739076749) (lf 8855473085556978401338) (lf 130303739076749) (lf 130303739076749)) (node (lf 44535523106831) (lf 5903651740395191353366) (lf 44535523106831) (lf 44535523106831)) (lf 1040497)) (node (node (lf 11879587985) (lf 963882476215304220) (lf 11879587985) (lf 11879587985)) (node (lf 105015777091735) (lf 119855089909850) (lf 105015777091735) (lf 105015777091735)) (node (lf 66526963769431) (lf 8117459189826991996954) (lf 66526963769431) (lf 66526963769431)) (lf 3211559)) (node (node (lf 119857170497674) (lf 1080981565829988382) (lf 119857170497674) (lf 119857170497674)) (node (lf 4228309039) (lf 7969714092754625363980) (lf 4228309039) (lf 4228309039)) (node (lf 15101272225) (lf 8117414165925346115632) (lf 15101272225) (lf 15101272225)) (lf 3539291)) (node (node (lf 88255274378863047984037892) (lf 8855473078959908634670) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8486466154191170060422) (lf 7010483402019495477262) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 7449731119) (lf 113258623778846)))) (node (node (node (node (lf 548899) (lf 1080959577006932014) (lf 548899) (lf 548899)) (node (lf 2751782949) (lf 119854821228596) (lf 2751782949) (lf 2751782949)) (node (lf 15638012101) (lf 7305766415188206534670) (lf 15638012101) (lf 15638012101)) (lf 132507057660081)) (node (node (lf 11476885643) (lf 131949449314311) (lf 11476885643) (lf 11476885643)) (node (lf 105015240155303) (lf 981896877275037772) (lf 105015240155303) (lf 105015240155303)) (node (lf 53331750412365) (lf 6936768487716607623190) (lf 53331750412365) (lf 53331750412365)) (lf 3227913)) (node (node (lf 1237015) (lf 1080990361923141660) (lf 1237015) (lf 1237015)) (node (lf 94905178124558541550665770) (lf 882783598934523918) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 14698504347) (lf 8117396142730743578656) (lf 14698504347) (lf 14698504347)) (lf 3359035)) (node (node (lf 33537050976269) (lf 139646433460254) (lf 33537050976269) (lf 33537050976269)) (node (lf 139650796011694) (lf 7674692288364302270476) (lf 139650796011694) (lf 139650796011694)) (node (lf 130857387475110) (lf 7969930291925018607676) (lf 130857387475110) (lf 130857387475110)) (lf 3473779))) (node (node (node (lf 172037) (lf 1080966174076698682) (lf 172037) (lf 172037)) (node (lf 15637749925) (lf 963870383869182006) (lf 15637749925) (lf 15637749925)) (node (lf 1679437) (lf 8117261028144852451348) (lf 1679437) (lf 1679437)) (lf 8121147447)) (node (node (lf 43433863667727) (lf 1035922479140667420) (lf 43433863667727) (lf 43433863667727)) (node (lf 132503030849709) (lf 1080977168320561230) (lf 132503030849709) (lf 132503030849709)) (node (lf 132506252353681) (lf 7010483408616565243930) (lf 132506252353681) (lf 132506252353681)) (lf 3227925)) (node (node (lf 5972893719) (lf 1080959575597105182) (lf 5972893719) (lf 5972893719)) (node (lf 4094124077) (lf 6789068428839538032652) (lf 4094124077) (lf 4094124077)) (node (lf 15101288655) (lf 8117504229121800667168) (lf 15101288655) (lf 15101288655)) (lf 3211591)) (node (node (lf 34636696838159) (lf 981879285088993324) (lf 34636696838159) (lf 34636696838159)) (node (lf 401441) (lf 6789068429939049660430) (lf 401441) (lf 401441)) (lf 811051) (lf 3408255))) (node (node (node (lf 598021) (lf 113258758373454) (lf 598021) (lf 598021)) (node (lf 33538124849165) (lf 8855401027962940342330) (lf 33538124849165) (lf 33538124849165)) (node (lf 121510062301325) (lf 8560117993903508357140) (lf 121510062301325) (lf 121510062301325)) (lf 8389501021)) (node (node (lf 3288473613) (lf 963870381587218460) (lf 3288473613) (lf 3288473613)) (node (lf 33538661720085) (lf 1144031961552978006) (lf 33538661720085) (lf 33538661720085)) (node (lf 120960776175764) (lf 8117396139432208695322) (lf 120960776175764) (lf 120960776175764)) (lf 3473695)) (node (node (lf 14564139161) (lf 102262903357470) (lf 14564139161) (lf 14564139161)) (node (lf 68723570810925) (lf 6936669403027247153164) (lf 68723570810925) (lf 68723570810925)) (node (lf 53332555800609) (lf 7010609516003201613862) (lf 53332555800609) (lf 53332555800609)) (lf 3473751)) (node (node (lf 123156108083344) (lf 918829989548884014) (lf 123156108083344) (lf 123156108083344)) (node (lf 13758931139) (lf 6493947546356924235790) (lf 13758931139) (lf 13758931139)) (lf 8389500973) (lf 131948911755271))) (node (node (node (lf 1646737) (lf 1144034161046044762) (lf 1646737) (lf 1646737)) (node (lf 8707655931444491223180) (lf 1080966173472718906) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 12322920480632667160590) (lf 7231817313704694988822) (lf 12322920480632667160590) (lf 12322920480632667160590)) (lf 1024121)) (node (node (lf 1204243) (lf 112158508154908) (lf 1204243) (lf 1204243)) (node (lf 101167352037526) (lf 1080987064193646688) (lf 101167352037526) (lf 101167352037526)) (node (lf 12691900407449987383320) (lf 8117540254620284813338) (lf 12691900407449987383320) (lf 12691900407449987383320)) (lf 3326247)) (node (node (lf 18143888236565) (lf 1080983764853276702) (lf 18143888236565) (lf 18143888236565)) (node (lf 8523341871) (lf 7231862344203410636812) (lf 8523341871) (lf 8523341871)) (node (lf 1013430876934635680) (lf 8117450194722365145136) (lf 1013430876934635680) (lf 1013430876934635680)) (lf 3457381)) (node (node (lf 94569074278532) (lf 95665834098734) (lf 94569074278532) (lf 94569074278532)) (node (lf 4899528773) (lf 7969714093854136991758) (lf 4899528773) (lf 4899528773)) (lf 16175194287) (lf 119855693643806)))) (node (node (node (node (lf 1335429) (lf 100064484048948) (lf 1335429) (lf 1335429)) (node (lf 3288670245) (lf 123153624596532) (lf 3288670245) (lf 3288670245)) (node (lf 5302231115) (lf 7674728318260832927758) (lf 5302231115) (lf 5302231115)) (lf 8892402629997261095088)) (node (node (lf 42334217805837) (lf 9060712568) (lf 42334217805837) (lf 42334217805837)) (node (lf 96218744414351) (lf 8855473095452583051340) (lf 96218744414351) (lf 96218744414351)) (node (lf 101553310987325458780586000) (lf 8117396137233185439766) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 3178765)) (node (node (lf 84023517546404981246148614) (lf 131949717749788) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 94905178124557991190806554) (lf 990893079735795768) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 68725987057755) (lf 7969840204539308245024) (lf 68725987057755) (lf 68725987057755)) (lf 3506491)) (node (node (lf 85837127663781805736280084) (lf 1144008871808237612) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 516153) (lf 8117423153333391573004) (lf 516153) (lf 516153)) (node (lf 108807751488355205487591464) (lf 8560280145480326545468) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (lf 3424633))) (node (node (node (lf 1220741) (lf 1080976069681348684) (lf 1220741) (lf 1220741)) (node (lf 3154485291) (lf 100063612010550) (lf 3154485291) (lf 3154485291)) (node (lf 51132458639373) (lf 7674566191972782178324) (lf 51132458639373) (lf 51132458639373)) (lf 7986798679)) (node (node (lf 81605370723245044590043142) (lf 1080959575597105180) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 132503030833297) (lf 1144027563506499662) (lf 132503030833297) (lf 132503030833297)) (node (lf 8855446076609772716176) (lf 7969714100451206758426) (lf 8855446076609772716176) (lf 8855446076609772716176)) (lf 3162391)) (node (node (lf 3825475609) (lf 100059182432286) (lf 3825475609) (lf 3825475609)) (node (lf 33539064504349) (lf 8117234002149041668108) (lf 33539064504349) (lf 33539064504349)) (node (lf 17114603727) (lf 6789194542823244169252) (lf 17114603727) (lf 17114603727)) (lf 3342663)) (node (node (lf 10551816850382935736334) (lf 94566322307116) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 5033746499) (lf 8117234003248553295886) (lf 5033746499) (lf 5033746499)) (lf 1941707) (lf 8925724700))) (node (node (node (lf 598041) (lf 1080981567239487574) (lf 598041) (lf 598041)) (node (lf 103915728511147) (lf 8855419042361449857082) (lf 103915728511147) (lf 103915728511147)) (node (lf 130306960629901) (lf 8117414150532183326740) (lf 130306960629901) (lf 130306960629901)) (lf 14093884496544902529086)) (node (node (lf 5436219409) (lf 927843783054671900) (lf 5436219409) (lf 5436219409)) (node (lf 34638441930775) (lf 119855089746010) (lf 34638441930775) (lf 34638441930775)) (node (lf 12618104419557713788950) (lf 7305757414586021543962) (lf 12618104419557713788950) (lf 12618104419557713788950)) (lf 3211553)) (node (node (lf 50031738724379) (lf 112158239719454) (lf 50031738724379) (lf 50031738724379)) (node (lf 1548474) (lf 8117261023746805940236) (lf 1548474) (lf 1548474)) (node (lf 6510288977) (lf 7969822198936891752496) (lf 6510288977) (lf 6510288977)) (lf 3227993)) (node (node (lf 123156108083344) (lf 8855401021365870575662) (lf 123156108083344) (lf 123156108083344)) (node (lf 47834057990211) (lf 7231817309306648477710) (lf 47834057990211) (lf 47834057990211)) (lf 15906480301) (lf 139646903238684))) (node (node (node (lf 7379454317793767374980) (lf 1144037459580928096) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 1433647) (lf 1144016568390221882) (lf 1433647) (lf 1433647)) (node (lf 114912858267791) (lf 8117261029244364079126) (lf 114912858267791) (lf 114912858267791)) (lf 8121098337)) (node (node (lf 1812127763) (lf 113258019799068) (lf 1812127763) (lf 1812127763)) (node (lf 3825655849) (lf 1144037459111149664) (lf 3825655849) (lf 3825655849)) (node (lf 123709622509721) (lf 8117306070738196004896) (lf 123709622509721) (lf 123709622509721)) (lf 3408175)) (node (node (lf 15944730714125) (lf 123153356161054) (lf 15944730714125) (lf 15944730714125)) (node (lf 69823216705567) (lf 8117315066942334484492) (lf 69823216705567) (lf 69823216705567)) (node (lf 13134568226422340206660) (lf 7305757431078695960632) (lf 13134568226422340206660) (lf 13134568226422340206660)) (lf 3506535)) (node (node (lf 56628540203047) (lf 963870381587218484) (lf 56628540203047) (lf 56628540203047)) (node (lf 5436416069) (lf 8117315068041846112270) (lf 5436416069) (lf 5436416069)) (lf 17114718415) (lf 131950321729566))))) (node (node (node (node (node (lf 90119) (lf 9060712478) (lf 90119) (lf 90119)) (node (lf 127005875364007) (lf 1144014369366392884) (lf 127005875364007) (lf 127005875364007)) (node (lf 7047159881) (lf 6936804512115580141582) (lf 7047159881) (lf 7047159881)) (lf 7584161841)) (node (node (lf 9597722763) (lf 1080990363332509798) (lf 9597722763) (lf 9597722763)) (node (lf 91276186993368266130636814) (lf 9371873843126332932172) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 13893197967) (lf 7231844335302459260950) (lf 13893197967) (lf 13893197967)) (lf 3195139)) (node (node (lf 1220629) (lf 119854821228572) (lf 1220629) (lf 1220629)) (node (lf 12416630952) (lf 126452159676518) (lf 12416630952) (lf 12416630952)) (node (lf 12765696388745191374922) (lf 7010555469509138186272) (lf 12765696388745191374922) (lf 12765696388745191374922)) (lf 3424565)) (node (node (lf 51131384569883) (lf 126451891093534) (lf 51131384569883) (lf 51131384569883)) (node (lf 140200551866551) (lf 8117360102938608271372) (lf 140200551866551) (lf 140200551866551)) (node (lf 108203214782563847118798886) (lf 8117459206319666413624) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3441003))) (node (node (node (lf 1335435) (lf 927841587856785462) (lf 1335435) (lf 1335435)) (node (lf 7046897705) (lf 139646433460276) (lf 7046897705) (lf 7046897705)) (node (lf 13758980235) (lf 7010438369321756573716) (lf 13758980235) (lf 13758980235)) (lf 974899)) (node (node (lf 112711552868493) (lf 102258473943068) (lf 112711552868493) (lf 112711552868493)) (node (lf 8781505959233624260750) (lf 963883578008715342) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 114912858316945) (lf 7969849206241004863510) (lf 114912858316945) (lf 114912858316945)) (lf 3162383)) (node (node (lf 7896026202252887867526) (lf 94566053412894) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 104466222637226) (lf 6789041407241773760524) (lf 104466222637226) (lf 104466222637226)) (node (lf 68725718491165) (lf 7674701306558673305632) (lf 68725718491165) (lf 68725718491165)) (lf 3547567)) (node (node (lf 34636831121435) (lf 9371783753541599313964) (lf 34636831121435) (lf 34636831121435)) (node (lf 499769) (lf 8117504218126684389388) (lf 499769) (lf 499769)) (node (lf 131957033337000) (lf 8560280156475442823248) (lf 131957033337000) (lf 131957033337000)) (lf 3391869))) (node (node (node (lf 319495) (lf 981897977524863054) (lf 319495) (lf 319495)) (node (lf 12550774955) (lf 1144014369366933558) (lf 12550774955) (lf 12550774955)) (node (lf 121510062301387) (lf 8560081965106489327636) (lf 121510062301387) (lf 121510062301387)) (lf 8120901689)) (node (node (lf 927837190347636870) (lf 123151745187868) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 1080961229026295952) (lf 8855446079352376918102) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 1777861) (lf 7010555466210603302938) (lf 1777861) (lf 1777861)) (lf 3326231)) (node (node (lf 12416393367) (lf 927841584031383582) (lf 12416393367) (lf 12416393367)) (node (lf 4094074925) (lf 7010438364923710062604) (lf 4094074925) (lf 4094074925)) (node (lf 123159933796558) (lf 6936768496512700645414) (lf 123159933796558) (lf 123159933796558)) (lf 3457359)) (node (node (lf 53328528793629) (lf 8264961095818015064110) (lf 53328528793629) (lf 53328528793629)) (node (lf 1613893) (lf 7010438366023221690382) (lf 1613893) (lf 1613893)) (lf 130857723052202) (lf 117656804573212))) (node (node (node (lf 1384583) (lf 1035947770123173978) (lf 1384583) (lf 1384583)) (node (lf 103915728511117) (lf 8855446063959214129210) (lf 103915728511117) (lf 103915728511117)) (node (lf 8707854107422429315212) (lf 8560226080294565445652) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 1040509)) (node (node (lf 10805715085) (lf 102262903357468) (lf 10805715085) (lf 10805715085)) (node (lf 93696104730989123407757334) (lf 1080983765390327898) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 14430036119) (lf 7674701303260138422298) (lf 14430036119) (lf 14430036119)) (lf 3260709)) (node (node (lf 85232590831888008332066826) (lf 113257751363614) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 4228341807) (lf 7010483400919983849484) (lf 4228341807) (lf 4228341807)) (node (lf 15101305041) (lf 7305757426680649449520) (lf 15101305041) (lf 15101305041)) (lf 3440987)) (node (node (lf 55528894308389) (lf 981880384600621102) (lf 55528894308389) (lf 55528894308389)) (node (lf 98531217821735768226848774) (lf 6493974567954688507918) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 7449927727) (lf 100064618266654)))) (node (node (node (node (lf 548875) (lf 1144008872278605868) (lf 548875) (lf 548875)) (node (lf 8486322024707362447494) (lf 113257751363636) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 15638012103) (lf 7674692289463813898254) (lf 15638012103) (lf 15638012103)) (lf 132507191877809)) (node (node (lf 10403045515) (lf 126452897906790) (lf 10403045515) (lf 10403045515)) (node (lf 91277957943849737030778894) (lf 9371909871923351961676) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 16040714383) (lf 8117288050842128351254) (lf 16040714383) (lf 16040714383)) (lf 3383707)) (node (node (lf 10182836931263069331460) (lf 123153356161052) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 12416516248) (lf 139646433460344) (lf 12416516248) (lf 12416516248)) (node (lf 12765696388194831515674) (lf 7305739403486046912544) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 3506487)) (node (node (lf 33537319477261) (lf 1144046255204073502) (lf 33537319477261) (lf 33537319477261)) (node (lf 1144019321196298414) (lf 7305739392490930634764) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 128108608413863) (lf 7674701321951836094524) (lf 128108608413863) (lf 128108608413863)) (lf 3482023))) (node (node (node (lf 1597603) (lf 100064618840118) (lf 1597603) (lf 1597603)) (node (lf 15637749927) (lf 918834387595395126) (lf 15637749927) (lf 15637749927)) (node (lf 14698504387) (lf 6936669407425293664276) (lf 14698504387) (lf 14698504387)) (lf 13651140118577370775602)) (node (node (lf 918828891447050372) (lf 94561490010140) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 7583703087) (lf 981897976786665550) (lf 7583703087) (lf 7583703087)) (node (lf 132506252353741) (lf 6493974574551758274586) (lf 132506252353741) (lf 132506252353741)) (lf 3326223)) (node (node (lf 1677910037) (lf 963865983540641822) (lf 1677910037) (lf 1677910037)) (node (lf 104466155389082) (lf 8117206980551277395980) (lf 104466155389082) (lf 104466155389082)) (node (lf 15101305037) (lf 8117450185926272122912) (lf 15101305037) (lf 15101305037)) (lf 3260741)) (node (node (lf 17044242358287) (lf 963864886579478572) (lf 17044242358287) (lf 17044242358287)) (node (lf 3825606689) (lf 5534689832924518449166) (lf 3825606689) (lf 3825606689)) (lf 892971) (lf 3506557))) (node (node (node (lf 1368199) (lf 113258624122958) (lf 1368199) (lf 1368199)) (node (lf 12550758539) (lf 918836586887086138) (lf 12550758539) (lf 12550758539)) (node (lf 121510062301381) (lf 7674674278363839266836) (lf 121510062301381) (lf 121510062301381)) (lf 1040507)) (node (node (lf 3288473615) (lf 139646432870428) (lf 3288473615) (lf 3288473615)) (node (lf 3959873587) (lf 1080981566367072342) (lf 3959873587) (lf 3959873587)) (node (lf 14832672917) (lf 6936804518712649908250) (lf 14832672917) (lf 14832672917)) (lf 3490077)) (node (node (lf 14563877013) (lf 1035930175722176542) (lf 14563877013) (lf 14563877013)) (node (lf 8389107757) (lf 5903651734897633214476) (lf 8389107757) (lf 8389107757)) (node (lf 1843297) (lf 7231952430489609371686) (lf 1843297) (lf 1843297)) (lf 3244369)) (node (node (lf 6509830173) (lf 837765196524503086) (lf 6509830173) (lf 6509830173)) (node (lf 97926681079912863791333380) (lf 7969669057857863204878) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 7315693645) (lf 126452897726492))) (node (node (node (lf 1646725) (lf 119855828107354) (lf 1646725) (lf 1646725)) (node (lf 130304812884109) (lf 1035930177198932026) (lf 130304812884109) (lf 130304812884109)) (node (lf 12322920481182758551622) (lf 6789095455934860443670) (lf 12322920481182758551622) (lf 12322920481182758551622)) (lf 1040481)) (node (node (lf 14027071633) (lf 981896874993221660) (lf 14027071633) (lf 14027071633)) (node (lf 101717107859607) (lf 1144034160576233562) (lf 101717107859607) (lf 101717107859607)) (node (lf 12691792317210438467608) (lf 7969930273233320935450) (lf 12691792317210438467608) (lf 12691792317210438467608)) (lf 3227943)) (node (node (lf 119859250946194) (lf 117655797940254) (lf 119859250946194) (lf 119859250946194)) (node (lf 4228309023) (lf 8117288045344570212364) (lf 4228309023) (lf 4228309023)) (node (lf 15101206689) (lf 8560136023695180660784) (lf 15101206689) (lf 15101206689)) (lf 3318163)) (node (node (lf 88255274414891845003001860) (lf 9371981913024715604014) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 8486466157489772093574) (lf 7231844330904412749838) (lf 8486466157489772093574) (lf 8486466157489772093574)) (lf 16175194343) (lf 113258757996574)))) (node (node (node (node (lf 77978150488493595035746308) (lf 95666438078510) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 3288670247) (lf 119855089664052) (lf 3288670247) (lf 3288670247)) (node (lf 14564335817) (lf 7674701296663068655630) (lf 14564335817) (lf 14564335817)) (lf 132506789224625)) (node (node (lf 13624369291) (lf 131950321827952) (lf 13624369291) (lf 13624369291)) (node (lf 97318524477583) (lf 9371927886321861476428) (lf 97318524477583) (lf 97318524477583)) (node (lf 62127843434573) (lf 6936804516513626652694) (lf 62127843434573) (lf 62127843434573)) (lf 3260681)) (node (node (lf 47832447049751) (lf 126451891093532) (lf 47832447049751) (lf 47832447049751)) (node (lf 94905178124558541550665754) (lf 792721503602212896) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 120960977551514) (lf 7010609512704666730528) (lf 120960977551514) (lf 120960977551514)) (lf 3391803)) (node (node (lf 51129237020685) (lf 783720901215895596) (lf 51129237020685) (lf 51129237020685)) (node (lf 4228358201) (lf 8117414146134136815628) (lf 4228358201) (lf 4228358201)) (node (lf 1908841) (lf 8117504244514963456060) (lf 1908841) (lf 1908841)) (lf 3539315))) (node (node (node (lf 303109) (lf 102263507845178) (lf 303109) (lf 303109)) (node (lf 12416589993) (lf 981884782378696758) (lf 12416589993) (lf 12416589993)) (node (lf 51132727140421) (lf 6789122476433113088020) (lf 51132727140421) (lf 51132727140421)) (lf 8523800679)) (node (node (lf 81604190059559036492267526) (lf 94566053412892) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 132503030849705) (lf 1080977168588996686) (lf 132503030849705) (lf 132503030849705)) (node (lf 8265082710607389065360) (lf 7231844337501482516506) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 3277077)) (node (node (lf 2214797333) (lf 95665565057054) (lf 2214797333) (lf 2214797333)) (node (lf 4094124061) (lf 6936642381429482881036) (lf 4094124061) (lf 4094124061)) (node (lf 17114603739) (lf 8117540257918819696672) (lf 17114603739) (lf 17114603739)) (lf 3227975)) (node (node (lf 10551816850933027127318) (lf 9371927868729675431980) (lf 10551816850933027127318) (lf 10551816850933027127318)) (node (lf 11806195463340117327904) (lf 6936642382528994508814) (lf 11806195463340117327904) (lf 11806195463340117327904)) (lf 614443) (lf 3473791))) (node (node (node (lf 204817) (lf 981902372551442437) (lf 204817) (lf 204817)) (node (lf 90673421238059478307651620) (lf 963872582892437562) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 130306155323533) (lf 7010609506107596963860) (lf 130306155323533) (lf 130306155323533)) (lf 8389369917)) (node (node (lf 5435957261) (lf 100063611633692) (lf 5435957261) (lf 5435957261)) (node (lf 11363464596172608782372) (lf 1144031961553010774) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 1761367) (lf 8560117997202043240474) (lf 1761367) (lf 1761367)) (lf 3490079)) (node (node (lf 1269787) (lf 1144016568389681182) (lf 1269787) (lf 1269787)) (node (lf 68723570810909) (lf 7010456379322219577356) (lf 68723570810909) (lf 68723570810909)) (node (lf 6510321745) (lf 8117423167627042734118) (lf 6510321745) (lf 6510321745)) (lf 3490135)) (node (node (lf 15033704600) (lf 918829989817319470) (lf 15033704600) (lf 15033704600)) (node (lf 13758963909) (lf 6789095451536813932558) (lf 13758963909) (lf 13758963909)) (lf 7315497005) (lf 8926461980))) (node (node (node (lf 1384601) (lf 1080987064797626464) (lf 1384601) (lf 1384601)) (node (lf 8707709976289488486540) (lf 9372026955618059157562) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 14027448523) (lf 7305604289999667413014) (lf 14027448523) (lf 14027448523)) (lf 8389533793)) (node (node (lf 1543675923) (lf 963883575726948380) (lf 1543675923) (lf 1543675923)) (node (lf 104465886920854) (lf 9372026976508780085344) (lf 104465886920854) (lf 104465886920854)) (node (lf 15101272279) (lf 8560280126788628873242) (lf 15101272279) (lf 15101272279)) (lf 3375405)) (node (node (lf 18143888236557) (lf 119854821228574) (lf 18143888236557) (lf 18143888236557)) (node (lf 8523341855) (lf 7674584201973245181964) (lf 8523341855) (lf 8523341855)) (node (lf 827491) (lf 8117504237917893689392) (lf 827491) (lf 827491)) (lf 3408231)) (node (node (lf 94569275629700) (lf 1144009971320422446) (lf 94569275629700) (lf 94569275629700)) (node (lf 5436416071) (lf 8117288046444081840142) (lf 5436416071) (lf 5436416071)) (lf 17114718439) (lf 119855827861534)))) (node (node (node (node (lf 1138823) (lf 8926462004) (lf 1138823) (lf 1138823)) (node (lf 3825541157) (lf 131949449314356) (lf 3825541157) (lf 3825541157)) (node (lf 6107537483) (lf 8117540248023215046670) (lf 6107537483) (lf 6107537483)) (lf 1085498367919390896)) (node (node (lf 80999653353768227677749252) (lf 139646903238776) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 105015105872015) (lf 112158508515404) (lf 105015105872015) (lf 105015105872015)) (node (lf 101553901283135817486237712) (lf 7010609507207108591638) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 3195149)) (node (node (lf 118207768879251) (lf 8322482204) (lf 118207768879251) (lf 118207768879251)) (node (lf 105016045559979) (lf 5460875833932270125068) (lf 105016045559979) (lf 105016045559979)) (node (lf 68725718605901) (lf 8117414157129253093408) (lf 68725718605901) (lf 68725718605901)) (lf 3522875)) (node (node (lf 85837127663781805736280076) (lf 8264961094718503436332) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 516145) (lf 8117450174931155845132) (lf 516145) (lf 516145)) (node (lf 132506789404873) (lf 7969930293024530235454) (lf 132506789404873) (lf 132506789404873)) (lf 3449251))) (node (node (node (lf 1351813) (lf 112159112495180) (lf 1351813) (lf 1351813)) (node (lf 3959791659) (lf 100063880446006) (lf 3959791659) (lf 3959791659)) (node (lf 59928551661581) (lf 8117288049742616723476) (lf 59928551661581) (lf 59928551661581)) (lf 7986798647)) (node (node (lf 783705509597364358) (lf 95665565057052) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 797232803100295312) (lf 8855419057754612645974) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 6107619411) (lf 8117288053041151606810) (lf 6107619411) (lf 6107619411)) (lf 3211543)) (node (node (lf 5972959257) (lf 131948911951902) (lf 5972959257) (lf 5972959257)) (node (lf 68723570860085) (lf 5682272791614206427148) (lf 68723570860085) (lf 68723570860085)) (node (lf 17114554583) (lf 6936768495413189017636) (lf 17114554583) (lf 17114554583)) (lf 3375437)) (node (node (lf 1318945) (lf 94566322470956) (lf 1318945) (lf 1318945)) (node (lf 5570617411) (lf 5682272792713718054926) (lf 5570617411) (lf 5570617411)) (lf 1941675) (lf 9059942428))) (node (node (node (lf 598057) (lf 1080981567373705302) (lf 598057) (lf 598057)) (node (lf 97318390292621) (lf 981886981401952314) (lf 97318390292621) (lf 97318390292621)) (node (lf 8707854109071898132676) (lf 8117423157731438084116) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 17114718399)) (node (node (lf 9731956877) (lf 963872580610506780) (lf 9731956877) (lf 9731956877)) (node (lf 31339772698647) (lf 1144034160576069722) (lf 31339772698647) (lf 31339772698647)) (node (lf 12618104419007622332438) (lf 7674692296060883664922) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 3244321)) (node (node (lf 50029859659795) (lf 112158508154910) (lf 50029859659795) (lf 50029859659795)) (node (lf 12685099180) (lf 6125039685380314759180) (lf 12685099180) (lf 12685099180)) (node (lf 53332287299617) (lf 8117396151526836600880) (lf 53332287299617) (lf 53332287299617)) (lf 3277145)) (node (node (lf 1335331) (lf 963865985822670894) (lf 1335331) (lf 1335331)) (node (lf 56630687948871) (lf 7305604285601620901902) (lf 56630687948871) (lf 56630687948871)) (lf 1957999) (lf 139647037456412))) (node (node (node (lf 1138699) (lf 131950321729636) (lf 1138699) (lf 1138699)) (node (lf 34637904994343) (lf 7896134317226884448332) (lf 34637904994343) (lf 34637904994343)) (node (lf 14027448463) (lf 6125039690877872898070) (lf 14027448463) (lf 14027448463)) (lf 991345)) (node (node (lf 10134659219) (lf 1080981565829988380) (lf 10134659219) (lf 10134659219)) (node (lf 8120639543) (lf 8322482276) (lf 8120639543) (lf 8120639543)) (node (lf 15101272265) (lf 7010510433512864399392) (lf 15101272265) (lf 15101272265)) (lf 3440943)) (node (node (lf 33537051025429) (lf 123153624596510) (lf 33537051025429) (lf 33537051025429)) (node (lf 34638307647519) (lf 6789194529629104635916) (lf 34638307647519) (lf 34638307647519)) (node (lf 13134568226422340206628) (lf 7969840217733447778360) (lf 13134568226422340206628) (lf 13134568226422340206628)) (lf 3539303)) (node (node (lf 88858040197222780681601030) (lf 981884780365135924) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 5973286981) (lf 6936768483318561112078) (lf 5973286981) (lf 5973286981)) (lf 17114718383) (lf 131950455947294))))))
set_option maxRecDepth 524288 in
private def p22060 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1dfe2ec877e9c93090c7244dff809e37fa054c0e9015137f60288dfc9c2f013470b4da980a236a26f4c0511bd1376e01e8dda9bab08bc6ea4dcd807a37326f1c0eb1bc5082602782088417013c105420d809e0832108c04f04210fb602883ec87e301441f843eb80a20faa1f4c05107d10fbe02883ee841f013c10740af807602ba055c03b0155044e01e81128187012c06140c78096031a092c04d0249049e0268126825701340954129809a04a2062c04b018902fe02580be8183012c06040ad807602b2058c03b0161048e026812283e300fc0f841f7807e07da0f9c03f03e507d601f81f487b301041ec4e9380963a4a745c64d1d15008e01f80229cdf176c7374eab8686058c2d68dac8d0b1a1400b4ea981ba1b961fb86e49d4f277408b89349d4b02fc0488ea38126171a750c53702dd3a7e289816e9d3b27d41578b089d372d04610817d18d936566ca8d1b0aba34726cac5630ac2365272bc13b0072395a74ccd471ab20b7c64a4e979d2e342c1d88d049d2f0ecc1da8d589d2b00b401284329d27039423c8e8e9d230f141f54e8f81260302746c04b009e0a8a12bc5d103d2095a745c6510c9e2bc2255c2bd09553a265ce8c5f031234aa743c17503122d72742c1550609019e740802b0206082c17b402380ce008c0f94e8396ce30ec0cb8d2a9d03013402782f69cff2f4c592817d17652fbe5f78c87035e32da73eccbf191e06bc5fb4e7b803e00840b64c6198c233ac0be8b9e9a7734ec0e281cd122134ee4bf81cf11551c562f984a50c3d12ae2f984ab0c3d1a3e34787148f871f0c28f87c88df71e3c37d477f8076010425784688b0f01ac034856d03b50b8e1b682cb05f215dc2f3863f03fa34ec17185970e22161c393877e9b5f09046d74e798be612a430f4e77870e353a73ac4bf0a111d1e3c787469ce739c45b2817d196539c60ba818916a915ce2b981dc9c0708fc19a8e028bc7193c2f1865c9cdf00ec01f82b5048609d2736c5c30c3d39ae380871a9b7b36f43174e69816a2012733c5f309521862732c5f504920e141534e6380d201b415f4d4f8be2198269dc03f008234ec6a9857b1a9d39862f785929cbf19ec43e47758f1e1dd234ac7990d2a0182371c75103a21c8437146e589421b940304e5d8eb21af63d086bc9cb71dec3b44e4f82a2393a3c8c7a90f2218ba729c1d11ca61b0272bce57021639663ad86b38f461aca72bc3ff09e937de07b811a8d3f37dc34f4e55896a01f2385c79f0e15266e1a4834d13351e4e3cf87930c5d1a9e3d086a69ca71e6436f4e518f461a7a727c0ed00f93936077807c9c9713d434bc0610d2e1d7a372c6e50d291d763ae86e58f321d3a0b8c7990dc905be0b8802502dd392615a85f50549391e099814109b9391618c871f0a1d390e17b82f10206051c0924e0d8bfe383238fc71f0e4e1db2720c5f70cc138d63208e348ea71e7c3a947498ee21d2271fc7270e3d1dee3c7877a9c7b194c1678379062938ee6dd87a49c07194c1b28e029b7f194c1b481631c720c5c2db8dbe9c730da46d64e058af2381271bc0e3018138d608b82e89c670f7c2c24e3182f606346184e2f846e0c3a716cc5f031634aa715c0b5038a06e2714c42308bd389e20a807c9c4b109429685169c4712fc28346c98f421b22710c69700c11c4e3b787129c3f12fc26e4e1d8b1e168a347c68f0ded386e2ec86188f131e242dc442b8bb610ac21647a7838a045c05a81ba8d131a243d347b38492171a3b1c7b30ec5386633d8a1a9c2f040c09542c584720afa160c2c500e60b0270ac1c51909384e2ed8360885b17cc2e34429885a10a401845898af21622708c4230e05383e3338a249c1b0e243304e0b871619823c1c68f0f0616e23c2c5b905121e143d486fc8ed708ac14a82be8d171a2c3b54e098f521d926dccdb90ec9381e016816c8e831e3c3a047038bba3792346c68d0e051de63cf877886130c242dc4e0587be1622701c2cf06291cfe28384410ec61ecc39f4e018ec61ecc3d247018f1e1c026ffc2090bf6083234bc78d0d2d37f61e083ea9bf700fc11481e303e50bb61768304815300ec13380a89bf31acc6fbc7a30db937d62fa80b101521764046824b0b8d37ce2b7861e9be300f40a6807c9bab163c2078dd49bdf11dc2b584b69bdb013c1218245041537ae69283fb1a5937a624183c507d1379e6d48de707de0fb423d83c108bd379e204840b08bd36a62418da89bcb091c2e34de3807609b422b80ac9bab013c6ea4de1809e08b403e4ddf82d605b41928ddd8a2a171a6edc101029a044a6eccdc70156090c2ee8dd7884a171a6eac20d005e0fb26e9c15103a53746205847b0975373e028840f00f9373608081129b97371c05585dd04e5372607381d29b8f00ec0544dc5809e08ac10747338f421cca38bc7170f521b4a6e1c64d0a161d8c34787a50cb116b632687150e3a1a3c34587a50ed6142c2d686589b830dec05a81b89b7f18b4286463b8c9e18ec1c0865c8b5316a42d7862f062a36f63c9879f0e3136ee3d987149b731a243da425b8bae096a6dbc4250a2d1c9634687249b6b058c18e4db3822e06da6d8c7a90e2d096e04e825a9b5f0b3418a43098f521e12183c30900ee0c1a6d6c65102c60c626d5c34d013a067a0ecc5fb040e16520ebc1d700e207626d4c3c507e10b2603880770591) (q (ReplayFast.packedGroup 6 0x58428c867b121a056c563416189ba05824f4c2f905960b92276c36f02c6391a26ec6670cde2bd20b0c49902c213b4753876d1c7e14645338e4315ee27a453a89f30482137471c49e98eda38fc4f44a679c7e1b641b78a67059e391c18e8af515a216dc0e681170e21299e1b78a6714aa07346d944ed8eda38fc36c85431d4e13b47218af71de627a633d8a6713d23bc619c82411c7113b61b7876d1c7e3bc453a82cf062e137619b891c82c31d9c3a9850502c2151c2fe8f011c86057c57a8ad1097e045c32084dd09da2c22780c3870cc105860b0815702b624740af8ef5870e19842e1832e82c338342a1851902c23bd455b8edd13e53bd633d82d0893312645864ea782c63a9c53a4ef395ea2adc53a89f3039a370276ec3731db93bc61b785191c8e3a9e33d8a669c8f0ce4781457f83d215fa70fc2cb0f25382e2db831c9513146470585391e0212fc52a852f02c62a22705c5190a5e3be477a4dd9867e1e3257bc5ff1c152ac628c850b08422ada552c37b04821e5a2d7c5af0cb11f5612182768fa3090c2e347118e22142a0afc15f0c7f19d458544998cf62bda1eec6890cb10bf621085ed08e90ba62fb859485a319d45794161839a0714486415f9c862ac429d853d06de1464721852f154a057c0b0815b0fa21f5447888ff11f2045c32084bf1c9e1da43b387470e161d4c26f8e1f0c7e0f6c1fc83dd0bee165470681f9117a0ba41738ee705a20bf472384991bb12a967218a890ece1db43a986d9154a0e247208ea7022e12fc0db81c50c7d3a9e33a8ace954b2a9445e8ea7038a06da552caa5022e06dc0de80b5038a23e2552c8ff154a07147794ab18a320dbc558815b0cf62432558cac71c1a2ac2563c5090a1612fc210867b1de12ac63b686d90cf624344f481c51de606dc5588117158d3c166dc850a8e233b6c0db44298852171a317c7110c5d3b8e1a2815d1dc53c0e1678ee28ce717543394f018a323be42844eff82b6247277acef50a153bf62f4863a94130b3c5044acd8c8218d4567463f8c7e23fc47c8acd122938062e98e00959b045c1ef84de8c7f18fc3208acc9df7050c091428983fa0a22339c3550cb11996332867316153bde77b86730cc62bda77cc16302b6238a77bcb0b0cca2bca6f3c5ed1bcd2a262858509083e12fc5444ef58842107c5404ef386fe3b72778cab1158f150c5634e3d847e0d0c71e4eef816a17b41454eed8d2a1aaa775c2cf1c6928261658a089dd3045c70f4ee7884202d42f684709dcb0b3c18b4ee38b5a0c5a770c14902513b7e25f854315a13b7621080b50a1606e476dc6d90ed93b6676c8a21067a29d276cc357068a282276bc4230a8d3b56039807703a93b4e2ff86609da30f6426a4ecf82a20c32766c159062d3b2e190816e9d93091c1934ec784920e52762c091018d3b0e0458dc69d830f041f44e439c86290275fc22f04113af670485069d770f3439080609d73023c05f477d846e0c123a4c421097e1ddc3be8e090e921d5c2878475035e137a26dc4db0ea61d9a75bc14d02253ad612483269d6732e426c8cbc9d63023c0634eaf8a5e15d2700ce010cb13aae08e8ea98d7a1a1a71bc08f1c6d3a9604780c09c8b146c7224e8781ca031273ac7470ed139c627085029c9f12fc28f8e45883e141a721c675148538ce21085069c47107c2854df78b9a19626fac241063937be07180c49bcf08f43c04dd98d0a1a1a6e5c0491d511b9602486e48f4f0dbc3d34db58ca6391239fc6510e7d36be11f8eaa8f53012c75247a39d02390a3d0c03b1be91e7e01d8dd88b5700ec6e545a98b5616a23cec63d1c651e660288de68f2f194c6da4795831a3a1a3c7c18b1ce11e363298dae8f1701146fb4789846e393a327c64f1ce91e1e3288e2285db051c1764771882e37ba39cc23306090c6632983188afb15dc2be4109806a04222c2c5790b0907b601b81ec83df00dc0f741eb806e07aa1e7c039079d0f3601c83cc87a300e41e840a38066028a04fc033013d028601980a0814b00cc052411d808a047208dc045023504660228118821b00d408640b7808602da05dc043017502e602180b8817b010c05e4201808e0802101c047040507fe02381fe821f00d408743d380720f4a102c0470409042e01a810a87c701241f143e580920f921f0c04907c10f9e02483e68df31ea437c472f8f1a1cba378c78d0de11b9e3c686e68d471e3435146ad8f1a1ab239bc78d0e711cb63cc872c8ddf1e6437746c18f321b0235ac7990d691c9e3cc87368e231c9c38846d98e4e1b62368c7270da11d5e3b887568daf1dc436b46cf8ee21b3a3c0c78f0f111cc63cf879c8e0f1e7c38347218e421cc23b0c7210ec11d4639087508e7b1c8439e476f8ede1e02382c76f0e091bce3b786f28dd31dbc37440178f46005a395c7a30e551a163d086848dd71e84375462f8f2e18ba34dc7950c5d16e63c585b88d331e1c2dc40618d360182349c69900c11a4634980608d0f1a4403040178d0e005a756c37d02c60c5c316864f063216dc31385b10cba1ed43b2c7a90eca143a18ac65306290c76329831c862f194c18b431b8ca60c6a32cc64d0cb11976327865c8a171944285450f8ca2143a283c6510a0d142632885088a1b1944286457f8aee15fa748c0511d213a3e0258e8e8957176c2554e37809638da38ac5d90e29) (ReplayFast.packedGroup 6 0x33fc0f080a31a52016402f84c51a5610f405286a10d3a05c40f683c91bfa015402981131b9a03d4342808319690fbe0f28c3b0146132469443c1807a028c6948dfd1b9e34941fa84c91a45079604c80a31a52041c0f28e830782130469143c183ca026408383ee83cb049c25382531bfa0f040f286a51a4a0fd46918e27009a012c6428bed01ee02043a941e580ba0164006801103c91a9625381271bfa014412983c11c4e348c1f9807d0036028c694805d0d4a1adc08580f7190a139409246ed8dda2fb2352c05900be1a8c37380a5079607b21e0c05d00be08bc11d8cff1a1a0784169810f1e2207aa093c4a704a602640518d2900b20fcc6968deb0802348c1e084c909823a0c09386a1014a10d41ec41278132028c69484011a4613042648e83187601046fe805d00be0fcc35a86ef0216043c07a800b002203dc16986a5190a34342cd84e51bc2049c67f82d90405129e1298f071a5a37ac20284011a4e348c0728bed01020f040518d2907e613243a98c3b01ee32141ec84e5094e3b02783c2531e0e348c1fe8d2701ca2fb478a8f271e4a348c1fa8d2500be0fcc0f681e119fe163c7904f279e0e348c1fe8d2701ca2fb41fa8d2504a60fcc1e58f210b02163c67f81e10dd93c96040809900b205c4350809f07df0fbc7414f2180e6168a78ac0a3099634a2783c0a3098e34a2352c099014634a402c805f099213043a98e830022027c0f686e90d491d4e04c80a31a52017402c84c9098230ec74181e5813e1d4c08540a39e42100c69380a301d62d9c0728bed01e2341c03983ff1a460fe469283c1080e34b41f98435088a114425383eb0b02162c2c785c719fe079437681df03c207cc67d41e584a2094c67d81e503e1028e7838c8507fe348c1fc8d25078201442018d27080e34b46fe83f31c4e08bc11a823b047233fc67d8d0d1a0e078416f8f23086a114c222845116ce094c0518bed08fa0fac2c58f150b8d028e02c805f0502020405181fe9e470f041ec4f2187fe348c1fc8d251e370f041f983d89e0f0fcc2018d2707f234941ff8d23078239c2376c05900be0a0404082010147028c72886ec9ce311ec27383e89bfb0fcc03b8e711a52101c2018d2d1a4e37f40a38f069bfb0fcc7388d2907f234942018d2700e2101c6968f1b1bfa163c23d84bb0c2e3c2417b83069bfb39c469483ff1a460fe469284031a4e0fcc23d8dfc9e3f3a0c2298f1d811202aa78cc3c11e313c6e7388d2907fe348c1fc8d250782100c69384071a5a01dc1f98f1987b212bc2d34f17812a05b278ac09101813c4e02e805f03de043c788c6e90d7139c67388f0f9a4e0ff4785c4c71a451aa604080b9014239443544e719ce23c2c23d8dea9e1b30ec02e8059086a114c5b38e830102042c3a980a09e17055403b83f31e0f3c1c2d34e7189f20554686807107e63c346938e711a46100469685011e1539c627c8f0d1a4e0fcc7608deb02aa343403b8e710b4d3c361f983f707fa34947608d229e1739c425d4f079a1a39c630b8f068ae3020405d4545876234321f7c3f51a4a0fcc1fe8d2708f60ffc69484e107de15c473880711c8212dc29685449ce30fcc1ff83f51a5239c46924f099a1a3c1e1d88d068d9703f40b3811b0d821b2a781c4e107d13bfe04380df01813be60458ef381d602aa778c23103e53b7e0d481311c8e03f435586c102353b762c085a29c4f010471340139c420184361873d023a004c1f04ea7829a0c3a723c085017138e60f081ea89bb0a6407182be89330dec1208dc10e2e0c62168c2470655057e0af852905a2126433384dc89330b4424c4aeb828a04a2563c0e101892ac635986be951302240b64a77811e05b20afc15f15d20b443338aea94db0e0c2f5865c94cf06bc5f642d182be0b4429b890502be0b4429b85690a7614f45558abf038a299c7208ae107be29b4721836f022e349464283f1005a04aa536caab1dea2bdc75889e306e602d45f64a6782be0b4429b853b0a7a2aac5748351157e14641c383891c86278c3d386d30d1214bc54885d30cb10b9e1b782e685a3299c1688af494cf19ec3408b08941317a431c865c917b0e1c19447538d461ada388c071058d18fe1c28249065d110e20f844282c338840b043178ec61b32173c1170c8227a20b0c75f09e1057e28c816102be0b9c5448a750ed21d9c3b687010e161b6471f863f06d2058c29d853d15a22adc21083171c862bdc4f982411b8238e41d48eee862f0da40b182cf022e190418b8711074a0b92173c15f05ce18fe586866b16110b9e0af81610a3214ec29e8ad1156e12fc21085070ed21d9c3b687010e161d4c36c82e71c862bdc48e89f30b5f056c276c1c51db90b9e1b781170c82137c1ed83df160a17dc2ca8e0d03f227cc17380b50bda06ec1d7828c82bf058428c815f15121db43458e3f0f5e13b43338a77067216bc71c44ed82c2057c544876d1c7e1d9c3a9870b0ad2146429d853d09da390c57b85051df205bc31f81c506a20d74659463f91c63bc445e44ed86de13b452a8a51097e045c32084df07b60f7c53685f70b2a07e45048e3482bf057c333863e82bf0584282865b0a76057c1c38f0115ee39042e1832f0f46019c03b822d05e62436081812480cf019c105802702d90586486816109bb13745864161921a058477f85190a123b7c558490d9dee))) (q (ReplayFast.packedGroup 6 0x35bc3a98d671eea34fc1108d6f05b23d8c64a805f00b6084c07a81e708363de426b811d0d86131c39b8d6507763b741f241e79ace3dd469f82211ade0b647b18c9500be016c07a8d6b09b2047435f86c30d8e1acc39587370ec213bc2748f7d1aca134c2668c411ada043408581e70a4a2b2a7bec05f04260eec1f083e5079a160424a85a3083235a27bdc17d1ea13de60aa8f77883602e605c85029eeb084c02a4f738c8613c27b8c48b01813dbe0be8b8101ce3db622c80aa9ec7084c7b68f631ab20bbc6a3821500aa34fa7b6c2131ec635640a383049ed7008400d84111c993da61e68b811ecf10d47b2c0e701553d8e10c821f1a8e37ec69f478d8f1a2ffa7b0c0e71b8d3d7e0608bfe9ebb10d421c8f5b81562e027acc20d1a8d3d5e0d481a5192a040c6624f5581ae10e40504f51810602827a7c3f707c1394e09881a31ca6046a47ac4c11ac91e3614f8d628773034c0668b811a4a2ffa05cc56d1a0a15ac2b280b9098e35a46b68b810876064423088f50cea23ca05cc3b9198a02e436e43b98ada34142b58d6901b615946b68f510a9e1e3464a8df907723d3a6fcc1a90dbb166c5ff43b981ee37e205cc56d1a0a15ac6b480db0aca35b47a884ff09ee153c0d2817b03a202e436e846b08da1cac6b38ec107d235941dc83fd086e0f327a9cf0d1d2d1abe04380df0155129e22980aa81733d442b68d050a9e074436d84a70d4e10dc05c8d65001613246fc8c40894f3d442b68d050a9e1abc05c800b1bf2129c62083fd099235927a8c56d1a0a04dc7a7c4cb18811abe35786a70ea21b6c24e805d03a13d3611d830e9e9719d457340a5809202927a4c01b004201f27a3c045025e3c523bbc7910eee1622781c41708f63c0a75dc04907763aea7a2c5f90b253d0e045808d0b8d1e36271878c8e7308a439c4f4188da02e279fc1af1c8d3c5601a8f149e7b00d409d84031e293cee1dd858307c5348e2ed8d228f1b0524486448d81be371a240c03b01ce01f223cc4790902171a242c33306ce1e3214dc485091a171a149c2930536171a79cc3f300ea1ca40fb843501553cde26c811a81f303e416981089d23103c2c78e909e6b15a40ea4f338292138c0924f31890e3a3a797c48b07d13cb601380be9e5708540f081ee9e53122c7524ab19562042a793c7371c4200141f04df9831a07446fc810a9e4b10242458ec09e4700e41ff8e209e43021405b478f8f1e2cc40bc8b369e3f09cc13c80e901553c6e177820c9e2b388435b810a9e27037c04380be813f034c041809e9e2311540554f0f810e030a786c07300e20c3a785c07900f60c3a783c14503a51a7e0bb869e9c3b050c70e469f81a6020c0d1809f0d3e074270ec0ff0225280617f8a009c0300940554dfd8262046a6f5c0ab004a044a6e8c41b0b45372e2db850c9a5b08d413a4d2588fe3bfa284c4bf0a11348e15e861e8fa310441ec479d846607ca3c1c46d1b951dc6210850a8ea7103c3a946978d2e13ba3a9c22f1c391ce60f181f08e4f03a46e347118b2a3afc2c847058bba09e237bc14f1b991bd62ec84b101ce1192376c6150c1e171a371c4bf0a1d1aa6727851f1c01188e4608675117d188631185bb0c411a962ec84af0c311a762bc879c8d3706d45f546858c0a11ba30bc7830ded18463c0869a8c1708fc18a442f884a10bc1ec4381870236ca300c185035e1aa22cdc08701be371c0558eff017e108c30081268a8b034405086a10e4e11b41f0446981c2074a230c4690b7a118225ec45d089a171a253c0db0dc6127222bc24d065911462358efe87df160c10083e70e7a1bd21e4c03301ae1a1a1e0c41508f2171c159c45107b1098e0698033008a03dc34886b30312042a103c4150bb20f620fbc3bb079907b6349870505650796038850283bf01dc3884011823200440ff41718b76170423241278bba1f42087c1510e7103c603d8073097502961fd8694814717ec103859280ff112422b85c680a704ec07b84d90239008e02c805d1bfa028c69480231a0e01fc07880e301d2349c5f68b6707ee0ff40408d251a4613242608c3b1d0634ac029843b01421a8435a810b01ea03dc0928c8480ff008c683807f1a4610041fa83fd1a5a349469386171ba201fc69183fd1a4e028c2b58d2880ff008c6838dfd008201fc69383f7080a349469682391b9d01fe02080231a0e028c6948dfd07e6049c03f82390c2e01f4026804b190a2fb42648c3b01ee3c342b584bc80ff37ac78d84350046341c1f980411bfa014403e823119f608ac67f81e1046e34340528b671a5a049c0518d2900ba016402f84c9187605c41698f13021e166c35886b70dd61a8c10080a104fa01fc0408bed08fa030a093c0a3098234a2011c1271a4a0fdc693802316ce0fd4691845301d602940518d2907e615ac3b884bd0c1618442e3808b015a098c1d58d1682e330ec6958f1f030232d2093c0a31a523c3c0118b67014a37f401d80eb1b9e08ec2a240a587e634b46f584050802349c69184531e45008e0518d29004634b42008f0a80a7028c2708d288047014c67d803f014634a46fe83f3046a131c26185a31a4634ac01181f703e637ec2c083fd087a01f412881df19fe349c07286ec80ab00ac0f9405383ca30ec02980a31a5237f46e684c5196a0614695405387de348c0938253094e079461d83c1045e) (q (ReplayFast.packedGroup 6 0x3c420fbc0251eae2ffc09bc47f01ca030208fc11f023104866a385830409047e16c804900b6014c6b783fb00ae310401a8e210d6e03d408482f91d0a356202fc04900b6014c6b783fb00ae310404d8d0501b603d402f8071023e359478a818d098235b208fcc41006a01240298d6f07f6016c02b80db0d221cac01283bb1eba047c1e7405f988200d402480531ade0fec02d80570136341406d86910e560094015805f1e92104c6b283bb1eba02cc1e7411f80a635bc01580b38af62b2a02fc0750092016c0298d6f07f6015c620809b1a0a036c07a805f192a3e2478a405f8092016c0298d6f07f6015c62080350136341406d86870d7a017c16c8c4100ae026c68280531ade0fec06d8049006a016c34386bd00be04541ed802b061a3a646ff85910419017e02d80f50232017c7a3409b8ada075a02ec40d02a613842b6850280af3104096805d026e04bc09d8d05192a35ac0818cc500ae2e040be8083098e35940598d670776026c6b48105882e3dfa059c40d0539026e21c8f550d421cb41e64057988204bc64a81391ab204ec6b581371a0a015c02e812d00a635bc01280210056039c240840d0826105c6b38d651ad23d7c7b3809b0e661d34302849e81370eec79d83e31a8e160478d405398820084029809b026e04ec68282131ad5026e02981210136310401a805b01ea008400d80b31ad6106c1098d05020a01f405c80c901be03ac26b8bff1ad23d5c558878b192a040c2728cc51ace02141fb8eed1e810416010821302aa3a5a059c0530242026c620805b01ea006c08586b10d6e1bac3978105023e10d40598d6507fe3c8c0fb83cd1ace00542078dcf0ea6168c6a385810402080c13e82631a0a033406d8bff1ad211f47874263828a054474c411f9882026c09080531c02041602d80f5019203ac79e8d68816703d408586bb0ec2048402d802108b2114c6b68d691e7a100c06885510192036c5ff84ef1c4e341426b8145192a13647928d6680a7310404d8121170202cc6b5813b023e03d408586b700b600b4131810500a63c5479e8f2307f235a46b28d6707d2169c25283d880a73d246b5813b01a6035c0658d051ad2014c5ff411f80b603d41f984191ec63c52082c4d71702026c07a8c41016635ac09d810b0d621af41318f49023e3254082811b023a13a416c802b1e5208845ff8e991eae0544682426381ea04ec08586b70242016c01680c91e7a3c8c6b48d650b4e12c41ec40b38242016c07a80210036106c2638d6501663254097810b0d621af4131807d0172032478a83f509c2359a131c12f00b6054c7be8d051ace0fd413140b38836048402d80f50042006c0a4807d019202cc78a83f51ace0a7627280b88167040c66280830036106c010814900fa017409b81391a0a35647bf8f7501c23de46b48bff09ae13946b383bb0a89014e0a2815100a63bcc6b34053992a106435886bd006a0094015802d00a602cc74c83bb018202fc2c6829d07823592779c0251dbb11f406043cb886a0fcc1e583d91ac904860228121192916ae0aa8f4c8427106c10941eb81d6115477c85aa8137015469f8c41004a3b747c48c95013634140ba8189031a33145c08d6d1bf207ac6b58f531f16100c1ff8d691aca113c7794f8b825e011401a805b01ea388435b86c3021a046416982d9060e35627a9c0c901b63c7422a8d6883d73414097803500b600942608d651ea6359c7c580ab00e207aa7c5c3f5086a115475d80db1ad13d4e09780f503d63df40aa86bf1ab21acc169810c83d73d4c7a4409b98823b747c48c9500aa34fc7c58b81032e35b404d8f4903d6130c6b541eb81de35a4064812f008a00d402d80f50806388435b810d05a63c346ac409b9882015476e8f89192a3e2c5c081971ada04bc0228d3f006a016c07a815302a235ac6ac82d3021a1adc373809b03d638e400a8d4701661d4c6b340b387f202ca04dc05b005a026c7108f23080635946b4827b889e0f62138c2710b7e09ea7c5c12f1a7e016c07a8025004200ac24080e71b8e054c0a885ab04a235ac6ac824305a6043435886b70d7a1b9c71c8d47041237b416c858f00a6359a7c4c021020633140ba817d1a0a2e040a284809dbb01d41f9840f0832106c20a8d671ad235ac6b2813b1dba3e0c64a4edd883635ac20a8d65081e359c1dd84191ad20fcc03a802509b23b743998f4f1ebf11ac2368f5e9f0700d402d8025020633140be8b810b3602ac5ff843501a23aea090c02b005a01240238f831ace351c090840f0b1e0fb27c3c0d3019a3e1636e8b809f0701240238d670442351a7c0c0db02ea04dc02d80f5004a3c5402480431ace3dc67b88bfe9eff054c0778f489efb054c6828155081e045407a802d09c20fb4797858f17fe3a647ab81189eeb01c424080ef170210e46b44f6381ae35a2059c4d9008a016c07a80250d621adc39986bd1c420f8479b80c908d602cc7af478d85b20454010801b0056032403e815502a6356474c8d0505ba0824066878c9e732ffc23f80c09dbb04bc022805b004a106420a8d691aca0f2479c8b808427054c240405b8056016c6ac821f042634fa2c6c58d041617d42d24213842607ca565c1f31a7d016e02d83068a4b074c68242218b1e083210ac55f1ad2102c23d83e883cf08246a3405f831237e45c0405b9eea34fc10a8d470442) (ReplayFast.packedGroup 6 0x46408d816702ca074404f80a1097e380c38f8e44800b001c010814b001235a40028f4909022e04023805d87fa100c02bcd65098e35aa023c101198a03fc64a80e117fe06bc04180330192011402d80571ace11b47a080470d5635b434a8135098a35aa02bc101198a03fc64a81af0066011402d80f5005a01746b581350d0e1a9c35e80559c8e046c23584d707d1011e21d8600800b01d4003814b03ba00142b68d6a800b0fcc03a80091ad2001c0a580ff192a01140808cc500b600940168135000a359c20784091ade359401c804700aa135c0908e210ebe190c0ea854f09e9015601c80ff192a04d4022805b01ea046c361820d1c41011e0d78f70800b001c07f8c95026a0fcc03a80091ad2040466280f5004a00ac26c80571aca10546b78047000a015439986bd1e6e04740d782d917fe0294060846b07cd015607f8c95026a0fcc02a4047800e00246b480571aca10546b780ff192a136409a83f300ea011402d8025008e1d641e48b811eda35b42a883ce80af03fc64a84d907e601d401283bb00ae1ccc7af83e080af00e407f8c95026a0156022805b041a1a1a004c007029603fc64a8021003604140778f6b1ad601f46b2813507e610642058d6f1ace13641dd80470e520022029c5731ad9011e00380ff192a03d401587330d7a0f9408e82d90149002601580b307a1001e02d80f5004a008400d8c41006a014c6b7805700be35ac2038055020633140b08047028a001c6b480ef1ed601f46b2840b1ace012475d8f15086a05f47ad4007808e058402a8103198a014c6b7805f1ad6101c02b8c41006a016c012802b000e3e240be818100ea2e046b68f650b363db421a8bff1aca010c1e0400780aa011c0a2816100a635bc02f8d6b080e015c620805b01ea0094010801b1e2a042c0248043000e002435b8d6717fe1a8c39780e100fa10246b28f551ed1011e0b08055020633140298d6f00be35ac20380571882016c07a8d0502ea098c6b4855f04f635947c08e571e2a01c432480471ab2351c177830c84f7040c6628175080e016c07a8f150092010c6b38bff09ce3c92131cc4100aa040c6628d0502ea058402a80531ade017c6b5840700ae310402d80f5005a3c540248d67081639c20b0c0c900aa008400d816100fa05147c38d0482c305841068d6882c301e40128161170203246928bff019a34140f3c56f03a9058606480cb1e710526205847d07d102f6273812080ab014c6b7805f1ad6101c02b8c4100b603d40168c95008a015478a80bd09ae13646b381218242102c6b480d701a22e045ff848b1dfd02f620386430216396427840a58b02160c7ac4055992a01140298d6f00be35ac2038057188200d402d80f5005602f46b384d90542341402a8d650292032407380e101de02943438b8117fe35a435587330d7a11b42b883e7023a09f42c182d903cd015602f8d6b09b2014c6b7840700ae0eec02a8d3f0af60f44395875b1ee505266208025005a05246b48411094e2e040cb827b1ad905260298d6f00be35ac02b8c41004a098c03c816117023db40a48d6c82c3014c6b7805f1ad605446ac8649008a101c02b8c41006a016c06b816084c7101c02d8262879f190c27942a19ade35ac20382a0817b325401280bd00ea102c2048d691aca3d74106805f1ad6310402280531ade101c02b803500b600ac1e0c6910e5602cc1e94263808a00d413183c11a09098e06d82628783011401a820d0d2e153c0ea420d81ae03447c240bd992a01140298d6f00be35ac2038057188202f426b82a1041a3412150c03500b600940ba8189031a080c6628b811ada35a47a982638abe1a5a106c0bd09ae32540a482131ad9052602280531ade017c6b5840700ae310401a805b01ea0094010802b032e2e042cd848101ce2ffc0a88dc70156356432484f10eb21d7c35e8e21023a034416c82631ad237fc1048449024d02f664a804500a635bc02f8d6b080e015c620803500b6009401683e908d6052405e820d0d2a1d3c23d8f2f1ad22ffc7ab8d05042635b40cb855117023d9c24e42138ad2075a106c02d02410526016804500a635bc02f8d6b080e015c620803500b61b0c710812187d211ec7978d6901a22ffa05ec02d07da0fa42fc846b192a01140298d6f00be35ac2038057188200d402d80f50056046416c847b1e5e35a45ff80d10d0e1a9c05e827d0412164a02fc05700a635bc620803500b603d4015802d0136341402f8d67081a04846b480db080a05247c48189192a2e040228df90d0e1a9c35e811b0232135c16c83e907da11ac2fc8593041209f405e86dc8293014c6b781211ad2101404d8d0501b6017c6b3840d00ae310401a805b005a13841f4846b029232540818cc509162ffc0218f571dda391a0a4c0db00b603d40228f148243017c6b3811f805a3c0a02fc09b1a0a015c0298d6f1882016c07a802500920fec02f8d69082e080c08f8c9502923d240648f14823f0094620809b1a0a017c6b48203082e015c0298d6f00b603d4010801b005607dc08f80c901a61e34066807d170204645ff81550d8a1afc6ac86f30d6604241698d3f1bc607c413084791e1e09f410682a10241083620b807f0c3612e208fc09b1a0a017c6b481f7004a310410180531ade0fec0248057006a016c07a86870d7a047a101c189031a2e046b6820181d6)))) (q (q (ReplayFast.packedGroup 6 0x3fc6208035000a016c0508d051eae0334710869500c21b8435086ab0e42001c0e8401780123254024805501fe310401a805b01ea005c00a83e10e6a1ccc3598687019a03446828d690216014e0048c9501fe31040818cc5000a01dc039818100a5005e02480550012325407f8c41006a040c662800500e6016c012801707ce0f842c183bb1ade359411a823b1a7e35640428e210d261adc37480f9010605f45c04085800a01cc01280d1019602e200bc009192a040c66280850092015407f8c41006a0014039805b01ea009439a8733002e1a1c1dd80d10196359405ccd69094e2e0202ac009192a03fc620800500ee01ec09d8d6b09c602e2004c00500ee01ec00484d700aa04d405940558012135c002807b00ee0154059c0b91ad502961f48f4507d9015600484d7008a001403d805b005a13646b383e909120fb40908f2f08d611ec5ff8d69080602946628101188200d434a86a10e9e0154059822d0476164a02ac1011882001403b80731eae015468240b39ab2002426c8d67005a001403d84d707d211ec6b4840300b6011409080a5198a040462080351c421b0c08a80f502323a64114822f1a7e35bc16986491281029600484d91ace00b4002807b09ae0fa423d8d6908063cbc5ff846b0242011408a805b01ea06bc72386ab0d821a5408c80371a7e08cc1148e988143001403b807303cd027e13085c681070b4c71c82511b8d015679a8d6d00aa2e0421d81970102028202ac0731e3a3b5421a854f093900260048d05000a011e03b807303a500260228115000a01cc02d80f5004a04c40048cc50202310401a80551ad2036c02e8e210d0e1b0c399878b023a06ac7ab8d6317fe3ae414f80c11e52351c74c846b1ace08ec02383e680ab00246628101188204c407a802503ee080c5588dfc801301546b483b90011017e03f80aa808f160c6b7400980aa35a4022813101ea068c6fe86c3008e00245ff86bf1ca2001403d805b005a394c2a7805f1aca00e471083f50802359c6b7847d07d61684078405f8a9e0014039807b08fe12dc21a84531ea22e0202ac045026203d40d18dfd0d86011c02d80db1ca6157c2ac8d6b1ada23d401c83fd1c41011e002807300b600940bb817b170235b402380ab1aca115401c8d6901b60152004c0f5034637f43618131008a0014039805b004a0334004817702f62e046b680470156359422a80391ad2015602e8e208013033476f846b01ea068c6fe86c30d5a1afc3958e5102620114002807300f6016c0168e530a9e001c6b383e909c235ac2af8f230aaa35a46b28d6d089e12da003c54f010a01cc03d80831ad212dc21a80a11702114c6b283bb07ea0f32002c05b01ea001c08080ff198a325402280051a0a068c09880091ad2027c5ff80cd010a02cc02a8d6b014a03ac5c0803302ee017c6b381051bfa1b2c72986bf0d86394471080a107ea146c6b284cf1ad904160a784d70171017e0048d6900aa047c6b5405581660014682809f17fe033400380ff192a04c40808cc50346011402d80f5005a017c6b381051ada133c6b2803907fe3c8c34386c30d4e0152082c0cd0262068c07a802d02f615540e88e530db6135c35383e908d6391a02fc0051a0a027c5ff80cd001235a400380ff192a04c40808cc50346011402d80f51e6e0fe43618e211e4600cc6b28b8101d6017a059c0051a0a027c5ff80cd001235a400380ff192a04c40808cc50346011402d80f50816105c2088d671ad6359479b8f230d85027e0048d69000e039402f8d65014a35ac04f8b8101661afc39581051ace0eec35783ff086a0f32082c0e5004a00b4205847d0d5e0fac78784490bf6049c6e340b3800e00246b480e5014a35ac07f8c95000a34140988101198a068c07a802d02363cdc26b81491acd027e00380091ad202946b5805f1aca03fc64a80051a0a04c40808cc50346011402d80f5005a034c0bb809f03a23c8c361811b1e6e135c10a8d66814b008400d814f082e01f204fc05f1aca00e400380ff192a00146828131008a016c36f86e10d2a3c8c1f98d6b029e3d2202fc0091ad2001c20881111e91011e0bd8f6d1ad9002602f802d000e01740028d0501b603fc64a8131020233140d1804500b603d401586870d4e1af408c811b05b2135c0238d6700122ffc7238f2108d609f41f4820900f20c1474c4009800e03fc64a80051a0a04c4022805d01b6016c34380471ace03d40808cc500122e04010801b01be027c6b5814f081a01f204fc0f500b6001c0808cc501fe32540028d05005a01740048b8101be04c402280db0d0e011c6b381a30d7a046c26b8e210dc200942af81d102f6122c0558dc71ada0fc4787845d048611342fd85c6808f001c07f8c9501ea00146828131020233140d186bd02320b643538733008e35bc02d805d00122e0406d8021003600ac79b80a51ad6053c0418bff01be01f42098d65077611441f14083810a3d02023c00700ba001468280db01fe32540988101198a068c022805b01ea017c34386bd008e046c6b384d71e6e35ac0a78f7680bf00ac01b8aca808f103c07a805b000e040466280ff192a0014682802d00ba00245c080db0262068c010802b0d4e1af408c811b05b2135c11083e91d3211ac6f88f3f01be2ffa004c177010600cc06d8131034601143438e210d221af436486e11ca2) (q (ReplayFast.packedGroup 6 0x1a1a232c4af0bb214ac21284648d5b17d41ca46a38d6a1d3a12cc23d05560962350c159038a067a203c407000d1a7e0b1815912151a760e28db2880b101434a46918d2234aa349c17d16dd1a461908d1e8d0f10743c046778bda1e02334c04f00a216520ffc1ff0ccb1bc4361465d86e63bba0f1c1e305e916e60f1820a879b18f42bc842107be0f342dc463b82ba0c661b38241063118762e8857c8c170d9477241118bde0442300c17519a9143638c850d0b661e4a2fcc15d12f5168632987670eda1e4c71f85b5063916761ef874903c916360b184211b6909c601f803b04e10cd619b833511711616014802d02d515ee21184648ae717646eb45718c6a387a2a2cf0d1ba5096604e85d704b1149603b8071057d146e07480ac89e30dcc0e28cb5187605f45b344cf98ba2e5c0c48d1e8983175c3c044a7832a065c68f449f8692250a24dc17f19611236210850e861b01cc038830c879f0f3c51182f914890f3e17f83ce88f7374c0398ece88f30e24124832a88b73114665817d170d112e225845b0b8d11be66a8d1502ee2e4a22cc1df07e1115e20f850c88a73d0c05544518316063c59a444f9af6356c1d48d0c88933c7c0448278883303a405844179822347c0d48ca288270e1475a440d8052381a205c0610ea21272204c07500f2074a200ce891d0606340c88b3887f7314c66a817d17250fb61f68a2505f2291a004c34700110fd6116820a87e703ac00a43f181da074a1f7c08d1b8d0fb618082ff140d0f9601480c087c30a8419743d387a60db41b7893887a7252c1b989ca87a317941ef87490b110f3e1808a04879b1d5c26f43cb8ef616221e4cebd0f690f0604480ae8777176c30f43b98e021c321c0ceb1018e0244196433b81fe0492182c2a108ad095e1a382ab047a095a181c2430bb6171a177c40f07d1014e2f580b500a61972159c5dd0e0a3bc413b42a1804e00ac0b6429d883e147c6e1428b813a0d4c5b9427b89663952107c2cd0676182a033c067041d098e2bc877680030fe40004261883e1cfa08fc407023d08ce2058f188443148c77142158bee1c42009c1350025033602680cc841b03447a04203826a3cda0fbc1310d3d07be33b866483d708d402441e788320aca0f2c5e50d390786097878a810f021c24640df81be3c3a0eec4091d81076e1c3832683a306246244167856a1f520b2c1c51a1505866dc865c824f100c06e8686817703ac0584049882a168a009c4d901fa0472000c04909b2004c79380010d860472007c00f01750486072847f1d49047e11381410d2904462ed861c821703a400a410981c63ae2082c5bb0b8609ca07cc097012a171a07ac0eb094d03c62f9842301b717642e340cd828a393205ec5b70b621d1c3bd846f0c0a161205cc2930167038c3d440a588160faa050c14b03a5021603a81e481071784145405d8cd22bd202dc3810db21eec31d405380a606e202bc0e11d4901560a2890d0a2d014e36b87b8802f039c00ac0891b8d00260f48d3e800f38843af84f2800b001c26b800500f601dc059800907f2005c6b3400980aa002464a80ff1882001403b807300b603d400a8d670092014c78a8f871a0a076c0048c9500aa03fc62080f500a6042c35d8761000a153c27a86430c8e35bc11d8d5880a7002464a80ff1882040c662800502ea06046828d6d0ad23b5200ac0550012325407f8c4102063314002807700e6016c07a801500a62ffc0218f1502ea1492029c02d000a01ec00384d71e5d00560168009017a3252003c0550012325407f8c41000a03d40038d67002e014c6b782350476005469f8d591ad60b4c08686bb0ec2191c2784053800e359c0048c9509ce165c0038d67000a01ec01680a500a635ac0048c9501fe3104002822d0452356469f864905a6284a029c007002a359a00bc009192a001403b807b002e35bc203829d1ad5005e0168009192a01746b4805900aa03fc6208103198a0014039805b01ea009411782350476351c69f8d5905a600546b5810d0d6e1a8c3738e391e5609441e58f7b07fe2e046b28453015900560048c95000a01dc03d829c800f001c1fc83f500ad001e02a8009192a03fc6208103198a00140398025000e351c114801502ea06040be8d051ada2e047b781eb1aca3e0c6b440158012325407f8c41006a016c0248055000a001c6a382291a7e08b46ac8103198a03e435b8e2100e600947c38d05002a3d7c0508d68802b002464a80ff188200d402d804900aa1adc7108f871a0a1ae438986e70d621ccc00280071a8e08b46ac82291a7e0b4c1178d6f00ee01cc01283e707c200541dd81ef1aca1664042830317fe0b6406081290a72076a003c04900aa002464a80ff188200d4002807700e6016c07a8025000e2ffc06080bf08d609f400b8d5908fe35a402980831a7e08d46b7858307ce1cd439d87330d661bcc3b787590d0e042410282fb05b21674094849b09c613cc6b54083800e2ffc0248053000a01cc01280c108fe35a400b8d5908d601540048c9501fe310402d80f505a6042435b820d1e4d014e0048c9501fe31040818cc502fa166c5c04017800e2ffc012800500e602fc13e80c108d6016c119823b1a7e35bc0f083ee800f002464a80ff1882040c662800500e6009400b846b1ebe35a4003817500a63412003c009192a040c662804900aa) (ReplayFast.packedGroup 6 0x290423c838b13e214f455a8c45038a246a1d4c369188a108412081630d7e143c1d4865d0ed10e964c5836902121234573816316160b3c29d853d159e2b3455a84bf022e10843bb86d30e12143c0db82e50eda0e9471f8ee48bab17541ac8658891b1234584465b8cce2c22246c537091911e632d84790ed21d1c29d8acf0a7a2ad457b86611c8227c429b85df1606262c57383df016a108423a463786f23baa2f1c421121639d423a448d8cce2c2a23ccb0b0a6e11e44c58a6f15cd11e629d85370a7a2b3c5738ab5078b12fc24641098bc628ec08489eb15ee110a084c97d021229a4487815908f20f1436b844314b62acc0e28dc08bc725f4487810914d223a40ac847915b20f1436b869915f614fc34e8ac88b5b18f46b145418c6e178a23cc47915f113c61208eef1cd636b223cc97d021229a41e2868b0d0a058c19c85ad1b7d0f1657c890f021229a438e8339078a27ac382897c878b0424534833908862bdc51d878d12f9093e2e7851f0cb105962ca8593078a0bba084c24f1476042417c8a1a82131504084832d0b8616fc0b289b9088611e44f582ab03ae093c4be8a1b068e0c1c6678d591a1602cc0d28c06862f107c18b424f9a4a042431f824f065e0e1c221424f92fa243c0e281d702ca26e44f582ab021234fc2df85c3049e0c7c6838cb50e4e02cc2788bed1c3a06bc5794d2592fa243c0e2816513720d340eb81090c7e27ac155832d196634142df85c3049e1c9c0598e7317d634940d78e1d1905309661281a9176d2bce487897d03ae385254ccc0d1a2e06a464f42c1980e06a464b41098d322bec0b289b9121e0d34579832506420e244be81d713d607141558d050582042c0848b6517d6027405a8a9901e22aca579caf90d322bec33c8d4f15e51bc611e82ab0de134fe69f8afb06ee25f218bc5210a160c5c6d54d3f9a7e27ac57b8d469ac717947024d4794760dbc4be4d3f86e625f2474c37711d22bea3d3c27d016a031c5f4416582ca150657c890f0a822b644be81d7038a056c2218a1b11d219e45798e7714760c1c17c8d0d064232c22a0c97d15f2243c50d81c503ae110c2a08ab311d219e45798e770a7e28ec1838ac905960be46868641022e0e2417289eb0e1e1b5c3d348e986e60dbc47441658886091c0ed8a3b14360c1c17c890f0692243c4be81d702c934960e281d718711a6632d84428d0b148c48743098bca0f7c2bc869906121de43a1868503c923a64f58af714751e163c288e906a229f25facbf5036a323262dc65318b5346625f81630a1d06f60de850e98b7058c21086770e361da4552caa50c5a143a622c163084237043698e091b62143c3168df4837b1db436c81bc983317bc38845d18aee17420b3c5db02cd14ae212852b08bd2dce12f87268ba317446f34afd8bba117a565c5f5056a16d213bc16f1e3a091c13b4ab18ad2145a33bc2410ced29c629183451b8504162ed81050c3d0f2e1e584de94df056c48d4a5b8a7a150456c459d8c7a1672529c5f50ae5292e2ec86ea940f14ac6db416182c2193a500c3731c55253e393861e91c329bc4708a06811f023c0b548e194de280453788e114e2253c29d853714a6296c0b7815b0a461aa4525852f06ba338a538c35114dd2996257846084c314842eb809d04c1281e33d8a64940b148c4854a018cce29c2377c74708e9004636086ef0021272e04080b68e73099439c4443894e2be43338afa8883099c08543fd883e175c04e844107fa110a4e3c14b1b9926be5b18197186d24ee01287ab80e2044a16bc67306aa07a416b87aa921712fc71944438a42110a374c5211c4516d62ec85b4894f1a043744259869a09621f0c189094d093612683e0866b0ce419a44638bb2118a2bfc5d10afd169e03985a691eb0bfc17248c78cfe2b423eac67f161916d6257861e86371d9c3b687931c7e16d418d473b8baa1cea3d9c5f10d491cce2bc85e50e651e5e05a8c1a84b71a3c12d478d859e0de4766478b9a5206a460c431d86f20c7218ac24106291e1619b833912451d3e19b874e8f030cdc19988cc8eef36c47048776892317cc24844298be610a23bbce0b0a1d1a1e2e986868edf1dbc0cd819316cd1dbe695818f17391d6e08b89ae8eb325e408b8ac28ea708ec6e8474f82ba3b9222bc52108ad1cd62f987348e9b16f42e0861a8bf717ec2c947499876064c62b450d848e0afa18ec2cf0ca2058c2d0850d06391cfe2ed861a8e0f1c1c18a473b868638f4383ce3b0cb10b5e38382d680bb19c402e8afc88cf010401d84668e6b129470d43cb87961d52338c6711ded0c766e5831c8e67194c11f84c1883a13022d9c5b70b6636f43cb45a186f20b3c0b185a08e5f02247b2472d81f205aa395cdbb0ee519de21086768e53170c13b47218bb609d2389c5db04ed1c160ac83188de702bc1e0808d0a2d0a2611e82ab05111976380865c867705d462d414382860cea378c5790bce07f43c246eb8bea1eca374c66b0cea2bf2181c5f506051b9e11582be8dc317fc3d946df8cea2bd236ec3891c8112660ac84988db70d441a588c68d970c8c2e346c98556271a2bdc5d9094a15ea362cc1b195206a46954463894a108c23146bf8842058c1b48db48d7b056465946bb838a32ca35cc195169d1ade2fb85908d6b0c0450046b396ca346c21c8d188d630d9c49d46af8bda))) (q (ReplayFast.packedGroup 6 0x300c1578896841702d41288679100901ae09184970416095c0918497112e174c0b9864d0bda0064034801b0396030c020806b106a0b3419f82411bb21c1c38d8437162a1a1a12bc4970246125443b88970bda07541b182511c82221c29d853710ba21a41ef851f0bc50946091820b816a1ff2035c01900d2006c0e580c3024601b410582c702461ff400c80690036072c061806b007a00ec13887d30642074c0e28e7e841700ec0208c1308722caa0fbc03b0082307421e8b2c83ab119c23c41cb88ce048c0e588ad1131072e0e5853d0246225c341887a839719e429e81230cf621da0b9c8210cea207a091c173103e048c0b9c46708f201b4035830f03aa19d40b981f71112007400d820b102e17c444082e31056093c41b848503960d9c120871b0bb619ec380861b10f214f415488011dde213a127c38705e107de00d8817069617c400e806d00de39842c888810412093c3d687a50df636ec12b8485101620dc2ed8de5070e37a427382f282e7006c036806b061e075433a8817069622040fb824f02e61e946dd84851cee20da0fbc01b0cea205c1a5806d00de09442d1880b049e07dc3eb81c51001093e2e686590cf6146443c877f0a6e20fc127886c83ef176c00d8817007600fc3d287b11b761c942428837048e09d415483b706c639020eac88311360c0412d801b103217c4036806b061e094440685db03aa20e4329848504821c6c0fb868110f61a94733884110a6173c35741f791360c04036806b061e006c40c81d51072121438c82cd0ca6165c0fb833310c507de3988301007a010431981f70c9612fc34084eb10e221ec29484d4866714ec340887a83ab006c40c8251101a176c2f8806b00d2006400e806d00de39dc104882d05c622343888de5090637a4429853b03aa201469d87a684a3006c01f8251055607a47318d3c8397220440f81cb10150bee2b3861e85af14f429d83e884b715dc441420f868207a412d820e853b10ec6b9428f803601a401d803f00da177412382c704e90a2e29485168037119c00d40a3808a3aaa00dc01b113e028c33f88988147006c2fa88851046228c051828f108a0a2c28f8874851f1464147877f10ea147443e40a38036227c442867d0ce61eb43ba857f0b2e196c051883105960bec16b428f8a5a0a3c2b9428b8036228c33e828b0a52208c0f487dd007600fc293809d16f10a2e00d8e5e83ef15dc3c941cd83d20a2a00dc01b100207dc00d81cc83ef14f400d81f70fda383414e88950fe214dc3fa8421097e1ef448d850f15ee1db471f87e4853b14a429787bd0fea1fac4028351123604920fbc01b1002073634087f8803701ac03481d3003504962e9829c80372bdc0928e0d09ea006c33a882c8037383409284f50036048e33a8820803738340928173003601ac091806d061e146401d801b003205ac1ae8503039a07143e087d906661cec64b8b8b03ee333a281c03d007e30dc67c82d51a1513d641b882b0a32226c39d880b1cde19e40e4417382e6207c17c882a82e70bfc180881c824b006c01e804109aa3ccc2c38e0d00d601a401d801900de13d428185370a7a15ac0b980c115ee1184092835d0f86105c3c0c3390f011f0e3e188e9107e19d442044f580d200f401d801b003214ec29f854302e603041ae87cb1cfa13d474d8e7f035e32cc0cc8c2a824b006c0358125007a00ec41988250fd21f02490ccb514ce32123f4c1c50fd11f2e0e681c50f951fa608b8e9a8fcb1fa43f283370c15246e0ae815b0fd11a4e61f8693197d243e59b8c3902ee30ba3e1c7c30fb123a6290852710e122b633c88a2912b00f402084f709a90a9e027804b0b8a1704153489386ee0da44e8489184be3b0a407c8e50cea239a3eac6670ebb19ac511470f83fe0462277c0e30e1d1276201849d0eba13ba3e4c4d90d2d1e1e11d8df08ebf157408441d58a7607523abc14b1b911cf60a2890c8e57198c4bb472788aa02ea387c2991d711c160a583f08dfb012c02782a68df30dbc1b289568daf0384050469f86420d722fcc69f0bf222b20ddc1bb0a9e01721a2c345134d1a762bf872b041d1a6633a8aa08d1f19d453d46858cea27da33ece6f101d19c64ca866f8cea264a334c675124119760a883f0845f08bc105465b9122166444f43cd897e0f320f7c1ef0ac615846d244a78d021a0c0e441ef9a6e157469a41bb83761f5458741bb8cf219d40dd405d83de19c4253805c83df07bc08444a78cfa2c320f7c1ef161d110e221866f094e19ec58745b18df21bf227ac7cb0fb214743e4448d8ba21da223cc89f0cea228a233c66b0cce226a158c2ab056220521f1c5f70cd10ee65bd8b9b17220bac1168208874b19d40e442e585261ea2029c38300a50ab605580b10bb63d0a07fc0ff1df50a3e2e285bf08cd0a3671a83b9051d07ee21087871cb616b20a3c1471219072e242868f04ad07260dd867b161106ee32d81ba801f018434a873d0d56003c1f141bb96160e9453981bb1c1a27c20ddc65d02122c2c1d28a73039206ec52041c9870e11e20ddc98b06e604242468ae7159e12fc44a8893159a045c50f82cb05f20b94386870f0e021b5c3ab8ee909be0fe434281bb0392072c27a875f1c4207ec1568287851a16c414346858212262c05a853d15691976084853b16150e96585898b021212345738369074a) (q (ReplayFast.packedGroup 6 0x6d45fb478f9a4e322c0d88cba8e6b1cd43e581930f1d1f2e5b0819b1a111cd66b68d0503222e02005c13300151cc63988735172e05dc67147c9830e066c5a7473182f2064c39847c392be148c4ac47c186a20d344d247bd8cea22a23d8c17503122d62383c70717791e9e1cd8d04868f01bc45c834711991e3e0c78b868f130a146a4477f8a2614c235cc17f197d002e16f800a8b23139c63e45638f2a30d40bb8b3c8a5b164429685630d7230aa3bbcb53031230b23a7c33706a2255239ac19102f62d52398c18f16b91ca65b78183197d1c7e6478d2b036232fa020c041007d1c6612f826b0b8d1c4638887191732064c5d64719831e06446ce471196e234840cd8d388e1f31640ba8cde899f16ec39443e1899e1c3c1f08b33033630fa267c4cf031e062c0c98b3c899f133c0c68191166d0f860cc83e116dd1c3e5b283e11871131e26384608e1b05f45b5470985f228ca383c189031a2cba37ec2c3128a0dac4a646fb8bfe0a8a37cc38705e509b664b8d7b05c2353204fc26d013d1bbe0d581a9182d1abe6108c3b036a2eca28ec2dd05c23542283c51d0a0d1ab60d88cb28d432f740d48c7484032f341008ca48a0f24842838bd3036a31b2341c0450d0508ae027822b00f91a2660481ab17851a1e0218bd08d07010c5e0451d8a0e14740d681ab177d19f609d812f169519de5c48605170919ce5f982011a4d17ae62386051885178e2f585e3175d196e33f868302110eae1d58e968c6f308c61b81a917690176301866d00b918d60d48c78879b01141e645eb835206b461345e383562ee2113c609175108963048c668437089c10d8225042e354a10dc2271a8a086c6b042278432089c1118d4a8b9f340410c8d148b732d7c10c8b62801f010c23683f7001d101611384048b6f0a5c2cec22b04111646296818f0f1d161e5f58cb3035e320a2b1c17f03062cca296ce73121d14766398cb503522f6a283c5070366069c0d88bc08a0f24840d281a3178d002e140800a851b07f41ef828c8a0732ec65c855d09c232f226dc4bf09b6242a18ec641097e147c18e428d816a17b471a828d0e1a16dc377429b826a1364279426984ba09a414d43e581c23cbc24583e489eb01442078786861330c465a818916ad02f605e830889e334ac62f817519d1139e08a8e7d034606a45f144c18bf2255a25dc1fd03f512e66778563197912de0be81771875128e25186090c0e33ca251ccc90c0a333224ec3df0bc500e62df85bb0df900de01c803700662dd224acf2d04110ba60fc82e8890b12bc75742d3822e0b4a233c2cf0c6e058c2334479818e03140138073041111d64dd8675137911c625f83a888cf1ddc384445786de0b2c32884bf022e1e4438489e8887f02d455d443d832a2d8a06ec6750211017e7a1805e807b011400983f91d51004630480dd0945003609a84f31cba00f2005c21700221aac05b800b001a1c3a0ddc1bb084719ac2114435883e14842834229845216e2214c08902d5108e33681c880130024214427b801209ea066c00901990ff6004878887bb00246f04031801200c203ec00900f90f3609a87c882c317ac0b0429d879a0a746bb84391ae90a7621e829c879b2e1c5c2843717050ee62f886ac86e3025c21943558aee0b2c3c84341826a1364236849c8667057453842f18bca0f32107c23f041d0b8e1bd84f085ab0dec62241618c720582169c63511e90b1e328867685870dc437c41658b820592158c5e50b390a3e29083fc8507039476e427f8196272a13ac0f91bbd09c6326868684b70cdc350425782b62802000c135000109561b2874e84a70d641aa88ce80df0d440374251897e137c17e87470ea9082e67a8c1f035e32aa101c1a517a108060d681b5191507de21c8d2e83d315d40eac75709a9072e39a8715047217642f984230af603a470886eb057d05ce24784870b8d048e2718ee0816737bc24780b281b702d42f0847508e616dc3048eee81873a4c06280c1097612dc04885f501b5006e00d891f15da148454f401b8036149c28f890680df0d2c1a788ae80db03dc101406b81ea080426a40698112144c0b6404185060a046ab403f980a2ff413f8c1a807b04d408d403b9a222fa42368d0e803b1d3c38f8456803723cc2918a9280332cfc0d48b228013006c0348019007e01b409181730396030c00e82c70012206444b8853108200ec1578883101a07a47348bf88013048c00e80090cf220f2004c1230076002433c8808801319e401d801b00d201b409182c702e600fc43f82b106c2002201dc01b00d201b409182c7051e0d74138401d8396048c00e884b0cf2214a00ec01d0036048c40a801b0cf2206200ec06b003a07540b98123092e125444b880910ee0d5429d853710ba1aa4434401d80d2048c00d806d00d60b0c2f6806f039610d425c8173007e01040fb80b5003a1f8411e82ab1636350458c84c10f5a35cc12a843f087a1964402401d803600f401d801d007e2cec5bb8b8505a60a0c14083b883ef01a4091801b00da01ac16185ed083a01bc0e58435097200640618173007a00ec01f8041183a2cb45fd8bbb03ee300c238843f04a60b543a183dd101901ae2f6841d00d201bc09181cb086a12e400c801b018605cc01e803b007e0104036806b041630745968bfb177607dc21f82d508e21d0c3448659058e) (ReplayFast.packedGroup 6 0x3604629817f19a9002e63e8be31996002c66143fb87f61f240c2818116691f265a9819718591cc64e18301139117ae2f587310f92208a384ccb5030230ea324c87910021c22203c649080d1c3e442870e86770cec68e413f827e207a0bacd1719b205d462b488980de266a387c70f1a350cee19d8ce0887b10f461b4887972a337c0bb8d1a82f330b40bc8c36910b22140bc818b1865221665d817f1879218e1a4886291073604685818d18912206201869690ff333c62481751a1521f66c08ccf0302312243dc9fd05fe284a43cc801141d21de0748891097921d60be8c5c90e3112c26a486d9e8601aa434c2f9060228d2431c33706a22832422c17d18d10d4e42289b684a70d4c1298357133921760ba8bbc90a702bc49d80b088df11bc429819102f62d42429cccb02ee2e1a237ccaf1a1206145b0425988de09640c8817b16a5096612c8cb08c03214c300818d02f630b2300c60118a5214e6588d15030230da0c4c84f18a634540c48b92909f26bc0c68191166909660c28b62847b175c11e825883a32e2c0e88d0a9097080c1908400908b027454b43c5878a27fc17f8a14908319e47a540bd87be02f21e2c3010789185e1a48a2686a7289c1a989c0878b285417c8a3684b3185c12c433d867a18cc1e2401d82ba00721b2c55b154500761b2801c810709041b38082907f18c431c8a56907b19d452f48398cd62bb2142c28505f920de33a8aee906b19ac4fa48338cd62ae2347c6670d1d1dde3338675157518ee19b863a8dbf231c56944bb8a4612ea32dc2710e350f1625f815d0eee0f121b6c36d0bce0a222d8c4bf0c660f7c71984db0ed21dec32181e48a1f042432d86de86370c6c28743f587ea0bda144c2590b620a223bbc2cd0637194c18d43c582ba0f12067c777019d02360588dc7017612f422585d9011a117a286c2490a1920c669a8cf102ee2e9a416c5f5096f0ad41dd437586ea0582184c309096e2d9c0ba8b38819f30dc5b1817d1961002e067800a905716f42e0861890130f7c26d44258b7a17042128452900b0c0417c89488f1f00d40198b368ac320143c741b18362306c65481af19d106c64048be303622f422aec5610ab920960d681b3197d104626a84111da1205e3f686fc8f4f205c5fa4283850600a40a4455d8aba32ea1cbc3971a2e1e9c6854805900a069c0d18ca4900b339c0d58c788f9706940d18bc48d8b20143e586c490472d940c28cb2903f04d441140bb81d6207c05d482382823202410c13d0262326a40fcec300fd1bce71286f28eb73b64464891d067e238a2d3c0eb1e39156603a85a68aab1d6c4d144b18ab212c42a885551a4d205e0d581ad179d1cb60998c8c8db706a460545598962367c2ac8d288ab719ac54f4557902e247a258cda31b42157c69544ad8cd626421d1c369145507be1d181ee889f1b6c488834914390cd631a833480fb12c4256807c8747155c2ad85531a650e66080872c872f0e8c1cc83971a050e8e22783a31a0d129625280f10af6170c12f83ba8efb077c3be442d8bb610b2383c70717ed207603f861e9033317c674817d1739205e335892287bb0f7417940c381ca030a40ac67512fd20362f883ba82ab055471743dd82aa0c1c7868f0b07ba0bda405c67b0d022642404c1b3036a31f238fcc6f17ae06a465840d981b21c7a402c805035606a460d4805995206b45e840d981b206ac0d18ce881b331f40d38ca881ab036468480d516dd036606c80d3170d200617f830113f50ade15b82b900f90af615d82bd00f91ff61b4836712690dae1b5837512551fe62de85c10c3d1fd61b383148667107c19942939d1e0a4a1d0c3b507411fc63f88bf1191206bc65c47f18fe22f7c0d48c768fe306940d18bca8bc706342f142f18ca20bc214dc3f905350f4631e83d08de30db437847ed86e6224a3f0cc6319da05f45d147d39682065c610437f964a065c5d942af85ba0b6c6494227855e08940cb822681e703cc1bf46b98fda1ae43e98c3f02f230d23e9c7d3030e30aa35cc7ed0fc2062c35c47ed8fda30e43e98c5c8fdb1f8468f817519c51e5608583e083ef07dc5b7420384061e543f68b4f032e30aa3f6c18503022cca3f5cbbd165e05f45f147c183021f023f4c15902b6298200cc1910031128e0808a88875b0abc113818509450eae1d583ac8f63149c2908a38875b0eb474b47778eee05dc0ba8b348e1b1c3461987b119751c3638687b102ee2cea386c70d18790dfe696807c851b0dfc14647e58cf2201a3f0c1990fa60604659434f8ff607f43f34335866a22c41a788e68f87109476b47958f2a080c0bd819116611f060cb819916a91e260be818102fe2e5a31ac7810f81139e2738789034a18d23c4cbe103462f32394cbff198a06bc64a43ad875a0e9c68146a19942303c0d78cde8cef1f0c29387c30a4225e214cc2991bdd181e33f8679123d17ae39887291a3d089e33b8607044d0b9624382e48ac719fc33c8990844b17ac3038224855f0abc2b1469397de1a840d281a3179116461338418855f18242c84083855e020a2c8c6051af1158e6bb86071b4d139e6458bf3035e32ea101c5630d2501062c884e7040639f201fc041007e1e246b847dd865e0d7a1d0c3a10766356a3eccc65174e05f467847d7835606b45e244c78986131a3e9c18d032605ec61747cb991e))))) (q (q (q (ReplayFast.packedGroup 6 0x2d046458439190d0d6e08b8c6c868726c44d48e4f136d0d067068622852737bc071829286770dbc6d9432989ce0a642b0432385fe072216dc98d0cce263a168c351093d0ace4ca8679131d09be434887a82231674088400f81a2003a136c64108ad00f609a803c84d718f41e5423781a20d02108c3f90799081e3ca86b883df238445a83431231076e3a788ab0672229a0e8c2371d4d071e3358667123d05e631f835c827b040c214412381d221dc15640b98ff21242058c4870be611fc05c861e814f176410387d10c4101f603e8822812b170c2df839880ff05dc5be4069827a02c202fcbab108a33d2002c005012a017c2cd807f00d2110c45e81c70e4e048c70e84c5112e0c1c05387108247025403f81c70e4e2224034800500be110c45e830703ae166c0bc80b308a21eac0918d94838f110c034807f000a025402f82d1048e197c25e84c280ff01fc034800500be025422183290cbe143c0e380e905b60cb20e3c5d9103a187c12380ba80ff025400280690886075c35c84c310a501a60e3809506c209bc133805f048e110c28785f110390016287809500fe01a4081851305421dfc226845d03ae017c4468a4b097a1b2c43b87031d860c9444480731e1a0bcc002820904da0e5c364899e80ff143c0e881d7012a017c10884430be239dc03f830703de076c227845102161c64441810101f1084604a805f088617c403f81db02161c641358515105639ec20d84f90579076e30f83bb0bb20f0203fc3f30b4e091c03f41d18a1e017c0e38323012a11041b0826f103a17c422141c78a1e02541b080eb0885025628780950e2102ce402893d05fe250204ac05f012a02cc2df85db02830d8419640b38282017c2218e0d038e227c059847f104605ca0e3c05f088639dc18381411c3a02540eb80ab08a2132c0e384d10081071e2a9887c8283017c2218e77060e075c04a80cf08a214b41018e131c1a17c41b08711048e37940e38511078a14c40ad80f10f86111c2138649018e1c34281846d1cfd02c609981411919029e0eb80ab08a20f140ad80a681571c7c0558be9035e3202055c1a503462f0a04ac0b103a2143c3bf85131122025405541d18a1e017c19280b10efe084428982a103ae22342ec80f10b8e09d42a584470202076c18384c703a20acc22888891b29097e1fa82f28423143c058877f00be0c841918513112502c628784431a9e075c05884430be20f846e68ddb0202017c1c482750bb614941d540b18162143a07cc0970a2a05b2058c05f06420d842ed84430be21b2c28a889106c2176c02f84430be203e4365851502da040408183210646075c0b980850e2102ae2a584cd08c502562fe8660810b021420081ad036a1f4c36240858e0e08441bf405f8a1e02ac042888d0156017c1ad809503ae02c442985d91e8602ec4a740b18d721c9c29885d910ee187a042c05f06b618d404a81d7112e1bcc71284430e4e02c429f870f1e1a02140bc875f067508be45188ad0d5a320a055c05f06b6075c04a852d09a217aa053c55d0971017e38980ab08aa110c2878e1d111a03ac26585470a86353c27480a70bb608bc12f8719056a017c4158e91071908be05385db103a1cfc1228243045e0e3627a82f50719151e446854704d61c52389c09506ba075c2f584d108a91c46405861b902a042222ac35d012a02ac0eb852d0d7214c422684550886143c44687191019130e28780eb8bb617c422980eb1a4502ae04a8e2506ba075c26184d10a2e17ac2de85c50862226405581f31e3d130e1ae80951c4a075c45c86b90986110c28785db0be2114c4368d228c1b05744a945ab80821a4c21b84e6812b143c04a835b0c6a05bc28a8e9f03ae16ac0808ddb0dee22540b5860d075516ae28a879511720f041f984430bb2208c04fc5f10b8d02560b785151d3e075c04f81011bb61bdc44a835d10c6143c0b580950c1a1c4a04fc09f0a1d0e5e0e78396813f05bc0eb835d1172022428a81d7088617c42ed8719013e041430d806b0b560eaa309c6450c8e360a306c0950dda07bc084860d0c8a1c42306c60d0c2603e2322c6450c8635fa464c2c11a15231e2128516917314b428983e0916331c40d48bd8915f06645d948ad8356069c63848a39a2e327c0d18cd8913f031c49d80c4913721f467a858f8b1e34da410c5a30c411d7e323875e8f831f0459b8185185d1cb630f86210bde168a09fc13f10421cb468947ab838e161a055c02700561eac055489980e601dc6f548979c4a214a44ac1010851224e078889090eb21d44a948919a9e152a446c5f10be6152a43ec87d16b6064465e487d82f606145b6487582ba25da112c225039221f4323887484d709ac07484530f861c6243fcd610c86357243ecc510c8631520bcc17910fd143e253850e8a3b14746c247c98f9221f40c38199185913ce32384f2910b315c66c81811b250b6e1238ec2858f0b1c38d426d85b609b464f82df1aa921e60c08bd290eb191463548238b7e39b22c7c17717550b6e13682dd05b63242117c58f045d1ad67168d928a3b312c0cb8b8c855f14741578c9c893731245c581971b0108460c8818d163d044675f81110421017e075805e8017002c66a44518d6a042221ec03500662cd20e8c1d108a210f20bcc1790316126a21ec43d1a15207e1808a2890032e5c43a8ce28f93) (q (ReplayFast.packedGroup 6 0x33c33a864d01f622dc246891282bf383431185ed016a19d4480849d122d044633a88fa81d722dc6d788e480f701ec07588d511be1cec45940eb8d5216c40f7407b91ee234c18e88dc801f02c429e85370a761464007807b152a257c5468a85079a056c3b686d9038a06844eb8af7067628c203dc00f016202f429b853d0a76146403d8971132225e44b4890b083e1da43b6877b1c7e03ac4c4811112aa18ec12a893915ee252a088c98312f219444b485f11cee383406789390ba224a2075c15f03c901ee05e80b1001e14dc29e853b0a32071403d816f0fd20e64075833506be32ca03dce0d1cee07142f88111019e01ec0b08aaf13ce2b744da841d0bda02d42bb823d0556073458b4161838a056c18b817503422662088ce7707a617c40fa811115862abc5728a3913ce17941ef81fd051a1d64091c62d04d504460e283cd02b60c5c3b686d9036e15542ed8de51d2a03e41e78cb080d306b464c400f816202f429e85370a76003c034867512b901a628c811102de00dc1af882d00d10446706851900d319d45498a8303422752007c537001e01a433a85d312ee0ccc4a9406982de0d7401bc1c506a232cc0ad81591079003e1a8853d0a6e17c429d8e77001e38340678069006d033e2ed8de502ca04440178027086501a632685190cea0584107841d034217b44d98adb0aee08f2007ce770a6e14f42f8853b0a3207d40918e0d001e01a42ed8de51d2a03e405984d1019d01a62e9864d0a7a14dc29d8069083a070433a8949124e1bc44c3406992c6251c496836d124900de33a81c2801f0d4409181c50d6607d473b85f1045e176c4068de504ca18646f78dc51d2a36a407c80370b2e04ac1948693015610e4137864900d20f145928b690b720ac40e3800e845f146433a8161041e0dcc0d085ed146e2b8c14489b2841f07144cb838d13c905860b08aac824717c409182ad00ea01cc41041f59cee0c1a0e3c3290d2602d40e341cd9bde106429281290d26139c0e3c43916462c840d18b2480f70a842068c1907d201d403d840f057e18820e1c34512ed070649b8933126216c449741a183420f32058c0b1033f155c0e38668824b23cc48388a911f6239445f89170ba615e462d40fb91e6241c7278900816302c41a883490eba289a058c0b101f604920afc5991305049633880b1816202f428c85330a720494333819f105a20e40ad81c10c62057c3b8868b0f7229b441a41c182b62ae427689f483433b6c12b419f907219ac0ad89bf04a62a7a0bac15b135a094c542416182b626ac1298a82824b14e42998161024a2af457883cb0eda1b6412b882d13f105862998427024b19d4092415f955e2a144ed815b083e3c1453641258a662bbc5878aa102b60492086c67101f719ac3338990816314a405e85190a9a17cc07d85db077612dc0868e9f0162076c3c2835102c20cdc53040b18a9a02c43388353095902c61c987ed02be1644058830882bf05d40a1822e821b15342f983bb05760aa425b84ab0bb61464123845302be0cb4198810d0cce20e40b084ac821b04344ca8aa315e207140ad839882bf055c15081f308920cc40af8667070625e44b883751271057e0868b0f132a2b5c5788a2713f214240e2830106e61db439283b6821b1a640af883681f714a42a6846b1d1602f4301854f0a32073474f835f021a199c07d84ac821b0cd41af833d0cde0d0c0fa87a50f5e02643b186cf0796096c53140fb8c6a03ec54a8a6115ba285c4da837d041d03ee0ad80fb089e33843b4876d0eea38fc7568a7914d62694321857e81f7056c22787690ece1db43a086d11c7e3ab452c8a4f14d6269441f84bf013a0a3c2bb879304c2067c0d081c3038203ec08686a309410d4e3958663068b2574354896e868737dc32c84750bae2a6a0fac34303ea298c1a985f916a907d61e583970d161ebc0fa434386b20d120fac88719b62d546fb84391535073629480bd0a3207344448361060a07d41a18667107212b40ad86ba86870cf41b0854d068619ba0b0c15b02c10cf6213899484a7071418b41cd8a52146415083c106c207d41298429039a12b40ab81610826385c1bf855a84a70a840fa836102ae0cf42238252867b0a840fa83610cce0cf21c1c83902c3113c34587b9106a0e0c0b08a6d0c622b4a213c42715451156333866e889f142c327841f1519073654a8add142e07344da444d8c8a184c6cd442988522a8a223c663124e25744c081cd1281094e4bd896104a604921a1c253067a10643108e790b2e172432c87ad0f4a1dd43b183cb06862b7c2bf8a18867b094c223868b0f5e0cf2223c3cb06862a5c56f81cd14310c261c987ed0a0e050c1844429960227040e68a26884f2bc44e081c5071b056c18b437f838a1acc1bf834d0aa90cf66fb85d508e9057e354838d024902f629480bd0392109c574891d0cd62c344c6853d0a76057c55b8ad114ea0cf45104427874a02f605e8606883714f429d88eb121623b205ec5290cf202f41fac67f15d902f62b1867f02b619e429481c503762a7c20f85190a7a14ec2858ab90ed2125c3a38ee7197602f44fa86dd02dd0f360ad85090ee2142c20f8a7e8797056c28487710a16107c5438539151d0e6665b8cbb08722d3a05ec65115a62a7c55c8b070a12172c20f863d017a1da21cbc15b09810e360ad897286ff) (ReplayFast.packedGroup 6 0x116a066c1070132080c0238409027600d40a28273019a0fc41fd87d908b6088c440426586de206210bc1d7040504be26b82d9022e2bac63e410f820e02643f580d7032a2004101817d01da0fc46e981d7025a05140a983fb0a9e06c402f84030c8e043c10c821f1986330414a82650dcd043e02180351c95004604c810702fa1fac08a81b10806035c0088cc3021e04bc17583b107f504be0be80111986026408386090552080c0eb854f01ae124c07b812f006a390c03086210f06028c0f6c7e109ae3752087c099020e05f410181d70a9e011c0978035008a0b6408b8061000e191c76783fa80c3080c111821d07f6043c66040118132041c0658203025e0ec41fd8281042e00d402281d71ba6153c077856d0fb2017c304840300c207b43a8809d002109ce17680731ba509863a4818d0332345a12dc21f19f6088c10c8d070e7233fa12bc00501bb037448841cf8c36073c02d4123851a045c1ef812281d703ac481424586a2185a0f9c52507e106de1238449060a06dc0f9422982b61ba2095c1431dc204ac09484d5005a01e41ec41e3939a19d44e741c186221fb4358416d89e238c438440f39bda08a413c407d848a078c13940658be207ba031c0391041016e3de88aa803f007c03e4051803e0ada027c01f0579013600f80f28097007c3c34009803e002201cc01f04f500de00f84808063007c1fe40218062007e00f8037069d007e12b800506a60f8c29b853b0a7a096c00f8257004205b418483490096013401c85670082148c1ba4039803e00840b6804b009a0f8c273801f04ae00840b68309006e012c1a0834302b6071418c8bd30cf211b44264037806e0cc4028403784ae00141f1805104ae14dc29d853d006e1fec3f987ef0fee148c2d88802806f00e400f8257004214dc0b6853d0a760f8c028806500c600dc0e98309038a19d402782610b060a1201bc039003e095c010853702da0144032806306b2074c1af8036807314dc29e853b07c60144153803900b6095c3f387fb0fe61fbc3f184bb0fed016e031825700ca074c00f802102da013418481c5009e0cf41a2805b02b60d6c413405b803e095c010816d009e0c24025834507be056c409832917a5014612b80510009013e027804b009a0db2028c2570042007c025804d00a220ec12d816b100e0c2428381c106be0d641c982db0a760e0a028c06500c6074c12b804f009601440ab88071cf6071429a88550a6614dc43288a50c72014c2f4881b00b60df2028c80700960134184805100820cec2c0837f09ee0ccc1c1c8650a7a0c621bfc257090a210c29083330a6e21ca1bece65105d014612b81c5009a01442b2852910e6056c6368eb310ca14ec1a94375863221921b6cc7f17ca06bc656435984860ad42fa8e8c86330c6442a435386620cca01cc38900710d3e3f287fe869321641a2c86707be211a151c13305450d0e42f867910c90d06435867910e50a9e1c38e8080730a9c01c86e0867b20a440881fd10b50cee44783e306650a16142888a8663199c1984333913a19ac4524331914219d44524329816a0d3a18ec5510f4d0c661ef888e84af095c3ed42db80a2013c2f7859484af0b6c12b430980a2012c02687f085b7019403180510042007c025804d07c61f3c16d853b0f8e1efc0e9853d0a6e1f140b683df0fe10b6e33d87cc85ab199c34c42bf85fe0be407d42bb8f020aec43188e685770ce41a5886311850ace30784ce845f090411740fb9446386407d8a150a6e383a07dce1901f6284c3ea853b144903ee15d80fb141625040b1867b0672042415f871d0d161b8c21082b2857f03ec50583190c16271457b8a0281f7288c70c80fb05771f5451240fb81f614dc50a40fb919625040e28a2302b6148c33c81c91cee14ec50180fb14250ace29e8a0e840319cc3778200834b341c60081a5198d0ac649a836712a10aae19b81c502b21e3438b833a8547086416f80a2851f12240ee42898db63272142c85110062184158886e84ef12d4691426b80820c8420b41cd8c820732131c39507720a8a130c86710921fec40982d511c1096e032806303a5003e007857484af199c3ef425582c6108455241f58ad207d2129c28b000908be31e822e847b2a3433a8a8a84633b1475180c6845f0f7c2bc8653097e10843c882630c221d0c14285a8841f0e84107839d073e340a107c3a11e1107d62b2816083df176c6f241cd8c5e0b9a0e3c82d06063a4c72441c3875218a462d41c1838a0cdc35e41b780e608c413b41a182b618320bac607074a24720b0c567001d057e333883682bb056c0ae8954824b056c3b8400f8a5e003a07dc5091db60cea075c6751201033e2df85c30c3102f658383df15a502c62b1898c80f70acc33682da801f133428c80bd016214ec2f885370a7a003c03d8909120622ac47e84bf12161d9c38580cf11b22bdc78088c10752239a067c2e7119901ee00787bd001e02c405e85370a7a17c429d851900f623bc20d88ed11d61d9c25f870b019e234457b8f0111760ea446d40cf85ce231203dc00f016202f429b853d0a76146408880cf02be01ec720836301d620b433a890111ca11c445f40eb8cea03aa03dc07b15ee049203dc111024a20b403d80fb122e22dc47287330ed1049633a8124819f033c0afc675120d033e73b8111083a17c40af8e0d0682))) (q (ReplayFast.packedGroup 6 0x4be0e484d308c21564099812f02623bd4721413385a226344ad896d0d5225d2098c32303921564098815b0cea2ba2098ccd30c86335a097c35d10c6113208ec11d1ad9049e3f681c112ad0166023830e80870d74431800c8023010c00881af00b100465ae8c35002231f208fc537072504765c081971881046e5db8b29032e304208cc16f0a6a015a087c8ff157e148c56840fd83ea001207bc7d5048903ce0eb856d09a9038e16a836481b3176c41680f281af364c65181b518210116022868681ab061421d8ce119ba31c411b8bd881a71e2c65340cd96562d1c0d48b66818700347b086b8814b14bc06e80a501831a0448f40a58a5e029205fc4bf08cd02de07d86751199029633d80dc8147165417785928133176c73c880d0a99024e5a681a903462cbc0908b5c803306fc020817b003102465a48ba509b22e82046c56f0009020606285f30f5101fe333883880db098435a406190960f82015c48f0055010e00087ea807b0ddc1b5403583ea1dfa015c0e305c9009e2ec845e804b0abc03f40139d860232006c7c11001002e43a81a102b2297a001c7e9001900062cd800b0dae000c5ae8cbf01a617ac0058e1d18fa00cc0098029004a024c0488eb70226335403c814f19ea00d40138cc305be000470e8c7d0262011444f802b19e2157c440821109ae0fa4676402b808a030c2a7821119da05241f584d70bf6162c34b85c707fe079c67540278016000c2f58013004a3adc66a80350226053c67a8071004e2d7465f80d31c3a31f4019802b075e11ba015c5b7052e0b64062800188d600ac0008cf108fa33b201ac219043e088c6618cc10e72332a015c55f0422122c6764013826e02042ba80048007002c01a85eb00063adc01283071e1a05e405f4003800a00d412c800b00da026401a802b053211bc11180d500163874030813301fa039474380c104fa0a7c014804305be15ac2c7800301460a0c05284d70b0204743328204800700f4009800303fd01b629c848b006a09640058e1d00c204cc23f88310a7a14d423580450a9e028c1fb80b709b2163c26483b304b217ac5b7803301ae07dc205806d0b9d02de1fb803500163874030813301fa17ac0158363016e068c0ad8b6f158a215c06b82a3008601b433686e4816f0fdc4b9896b02361b0c39b8f4f07ce0ef41df83c90a81028e69881771745026626585748103132c005406d843e088c036873908dd01fe6ab82af19520b7c6c2402b8056002c5ce81770dae34aa015c00b006a3874030839d04b2053401582d905c2010c116830a808701fc680402b806a002c1ce825903a203542378eb70056387403080fd008a010c26584d30b1e1e7409a806d023208743618f231a5e05dc5cf406d99fa05dc5bc4061969a05dc64740439c3a036201ac6d7001500360ae89788017002c101803500b2010c07081d31ba6075c204815307f6017c16e881900da003429a806080db0264101400d840603840e9815300be075c2b787d90806374c1fd86470086002c01a80590a9e03f4006815b00da0be4508406d8406075c0708dd307f6010c005803500b20b7440c853900c30ec414c845a80b330a40be8b4c8087002c10180e11e0e074c6e981d702a60fec2a7805f0c8e01840be8b4d00862e8c0098e5d0535010e10180e100b2206400580610f12374c1fd80470085018610180e103a6054c02f812d08123c1c0058c2901fa018408e801309ae0202030c00b167a060c400820301c2016440c8f071852374c1fd81d302a6017c32381d70a9e011c363876105361f84021c04309ba09a414c4059840601640a8839d07f5016623482028017080c07081d30406075c0968203028a31f461a8b5d001603dc051811d0d8e1d840a9805f02a20fec02c806d00c1028e101815300be051463e80790133135c26c808187ca1f82036c219043e330c6fd8cc080b3153c02c84f280c304b4101814518fa30d45ae800b01ee0474361854f008a054c02f815107f601dc01980a3080e3c8c20183f919ee318467882330fc1010e1d8845a8017041c04c817d025e002a01ac0e11e0d00be11d8ece8017002c16c8107013211ec101400b82fa026408383fb040604ec0058f0718fa0b7c66187eb021e0b64204804703a6075c0a9805f006a1aac2b7802e806b05f416f8cc30196010c08782d90132041c01a86c1023e078403681ec8017026408383fb0272080c09d87eb0196010c08782d902fa00d403a807301da03bc10b845b0fb2153c03080811986002c1408aeb04fe135c35580cd0d2a017c1fb84e50fc10206083809902fa04ec16c80610fb204e43f580cb0086043c01a802f0d561a9c34a840504ca049c1fb8cf718fa017c3f084e51ba900be04c87d90fd6020406580b7041a09f43f08209072a00bc16b42658272032c021810f05b205f404c8107006a1b0434a840503c20fdc0f6c1ed19ed085e04c8107042d04ee09d8099020e2064101815103a6026410180ed073e116a09dc099020e206410183fb027603b41cd845a8277041c04c820302fa0fec16e8f0718f9043e04c810702761fac065810e8277041c04c817d025f080c07082d9008e074c6e9814507f631f416f82dd1986206414f8494821f041c04c8203042e043c2b6805e821f041c04c817d042e153c3f58043040604bc13280cd18fa15bc3ec810f0022) (q (ReplayFast.packedGroup 6 0x4c60988eb1065d05264f0867513bd04ee1838b1d0ae1048e0fe85e7024504e65278675149901060008041040504de04181c90cea1b7a098c2491d8904b629a8f311d4a0a2a083ce1d0d89010670e8040815b32846c781b5181d02965298303015900d60528034811702a4133808b0fb903de411808b16e503d663681851681034613586c480ff2fdc0208be31c3a2172029cbd3030a2c9201dc137031a21e2003c007007603d429d853903ea14cc00884550a46056c0838053037e1ddc03f876d0db200b40dc83630a72001c0fa803b0a6614ec0088523020e306c07a805301a20e7460540d1983619741cf8c0480df148c2d740459d0e2b1c2ba4007827603dc2b6856f007603d429d853903ea14cc26b854f105a04c409c8045029205bc1508017008e0534209847b001601bc0f889c7025a30446cb8d811b32350c3c780d10c8e100c10f8006829b20b41b0414983ea03dc299853b007604c42b7882d002211540ad836100de338a09cc057000104c6291801081ef00ec07a853b0a7207d4299815f0a46014c00084f70271014e0af852308aa1b140208ecb082e0d5c07b40518002010201dc53b02760434299801102b614e40fa81c5007619ac55c80530bea01445228efd0f6e1ed43ba8e0904522a7c56581310d4a26fc1e385970c3a2bfa029c66b157210841bb802d13ea06e402986d30c4a1d92028c03b0cd614ec09d810d06ee0714299801102b603d40fa85f5029220b44df834d062e2a7c09885b50d4a105402882b909fa15d40a8814b029a05bc1af87a1001905262b784af003632fc695838502dd00ee29d813b021a00ec524814906c60da41b98a7d13f2056620981c706c1052629d803b149204ec08681c50a6600440ad80f503ea05240ac815d02ee15bc25780e30a42091465f869102dd05de2fa882d0aea270432e83170b6a2a8a0aec4fd09f613842b5805103b21d4c31041498a7614e40868533002203d427b814882b32c3c0a6816f0f0a0d745138301199d05361c282f282932af40e2815b005a27e40dc86d50e8e0bf41ed84e8807714e429d8abd02762c3c08681c50a6600440ad81f505b20dbc17f8307029200ec0a6856f105a00b41ca8ac7181105360078d15095e038629080e2807714e42b684e10ad632c4070803a82930b6429d810d06de0c1c58782ff038a14cc008815b13820d3418b8aa3029215b46588d0d1d96342a0a4c13b095e0c1c29d810d0a6600440ad81f50aea0d840058ccf0296005c24d413b8a7606ea09cc12100ae15d207ace1d01e904de5d9817b176103d609b84e3001e14ec0fa853301ea12140dd4137828a002a07ac4d5082200a420680f5040504d64d18675134104ce15f8730826317d42ec8acb095e16d4532845f05720fba097c60711f103867528e371e1a03841d54127858e1fd2092c2c30dfa0ddc1d1403d807a049a08ec20109620c74362406980d232045f481b51a19044e31e8808821f281402d41079d620002077ceb117da0c845f540db86f60f7c05a8c14810719e404140bd8eaa137a041c67f0ac6180c28781bb010614ec57b8ad31c1a291453c82ab0c0d020e301850f0376020c29e8ab88107180c28781bb010614ec56940838ac627d41b986031d3a06ec28784d70106291406d80ef017a1bfa077c0b5020d036e3a280bd8e160b9c07d40838ac627d41b985e10c063a7426b81bb0a7a2ae405a810f0e361da407785f7017a2c1c31e80db0e8a1d2c3bc868d0b12020c0fc8a791dea0e1c3d140db816a178423980db0c0a1bfc3bc81e481df180c0dd853d15723c0429b8a7904aa03ba087c0b50e021d1c083c0db050e0f6c17480bc81df180c42083f481cb291c3338a4481c31a7c1074077859e0de425f85b31a3212fc2d04067921a01dc03340d5835a069c5ea40698d1206a403440c992a202d45284093838a073a048ca3f0cea28f203fc5230249017e74980e50dd6020202cc54909521532021c09316dd00de02783ba8017075c0fa800a805b00b43338675087e27da016c02d0cd627d405a8ab8805b27e405a8abc80170fc402c81d30812011c01b800b005a010c07781bb104618843fc86f5074e0ec408e83610e420eec2f781eb053a038a021c1d7008607d45bf8b3507f62e4c0cc849b0d3e0e7c5c6404381de06ec3fc82130dea010c02f8c530876038a02fc3fb032a065c24d8d5f0d3e0e7c6c240439b12065c627402d801604340eb89c7020e002c0e980ef00b20fc401680ef03ae06ec3fc8ab1002203bc0dd87f903ae06fc021824500be146429185210dea2a8a02fc19d0d9a1d8c3b8850900be19d455e853915ad017e55d853915a9010e07787f903ae017c1d881f50dea010c66a405f83ea1bd466580438a4614842ad402d83ea056c0dd87f90a2e004603f883715e1002e0eb853d0a7614dc2b681f503a603bc07080c90812011c01b854f00b20fc400584d503ba00440b782a1121a1be47068215041220842d2821b044e07247218323087a089443f802d021e065c59380910cfa1e0c5c7402d993a361c1088d8a8023010c1fd8ef501660f3c1e2812902b6148c6788ccb0022017a005c1d70a7614dc2b681f503a603bc0708409008e00dc2a7805907e2271c70e8113005a0b5c097882301320d84444832d0016337c5aa80d519c5002e0058675000504be09785590759) (ReplayFast.packedGroup 6 0x17d403b415d8be601da0acc5f100ed05562f7807682a7176c03b41478bb201da09dc603059104e62578076826f12a403b412f896a01da091c4b300ed0456310807681af14ec13780c10d520f3a060c0c1079d015e6c98ca301ae06ac02b8d1e811711040454113804a001206ac44501a9043e444834682130b2c0e64077839219d448e800500ee001c48e407780ee290c0848b0d094e2bd406e802514ea0e2c29e89f3131a2adc48e81c5066e1262084c66b039101de2118b0d05b2143c29e8ab715a2390c4c680770a6e2ba203bc02506c6045c25f842100ee0e244f9891d016a056c0de40778ca2190403b8a7481d7040c17940e98dee040400786150c1e09d203cc05b0886353c287405b804a01e41b4837706e60dbc02d80db01d227e40128159037503a601281bb0cea05644fb40db81ca19d452440b1910a317c0bf8ce880f71ddc4198abc805700ac1494079800601ea02dc68f14fa19ac53c40498296054c03c81f51da100c67858e79095200c40aa800e804f071c0dd4003821a000c33a805b021a000c33a853b007e030401385d901d5009e08480b1021a000c33a85f10a7600fc06086190b2e08e44c085cd0d52257429e80db0092167c01383c70afa1dcc3b1810e804f14bc013846102ca03a4115850103d101262978dd10092003c0ea84608213043400186750a7600fc06084af01d71aa44ae40b1821a000c33a85f10b6a257429d803f01821aa402dc53712ed007605880038e2214dc29d8971132218cc02d802506c617c44bc8651097e000c73b894b05fe007427580eb0b6a12144a182d10552260c0df83550e460eda075c991000639dc4a582ff03ea14ec4b88979097e194402d895f0cee10d43b3813b12850076001853d01b625e429d8971132218cc02d85f1003a1a9433b84db02260f6c35b8988803b165c29d8971097e19444c886331cee252c17f89830c961e6c1aa8942800700941b1853b12e2255400e853712f212fc29e80db0842000c11f824112522b2c49c401d803a14f406d401d803a257a001c9790006255200ec7110a6e14ec4b8841d12aa25e425f80eb15ee252c00e805a81d714ec4b88979097e00941b1895512720904001c05b03b6000c6da40dd870e009206dc9690cea259a06ac4770a2a0f0c1b840c98b0e1f2c45840c186960d4405b40bf800a01ba05ec19f00de14f40cf806f0a7603ac05e891f101e23f405f8537121102fe210802506c612fc02d8d1907521d9c311870b0716236416782d2817b19d40cf80bd0182090c33d80dd101e009429d85ff15ee0d8c075805b11ae05d413b82b5060614f474786fb0a6e07e405f89068183067c33d80dd0a7603ac40783390c4609041b3853d0a6e016c33a88fb02f2241a05ec19f00de19d440783390a7603ac45b823f0a6e241c25f853d11f61afc02d406f8182037201fc901007e02f4084896f15a603244ef853d0a6e2a9c0378ac0819302f4084802506c62b4c033838b14ae28d416782210a6e2b0205ec67b15a500fe01f8ad480cf0e24012403f8cce2b4a012ced31c8214ec29e8083026e353c29b8025131a2adc56889f3160a2ba405a863d07be0f4412881f9022a0bda012c025007e04dc29b8e41049a019c12f403f9d42009609781371a9e07d429b86610bbe16ec01280831c8214ec29e8ef5017a15bc06a80db019200fc49a8163028e33a206dc53d0a76390404181370cc2353c29b81f5025e3bd401285bb0bbe02f42b780d50caa148c09188e30a46188c29181c311f103562dd8a5d12ea278c55580db06f602d414787991836305c6098437152102f605e80d514ba25d44f18aab06f61e5a06ac0c9007e24d40b18ce9104a2f8a01fc03f03f203544c2896d03f6259206ac16306f633a2064c1e311c20324528849d14a902f632b8655017a1e6406d80d503c623844a880c914a2295428383df0c7a045412840d581aa057c49a40d58a0e058c08a80d513da27644ee83df084218f425f82f119ca0c4c18d40d582c603541bd83b51969036e52e8abf12ea278c55580db15c102f60ae8507022a0584316862b0c4e04e452e8abf13c62aac5708a9104820f7c13880bc8273147c4e9813903862a020b0c16114ba278c5558ae1152209041bd83150af2196a0b0c51f13a604e45408a9d045e08f20aec9750a3e256a097cd4f03ea14dc33080831c8214ec29e8eff1d0e3ac4563816102e213ac2658203120a245447f812f02ee044a09bce410a7614f46a7815d026d05462918a2c804b00946a784588247148c02d40259a9e020c012853d1bde390429d86610bbe14dc09181510a0e254449a898d12ea057e4c2896512da24fc19f82cd045d05460418537004a05ba0a3c14706e60ac20a3c7fd03c5048e29b802502de14ec0a181f50a6e0094154853d0eb60d7435c805b11f2188c48282e311c50096720853b0a7a353c29b81f5049a077c0a38e43004a048a0a3ce410a763bd4486825e804b077c16c81511b8a04a43be80250a46057c4ba412380b623e448a88ff0246188a033c53b028e3904033824e82c30114563816082f312fc2c64177920a247428f88f081ab069406a8caf034a03540d98be682bf2afc4f18aab02462b820a8c15115a1033e41182c5019d057604181c90cea0546721898d13e62adc0918b04829b272446b8a3700de28ca060c67b0181)))) (q (q (ReplayFast.packedGroup 6 0xe40018dcd020201c4022804d825a29da022c06906420b040c982888073000c0c486010b3601a431b832103160b0201bce1d1c2e180201ace290a561532013c06f033e0024041815900ce14f429d853702a608c40018623060e024405b8027016a2c4c588803511b224241368902806b02dc33a88d7120e00fc25f8108804f044447e4009806a067c0048037006a00c2004c0350012067a010c1a70515002601c800b028a009c00485690296011c2048545010615bc07982f5085e071c55881550642008406c4039804e07d40138083008a00e409c804c808303445fb818b177900ee001803b031a064c612403b915e03ba01cc04500120e1401b8003006a00b4013808306c6038c01c86f700c2169c01040398006010406f807f00763874264814f113200e42d54041800601840208e1d113e0152022c009070a00dc0018035005a009c041800f008a04bc09c804f00fe00ec70e8253084a015600c8052809f054c12383211bba169c0e14037848e00dc04181a4806f020c01381f50a7200d4001824702a6068c0ae80f1026e05cc241804f0a8a10242b6803702ea052c0a2845300aa015c0cf801181c2004202bc20b033e00443f083fb02b6191c63e84d9007d013e0a98027026e05c4027800e80ab002419081b6804f00d42214009804e015c123832f006a110c004805b04fa110c0038003005a04c402a8bed0a8a1cf41794055838a000a013c03500ca009c02a4009806a110c0418247065e00240d2824c80cb00d4032868513f1019601a802680af067c01ac003048e020c0328ef5070e03740a9811303ae095c07c8101020600d437c83dd1e1a015c08e80d509a901b60a981d280bf11ac016405d82a6020402f81c0809f13fc280804e80af027c0b98e8e80ab199c41a40218106013429485750e5e145457e83d70bba022401080a9008e074a010c04d0a5215d439780f702fa055429a851502f214cc02a8afd01120f542ee80e7037e055c0018537003a05a4764802106c6374c0cb807d05ea0aa40fc807b005a06e436a86d90e021dec3dd8287029228242d689ee809b13fc280804d00ae020c01b804f022a04140aa82350b4501362b6850109fe14d4026850109fe0a2c2e08083006d013628a8083006e054c0bc804f022a170c758804c80af15b4280805704ce1a7c04181151e9a083a02bc50109fe0a2c5038431010617040d380370a35012654c801f8fae03ea00ec01d03ae007c059816f023e02cc00e80bd003e002c0248409008e16140b78537000e14d41c883e903b215bc04181bc80930a442c2816f010606b4024401f8166007405e835d10c6002c04d814503ae153c204858502de000c289856f000e14d408c80ad07d2015c03c8c0d1b22363464f846d09b208dc2938aa8803b02cc0b780bd00060d7400f801d10c6144c04a80e900ba01b470e8101112a023c39a80970c1202b204ac01f015e02cc0b780bd06ba007c431801d0006017471b806d1c3a376c54c82f30249017629a805c807b064c0cc86ae803b02cc00e815d02be3ac4074801f06ba02f40018863007a01b470e8a98803b0074059816f0a2a144c074801f06ba02f429a886300da1bdc04a80eb02ee15d2036c16f0a26000c45c806d027a166c02b85e301f71a6c64140eb817a218c00f835d0166000c70e8101012a023c152803d153103a600f80af822602f200fc0b302de02f40758083016603a40b7851501120e4c0af81790f3e042c057807300e2007c0d640eb8a6e0012074c0b302de02f41ae88b901d2025e059810102d6025c1ae80951bb6020c0bb83aa81d302cc0b785130dee15d400e40d783222d140d48b2881670d7405981f5003902ce05982bb017a000c2f586b91c3a166c06440c1810604e2059c35d03ae0304012865f057602f40fa856f0ada1514001800b00e205140a5800d0f92166c048838b01ae075405940d7801a03dc43881948183075c15d80bd03ea15bc060800b00e2052c006808303820582060c1d7057602f40fa8393001600f40a5888481671ca430486a08063152c003854c803b001405e400982a600c407580088007007433c867b0006186a00ec01d021902461e781db079e024433d84508123024429b83c4812303042828083079e0e7415f86670cea19ec06d80fb08a2035c51781cb0a5e165c04885770b9a02cc07482cd0d3a04d40d981ab0266049c32440b3857e0f3c706853d029a02ca0edc66707d903a615f881e80ef03a403b4031806201da001c00300ed033e067807680cb019403b40a5814a01da07bc0f700ed0756301845883a71cb403b41cf85f601da04fc09f00ed0736131807680b3016403b405f80be01da01bc03700ed036606c80768103020403b4099813201da0e5c7b300ed0726232807680c7018c03b41c783de01da0e1c2b300ed02e605c8076838320b403b40a7814e01da00fc01f00ed06f641080768377208c03b41b3959601da009c01300ed06b652980768357129403b41a78ff201da0d2c42b00ed068e2168076809f013c03b41a1839601da0cec74d00ed065e1dc8076832b0ab403b416782ce01da0c1c5b500ed041608280768013002403b417f8af601da0bec57300ed05e61818076807300e403b40f181e201da0bbc6ed00ed05d6255807682e339e403b41659cca01da0b1cdf300ed05863d0807682bf) (q (ReplayFast.packedGroup 5 0x3ccc016801f00760102024c015138e016a021c009003900f600081b080730cd4013c179071d007e001836307c23c4c00f803d0d89008e01c819e802b008c34f856f03ea00541f080c10b4d00560418e1d000604842b781f5004a04bc09c8137002a038c03d8049082e010c0c7802717ed0126293804901ae2d945f5809d00be059c02640498336064c592802780be059c4444023800604842b5856f03ea008c0138e1d020e0124041819b032604bc00a876f168206d4592402780ba0f82011c003024215ac2b781f50a9e018470e8ddb00d2009c3238063073a008a031c3f300122252030c56b00ba15bc0fa807908010176044806a802b22540048014806f00740128031006e0024444403782ba07d4206803700ba271c04d8163014e135202ec01d064a03c40038137006e02641e081f506c6018402dc6f7001d00de00e832100ba00dc085800503ea0f8402d813b00ed017602e801d1d6a3b240f9405d83ae07d400e80ed0142374c27780090106005c3b581f3004a05940cf80910935016e1038dcd0bd5015e29a8eb1051501364e0866b137d00e605f8083004900ce00e81d700120d84685402981b619ac0724025804a037400e4025800614ec00e8067001200a402b8025006614940948038806707d429d8159030604ac0128057003a00a401c8002804b015c00e80290012000c29d802500663b2c70b810f0099015e00e800900ce00cc2b78409008e07cc0de80570542103416b821480af0074004806703e615bc0dd814080ab006c17f804f8f620544518402f8cba00bc08a40298a7a019c06e853b02b203146f78479018e01d403980710052028c031404d81220c1c4644039860e024405540338a6e02fa015c5bd00563a4c0d340278f4e034a011c507010a376c034813f0d8a0334019819117da008c3418d2904b6032c72540098012091c0138003007200140fa800701220c1c01b84090136002c0768aeb0296013402780550106019c29e8153013e37a402d8065035e015c02e84d9029200fc05a8675155101966058bb5030206645eb869f180d01766288d8b19a6066434f8d7e80b732746118181033231bc34f8c9680af33446c38c4d0d3e06646be4055809e00dc013808d00120e5404181c0806b112c01a404f804e00240488307007200dc005814b000a07d412383270116016c28e4039804e00dc0238409011a00e2026c08300b900e6041806c806f00241838091004e000c123800503ea001c01b8045007234540268069064223240cd819916c618dc04484a31b9a14dc28a8071072a020c052404d8b36213c6e6810100e20132022c0030156166c12c403983ea) (ReplayFast.packedGroup 4 0xa400c800701060094001800b00a200f4000856f022a06ec0d3828b006202e46ea81cc803300a40038083001603fc001801f0ade15b40d3828b0032006c016800b01fe0084323802a805b2d2c0c28c7a805731bc0c28b428043020c005802e803f00a4003800b01fe000c041801f003200ac007889b024604bc0108045009606741294021800e00640058021022e191c5178527148900ae041856b034e145a010c083000e00fc323889b0ad60082014c0070106009400580ff00061c1402881d1003e0964014811705fe00fa00fc0f502f6064459f40198016013c08b823d0a42149c5614011910a02c40c381991861002e002801f002215bc0218361003a002c209832d010601c40674011803e07d4021801106c21ae2008c01f03ea001c0218003028600441af83350bd6021c0644011803e000c0fa80070286014406e863f0032020c008802b00ad006600c80dd003e000c0fa80070286014402186f30023020c00880308033007c31f80dd000607d4003814300a200640298083005a14d4008c1a10021007e041801d003e07d400a8043006e0d840218413064e3c5c0dd810103e6081a01bc037003f010c1b080490a6a07d400e80dd0086000c2098381003e005c016810f0235007e29a801d08260e04024816903ea005406e8003001e))) (q (q (ReplayFast.packedGroup 3 0x205c0128004800f0014041800b004a00447638083004a001c2e285c30b7e0004005838f0072092c14881cf018500462e2808300160024013400780160c7c1c7824306bd000e00181130885000e2e185bf0002020c0fa816d0022011c0b180ed04ba14341af400181fa000c3ab800080070004041800b000a009400180ff00a2001c00c801b010e141c00f8197072a004c124830d008a00843798054804300940a38034803f002c07f80030002001400d80870a0e020c01283908037020c0018025001600241c8859b0a0d00660038083004a04bc46380588003020c000817f000a020c01281c900610006002800b01fe) (ReplayFast.packedGroup 2 0x74004800b060e02441b0810f110500060218361003a000c1958005000e000407e86b8800f020c00580e7032e004a002c0010a5a043c0eb81f50019000e021836100060014000810f001a084c001400581ce3b0a001c0030b86020c00280bb01ed001600080fd0405000e00380030b8a020c005800902f2)) (q (ReplayFast.packedGroup 1 0x24c019400183ae001c002800b00020074004801706c2043c04881f50935001e005847a800b271c0004003888607d400180011b9a053c00a800e8007) (ReplayFast.packedGroup 0 0x230086043c04180010006009400583070122))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22060 : (runProg 6 (evenMask 217) (s22060,get4 s22060 0) p22060).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H2_R1_H3_R1.H4 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z151 := (m.upC 3 0 [1, 35] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z160 := (m.upC 3 1 [2, 7] (by decide))
  have Z161 := (m.upC 3 1 [2, 11] (by decide))
  have Z162 := (m.upC 3 1 [2, 19] (by decide))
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
  have Z228 := (m.sepC 5 (by decide))
  have Z242 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z614 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z662 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z672 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z708 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z711 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z717 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1613 := (m.upC 31 0 [30, 27, 63] (by decide))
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
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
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
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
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
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2723 := (m.upC 52 0 [53, 60] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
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
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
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
  have Z2946 := (m.sepC 57 (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [13, 14] [1] 1 0 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4018 := (m.poolC true [13, 44] [1] 1 0 (by decide))
  have Z4022 := (m.poolC true [13, 47] [1] 1 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4033 := (m.poolC true [13, 55] [1] 0 0 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4035 := (m.poolC true [13, 55] [2] 0 0 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4050 := (m.poolC true [14, 21] [1] 1 0 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4062 := (m.poolC true [14, 26] [1] 1 0 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4074 := (m.poolC true [14, 37] [1] 1 0 (by decide))
  have Z4078 := (m.poolC true [14, 38] [1] 1 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4086 := (m.poolC true [14, 42] [1] 1 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4090 := (m.poolC true [14, 44] [1] 1 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4094 := (m.poolC true [14, 47] [1] 1 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4110 := (m.poolC true [14, 59] [1] 1 0 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4589 := (m.poolC true [42, 44] [1] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4709 := (m.poolC true [55, 59] [1] 0 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z6057 := (m.poolC false [6, 27] [48] 0 0 (by decide))
  have Z6059 := (m.poolC false [6, 27] [60] 0 0 (by decide))
  have Z6069 := (m.poolC false [6, 33] [48] 0 0 (by decide))
  have Z6303 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6471 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6517 := (m.poolC false [27, 45] [48] 0 0 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [6, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [6, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  intro h32 h64 h78 h79 h96 h106 h111 h122
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u42 := (R u106 Z2136 106)
  have u47 := (R u111 Z2401 111)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u58 := (R u122 Z2946 122)
  have u124 := (R u122 (R u121 (R u106 Z2975 106) 121) 122)
  have u126 := (R u122 (R u121 (R u106 Z2978 106) 121) 122)
  have u114 := (R u122 (R u121 (R u106 Z2980 106) 121) 122)
  have u90 := (R u122 (R u121 (R u106 Z2982 106) 121) 122)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s22060 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4110 u79 79) u124 124),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z940,(R Z5320 u90 90),Z940,Z940⟩,⟨(R u4 Z1834 4),Z6973,(R u4 Z1834 4),(R u4 Z1834 4)⟩,(R u117 Z2848 117)⟩,⟨⟨(R u1 Z176 1),(R (R Z4682 u114 114) u124 124),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1135,Z5659,Z1135,Z1135⟩,⟨Z2013,Z7191,Z2013,Z2013⟩,(R u64 (R u32 Z3283 32) 64)⟩,⟨⟨(R u65 Z418 65),(R (R Z4873 u78 78) u124 124),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u32 Z1407 32),(R (R Z5862 u114 114) u126 126),(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨(R u106 Z2281 106),Z7419,(R u106 Z2281 106),(R u106 Z2281 106)⟩,Z3540⟩,⟨⟨Z659,(R (R (R Z5044 u79 79) u114 114) u124 124),Z659,Z659⟩,⟨Z1572,Z6819,Z1572,Z1572⟩,⟨Z2613,Z7693,Z2613,Z2613⟩,Z3799⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z4306 u90 90) u126 126),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u4 Z986 4),(R (R Z5413 u90 90) u126 126),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u53 Z1885 53),Z7038,(R u53 Z1885 53),(R u53 Z1885 53)⟩,(R Z2910 u128 128)⟩,⟨⟨Z250,(R Z4728 u124 124),Z250,Z250⟩,⟨Z1174,(R Z5706 u124 124),Z1174,Z1174⟩,⟨Z2055,Z7251,Z2055,Z2055⟩,Z3375⟩,⟨⟨Z535,(R (R Z4902 u78 78) u124 124),Z535,Z535⟩,⟨Z1476,Z6714,Z1476,Z1476⟩,⟨Z2357,Z7451,Z2357,Z2357⟩,Z3613⟩,⟨⟨Z677,(R Z5099 u124 124),Z677,Z677⟩,⟨(R u64 (R u32 Z1616 32) 64),Z6863,(R u64 (R u32 Z1616 32) 64),(R u64 (R u32 Z1616 32) 64)⟩,⟨Z2699,Z7783,Z2699,Z2699⟩,Z3866⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z4506 u126 126),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u53 Z1038 53),(R Z5503 u124 124),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1948,Z7108,Z1948,Z1948⟩,(R u57 Z3015 57)⟩,⟨⟨(R Z329 u79 79),(R (R Z4782 u78 78) u126 126),(R Z329 u79 79),(R Z329 u79 79)⟩,⟨(R Z1230 u96 96),(R Z5793 u124 124),(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨(R u106 Z2173 106),Z7316,(R u106 Z2173 106),(R u106 Z2173 106)⟩,Z3425⟩,⟨⟨(R u4 Z566 4),(R (R (R Z4949 u79 79) u90 90) u124 124),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1508,Z6749,Z1508,Z1508⟩,⟨(R u111 Z2441 111),Z7506,(R u111 Z2441 111),(R u111 Z2441 111)⟩,Z3675⟩,⟨⟨Z759,(R Z5192 u126 126),Z759,Z759⟩,⟨(R u65 Z1689 65),Z6902,(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u117 Z2744 117),(R Z3994 u78 78)⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z4612 u124 124),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1108,(R Z5564 u126 126),Z1108,Z1108⟩,⟨Z1972,Z7148,Z1972,Z1972⟩,(R (R (R Z3259 u123 123) u125 125) u128 128)⟩,⟨⟨(R u68 Z365 68),(R Z4821 u78 78),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1358,Z5828,Z1358,Z1358⟩,⟨(R u111 Z2220 111),Z7357,(R u111 Z2220 111),(R u111 Z2220 111)⟩,Z3472⟩,⟨⟨Z614,(R Z5001 u79 79),Z614,Z614⟩,⟨(R (R (R (R Z1552 u78 78) u90 90) u96 96) u126 126),Z6781,(R (R (R (R Z1552 u78 78) u90 90) u96 96) u126 126),(R (R (R (R Z1552 u78 78) u90 90) u96 96) u126 126)⟩,⟨(R u64 Z2473 64),Z7641,(R u64 Z2473 64),(R u64 Z2473 64)⟩,Z3732⟩,⟨⟨(R u1 Z814 1),(R Z5283 u126 126),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1787,Z6926,Z1787,Z1787⟩,(R u53 Z2810 53),(R Z4050 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4174,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z964,(R Z5336 u90 90),Z964,Z964⟩,⟨(R u68 Z1848 68),Z6983,(R u68 Z1848 68),(R u68 Z1848 68)⟩,(R u64 Z2879 64)⟩,⟨⟨(R u65 Z206 65),(R Z4698 u124 124),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1151,Z5676,Z1151,Z1151⟩,⟨(R u111 Z2020 111),Z7195,(R u111 Z2020 111),(R u111 Z2020 111)⟩,Z3331⟩,⟨⟨Z461,(R (R Z4881 u78 78) u126 126),Z461,Z461⟩,⟨(R (R (R Z1443 u90 90) u96 96) u124 124),(R (R Z5869 u124 124) u126 126),(R (R (R Z1443 u90 90) u96 96) u124 124),(R (R (R Z1443 u90 90) u96 96) u124 124)⟩,⟨(R Z2318 u47 47),Z7430,(R Z2318 u47 47),(R Z2318 u47 47)⟩,Z3574⟩,⟨⟨Z663,(R (R Z5049 u79 79) u126 126),Z663,Z663⟩,⟨Z1594,Z6827,Z1594,Z1594⟩,⟨Z2639,Z7719,Z2639,Z2639⟩,Z3806⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4336,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u68 Z999 68),(R Z5428 u124 124),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u117 Z1909 117),Z7049,(R u117 Z1909 117),(R u117 Z1909 117)⟩,(R u57 Z2926 57)⟩,⟨⟨(R Z275 u78 78),(R (R (R Z4748 u78 78) u79 79) u124 124),(R Z275 u78 78),(R Z275 u78 78)⟩,⟨Z1182,(R Z5723 u126 126),Z1182,Z1182⟩,⟨Z2064,Z7261,Z2064,Z2064⟩,Z3384⟩,⟨⟨(R Z544 u79 79),(R (R Z4919 u79 79) u126 126),(R Z544 u79 79),(R Z544 u79 79)⟩,⟨(R (R Z1496 u89 89) u125 125),Z6721,(R (R Z1496 u89 89) u125 125),(R (R Z1496 u89 89) u125 125)⟩,⟨(R u106 Z2375 106),Z7456,(R u106 Z2375 106),(R u106 Z2375 106)⟩,Z3632⟩,⟨⟨Z710,Z5137,Z710,Z710⟩,⟨(R u32 Z1620 32),Z6872,(R u32 Z1620 32),(R u32 Z1620 32)⟩,(R u53 Z2722 53),Z3875⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z4536,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u117 Z1064 117),(R Z5508 u126 126),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1954,Z7118,Z1954,Z1954⟩,Z3072⟩,⟨⟨Z334,(R (R Z4795 u78 78) u90 90),Z334,Z334⟩,⟨(R Z1234 u96 96),(R Z5799 u124 124),(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨(R u106 Z2177 106),Z7337,(R u106 Z2177 106),(R u106 Z2177 106)⟩,Z3441⟩,⟨⟨(R u68 Z581 68),(R (R Z4963 u79 79) u124 124),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u32 Z1512 32),Z6758,(R u32 Z1512 32),(R u32 Z1512 32)⟩,⟨(R u111 (R Z2450 u79 79) 111),Z7574,(R u111 (R Z2450 u79 79) 111),(R u111 (R Z2450 u79 79) 111)⟩,Z3686⟩,⟨⟨(R u32 Z764 32),(R Z5219 u124 124),(R u32 Z764 32),(R u32 Z764 32)⟩,⟨Z1715,Z6909,Z1715,Z1715⟩,Z2753,(R Z4018 u78 78)⟩⟩,⟨⟨⟨(R u68 Z164 68),Z4634,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1117,(R Z5569 u124 124),Z1117,Z1117⟩,⟨Z1976,Z7163,Z1976,Z1976⟩,(R u64 Z3269 64)⟩,⟨⟨(R u68 Z372 68),(R Z4825 u78 78),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1367,(R Z5833 u126 126),Z1367,Z1367⟩,⟨(R (R Z2239 u105 105) u123 123),Z7366,(R (R Z2239 u105 105) u123 123),(R (R Z2239 u105 105) u123 123)⟩,Z3495⟩,⟨⟨Z644,(R (R Z5010 u79 79) u126 126),Z644,Z644⟩,⟨(R u32 Z1556 32),Z6786,(R u32 Z1556 32),(R u32 Z1556 32)⟩,⟨(R u111 Z2484 111),Z7646,(R u111 Z2484 111),(R u111 Z2484 111)⟩,Z3738⟩,⟨⟨Z882,Z5294,Z882,Z882⟩,⟨Z1813,Z6935,Z1813,Z1813⟩,(R u53 Z2820 53),(R Z4066 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4220,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z969,(R Z5382 u90 90),Z969,Z969⟩,⟨(R u68 Z1857 68),Z6997,(R u68 Z1857 68),(R u68 Z1857 68)⟩,Z2897⟩,⟨⟨(R u65 Z213 65),Z4706,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1157,Z5683,Z1157,Z1157⟩,⟨Z2026,Z7217,Z2026,Z2026⟩,Z3351⟩,⟨⟨(R u106 Z470 106),(R (R Z4887 u78 78) u126 126),(R u106 Z470 106),(R u106 Z470 106)⟩,⟨Z1447,Z6057,Z1447,Z1447⟩,⟨(R u111 Z2323 111),Z7438,(R u111 Z2323 111),(R u111 Z2323 111)⟩,Z3579⟩,⟨⟨Z667,(R (R (R Z5054 u79 79) u124 124) u126 126),Z667,Z667⟩,⟨(R (R Z1602 u79 79) u96 96),Z6833,(R (R Z1602 u79 79) u96 96),(R (R Z1602 u79 79) u96 96)⟩,⟨(R (R Z2660 u113 113) u123 123),Z7736,(R (R Z2660 u113 113) u123 123),(R (R Z2660 u113 113) u123 123)⟩,Z3835⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4366,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u68 Z1008 68),(R Z5452 u126 126),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u117 Z1917 117),Z7059,(R u117 Z1917 117),(R u117 Z1917 117)⟩,(R u57 Z3000 57)⟩,⟨⟨(R Z280 u78 78),(R Z4754 u78 78),(R Z280 u78 78),(R Z280 u78 78)⟩,⟨(R u32 Z1197 32),Z5734,(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z2072,Z7296,Z2072,Z2072⟩,Z3412⟩,⟨⟨(R u4 Z551 4),(R Z4929 u79 79),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1500,Z6732,Z1500,Z1500⟩,⟨(R (R Z2398 u78 78) u126 126),Z7470,(R (R Z2398 u78 78) u126 126),(R (R Z2398 u78 78) u126 126)⟩,Z3641⟩,⟨⟨Z717,Z5164,Z717,Z717⟩,⟨(R u64 (R u32 Z1624 32) 64),Z6885,(R u64 (R u32 Z1624 32) 64),(R u64 (R u32 Z1624 32) 64)⟩,(R u53 Z2729 53),Z3879⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z4544 u124 124),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1076,Z5538,Z1076,Z1076⟩,⟨Z1962,Z7123,Z1962,Z1962⟩,(R u57 (R u53 Z3122 53) 57)⟩,⟨⟨(R u4 Z341 4),(R Z4801 u78 78),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u57 Z1250 57),(R Z5812 u126 126),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u122 (R u106 Z2181 106) 122),Z7346,(R u122 (R u106 Z2181 106) 122),(R u122 (R u106 Z2181 106) 122)⟩,Z3458⟩,⟨⟨(R u68 Z589 68),(R Z4975 u79 79),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u32 Z1516 32),Z6767,(R u32 Z1516 32),(R u32 Z1516 32)⟩,⟨Z2465,Z7584,Z2465,Z2465⟩,Z3696⟩,⟨⟨Z780,Z5234,Z780,Z780⟩,⟨(R Z1736 u42 42),Z6913,(R Z1736 u42 42),(R Z1736 u42 42)⟩,(R u53 Z2760 53),(R Z4033 u78 78)⟩⟩,⟨⟨⟨(R u68 Z168 68),(R Z4642 u126 126),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1123,Z5580,Z1123,Z1123⟩,⟨(R Z2001 u47 47),Z7178,(R Z2001 u47 47),(R Z2001 u47 47)⟩,(R u64 Z3275 64)⟩,⟨⟨(R u68 Z379 68),(R Z4845 u78 78),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R (R Z1389 u89 89) u123 123),(R Z5837 u126 126),(R (R Z1389 u89 89) u123 123),(R (R Z1389 u89 89) u123 123)⟩,⟨(R Z2266 u42 42),Z7384,(R Z2266 u42 42),(R Z2266 u42 42)⟩,Z3503⟩,⟨⟨(R (R Z649 u78 78) u79 79),(R (R Z5027 u79 79) u126 126),(R (R Z649 u78 78) u79 79),(R (R Z649 u78 78) u79 79)⟩,⟨(R u32 Z1560 32),Z6791,(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨Z2491,Z7656,Z2491,Z2491⟩,Z3763⟩,⟨⟨(R Z911 u90 90),(R Z5307 u124 124),(R Z911 u90 90),(R Z911 u90 90)⟩,⟨Z1817,Z6939,Z1817,Z1817⟩,(R u117 Z2834 117),(R Z4086 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4246 u126 126),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u4 Z978 4),(R Z5396 u90 90),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u68 Z1863 68),Z7004,(R u68 Z1863 68),(R u68 Z1863 68)⟩,(R Z2906 u128 128)⟩,⟨⟨Z228,Z4718,Z228,Z228⟩,⟨Z1163,(R Z5690 u124 124),Z1163,Z1163⟩,⟨Z2034,Z7239,Z2034,Z2034⟩,Z3357⟩,⟨⟨Z514,(R (R Z4896 u78 78) u126 126),Z514,Z514⟩,⟨Z1471,Z6469,Z1471,Z1471⟩,⟨Z2348,Z7445,Z2348,Z2348⟩,Z3593⟩,⟨⟨Z671,(R Z5071 u126 126),Z671,Z671⟩,⟨(R u32 Z1608 32),Z6846,(R u32 Z1608 32),(R u32 Z1608 32)⟩,⟨Z2668,Z7759,Z2668,Z2668⟩,Z3854⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z4414 u126 126),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u68 Z1015 68),(R Z5486 u126 126),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1937,Z7072,Z1937,Z1937⟩,(R u57 Z3011 57)⟩,⟨⟨Z303,(R (R Z4766 u78 78) u126 126),Z303,Z303⟩,⟨Z1218,(R (R Z5750 u124 124) u126 126),Z1218,Z1218⟩,⟨Z2079,Z7300,Z2079,Z2079⟩,Z3418⟩,⟨⟨(R u4 Z560 4),(R (R Z4935 u79 79) u126 126),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u32 Z1504 32),Z6739,(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R u111 Z2432 111),Z7484,(R u111 Z2432 111),(R u111 Z2432 111)⟩,Z3647⟩,⟨⟨(R Z729 u47 47),(R Z5175 u124 124),(R Z729 u47 47),(R Z729 u47 47)⟩,⟨Z1659,Z6892,Z1659,Z1659⟩,(R u53 Z2736 53),Z3885⟩⟩,⟨⟨⟨(R u4 Z154 4),Z4592,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1100,(R Z5557 u126 126),Z1100,Z1100⟩,⟨Z1968,Z7131,Z1968,Z1968⟩,(R Z3183 u58 58)⟩,⟨⟨(R u4 Z351 4),(R (R Z4811 u78 78) u126 126),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1341,(R Z5820 u124 124),Z1341,Z1341⟩,⟨Z2198,Z7353,Z2198,Z2198⟩,Z3467⟩,⟨⟨Z602,(R Z4994 u79 79),Z602,Z602⟩,⟨Z1520,Z6773,Z1520,Z1520⟩,⟨Z2469,Z7633,Z2469,Z2469⟩,Z3725⟩,⟨⟨(R (R (R Z808 u78 78) u79 79) u96 96),Z5264,(R (R (R Z808 u78 78) u79 79) u96 96),(R (R (R Z808 u78 78) u79 79) u96 96)⟩,⟨(R Z1761 u114 114),Z6922,(R Z1761 u114 114),(R Z1761 u114 114)⟩,(R u117 Z2782 117),(R (R Z4042 u78 78) u126 126)⟩⟩,⟨⟨⟨(R u68 Z172 68),(R Z4662 u124 124),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1127,(R (R Z5584 u124 124) u126 126),Z1127,Z1127⟩,⟨Z2007,Z7182,Z2007,Z2007⟩,(R u64 (R u32 Z3279 32) 64)⟩,⟨⟨(R u1 Z392 1),(R Z4855 u78 78),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u32 Z1395 32),(R (R Z5850 u124 124) u126 126),(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨(R u106 Z2272 106),Z7400,(R u106 Z2272 106),(R u106 Z2272 106)⟩,Z3528⟩,⟨⟨Z655,(R (R Z5034 u79 79) u126 126),Z655,Z655⟩,⟨Z1565,Z6802,Z1565,Z1565⟩,⟨(R u57 (R u53 Z2518 53) 57),Z7683,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3787⟩,⟨⟨Z917,(R Z5312 u126 126),Z917,Z917⟩,⟨(R u4 Z1827 4),Z6947,(R u4 Z1827 4),(R u4 Z1827 4)⟩,(R u117 Z2844 117),(R Z4094 u79 79)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4112 u79 79) u124 124),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z941,(R (R Z5324 u90 90) u124 124),Z941,Z941⟩,⟨(R u4 Z1836 4),Z6976,(R u4 Z1836 4),(R u4 Z1836 4)⟩,Z2859⟩,⟨⟨(R u1 Z180 1),(R (R Z4686 u114 114) u126 126),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1137,(R Z5660 u124 124),Z1137,Z1137⟩,⟨(R u111 Z2014 111),Z7192,(R u111 Z2014 111),(R u111 Z2014 111)⟩,(R u64 (R u32 Z3284 32) 64)⟩,⟨⟨(R u65 Z424 65),(R (R Z4874 u78 78) u126 126),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1418,(R Z5863 u124 124),Z1418,Z1418⟩,⟨(R Z2293 u124 124),Z7423,(R Z2293 u124 124),(R Z2293 u124 124)⟩,Z3543⟩,⟨⟨Z660,(R (R (R Z5045 u79 79) u114 114) u126 126),Z660,Z660⟩,⟨Z1573,Z6821,Z1573,Z1573⟩,⟨Z2623,Z7695,Z2623,Z2623⟩,Z3801⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4310 u90 90),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u4 Z987 4),(R (R (R Z5415 u90 90) u124 124) u126 126),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u117 Z1900 117),Z7042,(R u117 Z1900 117),(R u117 Z1900 117)⟩,(R Z2911 u128 128)⟩,⟨⟨Z251,(R Z4730 u126 126),Z251,Z251⟩,⟨Z1178,(R Z5707 u126 126),Z1178,Z1178⟩,⟨Z2056,Z7253,Z2056,Z2056⟩,Z3376⟩,⟨⟨(R Z540 u79 79),(R (R Z4903 u78 78) u126 126),(R Z540 u79 79),(R Z540 u79 79)⟩,⟨Z1481,Z6715,Z1481,Z1481⟩,⟨Z2358,Z7453,Z2358,Z2358⟩,Z3615⟩,⟨⟨Z706,(R Z5100 u126 126),Z706,Z706⟩,⟨(R u32 Z1617 32),Z6865,(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨(R (R Z2716 u114 114) u124 124),Z7787,(R (R Z2716 u114 114) u124 124),(R (R Z2716 u114 114) u124 124)⟩,Z3868⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R Z4508 u126 126),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u117 Z1053 117),(R Z5504 u126 126),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1949,Z7112,Z1949,Z1949⟩,(R u64 Z3069 64)⟩,⟨⟨Z330,(R (R Z4785 u78 78) u90 90),Z330,Z330⟩,⟨Z1231,(R Z5794 u126 126),Z1231,Z1231⟩,⟨(R u122 (R u106 Z2174 106) 122),Z7328,(R u122 (R u106 Z2174 106) 122),(R u122 (R u106 Z2174 106) 122)⟩,Z3427⟩,⟨⟨(R u68 Z574 68),(R (R (R Z4950 u79 79) u90 90) u126 126),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1509,Z6753,Z1509,Z1509⟩,⟨(R u111 Z2444 111),Z7527,(R u111 Z2444 111),(R u111 Z2444 111)⟩,Z3682⟩,⟨⟨Z760,(R Z5193 u90 90),Z760,Z760⟩,⟨(R u65 Z1692 65),Z6906,(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u117 Z2745 117),(R Z4002 u78 78)⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z4614 u126 126),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1110,Z5565,Z1110,Z1110⟩,⟨Z1973,Z7154,Z1973,Z1973⟩,(R u64 Z3265 64)⟩,⟨⟨(R u68 Z366 68),(R Z4822 u78 78),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1363,(R Z5829 u124 124),Z1363,Z1363⟩,⟨(R u111 Z2222 111),Z7358,(R u111 Z2222 111),(R u111 Z2222 111)⟩,Z3475⟩,⟨⟨Z615,(R Z5007 u79 79),Z615,Z615⟩,⟨Z1553,Z6782,Z1553,Z1553⟩,⟨(R u64 Z2474 64),Z7643,(R u64 Z2474 64),(R u64 Z2474 64)⟩,Z3733⟩,⟨⟨(R u65 Z840 65),Z5288,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1788,Z6928,Z1788,Z1788⟩,(R u53 Z2817 53),(R Z4056 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4178 u124 124),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z966,(R (R Z5337 u90 90) u124 124),Z966,Z966⟩,⟨(R u68 Z1851 68),Z6988,(R u68 Z1851 68),(R u68 Z1851 68)⟩,Z2891⟩,⟨⟨(R u65 Z207 65),(R Z4700 u124 124),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1153,(R Z5677 u124 124),Z1153,Z1153⟩,⟨(R u111 Z2021 111),Z7196,(R u111 Z2021 111),(R u111 Z2021 111)⟩,Z3337⟩,⟨⟨(R Z462 u42 42),(R Z4882 u78 78),(R Z462 u42 42),(R Z462 u42 42)⟩,⟨(R (R Z1444 u90 90) u124 124),(R Z5870 u124 124),(R (R Z1444 u90 90) u124 124),(R (R Z1444 u90 90) u124 124)⟩,⟨(R Z2319 u47 47),Z7434,(R Z2319 u47 47),(R Z2319 u47 47)⟩,Z3575⟩,⟨⟨Z664,(R (R Z5051 u79 79) u124 124),Z664,Z664⟩,⟨Z1597,Z6829,Z1597,Z1597⟩,⟨Z2645,Z7723,Z2645,Z2645⟩,Z3808⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4358 u124 124),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u68 Z1002 68),Z5430,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u117 Z1911 117),Z7053,(R u117 Z1911 117),(R u117 Z1911 117)⟩,(R u57 Z2927 57)⟩,⟨⟨(R Z276 u78 78),(R (R (R Z4749 u78 78) u79 79) u126 126),(R Z276 u78 78),(R Z276 u78 78)⟩,⟨(R u32 Z1184 32),Z5728,(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨Z2066,Z7283,Z2066,Z2066⟩,Z3385⟩,⟨⟨(R Z545 u79 79),(R Z4923 u79 79),(R Z545 u79 79),(R Z545 u79 79)⟩,⟨(R Z1497 u125 125),Z6722,(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2376,Z7457,Z2376,Z2376⟩,Z3633⟩,⟨⟨Z711,(R Z5145 u124 124),Z711,Z711⟩,⟨(R u64 (R u32 Z1621 32) 64),Z6874,(R u64 (R u32 Z1621 32) 64),(R u64 (R u32 Z1621 32) 64)⟩,(R u53 Z2723 53),Z3876⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z4538,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u117 Z1065 117),Z5527,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1957,Z7119,Z1957,Z1957⟩,(R Z3076 u58 58)⟩,⟨⟨(R u4 Z335 4),(R (R (R Z4796 u78 78) u90 90) u124 124),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u57 Z1239 57),(R (R Z5805 u114 114) u126 126),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u122 (R u106 Z2178 106) 122),Z7339,(R u122 (R u106 Z2178 106) 122),(R u122 (R u106 Z2178 106) 122)⟩,Z3445⟩,⟨⟨(R u68 Z583 68),(R (R Z4964 u79 79) u126 126),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u32 Z1513 32),Z6759,(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨(R u111 (R Z2451 u79 79) 111),Z7576,(R u111 (R Z2451 u79 79) 111),(R u111 (R Z2451 u79 79) 111)⟩,Z3688⟩,⟨⟨(R u32 Z766 32),(R Z5220 u126 126),(R u32 Z766 32),(R u32 Z766 32)⟩,⟨Z1724,Z6910,Z1724,Z1724⟩,(R u53 Z2756 53),(R Z4022 u78 78)⟩⟩,⟨⟨⟨(R u68 Z165 68),Z4636,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1118,(R (R Z5575 u114 114) u126 126),Z1118,Z1118⟩,⟨Z1977,Z7165,Z1977,Z1977⟩,(R u64 (R u32 Z3271 32) 64)⟩,⟨⟨(R u68 Z373 68),(R Z4838 u78 78),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1372,Z5834,Z1372,Z1372⟩,⟨Z2242,Z7373,Z2242,Z2242⟩,Z3498⟩,⟨⟨(R (R Z646 u78 78) u79 79),(R Z5021 u79 79),(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,⟨(R u32 Z1557 32),Z6787,(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨(R u111 Z2485 111),Z7647,(R u111 Z2485 111),(R u111 Z2485 111)⟩,Z3739⟩,⟨⟨Z885,(R Z5295 u124 124),Z885,Z885⟩,⟨Z1814,Z6936,Z1814,Z1814⟩,(R u53 Z2821 53),(R Z4074 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4236,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z970,(R (R Z5387 u90 90) u124 124),Z970,Z970⟩,⟨(R u68 Z1859 68),Z7001,(R u68 Z1859 68),(R u68 Z1859 68)⟩,Z2898⟩,⟨⟨(R u65 Z214 65),(R Z4709 u124 124),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1158,(R Z5684 u124 124),Z1158,Z1158⟩,⟨Z2030,Z7223,Z2030,Z2030⟩,Z3352⟩,⟨⟨(R (R Z487 u78 78) u90 90),(R (R (R Z4891 u78 78) u114 114) u124 124),(R (R Z487 u78 78) u90 90),(R (R Z487 u78 78) u90 90)⟩,⟨Z1458,Z6059,Z1458,Z1458⟩,⟨(R u111 Z2325 111),Z7439,(R u111 Z2325 111),(R u111 Z2325 111)⟩,Z3586⟩,⟨⟨Z668,(R (R Z5055 u79 79) u124 124),Z668,Z668⟩,⟨(R (R Z1603 u79 79) u96 96),Z6835,(R (R Z1603 u79 79) u96 96),(R (R Z1603 u79 79) u96 96)⟩,⟨(R (R Z2661 u113 113) u123 123),Z7737,(R (R Z2661 u113 113) u123 123),(R (R Z2661 u113 113) u123 123)⟩,Z3837⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z4386,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u68 Z1010 68),(R Z5461 u124 124),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1919,Z7062,Z1919,Z1919⟩,(R u57 Z3002 57)⟩,⟨⟨Z290,(R Z4759 u78 78),Z290,Z290⟩,⟨Z1205,(R Z5735 u124 124),Z1205,Z1205⟩,⟨Z2073,Z7297,Z2073,Z2073⟩,Z3413⟩,⟨⟨(R u4 Z554 4),(R Z4932 u79 79),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u32 Z1501 32),Z6733,(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨(R u111 Z2428 111),Z7474,(R u111 Z2428 111),(R u111 Z2428 111)⟩,Z3642⟩,⟨⟨Z719,(R Z5169 u124 124),Z719,Z719⟩,⟨(R u64 (R u32 Z1625 32) 64),Z6886,(R u64 (R u32 Z1625 32) 64),(R u64 (R u32 Z1625 32) 64)⟩,(R u53 Z2731 53),Z3881⟩⟩,⟨⟨⟨(R u4 Z147 4),(R Z4546 u126 126),(R u4 Z147 4),(R u4 Z147 4)⟩,⟨Z1088,Z5554,Z1088,Z1088⟩,⟨Z1963,Z7124,Z1963,Z1963⟩,(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨(R u4 Z345 4),(R Z4802 u78 78),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1302,(R (R Z5814 u124 124) u126 126),Z1302,Z1302⟩,⟨(R u122 (R u106 Z2182 106) 122),Z7348,(R u122 (R u106 Z2182 106) 122),(R u122 (R u106 Z2182 106) 122)⟩,Z3462⟩,⟨⟨(R u68 Z590 68),(R (R Z4976 u79 79) u124 124),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1517,Z6768,Z1517,Z1517⟩,⟨(R u64 Z2466 64),Z7586,(R u64 Z2466 64),(R u64 Z2466 64)⟩,Z3719⟩,⟨⟨(R (R (R Z805 u78 78) u79 79) u96 96),Z5254,(R (R (R Z805 u78 78) u79 79) u96 96),(R (R (R Z805 u78 78) u79 79) u96 96)⟩,⟨(R Z1738 u42 42),Z6917,(R Z1738 u42 42),(R Z1738 u42 42)⟩,(R u53 Z2761 53),(R Z4034 u78 78)⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z4644 u126 126),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1124,(R Z5581 u124 124),Z1124,Z1124⟩,⟨(R Z2002 u47 47),Z7179,(R Z2002 u47 47),(R Z2002 u47 47)⟩,(R u64 Z3276 64)⟩,⟨⟨Z384,(R (R Z4846 u78 78) u124 124),Z384,Z384⟩,⟨(R (R Z1390 u89 89) u123 123),(R Z5847 u124 124),(R (R Z1390 u89 89) u123 123),(R (R Z1390 u89 89) u123 123)⟩,⟨Z2267,Z7386,Z2267,Z2267⟩,Z3505⟩,⟨⟨(R Z651 u79 79),(R Z5028 u79 79),(R Z651 u79 79),(R Z651 u79 79)⟩,⟨(R u32 Z1561 32),Z6796,(R u32 Z1561 32),(R u32 Z1561 32)⟩,⟨Z2495,Z7661,Z2495,Z2495⟩,Z3775⟩,⟨⟨(R (R Z914 u90 90) u114 114),(R Z5308 u126 126),(R (R Z914 u90 90) u114 114),(R (R Z914 u90 90) u114 114)⟩,⟨Z1818,Z6940,Z1818,Z1818⟩,(R u117 Z2835 117),(R Z4088 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4248 u126 126),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u4 Z980 4),(R (R Z5400 u90 90) u124 124),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u68 Z1864 68),Z7005,(R u68 Z1864 68),(R u68 Z1864 68)⟩,(R Z2907 u128 128)⟩,⟨⟨Z242,(R (R Z4722 u124 124) u126 126),Z242,Z242⟩,⟨Z1165,(R Z5697 u114 114),Z1165,Z1165⟩,⟨Z2050,Z7243,Z2050,Z2050⟩,Z3359⟩,⟨⟨Z515,(R (R Z4898 u78 78) u124 124),Z515,Z515⟩,⟨Z1472,Z6471,Z1472,Z1472⟩,⟨Z2350,Z7447,Z2350,Z2350⟩,Z3594⟩,⟨⟨Z672,(R (R Z5086 u90 90) u126 126),Z672,Z672⟩,⟨(R u32 Z1611 32),Z6850,(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨Z2669,Z7761,Z2669,Z2669⟩,Z3859⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z4416 u126 126),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u68 Z1016 68),(R Z5491 u124 124),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1939,Z7073,Z1939,Z1939⟩,(R u57 Z3012 57)⟩,⟨⟨Z304,(R Z4772 u78 78),Z304,Z304⟩,⟨Z1221,(R Z5751 u124 124),Z1221,Z1221⟩,⟨Z2081,Z7301,Z2081,Z2081⟩,Z3420⟩,⟨⟨(R u4 Z561 4),(R Z4936 u79 79),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1505,Z6742,Z1505,Z1505⟩,⟨(R u111 Z2433 111),Z7490,(R u111 Z2433 111),(R u111 Z2433 111)⟩,Z3649⟩,⟨⟨(R Z730 u47 47),(R (R Z5180 u114 114) u124 124),(R Z730 u47 47),(R Z730 u47 47)⟩,⟨(R u1 Z1663 1),Z6895,(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u117 Z2737 117),Z3886⟩⟩,⟨⟨⟨(R u4 Z155 4),Z4604,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z1101,Z5561,Z1101,Z1101⟩,⟨Z1969,Z7132,Z1969,Z1969⟩,Z3211⟩,⟨⟨(R u4 Z352 4),(R Z4814 u78 78),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1346,(R (R Z5825 u114 114) u124 124),Z1346,Z1346⟩,⟨(R Z2210 u47 47),Z7354,(R Z2210 u47 47),(R Z2210 u47 47)⟩,Z3469⟩,⟨⟨Z603,(R Z4998 u79 79),Z603,Z603⟩,⟨(R (R (R Z1547 u78 78) u90 90) u96 96),Z6774,(R (R (R Z1547 u78 78) u90 90) u96 96),(R (R (R Z1547 u78 78) u90 90) u96 96)⟩,⟨(R u64 Z2470 64),Z7634,(R u64 Z2470 64),(R u64 Z2470 64)⟩,Z3726⟩,⟨⟨(R (R Z809 u79 79) u96 96),(R Z5266 u126 126),(R (R Z809 u79 79) u96 96),(R (R Z809 u79 79) u96 96)⟩,⟨Z1765,Z6923,Z1765,Z1765⟩,(R u117 Z2783 117),(R (R Z4044 u78 78) u126 126)⟩⟩,⟨⟨⟨(R u68 Z173 68),(R Z4666 u126 126),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1128,(R Z5585 u124 124),Z1128,Z1128⟩,⟨(R u111 Z2008 111),Z7183,(R u111 Z2008 111),(R u111 Z2008 111)⟩,(R u64 (R u32 Z3280 32) 64)⟩,⟨⟨(R u1 Z395 1),(R (R Z4856 u78 78) u124 124),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1398,(R Z5851 u124 124),Z1398,Z1398⟩,⟨Z2273,Z7402,Z2273,Z2273⟩,Z3531⟩,⟨⟨Z656,(R Z5035 u79 79),Z656,Z656⟩,⟨Z1567,Z6812,Z1567,Z1567⟩,⟨Z2576,Z7688,Z2576,Z2576⟩,Z3789⟩,⟨⟨Z922,(R Z5316 u90 90),Z922,Z922⟩,⟨(R u4 Z1828 4),Z6953,(R u4 Z1828 4),(R u4 Z1828 4)⟩,(R u117 Z2845 117),(R Z4104 u79 79)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4114 u79 79) u126 126),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z942,(R (R Z5325 u90 90) u126 126),Z942,Z942⟩,⟨(R u4 Z1837 4),Z6978,(R u4 Z1837 4),(R u4 Z1837 4)⟩,(R u64 Z2876 64)⟩,⟨⟨(R u1 Z186 1),(R Z4690 u114 114),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1146,(R Z5661 u126 126),Z1146,Z1146⟩,⟨Z2016,Z7193,Z2016,Z2016⟩,Z3317⟩,⟨⟨(R (R Z436 u89 89) u105 105),(R Z4879 u78 78),(R (R Z436 u89 89) u105 105),(R (R Z436 u89 89) u105 105)⟩,⟨(R (R Z1441 u90 90) u96 96),(R Z5864 u126 126),(R (R Z1441 u90 90) u96 96),(R (R Z1441 u90 90) u96 96)⟩,⟨Z2295,Z7424,Z2295,Z2295⟩,Z3550⟩,⟨⟨Z661,(R Z5047 u79 79),Z661,Z661⟩,⟨Z1590,Z6823,Z1590,Z1590⟩,⟨Z2634,Z7701,Z2634,Z2634⟩,Z3803⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4314,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u4 Z989 4),(R (R Z5416 u90 90) u124 124),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u117 Z1905 117),Z7043,(R u117 Z1905 117),(R u117 Z1905 117)⟩,(R u57 Z2921 57)⟩,⟨⟨Z254,(R Z4732 u126 126),Z254,Z254⟩,⟨Z1179,Z5721,Z1179,Z1179⟩,⟨Z2059,Z7259,Z2059,Z2059⟩,Z3378⟩,⟨⟨(R Z541 u79 79),(R Z4910 u79 79),(R Z541 u79 79),(R Z541 u79 79)⟩,⟨Z1487,Z6716,Z1487,Z1487⟩,⟨Z2364,Z7454,Z2364,Z2364⟩,Z3619⟩,⟨⟨Z707,(R Z5113 u126 126),Z707,Z707⟩,⟨(R u32 Z1618 32),Z6869,(R u32 Z1618 32),(R u32 Z1618 32)⟩,⟨(R Z2717 u124 124),Z7833,(R Z2717 u124 124),(R Z2717 u124 124)⟩,Z3873⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z4510,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u117 Z1056 117),(R (R Z5506 u124 124) u126 126),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1951,Z7114,Z1951,Z1951⟩,(R u64 Z3070 64)⟩,⟨⟨(R Z332 u79 79),(R (R Z4787 u78 78) u90 90),(R Z332 u79 79),(R Z332 u79 79)⟩,⟨(R Z1232 u96 96),Z5795,(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨(R u106 Z2175 106),Z7333,(R u106 Z2175 106),(R u106 Z2175 106)⟩,Z3428⟩,⟨⟨(R u68 Z577 68),(R Z4952 u79 79),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1510,Z6754,Z1510,Z1510⟩,⟨(R u111 Z2448 111),Z7567,(R u111 Z2448 111),(R u111 Z2448 111)⟩,Z3683⟩,⟨⟨(R u32 Z761 32),(R (R Z5205 u90 90) u124 124),(R u32 Z761 32),(R u32 Z761 32)⟩,⟨(R u65 Z1698 65),Z6907,(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u117 Z2751 117),(R Z4008 u78 78)⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z4616 u126 126),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1113,Z5567,Z1113,Z1113⟩,⟨Z1974,Z7159,Z1974,Z1974⟩,(R u64 Z3267 64)⟩,⟨⟨(R u68 Z367 68),(R (R Z4823 u78 78) u124 124),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1364,(R Z5830 u126 126),Z1364,Z1364⟩,⟨Z2224,Z7363,Z2224,Z2224⟩,Z3491⟩,⟨⟨Z620,(R Z5008 u79 79),Z620,Z620⟩,⟨(R u32 Z1554 32),Z6783,(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨(R u111 Z2481 111),Z7644,(R u111 Z2481 111),(R u111 Z2481 111)⟩,Z3735⟩,⟨⟨(R u65 Z843 65),(R Z5289 u124 124),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1789,Z6933,Z1789,Z1789⟩,(R u53 Z2818 53),(R Z4062 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4182 u126 126),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z967,(R (R Z5338 u90 90) u126 126),Z967,Z967⟩,⟨(R u68 Z1853 68),Z6992,(R u68 Z1853 68),(R u68 Z1853 68)⟩,Z2892⟩,⟨⟨(R u65 Z208 65),(R Z4702 u126 126),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1154,(R Z5678 u126 126),Z1154,Z1154⟩,⟨Z2022,Z7197,Z2022,Z2022⟩,Z3339⟩,⟨⟨(R Z464 u42 42),(R Z4885 u78 78),(R Z464 u42 42),(R Z464 u42 42)⟩,⟨(R (R Z1445 u96 96) u124 124),(R Z5871 u126 126),(R (R Z1445 u96 96) u124 124),(R (R Z1445 u96 96) u124 124)⟩,⟨Z2320,Z7435,Z2320,Z2320⟩,Z3577⟩,⟨⟨Z665,(R (R Z5052 u79 79) u126 126),Z665,Z665⟩,⟨(R (R Z1600 u79 79) u96 96),Z6830,(R (R Z1600 u79 79) u96 96),(R (R Z1600 u79 79) u96 96)⟩,⟨Z2646,Z7734,Z2646,Z2646⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4362 u126 126),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u68 Z1004 68),Z5446,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u117 Z1913 117),Z7057,(R u117 Z1913 117),(R u117 Z1913 117)⟩,(R u57 Z2928 57)⟩,⟨⟨Z277,(R (R Z4750 u78 78) u79 79),Z277,Z277⟩,⟨(R u32 Z1187 32),(R Z5729 u124 124),(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨Z2068,Z7294,Z2068,Z2068⟩,Z3386⟩,⟨⟨Z546,(R Z4926 u79 79),Z546,Z546⟩,⟨(R (R Z1498 u89 89) u125 125),Z6725,(R (R Z1498 u89 89) u125 125),(R (R Z1498 u89 89) u125 125)⟩,⟨(R u106 Z2379 106),Z7459,(R u106 Z2379 106),(R u106 Z2379 106)⟩,Z3635⟩,⟨⟨Z713,(R Z5146 u126 126),Z713,Z713⟩,⟨(R u64 (R u32 Z1622 32) 64),Z6879,(R u64 (R u32 Z1622 32) 64),(R u64 (R u32 Z1622 32) 64)⟩,(R u53 Z2724 53),Z3877⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z4540,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u117 Z1067 117),(R Z5529 u124 124),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1959,Z7121,Z1959,Z1959⟩,(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨(R u4 Z339 4),(R (R (R Z4797 u78 78) u90 90) u126 126),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u57 Z1242 57),Z5807,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u122 (R u106 Z2179 106) 122),Z7341,(R u122 (R u106 Z2179 106) 122),(R u122 (R u106 Z2179 106) 122)⟩,Z3451⟩,⟨⟨(R u68 Z586 68),(R Z4965 u79 79),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u32 Z1514 32),Z6760,(R u32 Z1514 32),(R u32 Z1514 32)⟩,⟨(R u111 (R Z2453 u79 79) 111),Z7578,(R u111 (R Z2453 u79 79) 111),(R u111 (R Z2453 u79 79) 111)⟩,Z3689⟩,⟨⟨(R u32 Z768 32),(R Z5232 u124 124),(R u32 Z768 32),(R u32 Z768 32)⟩,⟨(R Z1734 u42 42),Z6911,(R Z1734 u42 42),(R Z1734 u42 42)⟩,(R u53 Z2758 53),(R Z4024 u78 78)⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z4638 u124 124),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1121,Z5577,Z1121,Z1121⟩,⟨Z1984,Z7173,Z1984,Z1984⟩,(R u64 (R u32 Z3273 32) 64)⟩,⟨⟨(R u68 Z377 68),(R Z4840 u78 78),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1373,(R (R Z5835 u124 124) u126 126),Z1373,Z1373⟩,⟨Z2248,Z7379,Z2248,Z2248⟩,Z3500⟩,⟨⟨(R (R Z647 u78 78) u79 79),(R Z5025 u79 79),(R (R Z647 u78 78) u79 79),(R (R Z647 u78 78) u79 79)⟩,⟨(R u32 Z1558 32),Z6788,(R u32 Z1558 32),(R u32 Z1558 32)⟩,⟨(R u111 Z2487 111),Z7648,(R u111 Z2487 111),(R u111 Z2487 111)⟩,Z3741⟩,⟨⟨Z887,Z5303,Z887,Z887⟩,⟨Z1815,Z6937,Z1815,Z1815⟩,(R u53 Z2822 53),(R Z4078 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4238,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u4 Z973 4),(R (R Z5394 u90 90) u124 124),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u68 Z1860 68),Z7002,(R u68 Z1860 68),(R u68 Z1860 68)⟩,Z2901⟩,⟨⟨(R u65 Z218 65),(R Z4711 u124 124),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1160,(R Z5685 u126 126),Z1160,Z1160⟩,⟨Z2032,Z7228,Z2032,Z2032⟩,Z3353⟩,⟨⟨Z493,(R Z4894 u78 78),Z493,Z493⟩,⟨Z1469,Z6069,Z1469,Z1469⟩,⟨(R u111 Z2336 111),Z7440,(R u111 Z2336 111),(R u111 Z2336 111)⟩,Z3589⟩,⟨⟨Z669,(R (R Z5056 u79 79) u126 126),Z669,Z669⟩,⟨(R (R Z1604 u79 79) u96 96),Z6842,(R (R Z1604 u79 79) u96 96),(R (R Z1604 u79 79) u96 96)⟩,⟨(R (R Z2665 u113 113) u123 123),Z7754,(R (R Z2665 u113 113) u123 123),(R (R Z2665 u113 113) u123 123)⟩,Z3839⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z4406,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u68 Z1012 68),(R Z5478 u124 124),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1924,Z7064,Z1924,Z1924⟩,(R u57 Z3003 57)⟩,⟨⟨Z301,(R Z4763 u78 78),Z301,Z301⟩,⟨Z1212,(R Z5747 u124 124),Z1212,Z1212⟩,⟨Z2076,Z7298,Z2076,Z2076⟩,Z3415⟩,⟨⟨(R u4 Z555 4),(R Z4933 u79 79),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u32 Z1502 32),Z6737,(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨(R u111 Z2429 111),Z7475,(R u111 Z2429 111),(R u111 Z2429 111)⟩,Z3644⟩,⟨⟨Z722,(R Z5170 u126 126),Z722,Z722⟩,⟨(R u64 (R u32 Z1626 32) 64),Z6890,(R u64 (R u32 Z1626 32) 64),(R u64 (R u32 Z1626 32) 64)⟩,(R u53 Z2732 53),Z3882⟩⟩,⟨⟨⟨(R u4 Z151 4),(R Z4548 u126 126),(R u4 Z151 4),(R u4 Z151 4)⟩,⟨Z1093,Z5555,Z1093,Z1093⟩,⟨Z1965,Z7126,Z1965,Z1965⟩,(R u64 Z3172 64)⟩,⟨⟨(R u4 Z346 4),(R Z4804 u78 78),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1305,(R Z5815 u124 124),Z1305,Z1305⟩,⟨(R u106 (R Z2184 u105 105) 106),Z7349,(R u106 (R Z2184 u105 105) 106),(R u106 (R Z2184 u105 105) 106)⟩,Z3464⟩,⟨⟨(R u68 Z592 68),(R (R Z4977 u79 79) u126 126),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1518,Z6769,Z1518,Z1518⟩,⟨Z2467,Z7588,Z2467,Z2467⟩,Z3721⟩,⟨⟨(R (R Z806 u78 78) u79 79),(R Z5255 u124 124),(R (R Z806 u78 78) u79 79),(R (R Z806 u78 78) u79 79)⟩,⟨(R u106 Z1743 106),Z6920,(R u106 Z1743 106),(R u106 Z1743 106)⟩,(R u53 Z2762 53),(R Z4035 u78 78)⟩⟩,⟨⟨⟨(R u68 Z170 68),Z4646,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1125,(R Z5582 u126 126),Z1125,Z1125⟩,⟨(R Z2003 u47 47),Z7180,(R Z2003 u47 47),(R Z2003 u47 47)⟩,(R u64 (R u32 Z3277 32) 64)⟩,⟨⟨Z387,(R (R Z4847 u78 78) u126 126),Z387,Z387⟩,⟨(R (R Z1391 u89 89) u123 123),(R Z5848 u126 126),(R (R Z1391 u89 89) u123 123),(R (R Z1391 u89 89) u123 123)⟩,⟨(R Z2268 u42 42),Z7388,(R Z2268 u42 42),(R Z2268 u42 42)⟩,Z3506⟩,⟨⟨Z653,(R Z5032 u79 79),Z653,Z653⟩,⟨(R u32 Z1562 32),Z6798,(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨(R Z2506 u128 128),Z7663,(R Z2506 u128 128),(R Z2506 u128 128)⟩,Z3780⟩,⟨⟨(R (R Z915 u90 90) u114 114),(R (R Z5310 u124 124) u126 126),(R (R Z915 u90 90) u114 114),(R (R Z915 u90 90) u114 114)⟩,⟨(R u4 Z1822 4),Z6941,(R u4 Z1822 4),(R u4 Z1822 4)⟩,(R u117 Z2836 117),(R Z4090 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4254 u90 90),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u4 Z982 4),(R (R Z5401 u90 90) u126 126),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u53 Z1874 53),Z7010,(R u53 Z1874 53),(R u53 Z1874 53)⟩,Z2908⟩,⟨⟨Z248,(R (R Z4724 u124 124) u126 126),Z248,Z248⟩,⟨Z1167,Z5698,Z1167,Z1167⟩,⟨Z2052,Z7244,Z2052,Z2052⟩,Z3372⟩,⟨⟨Z517,(R (R Z4899 u78 78) u126 126),Z517,Z517⟩,⟨Z1473,Z6517,Z1473,Z1473⟩,⟨Z2351,Z7448,Z2351,Z2351⟩,Z3595⟩,⟨⟨Z675,(R Z5087 u90 90),Z675,Z675⟩,⟨(R u64 (R u32 Z1613 32) 64),Z6852,(R u64 (R u32 Z1613 32) 64),(R u64 (R u32 Z1613 32) 64)⟩,⟨Z2691,Z7764,Z2691,Z2691⟩,Z3860⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z4498,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u53 Z1027 53),(R (R Z5496 u114 114) u124 124),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1942,Z7076,Z1942,Z1942⟩,(R u57 Z3013 57)⟩,⟨⟨Z306,(R Z4780 u78 78),Z306,Z306⟩,⟨Z1224,(R Z5752 u126 126),Z1224,Z1224⟩,⟨Z2082,Z7302,Z2082,Z2082⟩,Z3422⟩,⟨⟨(R u4 Z563 4),(R (R Z4937 u79 79) u90 90),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1506,Z6744,Z1506,Z1506⟩,⟨(R u111 Z2435 111),Z7501,(R u111 Z2435 111),(R u111 Z2435 111)⟩,Z3651⟩,⟨⟨(R Z731 u47 47),(R (R Z5181 u114 114) u126 126),(R Z731 u47 47),(R Z731 u47 47)⟩,⟨(R u1 Z1672 1),Z6897,(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R u117 Z2740 117),(R (R Z3974 u78 78) u79 79)⟩⟩,⟨⟨⟨(R u4 Z156 4),Z4606,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1104,Z5562,Z1104,Z1104⟩,⟨Z1970,Z7133,Z1970,Z1970⟩,(R Z3237 u47 47)⟩,⟨⟨(R u4 Z353 4),(R Z4815 u78 78),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1347,(R (R Z5826 u114 114) u126 126),Z1347,Z1347⟩,⟨(R Z2212 u47 47),Z7355,(R Z2212 u47 47),(R Z2212 u47 47)⟩,Z3470⟩,⟨⟨Z609,(R (R Z4999 u79 79) u124 124),Z609,Z609⟩,⟨(R (R (R (R Z1549 u78 78) u90 90) u96 96) u126 126),Z6775,(R (R (R (R Z1549 u78 78) u90 90) u96 96) u126 126),(R (R (R (R Z1549 u78 78) u90 90) u96 96) u126 126)⟩,⟨(R u64 Z2471 64),Z7638,(R u64 Z2471 64),(R u64 Z2471 64)⟩,Z3727⟩,⟨⟨(R (R Z810 u78 78) u96 96),Z5281,(R (R Z810 u78 78) u96 96),(R (R Z810 u78 78) u96 96)⟩,⟨Z1776,Z6924,Z1776,Z1776⟩,(R u117 Z2789 117),(R Z4046 u78 78)⟩⟩,⟨⟨⟨(R u68 Z174 68),Z4670,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1129,(R Z5586 u126 126),Z1129,Z1129⟩,⟨Z2010,Z7184,Z2010,Z2010⟩,(R u64 Z3281 64)⟩,⟨⟨(R u1 Z398 1),(R (R Z4857 u78 78) u126 126),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u32 Z1399 32),(R Z5852 u126 126),(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨Z2275,Z7407,Z2275,Z2275⟩,Z3538⟩,⟨⟨Z657,(R (R Z5039 u79 79) u124 124),Z657,Z657⟩,⟨Z1569,Z6814,Z1569,Z1569⟩,⟨(R Z2581 u58 58),Z7690,(R Z2581 u58 58),(R Z2581 u58 58)⟩,Z3791⟩,⟨⟨Z935,(R Z5318 u90 90),Z935,Z935⟩,⟨(R u4 Z1831 4),Z6967,(R u4 Z1831 4),(R u4 Z1831 4)⟩,(R u117 Z2846 117),(R Z4106 u79 79)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z4116 u79 79) u126 126),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z961,(R Z5326 u90 90),Z961,Z961⟩,⟨(R u4 Z1838 4),Z6982,(R u4 Z1838 4),(R u4 Z1838 4)⟩,(R u64 Z2877 64)⟩,⟨⟨(R u65 Z202 65),Z4694,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1150,Z5662,Z1150,Z1150⟩,⟨(R u111 Z2018 111),Z7194,(R u111 Z2018 111),(R u111 Z2018 111)⟩,Z3319⟩,⟨⟨Z440,(R (R Z4880 u78 78) u124 124),Z440,Z440⟩,⟨(R (R (R Z1442 u90 90) u96 96) u124 124),(R (R Z5866 u124 124) u126 126),(R (R (R Z1442 u90 90) u96 96) u124 124),(R (R (R Z1442 u90 90) u96 96) u124 124)⟩,⟨(R Z2316 u47 47),Z7425,(R Z2316 u47 47),(R Z2316 u47 47)⟩,Z3566⟩,⟨⟨Z662,(R (R Z5048 u79 79) u124 124),Z662,Z662⟩,⟨Z1592,Z6825,Z1592,Z1592⟩,⟨Z2635,Z7714,Z2635,Z2635⟩,Z3805⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4328,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u4 Z990 4),(R (R Z5417 u90 90) u126 126),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u117 Z1907 117),Z7044,(R u117 Z1907 117),(R u117 Z1907 117)⟩,(R u57 Z2922 57)⟩,⟨⟨Z270,(R (R Z4737 u78 78) u79 79),Z270,Z270⟩,⟨Z1181,(R Z5722 u124 124),Z1181,Z1181⟩,⟨Z2060,Z7260,Z2060,Z2060⟩,Z3382⟩,⟨⟨Z543,(R (R Z4918 u79 79) u124 124),Z543,Z543⟩,⟨(R (R Z1495 u89 89) u125 125),Z6720,(R (R Z1495 u89 89) u125 125),(R (R Z1495 u89 89) u125 125)⟩,⟨Z2368,Z7455,Z2368,Z2368⟩,Z3620⟩,⟨⟨Z708,Z5114,Z708,Z708⟩,⟨(R u64 (R u32 Z1619 32) 64),Z6870,(R u64 (R u32 Z1619 32) 64),(R u64 (R u32 Z1619 32) 64)⟩,⟨(R (R Z2718 u114 114) u124 124),Z7838,(R (R Z2718 u114 114) u124 124),(R (R Z2718 u114 114) u124 124)⟩,Z3874⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z4524,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u117 Z1058 117),(R Z5507 u124 124),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1952,Z7116,Z1952,Z1952⟩,(R u64 Z3071 64)⟩,⟨⟨(R Z333 u79 79),(R (R Z4792 u78 78) u90 90),(R Z333 u79 79),(R Z333 u79 79)⟩,⟨(R Z1233 u96 96),Z5798,(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨(R u122 (R u106 Z2176 106) 122),Z7334,(R u122 (R u106 Z2176 106) 122),(R u122 (R u106 Z2176 106) 122)⟩,Z3430⟩,⟨⟨(R u68 Z580 68),(R Z4955 u79 79),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u32 Z1511 32),Z6755,(R u32 Z1511 32),(R u32 Z1511 32)⟩,⟨(R u111 (R Z2449 u79 79) 111),Z7568,(R u111 (R Z2449 u79 79) 111),(R u111 (R Z2449 u79 79) 111)⟩,Z3684⟩,⟨⟨Z762,Z5215,Z762,Z762⟩,⟨Z1712,Z6908,Z1712,Z1712⟩,(R (R u117 (R Z2752 u113 113) 117) u125 125),(R Z4016 u78 78)⟩⟩,⟨⟨⟨(R u68 Z162 68),Z4632,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1116,Z5568,Z1116,Z1116⟩,⟨Z1975,Z7161,Z1975,Z1975⟩,(R u64 (R u32 Z3268 32) 64)⟩,⟨⟨(R u68 Z371 68),(R (R Z4824 u78 78) u126 126),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1366,(R Z5832 u124 124),Z1366,Z1366⟩,⟨(R u111 Z2233 111),Z7364,(R u111 Z2233 111),(R u111 Z2233 111)⟩,Z3493⟩,⟨⟨Z621,(R (R Z5009 u79 79) u124 124),Z621,Z621⟩,⟨(R u32 Z1555 32),Z6784,(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨(R u111 Z2482 111),Z7645,(R u111 Z2482 111),(R u111 Z2482 111)⟩,Z3737⟩,⟨⟨Z879,(R Z5290 u126 126),Z879,Z879⟩,⟨Z1790,Z6934,Z1790,Z1790⟩,(R u53 Z2819 53),(R Z4064 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4186,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z968,(R (R Z5370 u90 90) u124 124),Z968,Z968⟩,⟨(R u68 Z1854 68),Z6995,(R u68 Z1854 68),(R u68 Z1854 68)⟩,Z2895⟩,⟨⟨(R u65 Z212 65),(R Z4704 u126 126),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1155,Z5679,Z1155,Z1155⟩,⟨(R u111 Z2023 111),Z7198,(R u111 Z2023 111),(R u111 Z2023 111)⟩,Z3341⟩,⟨⟨(R Z466 u42 42),(R (R Z4886 u78 78) u124 124),(R Z466 u42 42),(R Z466 u42 42)⟩,⟨(R (R (R Z1446 u90 90) u96 96) u124 124),(R (R Z5872 u124 124) u126 126),(R (R (R Z1446 u90 90) u96 96) u124 124),(R (R (R Z1446 u90 90) u96 96) u124 124)⟩,⟨(R Z2321 u47 47),Z7437,(R Z2321 u47 47),(R Z2321 u47 47)⟩,Z3578⟩,⟨⟨Z666,(R Z5053 u79 79),Z666,Z666⟩,⟨(R Z1601 u96 96),Z6832,(R Z1601 u96 96),(R Z1601 u96 96)⟩,⟨Z2649,Z7735,Z2649,Z2649⟩,Z3830⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4364 u126 126),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u68 Z1006 68),(R Z5451 u124 124),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u117 Z1914 117),Z7058,(R u117 Z1914 117),(R u117 Z1914 117)⟩,(R (R u57 Z2929 57) u58 58)⟩,⟨⟨(R Z279 u78 78),(R (R Z4752 u78 78) u90 90),(R Z279 u78 78),(R Z279 u78 78)⟩,⟨(R u32 Z1191 32),(R Z5730 u126 126),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨Z2070,Z7295,Z2070,Z2070⟩,Z3390⟩,⟨⟨(R u4 Z548 4),(R Z4928 u79 79),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R (R Z1499 u89 89) u125 125),Z6727,(R (R Z1499 u89 89) u125 125),(R (R Z1499 u89 89) u125 125)⟩,⟨(R u106 Z2385 106),Z7464,(R u106 Z2385 106),(R u106 Z2385 106)⟩,Z3637⟩,⟨⟨Z716,(R Z5163 u126 126),Z716,Z716⟩,⟨(R u32 Z1623 32),Z6884,(R u32 Z1623 32),(R u32 Z1623 32)⟩,(R u53 Z2725 53),Z3878⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z4542 u124 124),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u117 Z1069 117),(R Z5530 u126 126),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1961,Z7122,Z1961,Z1961⟩,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨(R u4 Z340 4),(R (R Z4798 u78 78) u90 90),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u57 Z1248 57),(R Z5811 u124 124),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u106 Z2180 106),Z7343,(R u106 Z2180 106),(R u106 Z2180 106)⟩,Z3456⟩,⟨⟨(R u68 Z587 68),(R Z4974 u79 79),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u32 Z1515 32),Z6764,(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨Z2454,Z7580,Z2454,Z2454⟩,Z3691⟩,⟨⟨(R u32 Z774 32),(R Z5233 u126 126),(R u32 Z774 32),(R u32 Z774 32)⟩,⟨Z1735,Z6912,Z1735,Z1735⟩,(R u53 Z2759 53),(R Z4032 u78 78)⟩⟩,⟨⟨⟨(R u68 Z167 68),(R Z4640 u124 124),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1122,(R Z5579 u126 126),Z1122,Z1122⟩,⟨(R Z1998 u47 47),Z7177,(R Z1998 u47 47),(R Z1998 u47 47)⟩,(R u64 (R u32 Z3274 32) 64)⟩,⟨⟨(R u68 Z378 68),(R Z4841 u78 78),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1375,(R Z5836 u124 124),Z1375,Z1375⟩,⟨(R Z2264 u42 42),Z7383,(R Z2264 u42 42),(R Z2264 u42 42)⟩,Z3501⟩,⟨⟨(R (R Z648 u78 78) u79 79),(R (R Z5026 u79 79) u124 124),(R (R Z648 u78 78) u79 79),(R (R Z648 u78 78) u79 79)⟩,⟨(R u32 Z1559 32),Z6789,(R u32 Z1559 32),(R u32 Z1559 32)⟩,⟨(R u111 Z2489 111),Z7650,(R u111 Z2489 111),(R u111 Z2489 111)⟩,Z3756⟩,⟨⟨Z888,Z5306,Z888,Z888⟩,⟨Z1816,Z6938,Z1816,Z1816⟩,(R u117 Z2833 117),(R Z4080 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4242 u124 124),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u4 Z976 4),(R (R Z5395 u90 90) u126 126),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u68 Z1862 68),Z7003,(R u68 Z1862 68),(R u68 Z1862 68)⟩,Z2904⟩,⟨⟨(R u65 Z219 65),(R Z4714 u126 126),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1161,Z5686,Z1161,Z1161⟩,⟨Z2033,Z7238,Z2033,Z2033⟩,Z3355⟩,⟨⟨Z512,(R (R Z4895 u78 78) u124 124),Z512,Z512⟩,⟨Z1470,Z6303,Z1470,Z1470⟩,⟨(R (R Z2346 u105 105) u125 125),Z7444,(R (R Z2346 u105 105) u125 125),(R (R Z2346 u105 105) u125 125)⟩,Z3591⟩,⟨⟨Z670,(R Z5070 u124 124),Z670,Z670⟩,⟨(R u32 Z1607 32),Z6844,(R u32 Z1607 32),(R u32 Z1607 32)⟩,⟨Z2666,Z7755,Z2666,Z2666⟩,Z3841⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z4410 u124 124),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u68 Z1013 68),(R Z5485 u124 124),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1935,Z7071,Z1935,Z1935⟩,(R u57 Z3010 57)⟩,⟨⟨Z302,(R (R Z4765 u78 78) u124 124),Z302,Z302⟩,⟨Z1215,(R Z5748 u126 126),Z1215,Z1215⟩,⟨Z2078,Z7299,Z2078,Z2078⟩,Z3417⟩,⟨⟨(R u4 Z557 4),(R (R Z4934 u79 79) u124 124),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u32 Z1503 32),Z6738,(R u32 Z1503 32),(R u32 Z1503 32)⟩,⟨(R u111 Z2430 111),Z7479,(R u111 Z2430 111),(R u111 Z2430 111)⟩,Z3645⟩,⟨⟨(R Z728 u47 47),Z5171,(R Z728 u47 47),(R Z728 u47 47)⟩,⟨(R u32 Z1627 32),Z6891,(R u32 Z1627 32),(R u32 Z1627 32)⟩,(R u53 Z2735 53),Z3884⟩⟩,⟨⟨⟨(R u4 Z152 4),Z4589,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1098,(R Z5556 u124 124),Z1098,Z1098⟩,⟨Z1966,Z7128,Z1966,Z1966⟩,(R u64 Z3174 64)⟩,⟨⟨(R u4 Z347 4),(R (R Z4810 u78 78) u124 124),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R Z1310 u58 58),(R Z5816 u126 126),(R Z1310 u58 58),(R Z1310 u58 58)⟩,⟨Z2189,Z7351,Z2189,Z2189⟩,Z3465⟩,⟨⟨Z599,(R Z4978 u79 79),Z599,Z599⟩,⟨Z1519,Z6770,Z1519,Z1519⟩,⟨(R u64 Z2468 64),Z7601,(R u64 Z2468 64),(R u64 Z2468 64)⟩,Z3722⟩,⟨⟨(R (R (R Z807 u78 78) u79 79) u96 96),(R Z5256 u126 126),(R (R (R Z807 u78 78) u79 79) u96 96),(R (R (R Z807 u78 78) u79 79) u96 96)⟩,⟨(R u106 Z1749 106),Z6921,(R u106 Z1749 106),(R u106 Z1749 106)⟩,(R u53 Z2763 53),(R (R Z4038 u78 78) u124 124)⟩⟩,⟨⟨⟨(R u68 Z171 68),Z4658,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1126,Z5583,Z1126,Z1126⟩,⟨(R u111 Z2005 111),Z7181,(R u111 Z2005 111),(R u111 Z2005 111)⟩,(R u64 Z3278 64)⟩,⟨⟨(R u1 Z389 1),(R Z4850 u78 78),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R Z1393 u89 89) u123 123),Z5849,(R (R Z1393 u89 89) u123 123),(R (R Z1393 u89 89) u123 123)⟩,⟨(R u106 Z2269 106),Z7393,(R u106 Z2269 106),(R u106 Z2269 106)⟩,Z3527⟩,⟨⟨Z654,(R (R Z5033 u79 79) u124 124),Z654,Z654⟩,⟨(R u32 Z1563 32),Z6800,(R u32 Z1563 32),(R u32 Z1563 32)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z7674,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3786⟩,⟨⟨(R (R Z916 u90 90) u114 114),(R Z5311 u124 124),(R (R Z916 u90 90) u114 114),(R (R Z916 u90 90) u114 114)⟩,⟨(R u4 Z1825 4),Z6942,(R u4 Z1825 4),(R u4 Z1825 4)⟩,(R u117 Z2843 117),(R Z4092 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4302 u90 90) u124 124),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u4 Z984 4),(R (R Z5412 u90 90) u124 124),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u53 Z1879 53),Z7027,(R u53 Z1879 53),(R u53 Z1879 53)⟩,(R Z2909 u128 128)⟩,⟨⟨Z249,(R Z4726 u124 124),Z249,Z249⟩,⟨Z1172,(R (R Z5705 u124 124) u126 126),Z1172,Z1172⟩,⟨Z2053,Z7248,Z2053,Z2053⟩,Z3373⟩,⟨⟨Z523,(R (R (R Z4901 u78 78) u124 124) u126 126),Z523,Z523⟩,⟨Z1475,Z6713,Z1475,Z1475⟩,⟨Z2356,Z7449,Z2356,Z2356⟩,Z3596⟩,⟨⟨Z676,Z5095,Z676,Z676⟩,⟨(R u64 (R u32 Z1615 32) 64),Z6859,(R u64 (R u32 Z1615 32) 64),(R u64 (R u32 Z1615 32) 64)⟩,⟨Z2698,Z7782,Z2698,Z2698⟩,Z3861⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z4502 u124 124),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u53 Z1032 53),(R (R Z5497 u114 114) u126 126),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1943,Z7078,Z1943,Z1943⟩,(R u57 Z3014 57)⟩,⟨⟨(R Z328 u79 79),(R (R Z4781 u78 78) u124 124),(R Z328 u79 79),(R Z328 u79 79)⟩,⟨(R Z1229 u96 96),Z5792,(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨(R u57 Z2095 57),Z7303,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3424⟩,⟨⟨(R u4 Z564 4),(R (R Z4948 u79 79) u90 90),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1507,Z6748,Z1507,Z1507⟩,⟨(R u111 Z2439 111),Z7502,(R u111 Z2439 111),(R u111 Z2439 111)⟩,Z3671⟩,⟨⟨Z758,(R (R Z5190 u124 124) u126 126),Z758,Z758⟩,⟨(R u1 Z1674 1),Z6901,(R u1 Z1674 1),(R u1 Z1674 1)⟩,(R u117 Z2741 117),(R (R Z3976 u78 78) u79 79)⟩⟩,⟨⟨⟨(R u4 Z157 4),Z4608,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1105,(R Z5563 u124 124),Z1105,Z1105⟩,⟨Z1971,Z7141,Z1971,Z1971⟩,(R u111 Z3257 111)⟩,⟨⟨(R u68 Z361 68),(R Z4817 u78 78),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1349,(R Z5827 u114 114),Z1349,Z1349⟩,⟨(R Z2215 u47 47),Z7356,(R Z2215 u47 47),(R Z2215 u47 47)⟩,Z3471⟩,⟨⟨Z612,(R (R Z5000 u79 79) u126 126),Z612,Z612⟩,⟨(R (R (R Z1550 u78 78) u96 96) u126 126),Z6780,(R (R (R Z1550 u78 78) u96 96) u126 126),(R (R (R Z1550 u78 78) u96 96) u126 126)⟩,⟨Z2472,Z7639,Z2472,Z2472⟩,Z3729⟩,⟨⟨Z811,(R Z5282 u124 124),Z811,Z811⟩,⟨Z1782,Z6925,Z1782,Z1782⟩,Z2806,(R Z4048 u78 78)⟩⟩,⟨⟨⟨Z175,(R Z4678 u114 114),Z175,Z175⟩,⟨Z1134,Z5654,Z1134,Z1134⟩,⟨(R u111 Z2012 111),Z7189,(R u111 Z2012 111),(R u111 Z2012 111)⟩,(R u64 (R u32 Z3282 32) 64)⟩,⟨⟨(R u65 Z415 65),(R Z4872 u78 78),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u32 Z1401 32),(R (R (R Z5860 u114 114) u124 124) u126 126),(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨(R u106 Z2279 106),Z7414,(R u106 Z2279 106),(R u106 Z2279 106)⟩,Z3539⟩,⟨⟨Z658,(R (R Z5040 u79 79) u126 126),Z658,Z658⟩,⟨Z1570,Z6818,Z1570,Z1570⟩,⟨(R Z2582 u58 58),Z7692,(R Z2582 u58 58),(R Z2582 u58 58)⟩,Z3792⟩,⟨⟨Z938,(R Z5319 u90 90),Z938,Z938⟩,⟨(R u4 Z1833 4),Z6972,(R u4 Z1833 4),(R u4 Z1833 4)⟩,(R u117 Z2847 117),(R Z4108 u79 79)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22060 ok22060)
