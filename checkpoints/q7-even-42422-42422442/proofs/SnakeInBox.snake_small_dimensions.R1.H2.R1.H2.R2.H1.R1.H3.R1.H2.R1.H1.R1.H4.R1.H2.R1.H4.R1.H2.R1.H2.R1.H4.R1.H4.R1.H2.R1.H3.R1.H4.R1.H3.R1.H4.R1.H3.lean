import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1
import Mathlib
namespace Q7.Orbit012347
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
def fstPort (b : Bool) : Nat := if b then 0 else 42
def sndPort (b : Bool) : Nat := if b then 48 else 44
def common (b : Bool) : List Nat := if b then [16,32] else [40,46]
def exclL (b : Bool) : List Nat := if b then [1,2,4,8] else [10,34,43,58]
def exclR (b : Bool) : List Nat := if b then [49,50,52,56] else [12,36,45,60]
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
    (degree : ∀ p ∈ [0,42,44,48], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit012347
namespace Q7.Orbit012347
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

end Q7.Orbit012347
namespace Cert012347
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
end Cert012347
namespace Cert012347
open Q7.Orbit012347
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,42,44,48]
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
  if b then [7,11,13,14,19,21,22,25,26,28,31,35,37,38,41,47,55,59,61,62]
  else [3,5,6,9,15,17,18,20,23,24,27,29,30,33,39,51,53,54,57,63]
def which (s t x : Nat) := if x = 16 ∨ x = 40 then s else t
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
end Cert012347
namespace Q7.Orbit012347
open Cert012347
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
end Q7.Orbit012347
namespace Q7.Orbit012347
open Cert012347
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
end Q7.Orbit012347
namespace Q7.Orbit012347
open Cert012347
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 42 44 48 = [0,1,2,3,4,7] := by decide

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
end Q7.Orbit012347
namespace Q7.Orbit012347
open Cert012347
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,42,44,48]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit012347
open Q7.Orbit012347 Cert012347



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
private def s17502 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1143997876692008984) (lf 155653) (lf 155653)) (node (lf 61027123585063) (lf 1062924286097981448) (lf 61027123585063) (lf 61027123585063)) (lf 2023623) (lf 3350935)) (node (node (lf 5167751181) (lf 9150485867354883948574) (lf 5167751181) (lf 5167751181)) (node (lf 105015642841255) (lf 1153051255569743884) (lf 105015642841255) (lf 105015642841255)) (lf 106390194929471084095537232) (lf 3539277)) (node (node (lf 31337759301653) (lf 109959484866604) (lf 31337759301653) (lf 31337759301653)) (node (lf 35738356228145) (lf 8707800059272789360708) (lf 35738356228145) (lf 35738356228145)) (lf 16846250155) (lf 927848735823216664)) (node (node (lf 8486322024707362447522) (lf 927853678659469376) (lf 8486322024707362447522) (lf 8486322024707362447522)) (lf 130306155323589) (lf 70926621024313) (lf 1008916280780783688))) (node (node (node (lf 2483101701) (lf 9150503878454858579992) (lf 2483101701) (lf 2483101701)) (node (lf 131404458746027) (lf 6494019600652427411464) (lf 131404458746027) (lf 131404458746027)) (lf 16711885013) (lf 3162407)) (node (node (lf 927837191354310794) (lf 9371954882630858309662) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 66524279021593) (lf 7674593222366639472676) (lf 66524279021593) (lf 66524279021593)) (lf 1925351) (lf 3440987)) (node (node (lf 1269899) (lf 954858784151830574) (lf 1269899) (lf 1269899)) (lf 8412670172896167502018) (lf 17114718415) (lf 89620801880094)) (node (node (lf 97318121824393) (lf 123153624596544) (lf 97318121824393) (lf 97318121824393)) (lf 8781650092566125265038) (lf 8389615675) (lf 1144050657881211000))) (node (node (node (lf 11208351879) (lf 1143997876692549656) (lf 11208351879) (lf 11208351879)) (node (lf 4362477613) (lf 8560172030501967134728) (lf 4362477613) (lf 4362477613)) (lf 1827037) (lf 3457327)) (node (node (lf 3422724115) (lf 900812289283194920) (lf 3422724115) (lf 3422724115)) (node (lf 11584834533905444192282) (lf 9445795905419894161444) (lf 11584834533905444192282) (lf 11584834533905444192282)) (lf 15906676933) (lf 3211631)) (node (node (lf 6510092319) (lf 1008906378532094006) (lf 6510092319) (lf 6510092319)) (lf 57729796874249) (lf 17248886961) (lf 1116999921649516590)) (node (node (lf 90068884532267570048622626) (lf 9371900864724097204300) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (lf 123709085573321) (lf 115457138711704186097745982) (lf 756688304577249304))) (node (node (node (lf 7379454317793297612932) (lf 819741997492781086) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 2007219) (lf 936838887815544844) (lf 2007219) (lf 2007219)) (lf 15101305045) (lf 3375425)) (node (node (lf 1745045) (lf 95665833492524) (lf 1745045) (lf 1745045)) (node (lf 34638576148511) (lf 9002839863767970807850) (lf 34638576148511) (lf 34638576148511)) (lf 13282128667113555558440) (lf 3473789)) (node (node (lf 10773348923200854310916) (lf 123151745286202) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 5302231115) (lf 16712114405) (lf 136352529055802)) (node (node (lf 59926672416781) (lf 9372062998708729348180) (lf 59926672416781) (lf 59926672416781)) (lf 102762974726248130400632852) (lf 70927023611969) (lf 8264925054926368129048)))) (node (node (node (node (lf 1106053) (lf 954846689523925016) (lf 1106053) (lf 1106053)) (node (lf 105015240155307) (lf 7674485120582419595272) (lf 105015240155307) (lf 105015240155307)) (lf 1777753) (lf 3522833)) (node (node (lf 5301854223) (lf 9150503881753393463326) (lf 5301854223) (lf 5301854223)) (node (lf 9076626847213796245654) (lf 8560027918612425900046) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 1153045214564942040) (lf 3457359)) (node (node (lf 3825410057) (lf 113258019799084) (lf 3825410057) (lf 3825410057)) (lf 11806492703664705568816) (lf 68726792429613) (lf 1116999920173121560)) (node (node (lf 1384489) (lf 112158508154944) (lf 1384489) (lf 1384489)) (lf 1062970472298815690) (lf 113643491687329514818043960) (lf 1008919579315667022))) (node (node (node (lf 10000343173) (lf 8265069170114444247064) (lf 10000343173) (lf 10000343173)) (node (lf 131403384938639) (lf 9002776794681489833992) (lf 131403384938639) (lf 131403384938639)) (lf 15101272217) (lf 3326247)) (node (node (lf 3288457229) (lf 819747494782402600) (lf 3288457229) (lf 3288457229)) (node (lf 12416639145) (lf 7674611236765148987428) (lf 12416639145) (lf 12416639145)) (lf 1925315) (lf 3408225)) (node (node (lf 1302559) (lf 1144009971319963694) (lf 1302559) (lf 1302559)) (lf 8412670172895966150788) (lf 16040960233) (lf 1008913530189774888)) (node (node (lf 128104984289445) (lf 139646433460288) (lf 128104984289445) (lf 128104984289445)) (lf 53331750412365) (lf 139654823035114) (lf 6420178589958019465240))) (node (node (node (lf 2751668233) (lf 8264898036627138740254) (lf 2751668233) (lf 2751668233)) (node (lf 11879694504) (lf 8781587002582412951560) (lf 11879694504) (lf 11879694504)) (lf 2056403) (lf 3227955)) (node (node (lf 46730922074117) (lf 1116985074618204200) (lf 46730922074117) (lf 46730922074117)) (node (lf 1564735) (lf 7010555472807673069606) (lf 1564735) (lf 1564735)) (lf 7449944167) (lf 3178869)) (node (node (lf 794689) (lf 7600977392753112088630) (lf 794689) (lf 794689)) (lf 99135754527527676485861384) (lf 1071986469257216176) (lf 107214598045750)) (node (node (lf 128654538793122) (lf 1117004866096398412) (lf 128654538793122) (lf 128654538793122)) (lf 15101206733) (lf 140204310388927) (lf 83566776385560))) (node (node (node (lf 2885787659) (lf 86865714036766) (lf 2885787659) (lf 2885787659)) (node (lf 16443187349) (lf 792726996127137804) (lf 16443187349) (lf 16443187349)) (lf 1810645) (lf 3547567)) (node (node (lf 2080563207) (lf 4295442476) (lf 2080563207) (lf 2080563207)) (node (lf 69823216705567) (lf 9445669807928862441514) (lf 69823216705567) (lf 69823216705567)) (lf 16712016073) (lf 3383707)) (node (node (lf 56628540203047) (lf 1144026463994478650) (lf 56628540203047) (lf 56628540203047)) (lf 13893214411) (lf 8523800631) (lf 112163272884288)) (node (node (lf 1433647) (lf 1144037459111149664) (lf 1433647) (lf 1433647)) (lf 9003002017000365523092) (lf 70926620958785) (lf 819738699360550936)))) (node (node (node (node (lf 1138823) (lf 1143997876692058136) (lf 1138823) (lf 1138823)) (node (lf 97318524477583) (lf 7674512142180183867400) (lf 97318524477583) (lf 97318524477583)) (lf 5973385241) (lf 3359007)) (node (node (lf 113811198697611) (lf 9150512888952648220702) (lf 113811198697611) (lf 113811198697611)) (node (lf 35737953558553) (lf 7010555459613533536270) (lf 35737953558553) (lf 35737953558553)) (lf 876645) (lf 3473749)) (node (node (lf 972878684850667668) (lf 1144037459110920236) (lf 972878684850667668) (lf 972878684850667668)) (lf 1630403) (lf 1957999) (lf 107212987432990)) (node (node (lf 57727112241189) (lf 1117005965339246656) (lf 57727112241189) (lf 57727112241189)) (lf 61028197556239) (lf 9445854497302812360920) (lf 1008922875703066708))) (node (node (node (lf 13221798021) (lf 9150539907251877609496) (lf 13221798021) (lf 13221798021)) (node (lf 1450033) (lf 7231916385199915925512) (lf 1450033) (lf 1450033)) (lf 761931) (lf 3260715)) (node (node (lf 663567) (lf 918826688060948520) (lf 663567) (lf 663567)) (node (lf 136901614297241) (lf 7010555471708161441828) (lf 136901614297241) (lf 136901614297241)) (lf 7047258181) (lf 3539297)) (node (node (lf 999903581552459926) (lf 1008901982364893230) (lf 999903581552459926) (lf 999903581552459926)) (lf 6912860231) (lf 16040927441) (lf 123158389325868)) (node (node (lf 6789194545579406164104) (lf 9371954905720602493000) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 6510223439) (lf 14020102025499227619420) (lf 7526983234382605828120))) (node (node (node (lf 92919001325703) (lf 86865713922078) (lf 92919001325703) (lf 92919001325703)) (node (lf 11289920815357227327522) (lf 747675606019325964) (lf 11289920815357227327522) (lf 11289920815357227327522)) (lf 2056347) (lf 3178809)) (node (node (lf 14295408787) (lf 9371864816135868874792) (lf 14295408787) (lf 14295408787)) (node (lf 69823350956091) (lf 7674638261661448142890) (lf 69823350956091) (lf 69823350956091)) (lf 15638257831) (lf 3424633)) (node (node (lf 1351843) (lf 8265096208204882935862) (lf 1351843) (lf 1351843)) (lf 128106595131529) (lf 7852679219) (lf 4295442467)) (node (node (lf 26941055131685) (lf 1008919574550937678) (lf 26941055131685) (lf 26941055131685)) (lf 1745107) (lf 9445881518900173848766) (lf 954846689523761176))) (node (node (node (lf 10403045515) (lf 900806791725056030) (lf 10403045515) (lf 10403045515)) (node (lf 1098979476094877844) (lf 1062942977795899404) (lf 1098979476094877844) (lf 1098979476094877844)) (lf 1040479) (lf 3424585)) (node (node (lf 10268893319) (lf 113254932676652) (lf 10268893319) (lf 10268893319)) (node (lf 96111964126363120197550110) (lf 7674728336952530599984) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (lf 1925227) (lf 3506559)) (node (node (lf 88859811120682653817520134) (lf 1144037459110920250) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (lf 1679437) (lf 17114783987) (lf 123156241842240)) (node (node (lf 61026184060971) (lf 950360688256548912) (lf 61026184060971) (lf 61026184060971)) (lf 974919) (lf 17249018081) (lf 8264961083723387158552)))) (node (node (node (node (lf 1204363) (lf 900803496679899160) (lf 1204363) (lf 1204363)) (node (lf 131403519221903) (lf 6494001586253917896712) (lf 131403519221903) (lf 131403519221903)) (lf 5973286937) (lf 3178789)) (node (node (lf 113811198828687) (lf 954849990743326750) (lf 113811198828687) (lf 113811198828687)) (node (lf 66524279136281) (lf 8707908115977032499214) (lf 66524279136281) (lf 66524279136281)) (lf 106994141370981130044981282) (lf 3408215)) (node (node (lf 3959676955) (lf 8264961095818015064110) (lf 3959676955) (lf 3959676955)) (lf 97926681079912863791333380) (lf 16040943823) (lf 954870333990141982)) (node (node (lf 57727112224777) (lf 1117009263874179136) (lf 57727112224777) (lf 57727112224777)) (lf 100949364644900102929432590) (lf 9445854497302006923448) (lf 123156242071648))) (node (node (node (lf 2617368583) (lf 1008889887736987672) (lf 2617368583) (lf 2617368583)) (node (lf 35737416622121) (lf 7674647250169005228040) (lf 35737416622121) (lf 35737416622121)) (lf 1007691) (lf 3506477)) (node (node (lf 663565) (lf 92367298592808) (lf 663565) (lf 663565)) (node (lf 136901614182553) (lf 8707718976887310499876) (lf 136901614182553) (lf 136901614182553)) (lf 7852564517) (lf 3342691)) (node (node (lf 253977) (lf 1008906378532044854) (lf 253977) (lf 253977)) (lf 8486430125394151096454) (lf 17248919761) (lf 900827139535339566)) (node (node (lf 8560118009301034107016) (lf 7822347340931912024140) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 6510223433) (lf 2089087) (lf 9150296712871999160344))) (node (node (node (lf 110512261243017) (lf 86869740453918) (lf 110512261243017) (lf 110512261243017)) (node (lf 1089971177395601554) (lf 1062927584632881164) (lf 1089971177395601554) (lf 1089971177395601554)) (lf 8389402717) (lf 3473723)) (node (node (lf 117108257235077) (lf 1116985074887098408) (lf 117108257235077) (lf 117108257235077)) (node (lf 35738356146207) (lf 7010564482205951082538) (lf 35738356146207) (lf 35738356146207)) (lf 9076870068535266164902) (lf 3375485)) (node (node (lf 1351717) (lf 109955995140154) (lf 1351717) (lf 1351717)) (lf 8560262138234951729288) (lf 68727597867093) (lf 113262784528442)) (node (node (lf 59926403964965) (lf 9150593983432754987092) (lf 59926403964965) (lf 59926403964965)) (lf 1744981) (lf 70927023841377) (lf 1143997876691894296))) (node (node (node (lf 13624500363) (lf 1008893184392560670) (lf 13624500363) (lf 13624500363)) (node (lf 34638441930791) (lf 1153018270220419084) (lf 34638441930791) (lf 34638441930791)) (lf 2089183) (lf 3375437)) (node (node (lf 10671546503) (lf 8322023468) (lf 10671546503) (lf 10671546503)) (node (lf 140200551768223) (lf 9445831940813982957616) (lf 140200551768223) (lf 140200551768223)) (lf 7449960491) (lf 89620398735384)) (node (node (lf 100616656707719) (lf 1008916274136809536) (lf 100616656707719) (lf 100616656707719)) (lf 100344827885064449117683724) (lf 2039929) (lf 8322023459)) (node (node (lf 61026049810471) (lf 765686706262343688) (lf 61026049810471) (lf 61026049810471)) (lf 1777863) (lf 3195139) (lf 918817891968040984))))) (node (node (node (node (node (lf 90119) (lf 900803493190172696) (lf 90119) (lf 90119)) (node (lf 91276186993368266130636814) (lf 1098953083653816328) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (lf 1630359) (lf 3547567)) (node (node (lf 1171471) (lf 900806795214782494) (lf 1171471) (lf 1171471)) (node (lf 7010591510958326464662) (lf 6125057700878335901710) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 141302345474257) (lf 3359055)) (node (node (lf 1677893641) (lf 1008918473160097836) (lf 1677893641) (lf 1677893641)) (node (lf 4362592313) (lf 9002947964452679057476) (lf 4362592313) (lf 4362592313)) (lf 15772246187) (lf 1008895936929988632)) (node (node (lf 8486285992611741450374) (lf 954875276826345536) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 8707854109071898132676) (lf 113643749955258445950943320) (lf 1008918479804039244))) (node (node (node (lf 2483134469) (lf 918817895189413912) (lf 2483134469) (lf 2483134469)) (node (lf 131403384971407) (lf 6789167505832317108232) (lf 131403384971407) (lf 131403384971407)) (lf 14564368537) (lf 3211559)) (node (node (lf 927837191354310790) (lf 1116979577328959518) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 11511056563710617518104) (lf 6494019616045590200356) (lf 11511056563710617518104) (lf 11511056563710617518104)) (lf 1990887) (lf 3490139)) (node (node (lf 10671579283) (lf 1008901980485582894) (lf 10671579283) (lf 10671579283)) (lf 7822338331541218279556) (lf 17114718383) (lf 107212987924510)) (node (node (lf 128104984289447) (lf 1144037459110920256) (lf 128104984289447) (lf 128104984289447)) (lf 8781650092016033906830) (lf 8523833403) (lf 139651063988348))) (node (node (node (lf 13355835527) (lf 756691601769955358) (lf 13355835527) (lf 13355835527)) (node (lf 4362477609) (lf 8707745983091911983112) (lf 4362477609) (lf 4362477609)) (lf 1810635) (lf 3211569)) (node (node (lf 7748434236364146507923) (lf 918826688061112360) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11585104751532957909034) (lf 6494019617145101828134) (lf 11585104751532957909034) (lf 11585104751532957909034)) (lf 16443547845) (lf 3244399)) (node (node (lf 532505) (lf 1116992771199598646) (lf 532505) (lf 532505)) (lf 99135754527527676485877828) (lf 17248690353) (lf 107214061666350)) (node (node (lf 90068884478223274941366282) (lf 9150593979034708475980) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 14027448521) (lf 115457101795695841518534718) (lf 8264898033328603856920))) (node (node (node (lf 900812294652502150) (lf 819741997895434270) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 1515685) (lf 1062939679260966924) (lf 1515685) (lf 1515685)) (lf 15101305037) (lf 3408193)) (node (node (lf 14295408773) (lf 100059853537324) (lf 14295408773) (lf 14295408773)) (node (lf 69823216705591) (lf 9445561721537805353002) (lf 69823216705591) (lf 69823216705591)) (lf 16712016103) (lf 3506557)) (node (node (lf 1026913085091496068) (lf 136347495432250) (lf 1026913085091496068) (lf 1026913085091496068)) (lf 7181295691) (lf 16712114389) (lf 13087244346)) (node (node (lf 59926403915789) (lf 1144030862041382996) (lf 59926403915789) (lf 59926403915789)) (lf 9003002018649834406084) (lf 70926889590881) (lf 9150368770466037219352)))) (node (node (node (node (lf 1138821) (lf 1008889885857677336) (lf 1138821) (lf 1138821)) (node (lf 97318524510351) (lf 8559928836122088685576) (lf 97318524510351) (lf 97318524510351)) (lf 6510288981) (lf 3178773)) (node (node (lf 5301985295) (lf 918821193724297246) (lf 5301985295) (lf 5301985295)) (node (lf 9076653869361651826838) (lf 8707601871202370748430) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 1153045214564942032) (lf 3375445)) (node (node (lf 84628054252196339615170568) (lf 1008922871206674476) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 565315) (lf 68726792233005) (lf 1144021517937393688)) (node (node (lf 26940786663461) (lf 1144026463994478656) (lf 26940786663461) (lf 26940786663461)) (lf 1062970472097464516) (lf 113643749955258445145505848) (lf 1117005970372755534))) (node (node (node (lf 11074084997) (lf 9150512885654113337368) (lf 11074084997) (lf 11074084997)) (node (lf 131404458745999) (lf 9445498652451324379144) (lf 131404458745999) (lf 131404458745999)) (lf 16711885001) (lf 3162411)) (node (node (lf 122889) (lf 92362869407784) (lf 122889) (lf 122889)) (node (lf 12416639129) (lf 8707628904894762926116) (lf 12416639129) (lf 12416639129)) (lf 1990851) (lf 3440993)) (node (node (lf 86441664369572064459407374) (lf 7822338317239982850094) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (lf 1630279) (lf 17248936173) (lf 10939269164)) (node (node (lf 101716168319113) (lf 7822338331533634011208) (lf 101716168319113) (lf 101716168319113)) (lf 5436465229) (lf 70926889558125) (lf 711652307900809240))) (node (node (node (lf 4899151881) (lf 783713199668428830) (lf 4899151881) (lf 4899151881)) (node (lf 1466419) (lf 9002947931467330224136) (lf 1466419) (lf 1466419)) (lf 1728667) (lf 3277107)) (node (node (lf 1243006692703223812) (lf 92367298756648) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 35738356244535) (lf 8560226090190170095654) (lf 35738356244535) (lf 35738356244535)) (lf 7047274567) (lf 3252619)) (node (node (lf 303139) (lf 7822338321638029361206) (lf 303139) (lf 303139)) (lf 114912455614601) (lf 1153052362329948336) (lf 927848737836482614)) (node (node (lf 1053937981793255562) (lf 9372062994310682837068) (lf 1053937981793255562) (lf 1053937981793255562)) (lf 15101206729) (lf 9445881521099734106334) (lf 83567179038744))) (node (node (node (lf 2885804043) (lf 954849988058759198) (lf 2885804043) (lf 2885804043)) (node (lf 1351829) (lf 855777391849848844) (lf 1351829) (lf 1351829)) (lf 1810637) (lf 3293509)) (node (node (lf 3691241495) (lf 123151745237036) (lf 3691241495) (lf 3691241495)) (node (lf 69823216672815) (lf 9003074050948594499626) (lf 69823216672815) (lf 69823216672815)) (lf 16712016041) (lf 3408255)) (node (node (lf 88858040197222780681601030) (lf 1008922871206674490) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 13758980235) (lf 17114800375) (lf 113262784528448)) (node (node (lf 26941189349415) (lf 1144050653250683000) (lf 26941189349415) (lf 26941189349415)) (lf 974937) (lf 17249067257) (lf 7379517368183718068248)))) (node (node (node (node (lf 1204359) (lf 7822320290746845429784) (lf 1204359) (lf 1204359)) (node (lf 131403519221927) (lf 6789140484234552836104) (lf 131403519221927) (lf 131403519221927)) (lf 6510288969) (lf 3408159)) (node (node (lf 96217938911367) (lf 927828392979054622) (lf 96217938911367) (lf 96217938911367)) (node (lf 66524816023607) (lf 7674728318260832927758) (lf 66524816023607) (lf 66524816023607)) (lf 876647) (lf 3490133)) (node (node (lf 7969822186296669536392) (lf 136347764326444) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 1663171) (lf 69826438094895) (lf 900827138461597726)) (node (node (lf 57727112241161) (lf 113258019799104) (lf 57727112241161) (lf 57727112241161)) (lf 100949364644900102929465414) (lf 9445854497302812360888) (lf 1008922877850550356))) (node (node (node (lf 882795696851320965) (lf 954846692208443416) (lf 882795696851320965) (lf 882795696851320965)) (node (lf 26941189365801) (lf 7674638242969750470664) (lf 26941189365801) (lf 26941189365801)) (lf 1007709) (lf 3375405)) (node (node (lf 106505) (lf 927833887449907240) (lf 106505) (lf 106505)) (node (lf 12416524441) (lf 8707655926492527198244) (lf 12416524441) (lf 12416524441)) (lf 7047258149) (lf 3195235)) (node (node (lf 999903581552459918) (lf 9371954891426951331886) (lf 999903581552459918) (lf 999903581552459918)) (lf 5302181895) (lf 16040927409) (lf 10939760684)) (node (node (lf 8560118009301034123428) (lf 1117002667073142856) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 53331750395977) (lf 14020102025499227553884) (lf 7600770210677578252312))) (node (node (node (lf 110511187370119) (lf 954849988058644510) (lf 110511187370119) (lf 110511187370119)) (node (lf 11289920813158002606098) (lf 765690004797243404) (lf 11289920813158002606098) (lf 11289920813158002606098)) (lf 9224371956932425629850) (lf 3211577)) (node (node (lf 1253525) (lf 8265096200508301541416) (lf 1253525) (lf 1253525)) (node (lf 35738356211759) (lf 8707655929791062081578) (lf 35738356211759) (lf 35738356211759)) (lf 16040911015) (lf 3449251)) (node (node (lf 1368227) (lf 9150593966940080570422) (lf 1368227) (lf 1368227)) (lf 8560262142083443769540) (lf 9224480056519836713138) (lf 4496818234)) (node (node (lf 26941055131661) (lf 1117005965608026190) (lf 26941055131661) (lf 26941055131661)) (lf 1728707) (lf 9408965512754617893054) (lf 1008889885857513496))) (node (node (node (lf 11476787339) (lf 918821190502973470) (lf 11476787339) (lf 11476787339)) (node (lf 1499191) (lf 1153014971685486604) (lf 1499191) (lf 1499191)) (lf 778271) (lf 3457353)) (node (node (lf 12282175639) (lf 116553870213164) (lf 12282175639) (lf 12282175639)) (node (lf 105015642808479) (lf 9445615768031868780592) (lf 105015642808479) (lf 105015642808479)) (lf 7449976939) (lf 3539327)) (node (node (lf 88859811120685952352403462) (lf 918844280247222336) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 59928551710789) (lf 17114783975) (lf 123151745310784)) (node (node (lf 34637904994343) (lf 1044951123838697520) (lf 34637904994343) (lf 34637904994343)) (lf 103367511432038938879508502) (lf 141304291852512) (lf 819738703387082776)))) (node (node (node (node (lf 1597579) (lf 9371846792941266337816) (lf 1597579) (lf 1597579)) (node (lf 105015105904807) (lf 6789149491433807593480) (lf 105015105904807) (lf 105015105904807)) (lf 8120901657) (lf 3195173)) (node (node (lf 783713206178758790) (lf 9371900839435329765406) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 35737953443865) (lf 6789167512429386874900) (lf 35737953443865) (lf 35737953443865)) (lf 1892581) (lf 3424599)) (node (node (lf 3959644171) (lf 1008901980485533742) (lf 3959644171) (lf 3959644171)) (lf 117111747322053) (lf 16040943791) (lf 1008895937332641822)) (node (node (lf 57728185999369) (lf 116556554731584) (lf 57728185999369) (lf 57728185999369)) (lf 114912858267791) (lf 9445854496202495295672) (lf 123158389555296))) (node (node (node (lf 9597689991) (lf 9371954879332323426328) (lf 9597689991) (lf 9597689991)) (node (lf 4362477615) (lf 7674674271766769500168) (lf 4362477615) (lf 4362477615)) (lf 614427) (lf 3522861)) (node (node (lf 401417) (lf 1144006672784916520) (lf 401417) (lf 401417)) (node (lf 1116994424628641944) (lf 8560226089090658467876) (lf 1116994424628641944) (lf 1116994424628641944)) (lf 15638241477) (lf 3178857)) (node (node (lf 4362330137) (lf 1144014369366425654) (lf 4362330137) (lf 4362330137)) (lf 1646665) (lf 17248919729) (lf 918841538044854318)) (node (node (lf 1400875) (lf 8265096220299510841420) (lf 1400875) (lf 1400875)) (lf 114912858317001) (lf 70927023726655) (lf 711652312329994264))) (node (node (node (lf 756688309476966532) (lf 1144001175226777630) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 1515699) (lf 1071934784021839884) (lf 1515699) (lf 1515699)) (lf 6241820749) (lf 3522875)) (node (node (lf 14295441557) (lf 927837185984806956) (lf 14295441557) (lf 14295441557)) (node (lf 69823350956079) (lf 7010591503803715354666) (lf 69823350956079) (lf 69823350956079)) (lf 1908841) (lf 3391869)) (node (node (lf 10773096719422698307588) (lf 112155286831162) (lf 10773096719422698307588) (lf 10773096719422698307588)) (lf 8560262142083443769480) (lf 68727329300565) (lf 116561319460922)) (node (node (lf 59926403964941) (lf 1008922873085821012) (lf 59926403964941) (lf 59926403964941)) (lf 64327135043605) (lf 70927023841345) (lf 6715398552731947221016))) (node (node (node (lf 3020005387) (lf 1116979577060065310) (lf 3020005387) (lf 3020005387)) (node (lf 34638307680295) (lf 1153029265336860684) (lf 34638307680295) (lf 34638307680295)) (lf 1826975) (lf 3391821)) (node (node (lf 12282224791) (lf 139646432968748) (lf 12282224791) (lf 12282224791)) (node (lf 105015575691422) (lf 9445588750832151019576) (lf 105015575691422) (lf 105015575691422)) (lf 16040960235) (lf 107212584779800)) (node (node (lf 127005875314855) (lf 1117002666804314176) (lf 127005875314855) (lf 127005875314855)) (lf 100344827939109294114947084) (lf 70926621122665) (lf 8322048064)) (node (node (lf 34637770743823) (lf 792708304429219848) (lf 34637770743823) (lf 34637770743823)) (lf 2023641) (lf 3252619) (lf 954846689523875864))))) (node (node (node (node (node (lf 548883) (lf 918817891968090136) (lf 548883) (lf 548883)) (node (lf 91277957943850287122169870) (lf 1152996279987568648) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (lf 2023575) (lf 3457291)) (node (node (lf 5301723147) (lf 7822338308443889827870) (lf 5301723147) (lf 5301723147)) (node (lf 9076653869361651925158) (lf 6272631653468280750094) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 9445746397716005191888) (lf 3408207)) (node (node (lf 3825410069) (lf 112158508154924) (lf 3825410069) (lf 3825410069)) (node (lf 70922862583865) (lf 8707908152260916215888) (lf 70922862583865) (lf 70922862583865)) (lf 1941613) (lf 1008913529116033048)) (node (node (lf 8486322021408760414342) (lf 1008918473160097856) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 990906280989769924) (lf 113643749955258445950943288) (lf 112163273277516))) (node (node (node (lf 2483200005) (lf 9371864807339775852568) (lf 2483200005) (lf 2483200005)) (node (lf 105015105872015) (lf 7010528434717234380808) (lf 105015105872015) (lf 105015105872015)) (lf 15101272265) (lf 3227943)) (node (node (lf 1006739465) (lf 9372062969021915398174) (lf 1006739465) (lf 1006739465)) (node (lf 11511308765289750265880) (lf 6789167521225479897124) (lf 11511308765289750265880) (lf 11511308765289750265880)) (lf 1892547) (lf 3318163)) (node (node (lf 10671579275) (lf 1116988373153087534) (lf 10671579275) (lf 10671579275)) (lf 8412634141899923931268) (lf 16040714415) (lf 1144021518340046878)) (node (node (lf 128104447402121) (lf 136347764326464) (lf 128104447402121) (lf 128104447402121)) (lf 1712209) (lf 17114816755) (lf 6198817661073102192664))) (node (node (node (lf 13356032135) (lf 756691603112132638) (lf 13356032135) (lf 13356032135)) (node (lf 11215908654132681343016) (lf 8560226073697495678984) (lf 11215908654132681343016) (lf 11215908654132681343016)) (lf 2056413) (lf 3162419)) (node (node (lf 1220629) (lf 954855485616947240) (lf 1220629) (lf 1220629)) (node (lf 11585104751532957909018) (lf 6789167522324991524902) (lf 11585104751532957909018) (lf 11585104751532957909018)) (lf 16443547813) (lf 3285391)) (node (node (lf 794649) (lf 100063880151094) (lf 794649) (lf 794649)) (lf 99135164195684672269221896) (lf 1153052362330144976) (lf 1144021519413788718)) (node (node (lf 90068884532267569981440010) (lf 1008918475039309900) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (lf 15101206735) (lf 141304358985975) (lf 783709901133545496))) (node (node (node (lf 900812294652502148) (lf 8264961087021922041886) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 1515669) (lf 1153011673150554124) (lf 1515669) (lf 1515669)) (lf 1843421) (lf 3440961)) (node (node (lf 3691192343) (lf 1008906378532012076) (lf 3691192343) (lf 3691192343)) (node (lf 34638576082975) (lf 8560145027595900534826) (lf 34638576082975) (lf 34638576082975)) (lf 16712016101) (lf 3539325)) (node (node (lf 1368103) (lf 8322023482) (lf 1368103) (lf 1368103)) (lf 5302214667) (lf 8523817079) (lf 139651063988282)) (node (node (lf 11068262641749675245580) (lf 1117015861212676192) (lf 11068262641749675245580) (lf 11068262641749675245580)) (lf 8117540287063797563540) (lf 70926889590849) (lf 783709906368053272)))) (node (node (node (node (lf 1335429) (lf 1116976278525181976) (lf 1335429) (lf 1335429)) (node (lf 131403519221931) (lf 8781289765007005958152) (lf 131403519221931) (lf 131403519221931)) (lf 5973385289) (lf 3277077)) (node (node (lf 96217938911371) (lf 9371864810638310735902) (lf 96217938911371) (lf 96217938911371)) (node (lf 1515577) (lf 7674611224670521081870) (lf 1515577) (lf 1515577)) (lf 1153045214564909264) (lf 3391829)) (node (node (lf 828746454143238280) (lf 1117015860944044076) (lf 828746454143238280) (lf 828746454143238280)) (lf 614467) (lf 15906726093) (lf 107212987383838)) (node (node (lf 31338833174565) (lf 954876376337989696) (lf 31338833174565) (lf 31338833174565)) (lf 1062970472298815684) (lf 113643749955257345633878072) (lf 113262784905294))) (node (node (node (lf 13221568645) (lf 9371873814539030609944) (lf 13221568645) (lf 13221568645)) (node (lf 8781505959783715651750) (lf 6789194527430081380360) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 14564270233) (lf 3195179)) (node (node (lf 3288457225) (lf 92363272060968) (lf 3288457225) (lf 3288457225)) (node (lf 16711622839) (lf 9002776810074652622884) (lf 16711622839) (lf 16711622839)) (lf 8929278100447367282850) (lf 3490145)) (node (node (lf 105014031999119) (lf 8265096203806836424750) (lf 105014031999119) (lf 105014031999119)) (lf 5302198343) (lf 16040960209) (lf 13086752812)) (node (node (lf 128104447385737) (lf 9371864833728054919240) (lf 128104447385737) (lf 128104447385737)) (lf 53331750412361) (lf 114852675792889672658419804) (lf 711652308303462424))) (node (node (node (lf 4899282953) (lf 819741997224263710) (lf 4899282953) (lf 4899282953)) (node (lf 63225878470707) (lf 9445669789237164769288) (lf 63225878470707) (lf 63225878470707)) (lf 2056395) (lf 3359031)) (node (node (lf 10182981044251920580612) (lf 1144006672785080360) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 35738356244527) (lf 6789194546121779052586) (lf 35738356244527) (lf 35738356244527)) (lf 7047274535) (lf 3375481)) (node (node (lf 319523) (lf 8265060179407863906358) (lf 319523) (lf 319523)) (lf 128106595147913) (lf 1153052362061512880) (lf 1008906383028650038)) (node (node (lf 128654337392778) (lf 1144026463994871884) (lf 128654337392778) (lf 128654337392778)) (lf 1008921229322191048) (lf 9445881521099733975230) (lf 900803493190008856))) (node (node (node (lf 5033517067) (lf 1008893184392511518) (lf 5033517067) (lf 5033517067)) (node (lf 2007205) (lf 882798990016725004) (lf 2007205) (lf 2007205)) (lf 794719) (lf 3375433)) (node (node (lf 10268893331) (lf 109955995140140) (lf 10268893331) (lf 10268893331)) (node (lf 69823216672799) (lf 7674674293757002055728) (lf 69823216672799) (lf 69823216672799)) (lf 15638012073) (lf 3441023)) (node (node (lf 88859811120685952419553314) (lf 1117015860944044090) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (lf 15772278987) (lf 16712130791) (lf 116561319460928)) (node (node (lf 34637904994347) (lf 950356287525617672) (lf 34637904994347) (lf 34637904994347)) (lf 729111) (lf 141304358969569) (lf 7527091320773662916632)))) (node (node (node (node (lf 1335431) (lf 8265042148516679974936) (lf 1335431) (lf 1335431)) (node (lf 105015240155279) (lf 7674584199774221926408) (lf 105015240155279) (lf 105015240155279)) (lf 8120967257) (lf 3440927)) (node (node (lf 113810124955783) (lf 8265096195010743402526) (lf 113810124955783) (lf 113810124955783)) (node (lf 31339772715033) (lf 8707800029585975410702) (lf 31339772715033) (lf 31339772715033)) (lf 942183) (lf 3539285)) (node (node (lf 972878684850667656) (lf 1144050653250650156) (lf 972878684850667656) (lf 972878684850667656)) (lf 1613893) (lf 13503584176538450182190) (lf 918841536971112478)) (node (node (lf 31339370061861) (lf 1144027563506122816) (lf 31339370061861) (lf 31339370061861)) (lf 100948774286038799349235726) (lf 9445854497302812229816) (lf 1117015863829921888))) (node (node (node (lf 1105927) (lf 9371900836136794882072) (lf 1105927) (lf 1105927)) (node (lf 35737416622125) (lf 8707655911099364409352) (lf 35737416622125) (lf 35737416622125)) (lf 761883) (lf 3391789)) (node (node (lf 5435924489) (lf 1008898681950535720) (lf 5435924489) (lf 5435924489)) (node (lf 16711622825) (lf 9002803831672416895012) (lf 16711622825) (lf 16711622825)) (lf 7315693605) (lf 3228003)) (node (node (lf 999903581552427150) (lf 1116988373421981742) (lf 999903581552427150) (lf 999903581552427150)) (lf 13893181639) (lf 17248936113) (lf 13087244332)) (node (node (lf 8560118005452542083208) (lf 9372062992111659581512) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 5436448841) (lf 14020088513050675347548) (lf 7822131139562495524888))) (node (node (node (lf 92919001325701) (lf 1008893184392396830) (lf 92919001325701) (lf 92919001325701)) (node (lf 11289920815357025861650) (lf 936826793187459084) (lf 11289920815357025861650) (lf 11289920815357025861650)) (lf 6510321749) (lf 3359035)) (node (node (lf 14295441557) (lf 9150593959243499175976) (lf 14295441557) (lf 14295441557)) (node (lf 35738356211743) (lf 9002803834970951778346) (lf 35738356211743) (lf 35738356211743)) (lf 16577781927) (lf 3187075)) (node (node (lf 1400995) (lf 1008906380411404342) (lf 1400995) (lf 1400995)) (lf 7969930299079227113608) (lf 2007157) (lf 13086752826)) (node (node (lf 59926672416811) (lf 9372062995410194464846) (lf 59926672416811) (lf 59926672416811)) (lf 1990867) (lf 2105473) (lf 1116976278525018136))) (node (node (node (lf 13624270987) (lf 927828389891932190) (lf 13624270987) (lf 13624270987)) (node (lf 34638441930803) (lf 936845484885409804) (lf 34638441930803) (lf 34638441930803)) (lf 1843423) (lf 3490121)) (node (node (lf 10671546515) (lf 123151745286188) (lf 10671546515) (lf 10671546515)) (node (lf 140200551833775) (lf 9003074054247129382960) (lf 140200551833775) (lf 140200551833775)) (lf 7315742795) (lf 878288798956634136)) (node (node (lf 100617059377319) (lf 927851479636181056) (lf 100617059377319) (lf 100617059377319)) (lf 100344827939109294114947140) (lf 17114783927) (lf 123158389325888)) (node (node (lf 34637770743847) (lf 1153037514895786032) (lf 34637770743847) (lf 34637770743847)) (lf 1777875) (lf 3162371) (lf 83567179153432)))) (node (node (node (node (lf 1597587) (lf 7822338305145354944536) (lf 1597587) (lf 1597587)) (node (lf 96218744414351) (lf 7010510420318724866056) (lf 96218744414351) (lf 96218744414351)) (lf 15101272277) (lf 3227941)) (node (node (lf 927828394254614662) (lf 9150593953745941037086) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 66524816023593) (lf 7010528441314304147476) (lf 66524816023593) (lf 66524816023593)) (lf 1925349) (lf 3359067)) (node (node (lf 1302683) (lf 918829986595995694) (lf 1302683) (lf 1302683)) (lf 117111478853765) (lf 17114718439) (lf 1008913529518686238)) (node (node (lf 97318121824421) (lf 1144030862041055296) (lf 97318121824421) (lf 97318121824421)) (lf 8781650092566125297862) (lf 2056315) (lf 1144037463741677664))) (node (node (node (lf 11208302727) (lf 1116976278794076184) (lf 11208302727) (lf 11208302727)) (node (lf 35737416605737) (lf 7674701293364533772296) (lf 35737416605737) (lf 35737416605737)) (lf 1007643) (lf 3359023)) (node (node (lf 663561) (lf 8264925063722461151272) (lf 663561) (lf 663561)) (node (lf 34638576115755) (lf 8707800041680603316260) (lf 34638576115755) (lf 34638576115755)) (lf 15638241445) (lf 3211625)) (node (node (lf 532511) (lf 918834384642506806) (lf 532511) (lf 532511)) (lf 57729796874309) (lf 15906513073) (lf 954870335063883822)) (node (node (lf 32438747504683) (lf 9150539935839179931724) (lf 32438747504683) (lf 32438747504683)) (lf 123709085573325) (lf 115457138711704186634747998) (lf 9371657641756916432920))) (node (node (node (lf 900803497552822404) (lf 783713200876404766) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 1466533) (lf 765702099425329164) (lf 1466533) (lf 1466533)) (lf 8389369941) (lf 3162431)) (node (node (lf 1220741) (lf 1008901980485435436) (lf 1220741) (lf 1220741)) (node (lf 69823350956063) (lf 7231952432688632627242) (lf 69823350956063) (lf 69823350956063)) (lf 66527500509225) (lf 3416479)) (node (node (lf 10773348923201055662114) (lf 113254932676666) (lf 10773348923201055662114) (lf 10773348923201055662114)) (lf 8560262142083443753096) (lf 13724918087124272316500) (lf 123156241842234)) (node (node (lf 26941055082509) (lf 9371954912317672259668) (lf 26941055082509) (lf 26941055082509)) (lf 102762974726248130400632900) (lf 70927023808609) (lf 783709902341521432))) (node (node (node (lf 5167489035) (lf 86869740617758) (lf 5167489035) (lf 5167489035)) (node (lf 93696104730989123407855638) (lf 1044949469739221004) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 1843297) (lf 3457357)) (node (node (lf 12282159239) (lf 918844280247222316) (lf 12282159239) (lf 12282159239)) (node (lf 139650796011694) (lf 8707746012778725933118) (lf 139650796011694) (lf 139650796011694)) (lf 15906726059) (lf 900827138058944536)) (node (node (lf 127005875364007) (lf 109959484866624) (lf 127005875364007) (lf 127005875364007)) (lf 100344827939107644646129676) (lf 70926621122617) (lf 13087244352)) (node (node (lf 61026049810447) (lf 828737101985054728) (lf 61026049810447) (lf 61026049810447)) (lf 1777815) (lf 3260675) (lf 1008889885857628184))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 927825091357048856) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 97318524510375) (lf 6493893499862860808200) (lf 97318524510375) (lf 97318524510375)) (lf 9076798002143725928598) (lf 3408145)) (node (node (lf 3154370575) (lf 8265060166213724373022) (lf 3154370575) (lf 3154370575)) (node (lf 9076653869361651925142) (lf 7674584203072756809742) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 1013431976714764496) (lf 3440975)) (node (node (lf 31337759285257) (lf 1008919572671741996) (lf 31337759285257) (lf 31337759285257)) (lf 8657575993) (lf 68726792478765) (lf 1116982327987077144)) (node (node (lf 8486322024707295297670) (lf 1117004865827602496) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 1062963875027697860) (lf 113643749955258445950812216) (lf 954876383787122766))) (node (node (node (lf 4630683653) (lf 7822347312344609701912) (lf 4630683653) (lf 4630683653)) (node (lf 131404458746023) (lf 7674611221371986198536) (lf 131404458746023) (lf 131404458746023)) (lf 16711950553) (lf 3260711)) (node (node (lf 122893) (lf 783718697226567720) (lf 122893) (lf 122893)) (node (lf 11511308769138242289688) (lf 7010528450110397169700) (lf 11511308769138242289688) (lf 11511308769138242289688)) (lf 1990891) (lf 3375457)) (node (node (lf 14765211796) (lf 95665833639982) (lf 14765211796) (lf 14765211796)) (lf 8412670170696942895236) (lf 140203773255855) (lf 107213658521640)) (node (node (lf 97318121808009) (lf 1144050653250650176) (lf 97318121808009) (lf 97318121808009)) (lf 44535523156041) (lf 17114816747) (lf 711652306961285144))) (node (node (node (lf 1122313) (lf 7379454321087469649950) (lf 1122313) (lf 1122313)) (node (lf 11879702697) (lf 8707800026287440527368) (lf 11879702697) (lf 11879702697)) (lf 1810587) (lf 3195187)) (node (node (lf 46730922074131) (lf 1008898681950699560) (lf 46730922074131) (lf 46730922074131)) (node (lf 11585104751532957843482) (lf 7010528451209908797478) (lf 11585104751532957843482) (lf 11585104751532957843482)) (lf 15369543845) (lf 3482023)) (node (node (lf 6510092313) (lf 1144014369366474806) (lf 6510092313) (lf 6510092313)) (lf 99135754527527676485877768) (lf 1153052362330144944) (lf 107214597996598)) (node (node (lf 95668988559498) (lf 9371954907919625748556) (lf 95668988559498) (lf 95668988559498)) (lf 14027432137) (lf 140204578824383) (lf 819738698689380376))) (node (node (node (lf 1138699) (lf 9371765731446508404766) (lf 1138699) (lf 1138699)) (node (lf 2007225) (lf 936839987327189004) (lf 2007225) (lf 2007225)) (lf 14832804045) (lf 3522881)) (node (node (lf 2080563219) (lf 1116992771199516716) (lf 2080563219) (lf 2080563219)) (node (lf 69823216705583) (lf 8707718980185845383210) (lf 69823216705583) (lf 69823216705583)) (lf 136904835899561) (lf 3359103)) (node (node (lf 30239724216359) (lf 139646432968762) (lf 30239724216359) (lf 30239724216359)) (lf 99740291179273090748661770) (lf 8121147447) (lf 109964249595968)) (node (node (lf 11068532859376786292748) (lf 9372063005305799114848) (lf 11068532859376786292748) (lf 11068532859376786292748)) (lf 9003002018649834406036) (lf 70926889394241) (lf 819738698957897752)))) (node (node (node (node (lf 1597573) (lf 83571205734424) (lf 1597573) (lf 1597573)) (node (lf 105015240155303) (lf 6272559592575707807752) (lf 105015240155303) (lf 105015240155303)) (lf 8120901717) (lf 3522841)) (node (node (lf 113810124955787) (lf 7822347315643144585246) (lf 113810124955787) (lf 113810124955787)) (node (lf 35737953558569) (lf 9002776797980024717326) (lf 35737953558569) (lf 35737953558569)) (lf 843877) (lf 3424597)) (node (node (lf 972861642219094152) (lf 123153624596524) (lf 972861642219094152) (lf 972861642219094152)) (lf 1614019) (lf 15906676941) (lf 89620801388574)) (node (node (lf 22542605918217) (lf 1008919572671742016) (lf 22542605918217) (lf 22542605918217)) (lf 61028331806791) (lf 136905641238745) (lf 1144027568137027662))) (node (node (node (lf 13221666949) (lf 8265096191712208519192) (lf 13221666949) (lf 13221666949)) (node (lf 8781505959783715618958) (lf 7010555456314998652936) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 16711884953) (lf 3244331)) (node (node (lf 5435940873) (lf 900812289283031080) (lf 5435940873) (lf 5435940873)) (node (lf 101717107875993) (lf 9445498667844487168036) (lf 101717107875993) (lf 101717107875993)) (lf 1876069) (lf 3514795)) (node (node (lf 999886538786652302) (lf 9150593962542034059310) (lf 999886538786652302) (lf 999886538786652302)) (lf 6912811079) (lf 16040960177) (lf 123156241842220)) (node (node (lf 128104984289417) (lf 1008916276016054344) (lf 128104984289417) (lf 128104984289417)) (lf 5436465225) (lf 14020102025499227619436) (lf 7379409281792660979736))) (node (node (node (lf 40134926082057) (lf 86865311268894) (lf 40134926082057) (lf 40134926082057)) (node (lf 11289668611578869858322) (lf 738668406630367244) (lf 11289668611578869858322) (lf 11289668611578869858322)) (lf 1663131) (lf 3424567)) (node (node (lf 1220755) (lf 7822338313941447966760) (lf 1220755) (lf 1220755)) (node (lf 35738356244511) (lf 7010555475006696325162) (lf 35738356244511) (lf 35738356244511)) (lf 7449927719) (lf 3408249)) (node (node (lf 352291) (lf 9371864823832450269238) (lf 352291) (lf 352291)) (lf 114912455598217) (lf 1153051262549885104) (lf 1008913531129298998)) (node (node (lf 1053937981793255562) (lf 9150593980134220103758) (lf 1053937981793255562) (lf 1053937981793255562)) (lf 696403) (lf 9445881521099197104318) (lf 918817891967926296))) (node (node (node (lf 80396297311661228071944203) (lf 1144001175226892318) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 2007189) (lf 936842186350477324) (lf 2007189) (lf 2007189)) (lf 778319) (lf 3408201)) (node (node (lf 10671562903) (lf 112155286831148) (lf 10671562903) (lf 10671562903)) (node (lf 69823216607263) (lf 8707718983484380266544) (lf 69823216607263) (lf 69823216607263)) (lf 9150634525732254580904) (lf 3473791)) (node (node (lf 88859811084653856798556166) (lf 123153624596538) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 13893197963) (lf 16712130743) (lf 123151745286179)) (node (node (lf 26941189349391) (lf 950356289404665892) (lf 26941189349391) (lf 26941189349391)) (lf 680007) (lf 17249067233) (lf 7822239225953552613400)))) (node (node (node (node (lf 1597575) (lf 9150485864056349065240) (lf 1597575) (lf 1597575)) (node (lf 131404458762415) (lf 6272640657369000624136) (lf 131404458762415) (lf 131404458762415)) (lf 8120901705) (lf 3473695)) (node (node (lf 113811198697607) (lf 9150539910550412492830) (lf 113811198697607) (lf 113811198697607)) (node (lf 66524279136297) (lf 8781587005880947834894) (lf 66524279136297) (lf 66524279136297)) (lf 876611) (lf 3359063)) (node (node (lf 972878684850651272) (lf 139646433460268) (lf 972878684850651272) (lf 972878684850651272)) (lf 46734412161093) (lf 17114718443) (lf 927848736225869854)) (node (node (lf 57728185999397) (lf 1008922871206674496) (lf 57728185999397) (lf 57728185999397)) (lf 100949364644900102929465358) (lf 9187586568371679461560) (lf 1117015865977405536))) (node (node (node (lf 2617319431) (lf 9150593950447406153752) (lf 2617319431) (lf 2617319431)) (node (lf 3288719405) (lf 9002803816279254106120) (lf 3288719405) (lf 3288719405)) (lf 680011) (lf 3457325)) (node (node (lf 401421) (lf 1116985074618040360) (lf 401421) (lf 401421)) (node (lf 16711622809) (lf 9445525689442251440164) (lf 16711622809) (lf 16711622809)) (lf 7852564549) (lf 3309923)) (node (node (lf 8191210140077751713934) (lf 100059853570102) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 15503843527) (lf 15906709681) (lf 107214061174830)) (node (node (lf 8560118009301034123400) (lf 1144024264971616328) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 6510223437) (lf 14020102025498824900700) (lf 8264852997332330070040))) (node (node (node (lf 110511187370117) (lf 1116979577059901470) (lf 110511187370117) (lf 110511187370117)) (node (lf 12282388627) (lf 1044913185854963724) (lf 12282388627) (lf 12282388627)) (lf 6510321741) (lf 3391803)) (node (node (lf 10268876933) (lf 1008898683830009896) (lf 10268876933) (lf 10268876933)) (node (lf 69823350956087) (lf 9445525692740786323498) (lf 69823350956087) (lf 69823350956087)) (lf 15503777959) (lf 3219847)) (node (node (lf 1466531) (lf 9371954895824997842998) (lf 1466531) (lf 1466531)) (lf 8560226109437932765320) (lf 68727329415253) (lf 109964249595962)) (node (node (lf 24741897609229) (lf 1144027563506499662) (lf 24741897609229) (lf 24741897609229)) (lf 1728659) (lf 70927023841401) (lf 83571205570584))) (node (node (node (lf 11476885643) (lf 954849988058808350) (lf 11476885643) (lf 11476885643)) (node (lf 31339772796967) (lf 1062946276330831884) (lf 31339772796967) (lf 31339772796967)) (lf 1827023) (lf 3244363)) (node (node (lf 12282159251) (lf 136347495432236) (lf 12282159251) (lf 12282159251)) (node (lf 140200551833759) (lf 9445795912016963928112) (lf 140200551833759) (lf 140200551833759)) (lf 7315742763) (lf 107212584730648)) (node (node (lf 127005338443943) (lf 954873077803057216) (lf 127005338443943) (lf 127005338443943)) (lf 100344237589254090412032012) (lf 9372063017957968363702) (lf 136352529055808)) (node (node (lf 25841409253391) (lf 738665108095467528) (lf 25841409253391) (lf 25841409253391)) (lf 1827033) (lf 3187075) (lf 900803493190123544)))) (node (node (node (node (lf 7158066364012550996100) (lf 8265060162915189489688) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 105015105904783) (lf 7674593206973476683784) (lf 105015105904783) (lf 105015105904783)) (lf 14564368585) (lf 3326245)) (node (node (lf 927837190347636870) (lf 1008893186271871006) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 66524816023577) (lf 9445525680646158417940) (lf 66524816023577) (lf 66524816023577)) (lf 1876163) (lf 3391835)) (node (node (lf 1269907) (lf 927837185984954414) (lf 1269907) (lf 1269907)) (lf 117111747289221) (lf 16040911023) (lf 1116999920575774750)) (node (node (lf 92919941079177) (lf 1117015860944044096) (lf 92919941079177) (lf 92919941079177)) (lf 8781650092566125297806) (lf 8523849851) (lf 136352529088632))) (node (node (node (lf 13355786375) (lf 9372062965723380514840) (lf 13355786375) (lf 13355786375)) (node (lf 3288703017) (lf 7674728314962298044424) (lf 3288703017) (lf 3288703017)) (lf 104576584825608356753915930) (lf 3408175)) (node (node (lf 10035389090457404407816) (lf 8264961092519480180776) (lf 10035389090457404407816) (lf 10035389090457404407816)) (node (lf 32439015923739) (lf 9003074047650059616292) (lf 32439015923739) (lf 32439015923739)) (lf 16443613413) (lf 3342697)) (node (node (lf 794655) (lf 954863182198341686) (lf 794655) (lf 794655)) (lf 57729259970569) (lf 17248886993) (lf 1008913530592428078)) (node (node (lf 32438613270539) (lf 954875279510765644) (lf 32438613270539) (lf 32438613270539)) (lf 14027448525) (lf 115457138711704186634616894) (lf 756688303235072024))) (node (node (node (lf 900812293645844612) (lf 8264925058224903012382) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 1466517) (lf 792723697592205324) (lf 1466517) (lf 1466517)) (lf 8389369933) (lf 3350935)) (node (node (lf 14295408773) (lf 1116988373152940076) (lf 14295408773) (lf 14295408773)) (node (lf 34638576148527) (lf 8560118005998136262698) (lf 34638576148527) (lf 34638576148527)) (lf 13282196222757368004648) (lf 3441021)) (node (node (lf 10773348921001831055364) (lf 116553870213178) (lf 10773348921001831055364) (lf 10773348921001831055364)) (lf 1663051) (lf 16712114419) (lf 123158389325882)) (node (node (lf 59926672416805) (lf 1117009264142909524) (lf 59926672416805) (lf 59926672416805)) (lf 102762089264516544363790356) (lf 70927023808577) (lf 7822203197156533583896))) (node (node (node (lf 5167489029) (lf 1144001175226941470) (lf 5167489029) (lf 5167489029)) (node (lf 93696104730989123407757334) (lf 1062963868517138444) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 8657838161) (lf 3490125)) (node (node (lf 1253401) (lf 1008916274136809516) (lf 1253401) (lf 1253401)) (node (lf 139650796011678) (lf 8560226106682844512324) (lf 139650796011678) (lf 139650796011678)) (lf 16040943787) (lf 918841536568459288)) (node (node (lf 6715398561535624495238) (lf 1144024264971190336) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 100344827939109294114897932) (lf 66528306077753) (lf 139651063988288)) (node (node (lf 34637770711055) (lf 936823494652559368) (lf 34637770711055) (lf 34637770711055)) (lf 1728711) (lf 3293443) (lf 83571205685272))))))
set_option maxRecDepth 524288 in
private def p17502 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1a60f68069144e087450489ff004602a4519406983da07a40118a33006a28540e881a30c321b54315806904520fd2034ca33006a28540e8814b149213e403441ed804628cc0fb8a2703da096c51d8301006a28540e8819503e107de0118a3307ea055c03981c6830f13440c341f183e2068e12d8a3b006a28540118a33032a056a0c0c491092613dc523825b147600d450a8023146606542958529149a29142c084de8047097c01a8a1513fe052c5088181149a14ec52381e30a06186c36b86bd0046150452282a506050606011825b147609840fd8a4b0c3615f436b865314762c1c18382a6822f085c25b81168033055c00c4117806a28540a581e9042a070c0358a088047008c12d8a3b006a28540c68197143e06045224023947a07dc08b81890346096c51d8a4504c2292c2bf8035142a12cc011861b0dae1af41818a4d0b260c1447b4303806a2854259853509be132452441a383ee00d450a8a3d022e096c0da81570c16291c0d18a2703eb075c4ff41a389fa131a011c035142a052c011815e822f062412d8a3b02ae068c50f827903ea055c08b860f006a28540a5816d02d6133c01c8a49141208644ff81d703c6289c5958a46822f055c01a8a15029607ec30c86d50c4218ac0b6816b0926133c0018039038629245048a27041a045a0fbca3d0606096c51d8035142a065c52281f70a6e291a181c48f147a096c51d830304be2c1c3e0460f8c421b5430c81fb806a28540a5826104be292c50884b9004a057a0c3c041030d07de01a8a15096a096c51d8157029606240c68a1f09a207dc504860b0c1e289c27b806b03f6070c31786cb0c3a190e01181608c1f081c0e380110305182e01a8a1503c627fa247c25b04be0432152c25b147615fc1308a4a8303055c14084d10346083c0c0414f89f2053a034c069038507f65248a0903f313e40fe806b038507de10884d103460f620adc035142a052c0ad415d807207dc0a5860b02de123c249815d054a07e2305c14b0c42188c36a86d70c3218b40ae849103f1056e2fd815a8c0714cc52241f980d607dc0e1414f83f2133c0a7460188c20f9a2cdc5411489129e01a8a15040e082450f8a3d031a126a251c49302e50a96152861889431a94335425983fe1862127c5bb0a29091631786cb0c3a0572009c1570942129c0c3801304b107c630d824f048907be0ab81e903de00660088019030e128c12c41ef83d2055c0f881870026010412c8a09094e07bc2cd41f183d2128426981cf149207c451345fb806a2854011c02313fd17de01a8a150beb07744ff459b839e289a2c9c59307f6166a0a7c14f0c4218ac0b7855d8006070a151c13905451316524822b141112de27c8a48895f07a424d8039147a12bc0b744b1829a07a40b6816f04f600e451e821f141112be26782211491126e0f4814d04f205b40b584cf007229241118a0887ef1b5432240b78c06183a01ac9ff006a02dc5194329861e0ca21ecc0410305093e36b8642839705fc0c08011039507fe36a8620838317ec31241a98932180435c40cd89ee070201ac26b1422098c51d81510352067450b8a3f0c16033451e820f006a058c004818302fe13441398281148a28e425880c104da292c1ed857f0aa20fdc12940cd8352182c32880cc806b09ac50884c5149606a40ce8a17097a0d5c1ec8263147629142bf84af093617dc513860b147e009c18581510302060c01a8041141201ac0ff84b7147a0a0451c80c10aa2001c2ae824f0be907fe139826b1422131452581a9033a285c25e835707b2098c51d8a450afe12bc30580cd147a0a040ff45f7833a05442fb460b833a05440a7860a839712840e54651833a054425b860b944e17de10384c7038e12740058162896f0af425b44c7840e07220ffca390aa207fc1fbc55d0c8a093e36a86c8819b098c51d80cd04ea12da066c26b0352067450b8a3f04da098c12e80cc840314dc52240cd9422292c1ed8027147203040ff86450bee182c06641a9835209b452541ff8182093a0fac1f5144e07a410081ff07ed00c61878031098e0c921ecc3d907b628fc1878031098e0c9a0d4c1a9143d033658380cc835306a425bc25d14710a9636a862a835305341358a1104c628ec060855104ee094c32285f70d9206a450b8a3f096e0f6c2ae857f0afa29142a08a4c8353098c51d8277029a15441358a110182094c32285f70ca206240d48a450afe2c1c152438d8c461b5c3234387871a110c1c34a1d883e286623483e6942f054401884c702c501a603489fe8a0712d4012816080f3140c03c81cc8c2317ec35a849887ef2824524811780e6045a1fac9ff015228220f9c461083a121a051c6e90c2102860508011014507ae0f58a17144207cc51241eb83d628740f68a1883d707d40f58a2e82430fdc1fa8121165b01e42294b2b80e613f40e74b298da21b4c33246738d8e19ca593ca1f146607ac5134b2588ea2c8e2138b218be2122258fc265024d2c7608e812e963711dc586435d824a007a0b8c4cd02e10d5e1ae83f906ad2c662168112962f047c090801e962b1b743464b138dba1aa2588c36106ed0dbe1b783a2961f05440a981b4961b0cd41d0411789fe073a086c11707fa04321acc05906b12c2e20d82990b0d22765858149027a2272585c87b027e267a584c11d02612c1e50881051475) (ReplayFast.packedGroup 6 0x87445b88ad0bca22e2122c4290453050c3df421d83e222d42f8821c83eb0f440fa4227811a007a111c42f0b2a1014110c0d3022108760f888b5030311d4213818084370fc41a3421988c60f24242421787a21802109c6d30c9d083e217847508ca2c82054c0a90dcd0836290839c8413169c2d284ac84030f542d2855283fb0f4423383e683f70f441f341f986360f8a0fbc6af0d5907d606a83e680cb11e417c85230ba1018e031800900c9033627280cc83e7157c2b084ac83e3052445641ef8b4216c20f6c5170a3a12b20e7c42f0221071607d8130818310bc06041c3885613a42cc41c18dd21b9a0d8c4710ad20b5c2df41a388e215a417685be832b15a416b8068831b0adc088418788ea1194591418188ca12220b9c33506b505c636e86da82db1a3c2d886d30dbd05ae34681618dba19ba0afc6d30d1d01a6238859f0bb601a42df815d8db6056e36e86ea829703bc088411796261b6a066c56b08f2138c25685a70a2e172a060c0f3022102a6374866080d703cc2ba828680d3176c033c59f0b6100d623a81f2804710842ca4019824a04c2009c46706360f92002c4d709aa101a001c5750b99000601a8a15000228cc2fa8003000228cc00c8a3d03d2004c51c8035142a001451d8275032a0c040ad86190c361b5436b865d0ca60a8c17840058006004c51c8035142a052c1338a4b097215441328a11004a03040b0825507ee1862001c019147a004c51c82bd144e000c10e800107ea28ca001c019147a004c51c82bd144e000451981e9006a28540a58a1f04f6062c0018a0904462924267816d0c421b5430c89ff006a28540c581dd02b5000e0008a33006a285450f818b002628e400c8a3d04f607a40a5803902d6188436a86190bee056a000c019147a07a40098a39006a28540a58023149612e42a88003057a289c1058207041a282450f8a49007209ec26781730c42188c36a86d70c32191c12980010182057c508818d04ca28ea001c0131472008c5258551006a285425c81e90296019c5138003143e084c10880691492282403581c50c5e1b2c30e86490d6a0954000800502c212640ec84c90151000e0338a27002628e40118a4b0aa200d450a8019147a07a40a5827b04a2192c36286270c6203345048219149213e42678002819b01ac01c84a30389019e0098a390046292c2a88035142a006451e81e90296082c103820d1412287c524827b0072133c128838d02e5008e01a8a1500ce008c25a84b30153080452340678926019c52480cd0a5e291a033c0131472006451e8069143e09ec249849709e207a401a8a15029613e45138155041617ec504803902e6188c36b85f9039a019c00380c104de2842034c207042612dc5134023803228f40f48013147200d450a814b004601a413d8275143e28ec10382130422289c5248a09057a13240358a45038a18bc29b86cb148e18740ec80a880d301a45248213143e13343014069892a006451e81e9002628e401a8a150296133c50f82070422289c50482bd00d6071431786cb0c920942011c069148e03340118a48819b006451e81e9002628e401a8a15029608341098219144e287c50480cd04f600e431781c102e5008e0348a47003228f40f48013147200d450a80230dae186c31680cd144e081c50f8267147627fc0f18035142a06340ad40cd82960af40ec80cc8047006451e81e90d82008c1278a4c8047166c3118069148e008c00c8a3d03d2004c51c8035142a052c2538197144e0af40ec8245019901a600c8a3d03d2004c51c8035142a052c2fd8537148a045c51382bd00d2287c1088a0900d6071431786cb0c3a05740cb802282bb00d450a814f8296057a034c019147a004c51c8537148a17ec0f48035142a052c13d819100d205b208bc019147a07a40098a39006a28540a5820b040e08345048a1f149200e413d81910a7605c452686250b761b2c361851480d309640af400382e6000c0e24019806a285400c8a2703ea01a200cc019006a2854104821b1466062c50f4069803200d450a814b00d21b2c31781171466062c50f8227044a07f2054c035142a052c0a7406980d21874054414f84d2140c50840a9806a28540a5864280d3006401a8a150972292c0348a33032a008a034c019006a28541078a1f031a008e1338a3a803300d450a814b0032287c107821b044e08945198a27149228240e881f90c5e1b2c30e815a8033008c00c8a27006a28540ad815d0c32282436a822b029e2922011c019144e00d40fa8a148033004c51c8035142a08241108a331492133c25886210daa18642fa815a802700d450a814b04b628ec0118a33032a02a40d186190daa18840098a1f003201a451e8181144e087c2578a08830301a451e80190026287c05481a30c321b5412d8a3b006a28540118a33032a053c0ae84c480d300640f48013143e02a40d186190daa18ac310825b147600d450a8023146606540a58279093605b40b58a270926157200cc25b147600d450a80231466065400981b1015207dc59388a6802702a40d1861b0dae1af430c86d50c56008c519825b02ae00d450a814b00d228f414081ef03da004c00c8187039e2824513806b03f2070c0c08a4883db01a451e80a90346186436a862b006a28540a5821b044e08940fe8a26830f01040c381b902fd02a601185f71465)) (q (ReplayFast.packedGroup 6 0x15ac2cc44d58ad61352346c56b0b9519a6428868308d6162a0c6c5690ca5015e077836e80a7190406988f90c8223d4346805903e210b447984550816014c47783b700ae23dc2f1855908da1aac31284f70442238a02bc641085a04fc42880ef0319014e395872d0c82015c02986688d1f03bc08a468d8c82034c320842d021e03bc09f88508cff034c33f468980a608a2341c0d30c8119fe15b810c8cfb00f40d9467b88020e8a33ac2f7026100a602e8029024d19063e588f9028a04e447a885108ca047432083a5006a122c24388f30baa17c42f783fd0812117447b88fb0262156433a46418f96051447a84650c82102420c8487079623b2320c7cb0272214408e814511ea119447c85fb11da1904479867781c2049a320c7cb0096051447a8b2511ee04e4428845d0ab2190424584870baa17bc1fe88fb026219d62cf8565059216fc37586ed162a18941f081050b0d19c607083e48c830f241e288ef11e20c5c196864107b91466202813086db10e42de434986da14641ce42578b3e15942de416b869205ac1ee40f781ee095a337c32d0729183e26f860f0d7919ae01683228cd311ac1144667862e0f7c1ba862b8c561a4232fc39904a6170231ec63d06dd197630586f08cb71194114465781ea007a32ac5650ca7167c2df465187fa0dba2e1c3f30dda170a12bc2570185193e26183248c9b0da41ce464b884e192623284868c8f0384322c11d0c8711a4093464182d60d1231ec083072918ee2d185be8c6f05d414543438b060fc41a1463586c20e4a141c1750505140e19a835289f300a401683e489ab17ac27c4481885e140a175c45909a908362b482ea819b17ac06641cb878608320b7c155039505360a6816e86330c2c18c439588de0e521f0c3cf07c10f761e783dc88db11b424045bf88e216fa095c4730255170623885c08b7b11c42de45c388e2170a1ccc46f07310e4e2378392872f11bc1cb46318cd218ea317c6690cb5182e357860a8c5b1abc33a460f8dae183a037c6c700dd18ae363867c8c4f1b1c31b43f38da60fca312c6d30da1181636e86048c471b7433d46218dba18d2304c6e90c11187637486548c371ba431e46198cbe1afa306c6c50c19126635b84988c1f1acc24c443f8d4210fa305c6a3087d182634e843e8c0b1a7c21f43f38d360fca2fec69907e50d9e33b836680df181403740078bfa001a0fcc41f08ce07e2301c11d01de04c224bc56716150f661e18496803311ec00c40c1856203021ebc15307b10dbe23d8b1c864f11dc1b74321861e0c820b1c30f064d030e1eb80c282a305440b1418582a606120e3c155038d122e23a848a890f11d4243418382a6060a0bfc15302fd0fa61e883e887cb0f441f24323861e0c8a192c30f0649123623a848c86730c4419c41c982aa07220e6c15503990e7e23b839e873b11dc1ce43a188ee0e821d1c4770745174e23c85d28b9711e42e545cf88f2173a09ac47b026904be23d812e826311ec09845cd88f217322e8c4790ba101e60aa80788c03119412c45ff8baa06022fdc46508ea10941e584868bf310ac27485968bef031409345f5823a03ec179813788f604da210c47b16110f9e210846907a203841f345bb818a158a2cdc11d163d158e235812687cf158c1f3458b823a049a099c47b0265160623c8580838b0bdc0e2458181f60bdc58445518aa216c22bfc405022115762ea859f0b6213a42aa85968aa70a9c30945518b4223a229bc6e30a5f1abc33f451589221b8a10cc475043105861968b11068a058433d45038ad60adc27cc5950b32157c06644d5882a178c26a44f7852e159c2c344f1850a16c226bc463077a0e0a26ac3050b61133e367858286070aac18144c796520c22054c0a9061113163698670845b144411644978a4a125a25cc3a7120512de37484710dce16fa258c5a308e20b8c2b485be82b7056c32b44af856e164a253c2970ace162a001c47b05ee000a251c4850cd9125e23d849689370da41c4449781322c321efc3cf07bd122623a8488892b15ac2ca4493800e1a942ff420d866a0832248c6af0d25123e33486088087010c04f44858dd21a0a1fac049009a1f32175c2eb07e908062c8820101990fb61f683eb04fd07e61e881f880270f44009444189ba105c026832d075e0d1a1fbc3fd080a16521fac16704fd0f8e1e18b1a87ab1bbc1c6c6c70c8101ae155806a860b161c142c2850db5087610e858684d30f4423480e104d10a1636e86ce85070a0c20282848437086c2c1430381aa03cc180c4230221093e1e7855907c10916214822181e60aac11041c5888e11040e241f1915a07c41274229962e049a10ecb150d9d07c6456822903e222d423d824501f6047409882c905ee22ec238821d116e159445685df1156168c2df86e70dd2198417988a7085208ec184828d04410bc62b28068857b0f4450e42a78dba195a152c3cf062e0f720d1c59f03450a8e374864c85030704366427b8dd21a5c1f942798ae215cc256427587a22862134c42307cd096623a83cb084a121212ac6690ccd09164568245049f04f44214245849e22a4456847b03e222d4232824502861efc21480ef090e2c7404188b9074a17bc1e283c9079622ec45988b1115e11c42cf832d06c206c41ca82538dde09463638688848b07c445a846508f622b41228488849f) (ReplayFast.packedGroup 6 0x7a51ec46907d1047e08f81b882db04140b64a3b85920d42317c67d037a18ba51cc2e7096d19f62d086e6823f19f402e40f7823e03da317c62f058d28be1748436943f142c040837a9277020c1d148e9885a08821b9c171162a117c207855907ba16141b985ac806300c41f4486f837a0b1a16ac2d5059e24ea430c86111d221ba32dc0090016026a0b9c425078205ca0aac1550cb52876401813910e128662b38565128d285606980589423022443b49ff86220f4c20349378e5a108c32788fa8c8b191449b81df03a22baa49bcaf503b22b52076c0ed018515fe1fd857e82af1114228812682a7055c0a9828891d30b3c474472381a61cb4234842311f6130c19284f90d5f099c086458d827a052444a4585879e116c30243eb8b0a0fac2c6463782321aba193c2f50aea03cc15786368123024419347218e421c8c00f405980b21a6a47dc0d504e923e606982b3022123de168856508b6156403448f5827a1eea479c3f9090d23c607d82f308411e9e09e87a691df090418448ed88b61b5a474c2cb05a2219a471c13d02921eda240c5eb0901214616b885091b7177c46d48bb88f222ea281c4550a0506c62cf81b08dd3106c374467581f619d20e5c47903950b0e20e82c291b7168c16885738aca16fa2b8c5730ae208240f685ce843b156410e83dc87270eb41968392860b159418280668f3f1e7c2f385e30eed1e7e3be85e90f3d22ee1e98311085e15ac20348b98da21b8a0b6c40b08ba15642f1816d07c1030606980c08e5b11a439644d7861e0c4c26b48b7861e19c620e84610ce122d6187872c916716a42294359885a0c3c18884ed06b122be2ba88ae8e5b108c39647a1916617a42f087a091671ddc2ee877e916310bc1e983110ade22be0798406915b1da418b876c8b6f17ac3464503881611b21e1c3c30a050b0e23083e48363176c0d842c1858610f416045af8b5e10cc2db451f8112021c46d451b8a3e146c25648ab919223142ac88ca8c3f269c289899089bf04ec0a087d289a309bc09344bd921e178448b41ad897a06b40158150834b06942684025804a137c30f814e8c5318a443f48a985d224da268c4d1007a06120bfc04102fd229e044891e90c30b7416b82d110c1214617682e310d118a617089668c3317a42f289e889a7053427086190c510f5e26983d6908710bc2cc45c18a26170232ac32d075a0e521a8c5d70ca900b61a884bb005a058a356c40d0d591f3620983ad08d91f2e209845908d91efe40181f91009190e06a86428e5b03541f24645955a2afc0ea8ab48c772adc53281e1158113fe27f81c888af118420e8488886f159431d422788ae11b2085c61704a218542398089065a0fcc21b839481f302cc08540df81ea1914210811d0266037c07c8226883f148c2e885cf07f615cc22283e503f6130c1044013883e004a1aec0f5026a04cc07c835c84f309e42e8461f8c32187a091c1df154d03d609180f502611cae22685ce8caf03e432b46e9881e105c409449788c6125a356c45b062e1ab2305c60b0dc51b9e28585b28dbb0b7c0de8ad88b870cb42e1462b88b60dec31583e08db715a425bc4b708d91b5e18b83de8dab145403346d38a160c5c57e46d183ee11b2366c5650ace255a344c3170d111b2e1e2848a892f0f2424541a98352187a140c497050212c2194c32906a51b2629185d0896f12dc35346c78ab2161a333c00b00b91846206866686cf18441b346c58b460b9c2df46c3877e152a360c5250d7f0efc1cf4329805a0ca235ec31308a519061ee8315070913ee290839c89cf139c2c944bf880a04da250c2090b950f6e25f84fb09590c6624c84a106310c7657983db153d014e029831d0baa190434cc4290d7115462758592863b19042a880d50639023e092808f025d0c7635f855100a61904395872d08c210a41f281fb09860c7419284f90d32043218ec461085207ec1f2831d0d791afe396872b0c82014c2a88461085207ec1f2831f0d7b10a432d80f104ce04422a8c64100a610a42a886b988ca12222a8c6410aa2214402984650d6f047406981268d6b1b642d646b3811219ba2a8c55111f11ab61ee862b06fd1a2622d8b110c560f722a8c8f30d5a23bc3208053085211942438551078a23c232ec1710bf915461b0847308b60f3c3208053048a1a24471865d11f617b447b85590aa223a436c86af8b42182232ec4730b3e19740d146ad8c82014c352c4290d47118c1e484868d4303ac0d1869f8ad20fcc3764689823223a2341c4c3064118be31786e480a71904029872b0e5a1a2421180d508d21a0c159810d00aa08a234dc2b302191a2632080530846035423486890d36043408884f90d3b03c402f469b80a6190421180d50d3311a413381fa8d13014c320842301aa11a41f2831d0e561cb434480530c8211a421180d50e561cb408780f104511a5e19a839c8d070144078810e8cd3130c0b1405380a6175447a86410e561cb447c85e30bb223dc24088fa8c6b0cb431a42b9885e13ac15c859880a71a0c02944c182c613041c44093826e02360468093003d129e26e84a680a7014c47688f511e6115420588f90cd223bc1d9831708da1a9c35481c1162a1a5c1ee466991ea04fc33446978c821cac396855911ee10bc06082b70222238c26a80ef11f6068c428421b809a137410d46938bd6))) (q (q (ReplayFast.packedGroup 6 0xad42a8412b821604aa3a8c2f90c051a6e069869a8e3f04f438f463d88be287a298c0ab014e27ea225c479115d0d2e08e87110e1e2c5a038c071023a027219cc1db154500fe1a5803f0671104e46e84130ea61f12209c42908ca12242f7875100a50ece28084ff0b950e6e29980cc82d70ed418b816a844f14c406641c58a6e16d20adc2e70306056c362411788260ecc33e8117044d060e2d0886e8007000c228867480870cb41b0863c803310a407d84750aea0bdc33a81c50fce00642258487080e0e6c0214045808a060a066c0cd0b4a16da49fc4290c9124ee077893781a6073e15b81ce833f067c353493581f6108225fc4bf0ba523ee28784ac83f713e40fd431988c213e4161430b86160c62479c4bb02c51236214848c91db1e7c474c7750f3617943cb48bf917e23a449785e5124523a62f385e3124922fe49a89310bd2249a425c0fb109622f622881369153176c35e46db8bb21b6a363c361065a2b54342869d962a1b1a2fac0990be90446088869d02191e9e0a187a690c3238c3d6813f101508f645e8239047a2372039c073038d1b1e2fb86c68d5f046407582e10255165601d805d0016027a2c4c5590b1107d621181f4872f11ec08e86ae833f12140e0839680c310bc2ca403d807a067c03045018a020722425c5750ba50e5e1cc839707e20db23f3c0ef02691d4e0a180528ea304f40a1884b0f8a180c12282fc8dcf109c2f68488857315ac2f582b88daf109c2f686b8856303cc2b782b102a51b0636085e10bce278a360c99b0bb2267235fc6c10bb2179c4bf455d8aba179c35f42d585aa2182363c40d11d9086e20b821a82170ebc08546a188e21a820b5c40d02d505861d381608cf719ec2e843818a9a0e042a341298a4204a2360c97d0bc226da35fc9a50bc227aa35ec59f0b6515764d385d91349083614a820c8933070c215855c88ef155c2ad8498825311dc1b483bf02521932357c3d30d791a5e22c80668c830a7c3f346358482090c0f844ed89da0d4a2dfc3bf0a4a19322c2c3690d7d0f9618f83e48ae30da436040f7819e03da1ddc52706d20eec34b44fb86d20efc27d41cb86d2072a0c7ca451576063c5654055856601520ffc5710b99053e2aa85868043008425a814e829b07fc0a644c185260a7c3f841fb87ca193c0fd443f887e1fe216ac2dd05a9129e0038988830b0cb41d38344808301040c244638b9a172c29182fa88a713f41af838887ff0a9c1c682c10406092c0b2828887ab103c3634229882e129a028c46b01a60acc086805500a208a21c2c5590b0d035e260838480ab015406b810c86ef15640f743738082026a192cab50a420f142218445073a10042e5431b874e18d2127c45d049d0abe18d872c842f0f2401a41a389220d7c320412987fe114a074c45d03dd035623183bd11e6193203fc5231581001e03f80e9000e10a406a83710e5a1194243821709860c943574007800e04f403f80e908ca257c08c8245127e0b8407585670852121c2fd8977082e0e9409483c5131a2844085812a800f01fc074842908ca121c07f82af027a09141bb8a19078a068c1e083730ea625644ae8751000d0dce23981190b4616fc37583730b0a0d844c941a3935215640d143c185da22a20d1c3cb078a25fc4ca83170d6629340d143778bf603a21a1c31703450abe03f80e904f717bc34c40e9827a03a20d1c40f08b60f72089c29d052622fa074c961134201fc07481131282068c4cb8559081e0dcc36784f7142a231a0d1c961085a23ec2aa872d062a014c17085a1023203ac040850b0cfa291c36c80a3016204aa089c07f11d203a64d0845f0ee61dbc03f80ff08e60dc44bc841701d225042b380eb0e46265c1e783170ab2001c1ee898f0d16070413d81a30656268c2908961014603ac08c82e109fa04ac1af893a81d301fc0698979076a268422f837101e60aac07488c709ba044c4cb83170ab20aba089c469084624dc27c811281d301fc4bc84171342117c1b880e9132e0c5c2ac83dd02be1b7c4b089a1132e156422f81ee81d311a421180d5126e13e407442af882e0d0a074c0f3055e044a073c45f0dcd01fe1e08aa680fb0f54102400788b6103c1e783ab06c211cc19683170d661a143438623162a0fcc1bb86d701ce03a403f807d000d0d0e1ee8691162a19cc3678342878304f41e04ad587560e521e0c139101e0f043fa46b3876a0d8435943c18bf604e44018053076a04e4040850b0cfa1b8c2978379062a0c5c3388808866b107410b432987820cd4212832902e52b062ba82f50ba52afe2ba82f50d91024619a8090956b17bc3654aad8c0a184a2a4c4ed0a9118362cf85a112cd032e59681c6800f001c30680ca8b0f159c1498586954f04e4405812911c519f622f867c953f15642d848bd917a08d40f8463785ea18da317c5a108be18ba526c2510d210b3e167896105ba25c2167c2cf05d2268a31bc5230c6d137e26f805294971294255857713fd22ce25584a9062622ca1b9c473023216841b9443f862e1fea1bfc3f3087d0b0e20e82170c9e0b0a192c34f09f20c921bcc37908620dfa127c40f049d0a1e1fd83fd050d29260448394948f117c1bf85370b5928fe2ba85d08d6b168427e86b48c6f15d40ab85d289fb11cc31b42bd89fa072204bc1f70752089a018c2bd0061024604883a1012e) (ReplayFast.packedGroup 6 0x1cb41f7435986b20fba116c5a3096e1f341b682c905c61a9c39b87490382091c0ba822d0b791146187831108a10d9e1b384330ee9114621283cb09d910ce2f786990df6003c00d8017086604e438886b907f60ff4032809f025d10ce09c834a86cf083c13983b106ce0fbc1ac87670efa1ddc18785e30b421f2c35481710e5a2a7c3b6436788b21df210cc5eb157d083e10c820f06ce0fbe0a286fa84330864107877486cf08641078273061e1dd41d8839b0e221cb43b6840b06ce1df21cdc13f0ee90d9e22c85a1085e0d9c07787490f8a0b8c36d4219841e09cc21983ef0efa11d4458874901121abc30b82510c2604642d082190ed20d841d5845f073510ce107843307df0fbc3884433841e04e437d44278e5a1e4a1bac45f079e0c5c20684fd0cf21a2c1ba85ab07b9083e213813d041d109e0a4814312761c141f7c42708f60f4c232811d0d7217b4459420f82921c740a1820f0de90f6e289808b14190eb607d801b002e23c41d4c09f06dd0e6e237860507de292210cc4270be208621c3c0e50d3e12c2197c56b0bd60192139c32f0f1e0eb413986d70f1509ce197878f075a0e6c13987010ed60c3c14f83870e2e1d643c685810e96159c33883a8865f0cbc3c6438784e61c0409d876a865f0eb41cd82730e021dac1c3878708661b6436f81c10c4a06c41ed874b0f1615bc213832e88670e1c3c3845d0736019c2ac878b030e0eb21c3c30f0ce20eb2197c32f070d0eb61398701075a1daa1edc29f0aca0f521cdc2730e021dac1cd83ad828e1e221cdc76b08ca0e6c3c785df164a1e2a1cdc76b0dae1e2c2f2878c870f04ec38b42738ed609cc09e871684e70e6c1c38789085211d407789ff04e61d2c2b7839284e70e6c1c38789085203bc23a82731276292a1d4c78701d30f542ac86cf02e203a21cdc38704f61e221c3c1490ed50d9e2b7832f88f603ec4ff432592660b344b84301860215744f343018c3226a42f189a285b30cb41978366832311bc1b08609032100be017812685770cb418b8361030a128c1ca40db81b60c0214dc08306dd096e14882930fa9089e04c8570841b17bc192420b84161d4c3eb420b80a6082c0a4890e841710a435189050416244c23e80190c921a6424180d3000e162c42c420b80a604f442c814312761f5a0c8c67906f504ae044812a803300642ea80530d32050c02981910faa17943eb420182322ab435741918bfe00620c5c20b00e505ae2b684e30b3103362a783db0a9900b6072820c804728b450d818b1425006615d802d0046014c25e816b0baa15ac00c81c312021ccc39a859300c2089c06684eb07361f5c290852303e20a6c48488e1047206420b5c02300a612f400c87330e6a05ac2c784d483230eb4576416b804600b402984bd0baa15ac00c884304b500b648780238402064400c85d50866164c27581f10032175421984950856164c2b5802305b205ac20987310e5e033429082270a6614a4483802d0472014a016c7d311fe07c4027890b08a200b41c38903075212ea228ca370b5628d2219c4330baa1474346826f02ad10ce398872f0baa1584104868d0a2e07ca16cc20103221cc4397848082d706440b580190baa1cbc3988523040215ac066884282d706440b584df10a905ae2ea852305f201940b585ce8403134c029401980320b6436b820087eb114409842018032080421780530ea61f5c2f387d287af0c5c0b0420180320b642ea820100a6179c00c82b704b7051c3eb42018e5e1cc4100826708650806398872f0a2e14740f9825b040100be017832285b3175415d818100310aee25c805283d7023417e416b88a2146200cc88d003223742ea8699057504de22d816a8033014c32f85d5122e006417b86990f4d006646e81f10baa245c55f847d082608e451f8521003223f416c80a10492147c54840198aea1734222825908a228fc29081f1157e11f420983b301f604dc12480190b2a0f5c1fa81ea922f245c2ed85df1225245e48a85e5122d23f642b85e510b1237615a82b300a623742f281430fad2376266805291a3105c08548bb88ca122a446c0530cbf12f4269c5e70bca243225ec90f0bd2244a25cc4bd0bce176c48843a987520eb425c43a991fe0ea447e44cd82861f520c8c5e700a500e60c884cd0072134a1bcc9cd0bca197c4e0813d111a22ec0a48379138d22ee09e888d023a20940a389c708ca17dc32f89c10ab21794127815f0dbe03a44b4465f8cbe050c412465f827a22342cdc11d0c850de621480d302960de40a489c686f327344b4828d06f2272c207855901d205c4367858707d6253c15488d109ba17ec4d64379856e209409d888d08ca166a1b9c21106e50bb6040850b06f104ae075856905da04aa1ccc32d075e0e6232ac5130cbd15ce1b08a1e833f067c28142018ad60802219c56b0bd603342c844318bba10541d684310caa121412886a70dde11b42198572886310542b28439086212da1c9c36f08f6005c00d8a4b11e2027a1b6c7cd0a261a9c24281c106da0e4a395c5370b6519ee395867a915f0ebc3374689882e156434444bb862e2bc213ac0e104e90d362348676831f12ec2c84115880e0d3408a415982b22a840c9818e82b305640cc818e8fcf282419f8a92889b0be404c85d3089a11441d18403026d0bc622e855905e11f1645d877e8aa3)) (q (ReplayFast.packedGroup 6 0x48a1f7c5250d850c3e1b0830e83bf08c431d81df03ba2a021f2c04b108d0f4e0d8815d01cd0f06077810e876707845598ad303ae29da139c45d0b3e176c14f856504e50d664308359028a0eb609c887886b3050c430425b86b2096c47343a995c22b8c2bd8ade847308e4184409381f60bcc04941cf81de073a1d1c1c30856099c2c8437b887610f4395837a83db16942d381ed04f1006e188801d003614841d1439b88021742190c3bd093504ce19181330641087e10f8072872f0d3c3354359853e096c3e3409b81360d642ae899e870b294c0578a6e83c30e140ee81e103a62aaa1c2c38514c60744538438583aa077c52e4347868e262a180c3851309026e2bc83008037005c00d809a86030c041ac85dd0bae26821cac1bd14d90e1609e8886854b10341524379880217241ce4359860217842ef85db13c90d1e1bc89ca831f0c84341818e86530ca41c2873e868715641a14329803a0c4418983c5073a14441068745093e192c01a87410e861cf42b285d70b3e095c207855908ba1bac3768b1502e218941ee85ad0b06141426d835906520d1a1c9c69d0dd50e160a4873684470adc111436d881e162210ec45d043902ce05e80b28177117c05d4319883a0c621b3c5750765095e2eb8256807b00ac01e435989ae00721aac23b046e014a10ec40f04390c761e988b2861f116c30842dd8bb21a5a14dc2dd0781094e2de8253073109ee23383e4839b0c7457c4133893a002c0e6412580e6071c092813281770eac2b940b3817602cc53a420f90fa051e43b855910f502b6293844c813f0be429380990cf611342e284be803b00743aa813d041e027c00e86f7015a1d7c14d811d08ca0e5c2ce8755053e051c33a8763116e1d1c2f2875b0ace1174139c55909e20f520a3c29b023a0074056875f08ca0f4c23d88b2813f0a6c056801d0ebe09ec252820f0af203bc23d842913fe12ac2bb811d01de006c00b8131025e0bcc04f40ad803a1d540a3801d05361d541aa820f082a09cc18780ef023a1cb4301836f0eb60b240418455015a1d5c3e684310d561d9431286750ec60e143a340ad853610b41078579075a02b21aac20f003a17a43aa429b803a1c32107c29b003a1d7c0c3820e828f051c37b43478e760c5c39c429b803a05243aa422d845a17842f387a2845b1df42ec877e841f00743b041a58aca10542d185dd1471016e0b3823315850076116814900b6007411685fb027a0eb438e405b803a08b410781a500b610b42fd8359015b006c00b847b01de180c1b7829b1495016e02d80ac845f08bc1bb429b85f2027a142c5590695016e187800f0622005c21284510796016a117c28507a9010e216844a803b08b4021822f003a09ec1a385ef0036005c35c83fb07fa01941d4401d88ca083c25484ab0536175445b85a9072e0d5438f8465095612a42d4839708fa003c00e801b002e0d9c3c280070e410d9e23284ab095216a41cb813d0e2a1c9447b871886ab119425584a90b520e5c1e4893f068f050c09e86f48537125c107827302861a64196847d0dfe1c2438583af06c2177c46d80070dde1bd412886b9072a0ff414d431b85a20bc2117c20f008608b409e81430e261bf4214827b01de0e4a021c22d008605243c041a5829208b2021c22d0292010a04ec0e11479010e1aa80430f06083c3cb8273065a08b41d780ad034a08bc33086650c3a12140e08625098a0e5446d8441087610e43ce872906360c9c3a7856705261e6c04e83d50f250c6e39f82cd10de1cc2117c20f0f2e006c00b822f0e7e027c166834705261d3c079813d06de1c72117c3590f2e08bc168831b0e9e0a4c1a3c8ef0e610c6e1798602834b020c04480570e3902b60a18704813b119c45a4043841e1e5c139832d045a0c3c1b883a7079a0db40d2804300960cfc382809d011602b439f824715e102761398361041e1e5c187801b002e2b545498251013a027c37788db045f1d443ce404384e6083c3cb8371079a0e9c1b681a5061e003c00d801700860174000873f013e022c3f34043874e0d84196822f1492010c38e422f882e0c3c34384c5068a0c5c213404381de0e9c02141a5874e0d8420b832d07360fbc1a3866d090a070418d83951492236c288808301161c743ce873f06ce091c17c8001034a08ba1f7c04700961a6c382439b861e2bfc18b87930736012c396870487370c3c57f83170f26003c00b8a450e5a01721b6c797001e129424f801709de1ca402f84dd009a29121aac22d041e0d542f488e886b304f438e43558f3e1e5a116c20f04e60c3c00784a5093e005c3bb822d0e4e0d642ea83550ece017c27783af09ba01345228a4106da0f2422b88ac86ab0d64116820f0baa0d541b6c79f0ee90d56187800f0622005c21283cb091a016e02d835486b30d64107877704e60db43ba83b107361dfc1f784830d4e070421b82c90c050e6e1b6877507de0d6400d801701de1d441d4436d88660d6423d83d3023a11944594359841e1ddc388836d027e0d643ba436d8e220db41cd4483861e140c396876c86cf0bdc425434b8b6205c4267422d841e1ddc1398367045a0d2c1ac836d8baa04e434c86fa8697119423a800f07a6005c1a588b286b311f4003876902720f2449f86fa845b1ddc3bf8565061e12a400d8775076210543d081cd06b21d9c11684550eda) (ReplayFast.packedGroup 6 0x13b40cd813910fa21c405288750b3e094a0cdc80f0fba200c403859f086105362328651090d02ae01b82470a8614d42f7893f08ca05340ac848707fa0dbc05e80ab028604f454b87b30f52144c3de414d88ca150c49f8037048e14d42f78159090e0ff41b78143027a1ecc3d483db0f7900de2a185410be200dc0a68465127e17ec24383fd06de078c0cd81e9828604f43d241e3828604f43dc419b849200040588143027a282c26e87ae82b305641d0414d8a86053449f87c108ca121c1fe836f027221120a6c5430baa17c42f785350a8200dc2fd8465127e00d424383f907fa0e841b7814d0002078c0cc819b03ad078e0588a0a829b13b45068a0b033205320ebc97b076a261a0cdc5850d4610a40cc897b075e26420ccc4dd016a0a84401419393ee28040ec89f882b30e7c1fc8443090d053630f8924814b21d443f851310b900de01b85430bf6119449f848707fa0dbc09e83e4806f150c2a085ef0be2175401b826d04d6285c19a8357029a029446588c9119a2314460841708ba0a12052c401009a25dc4bf80a512f505360a688ab11820d0419f8b02829b01340cd80b592ee25fc4bd897d015f11742ac840f0609029622e8039881e0a1201bc53b0a82150c1b98053049200dc01c80a5015e295c0f18a98814b2c140f18a7c80732a240578aba806f07a42648159032608441038199096600e401b8a9503c6295201bc341016a138452886bb006e053201cc8cb015e029453f8a670a1600e4461833b0d4a146a0ccc199150e02d45274199815e02945304193870a075c0ec8a59015e29fa0acc19903260e140ac80af150a081c54141599552081c0ac4385870a02bc52781db15150e1653081db15790dce2a1853506e6150c24a824886e72a5c05a8a5a84230e1405280b5151901d610880a106e601d41ce451d85f6147429244a190160a644a040118022199a1bcc39d06f20cdc2504401809a25f21f7c3ef0c9a100436444fd89fa267a292c5330a49125605580b100010d7624a835c8a9314042e545338d7e14cc2ed89b08a3b147418b84948a671afc4d7451f93ca05244d2451d8a4a0c5c1ae45178cae0dba116c22d0f3a1e6c2ed822d0ee90bee28f851c84f3145c46385171196178c46442098b4e082413c817b02ee0bea26cc3f907f61364250452981120aea292c6bf12f1147e28f89c70bb6271228fc5e70bc2273228ec989131617644c245178a2e23542f388d88a3712b43e045178bca17a446b45159282248c0b388c68a1b26144cb831712f1111e223844505f214642e6444b889625c4165895689fb050c41b44f19246050c3f043e587ca1ebc02687a489df1ec41da87ae87cb01241f244ed89da021c45344ed90ea022c42e44df809a20521fac88907ea225a26bc805000e20320bcc96d02f224ba26ac7b10f6a0c5c3d744d382861ec2267c1391009131e22f86bc898b0ba43fa403184da09ac01842858aca167c14244bf908a0a5c43144bd9012156440644bb8a2a0d0a25cc50b150112b60258049118112ae0f18af689530bfc57d42d385960b4c48d44a5862e2712233c55906d507d623381f4893f0a4c320441f881e15642204239853a08e21b5c293098e161a06bc36b01ad0d7e1af88ae877b10e41c143778ace0a4c117c45d045d0c4e22e831281b3108c06c430d8a3a145c290801d09590b6618682d8822b10b408a422f8bca08ba048c31101210c961de8324862717941bb4039896600e20acc04702b107e61d3868881b707d413380da8027004c13781f8811b0be4291841f011a0c4a13dc0e304f50fbe1f782150ae107fe28981fe81a30d8424f408d81c603440464179837a243207ec0fd02f20a22251c2d110d9127e1d3866e81b3036413d4495892a1b042ed89da8937098400244958d822772246c971126606f448842bb881a0e9c15d448390ae2244213888888a3109c410444d8a4a011216dc2db05ae2462225c2d705a224e2203c3b7076225220cfc513033d0ef616d82d1123500160028288808b0ef43264005880e001402244418daa0f821f1c52107c510fe370862703cd0fd618b8880826b08ec12088de815b0be405680f5003a0752056c2f9015a02642028134812b0fec1fe8094862717442e7840511790ac623c82b11162120200dc313003502561fa85cc80bb0054006805d161d023e0478095003d0e661d7898c83ff022c1cc41ed83da07fa21ec5010d1910e628688fa88670f1c2a44229880a0ff415a84eb0b2d061e4c18187029226ea0c3c1870bde10f20c3c983030e26fc4e08439110a10cc4a581b10dda189421e85d50bf626ac11488cf0286207421480ef11f110f64c181430d32207221cc13d1305061e0c389bc886710e4219892a887304f44788884886710cc09e88848867050c40e85db0b3e05244dd893f00ae061c04189bd0bf60f142b289ab137210c62898252884f02ec29b80e68197140406543c188520f021aec6c1132d0c461888313073a0072152c45b05490ce621f87f683c3149400e851a83ab02341ae412382460752084c109020604145114109941e042454d41dd83c20ce203bc38d040501ce0e3807300ee04ba0e8c1d103ba29ca1d9cab715ae075c53c43398766109c0f18338884f297c0ec8a6883ab2ac457781d9159d074e5328ab703a62aba091c12315720744573412383aa)))) (q (q (q (ReplayFast.packedGroup 6 0x16ec12740bd80960d54510403380e2007c2ea80bd127e0f241e2853901fa17ec391805308fa067400e84290bf6034c142810f021a1564078826704c600cc322419d894e21f205ec5d500e202f42f7801f033a07a420d811d0bf61194029820704a60f140aa82c380a6047414285f700e90a164af8187131a09ce33e85370175097e4ac897312ee25d422f850b010219f41e7836106f6182a129c59f014a00d416483510dd605c40cd895f0cfa061a103c07100a6007c4be898900960ed40408207078a264c10e81551335087622d83d6840f00045198355124d07a6407880500a6142c26386d90dc60704297835101760b2440383c5014906761e480a5006a0b240ae83c9014a0b2435183f9006a05342fd8053043e06742cf83510dd605c40cd895f12ee012c10381e91241081e1e4844d073200020cec05312fa2594025819d124e07a61aa81b9837a28820cec3c9089a00041d78992817b01c42ea8053017a067443e88730a16131c371852f092202ec43a83c50bf600d4438834310ed067623e80d7800e133a05ec0710aca007c2ea83c9017a035c43e87ad10ba106c1aa85fb006a21c443b804b08ba01d45198285020a0cf410e40d7817a0f2403885ef0baa00d409c87dd05de057205ec3c900e202f43d685fb0d4621c41fc804b089a00041d78874817b0f2403885ef0baa00d409c80b3898a0572038c0710bde17c423280b3017a24fc2fd83c9078a26d44e589d5027a229408e80570c86020c36389e0817b17bc2f8807101ae02ce05e80710be21754059893f07920f1407e818b8b3e04f424140b3817a01c400f85f10baa050c2cf80b307920f14410882b084e1f52059c7d5048202cc51980b913f5033e2f881e2817b119403885f1017a24fc2fd83c9078a26cc4e489d3027a228c08e80570c86020c36389de817b01c42f88143107901c603880fd00e204742fd85ef0be2175406780bd03160d1c0aa81430327200440d87d9106a12ec33e418b8792050c01a811d08ca200441a83130dc612442fb824e817b033c038811d0bf6007c2ea80bd07920f140aa81430265055623286768267167c099815503160bc447b82c9126a127a0aac18706361fe2099c59f0aca04cc0aa818b8fa2109c41341558aca04cc47b8339043904ce0c3822f0ff102f601a80a505920d44379825505e2050c0a680a5043e0b243e887fb048223bc14987ef11e202f43ef40cf8bde0c8c038811d0bf6119400f85d5019e0f2433b8143025b1ffc40c883310460e4c46d40cf84160534052821f0286090405282c90ffe094c14987f311e21f9405ec1bd144202f456840718bf6007c2f78071127e10a4069822107920f1429c810f021a0bfc16a8723003a03c413180330246082c09e885305e2216a019c13300660552038c5ef027a081c00f80ab027a17ec2328077006a1074070827507920f1429f82c304da099c0048127037201c431a83e50a62281a03bc0cf05a20bc403b40cf8f5609cc435407782861ed203ac40f0ab2117422040378a120c2a00fc5ef0be214ec2a08543006e007c03a893f101a01dc23280a50bf6121c10a812d05fa25ec029896303160fec1248925009606f415480cf144e067405c819280ef04e443d4075803e00dc2a185410bde175403a893f006a0294164815d08ca121c1fd812d042a17ec04182310492014c03b8929135225fc4ce804b0ab2259c0c582fd037a0aa4084826f145101de02982c905fa0aa4067816500ee0d442cf86eb0dde05c41c6819b1242257c0dac1bd040501de4938965086e06f403b86ee82bb204440788090b3e03561a8815d033501d62328543006e150429a80d50142121c12483f900ea0e742278b1f024e09ac0da419990fe001c4c5417389ae1eb206ac543003e14d412381730bf612b4000813910e20ebc1da887301aa21d20b9c2470a8624fc00f85ef0be21754408880f0f8215942cf80350bf6066440484bd0dd211741a540fd88520f04132868e803f00dc29a85430bde17c42ea8173127e007c06bc143107d007e0f485fb028624fc41e859f006a205c05282150fc6119424383fb05920c4411882490faa0c14184828d003d033e144825d0369007e383812d023a049c06e825f019e0bf407e808f003e20ac06b8450860b167c3308663090a05c40ff80e71056035441041e9927e078a0b9c543006e14ec29a85ef0be217540f4817308ca121c1fc893f0bf600d437480a5025a020c18283230286206c41a83350ab2117436c86e3090a12441a183dd068e0c54022838306be20b219ac83506262002191c14310810c1649f85fb006a029416483050b3e0bc41a881430fbe204c37586ef02e209440ff882701aa1f440738186860b08c449f80a50592119424383fb0416050c3f28253051a0a4c3f987ff037a236c37583ff0ddd094e18486610382236c3ff417383d2150c49f80370a8214ec29a80a10cb605cc3d3813d028602ac01a80d509de1ec426a83230a162c020f4c543127e00dc2f785d5042a091c05280ab03d2084609e820782861ef20f4c93f03d204f40a180350bf61ba43da87af08ba137414240ab828623d2052c46508420ff424340378a8614d42f785f10baa00dc12380ab0149066e22e8a9e814b24fc0a680a510f604e440640a5829a24fc052881102b304e443f40a5927e05342b285fb02b2) (ReplayFast.packedGroup 6 0x4403b846500621b9c22b8259041a1a6400a802f027a02d2017c01108ca12241fe80310dce115c12c80150006047404a8073005e1a640408143106602cc3ff87e5062e0e52019c7f5100e00cc40440b58f76220c451804b0485029e29684ff03b9025617c8447012a122203bc015002201dc34c813d099d01de008846509120ff401886e70c021a6400a8457030e01dc0538973100a014c4ad8873130e012c001800908420be40398559127a247414c81bd1446099c51440a788ca122420483fd0dce1a6422b818709a6000c21082c9028620843e787ed0ab21794120836a80ef26240a1882280eb159c07440318022060401840718022119412c897d0832012c03a404581020904022853d14f1011604084b880670d841d383748063004434c801108ae01c400a803113320044300897b101a1044025846502061b2c4c8403180e200c4408801508fa203c2eb81e902e500c601880710022115c00a80330022119412c841b008a175c4ce897f0686012c18b86910ce606143658994808b0054019801108ca096420d8045009601d405386cb002d01d64cd801108ca0874365899280670d1c2eb89888063004422b807100ee00443008031135200cc4ce4031802211940388139002a00c44cd88770d960b0a018c0110c0201c403b801508b601d44be80b5020a00c203ac053010201d203bc015002211f41a3895b01ae168c35c811d07fa10740988187059210dc37581710336262203ac04b062e28143358a7a80e3005400880710286078c410846511761ae408e83fd083a10940978831102e020c1e286c7105501c60a18465002a004403a845704b201c40c9884080e30044232845704b2122c09e8075002a01c403b83c5026501c6232801108ae096403a801508fa01c408e812c8167206440b87eb0fee0ddc40940918412136203ac075107e179442040758bbe176c41e404592fa26dc2ef89b28063175c20f4015892e00462f78015051e17c4008401f86a206344a14017933625f44c982bb1311004600a893f0a720f142fd801f00620e5c1d280170baa11f4008824500a606740af82ff021e1834142847104be1034369898110e6256c095893c802b005400b80450af20a6a022c031002a005c2ea847d002205ca018c017002a17542f885ef0792004449f880d0f5a204401880b2802b007c07f80150bde17c4067801708ca175423e8053008a057c06b850b098e1b6437181c10a5e124405d81390e1e21ec4348875086e095c1e28199021e144407b8075083a038427c809103f501d62f885fb041e21dc1528870808b03fc01885ef019e005c306801f01fe00542f884650baa05642fd86a307f2011409c847110f621c443b88750836159403a80af03360f3c19681010cb905d6141824702ea09740d940d781fe035a067c01701fe007c00a820680e3075c41e40178bde17c400b80cf08521a8c1a3801f051e24fc1cb8539078a17ec02385d5002209140c582ff00e204f444d407185aa01c448a86d3136901c62078559027a01c4120885a831727ac4db89e313ae085c10540cf803e033c00ac4650029033e2f78017042100f60d5803d051102ae2d182c6805309b40d68596802f00a400b893f0156007c02385d50be217ec1e483c5051e062c45189b31392274c29489de802f005c0674045864214ac02240cf8156033a147c93f0852119400f82690e5a13e41a783c90c9d02ae055893f085200a42dc801f008e09142fd82d50d460f14391828f027a0d4417886eb10a6223c0c3862301750a3e105813d04872264441888b1126085e2078081043902ae0148031015604f403b40298b72004200bc465003e00562fd8009823a002400b802880230474232801f08ea0c742fd86b70013047401480110012005401d8516806b090c14783088063085c01a84610062107400f84f90796150c29f8290853717c440642918632018c132811e84c7156c2ab83cf081a0b6435041a38b420f3c22e819b0346141422986d8834716841e7845d0ab2066c35a81a30dc506760ce89a484a711c41c34207827221f20ebc7bb000e208a0c9c83f032620920eac7f509621fa20ccc2e905ce21720afc199134d035e4c380d710e504ae08c812a821f043c3148946821f0a6c0874155900a004c40140f581ea07520a6c04b1101043e428886281fb03ec0a9808f025d02960d882d7052202a2038c2d506d6219a019c15f12fd007e03885f10066043c43d801f01fa203200fc071006617c42ea85ef003e043c43d814d0bf625ec08e8419014a0f144c8804b02aa040e4c3897b1332087405382ba814b00cc03885f1021e21ec2fd897b083226942ea85ef003e05344c3845f134e029401a82c913320c5c02989630cfa1b6437181c10c5a124432983df07e2040c0eb8344829b17ec4bd89a7134a167c1e486a5014a053440682c90106258c10f80530096081c4c88227124a06f405e4207875e0cb400086551249043e2f880710066269409c880d127e17ec1d283c9078a25ec4c3899106c21acc34286230c7a014a019c46500e217bc2ea847d0066043c408893f0bf60f241e2897f0332262c4ca811d00ae190c04186c71339043e4d4847d021e06644c585fb023a25fc0af81551339057e1a1815f0dbe18340cd410f93520f2409c887f023a00d44ce855908ba259c0f786e30922)) (q (ReplayFast.packedGroup 6 0x224045c563130d016e02d8278811306f4285808103ce18cc31c861d0a5e060c21d863c80ff000c008899f028a2032022c01100062272019c01112da00bc1398179013e273a00ec3cf08ba1812003c0970dc5000e019801d000e000c0a480ef0ea204740698065008a24844af81bd06aa00bc035c563030d016e0bf824900b50116069811d0b0201143718491082a11642ac83dd062a07dc23686df0c4a0474069856300d60ee41db897280d71564069842d02960a341ea83eb0ace136c1e18406808b156422c81ef0b5e142c2b1895a806700cc0a480068067001c00e8003008a00c6069841508b201ac09f803110c621dc01986df04d20164312855509ee2112035c0d3082a156409f886910c600cc2d0856700b212fc1754045800e105400e8003044210b4021c13f00671164018803310e100c6434867d03de01144394007803a000c00380ef08420dbc3a885810592020c01880650022010c49c896b0482103c233406588d2036a021c043002224b44a887910f2608d40de8293005e23bc0c386610c3602240b3805111a5010e2d08011081e156422e8a9f0dbe1b9431282550b0e1d3c48c874d048223bc0de8113005e01444a64031802225840088923037a04740698355005e00c2003c01d0006001c0088065027a21b442f81bd046a1c6c38e80d3005e0c0403f831300d6010a03fc01110da0b3438d871d0dca095411c80511091019600888791246258408c82e50b42060c00a861d12821b64181819b132d001e0088003003a001c09e886d0e361c74069803f10ca0a4c165856711de08bc331889502e211a413480db0cfa099c0788887021a014415780d900bd00fe0698636800f034c00887710eea21e40038985007e2504032899700d7108c13482af01b2099c028811080cb159c00889610eea1dc4074829700a2231a01fc011000e2614235803e808704f444a403f8022001c4c289610b4201c4069807f0aea03cc15582f5064e01ac1458449118e09840be8269132e103c22e81a3153e0e9437186df0c5a189410d897900860eec01f8b18803b00740a48064803b009c08e80650006004400e858101161ff448d8939083608d4169836b0ab20d344b5408b80221604260811d02861fc42b3822f069a20ba044c92d04760b340da401d80ca004400e808782861ff200ec02705f2019400885810982047404f801d02861c0c3f880df0ace08bc417407789fe01cc202854880cb01940018077004e01d42c0808708d604740a287dd0fd206f41aa80890cee12f2044c2df0ace168420a845903de0bac36c86e30c3618740fb82c108da09dc0588202810f01d42c08459028a1fa440287dd05be142c1db808106f618ba03bc027023a0be40328523026210142e981450df202b406e815680eb05143fa4065802225840018359023a16044a084a10ace03a4045403784ce0272017c50b0cfa020421f402780220d62001c0110bc6179447685d500ca034c013811d0006250401780318ac62612013c01100ca01c44b085a110f204640138923037a00541728355010e060c4a086590c3a08842ba80f305560d9c1c686d907f2080c03a8165130a0a2427d826101422a3a013c01100e225843b8876f157e25042b380eb00ee0dc4018898f0112009c3578997055e23444bc40318a4600c41b483bf06f2143c1f7402788ba103c1e780eb05c2159c08c84730b42022435782010c2618540858363054e2c540b883f3058a093c1ee85b506620934013803680ef00444b085a1130a01d436c86e3014614bc35780bb010602c44c783e305da1c8c2864065802225841ac811d00062504017898500ca248c0de807701170d344cb407788d600441ac80030942047440587710ab201dc29080310b0a13ec0e58369077e04a410f833712f200241bc85a5009628a426183bc80ef00444b0800312820474032892305be0d5407285670836263c045824f0d2a2c5405b80f900ed022e235811d0bed01de045846f079e1dc436786070c7e17f41b6820504060cac19684db0a220e3c0b28979017e0f1c023854506b6143c26c406585f21464032402f802225842d0850b08be02040178923037a0d5416f81e70c6618e4313861d0a5e1b841638075087615542ac837d132e0c5404e40758a16117c2da40718aaa15641348996805f117c28580110ee200bc046898f132e02ec2ac81c4808b15540fa820e802b0b8408c8087002a060a019c6e307721b42018c521073613ea017c2f90a4e026433d40158aa61aba008c46500221a6401884570dce00541058053099a1e9c00c800304b6050c3e887c900ea1f1a00ac01108ca01dc244840900621b9c22b8259041a1a6400a802f08be01140198999132225ec4068317009602040b040338a16004445d83a508ca00c4373845704b2083434c847d010201c450e8095000e04e40194095828e1ab443b407180221194244840911760e9422b82590062083434c811d0012049c062826504de01c404a804b100e07e44044095940a27f42be8a0280e325d44bb83610ab218aa022c13d0a16117c2328259041a0114232848908121b9c22b8699010201c41fa88810f7222440a6816080e322ec1d284650dce115c34c811d024e0314038814310620c3c41540718d32050c40b40458bca011445d402f802201dc22b8699005e203c0408070805f) (ReplayFast.packedGroup 6 0x884204842d000e0524021400780ba0aac07980d30afe054c110842d0812043407b8003002200a42f9809b00ae180c179811d043e00ac02a856302921164008803b011e0f3400381bd046e00bc57483b1130100ee3bb83290ed20edc0d2402b8076092402f802b00f900a602e893b000600a4043c13f029221fa014c05d056e034c2bf8029000624ec217822105fe022c09f80868117176406982b70afe10bc22c82e309621bac153817105ba1af42aa85050446165c138824b058215040dd8122810f0524431407f908612bc137857e80fb01f415e81df0c7612ac53c407d876607440e9407985be06f454e8acf0492154415a826115b61b740838277144a0684563405d828a0174001814910210176013814500ba01f42ec845900f20b7433e85550292075440286f1044e07dc40383b10f9a140c3df880880f3176436c81c100f101760a2807d00ba000c17e85d908420ff403c86eb0de205c40fb82dd0aaa09d40a481250fba20240de8503017229aa03cc14903a9002e23580790a02071c0e4800b093a0e241c58121078e09d40b1407d804e051403e4007923a247c003867c80fb23c4001807d01f6176422c8421059205243ee880d037a08dc0d2815d005e0ee40aa407d829203ec1b78083055a15bc1f3811d01ee176437d87dd101206f411b802f100a01dc07e88070762067a03bc0dd0ac50186289807d0b81017617182e70fb501460088960809f0a4c1818864809b00443fe4045802221b201fc0eb079e0464206832d07e60dfc30a83910d5d00ce008896112d60bc44b6401b828a052440740198b3e17640b680ae801b09942b1400380060114019800d00221d7c3ae8481010d003e00888ea801b000c019803f0286003c2f5856b003210bc15b80d3001a070c08840198022238a007c5eb0ad60ad415c801909d6013c0e1826d001e006c123811e807f000c2f5856b008a00cc008832f009a01fc01f807702861f843e987c30492018c26f808a807f00fc0014017856a15842734003808a005c00880031219013e2f5856b056a13ac02781c300b9013e24085eb0ad60ad4027801909d6118c2b0869303da171c048403f8bd624ec2b582b5003213ac0e1855f0ac209bc01f404f89d60142026c2b70ad617ac0e7826f00c101160a48033808a01341588032809b011402980030ad624ec2f5846301a6055a006c00d001e1202014c42f04d600a408640458022013440583ad002201344b08011009a202c02288c7006615ac2f58077065e25e4491804f00c6014c03f8249011501360088359006605143fa80450f82014c2b585eb00ee0cbc40187dd00fe018c124804d011708cc0dc407f8bd613fc21e407789d20e8a028c2a90aea17ac2a881c300ba1a4c10c855f0ac2006c18680910d19011602980030ad60ad400c855f0ac209bc27585eb038600fe02e830d02ae16da010c4cb0c1d00662f58550802f11e40088579002e0084028803f003201dc022807f0aea0aac0798413041608f40f888eb053a0b34184866302e20c4c48583d10846126c134407f808a01dc2bc8017007e006402880210022044c209820b11ca08f40f882d30ace0c240b388eb045e1984332890b0546189413483ed029d011603b8579002e00fc028807f027a011417b860280ff0acc008820b11ca034c2b3829311d608bc09e890b008a108c0a540778af2005c01f8051002201dc3e9813b0b02011203bc03f002201442608579002e1f4c10588e50ace23ac117813b1216191c022405b8292014a010c579002e016c010820a80b715e400b805105f2004430180598ea61f4a028c149007f15e400b80528043000c010803300a2116420a805900b6213c03b81ef0dbe18942c3803f109901de2aa855904d2214a02dc00300660504028405980061e9c0194051827a011600888548067000c02940218032000e00b80030022147a00bc0170292000c00b80330482008400887990f3624c4069896f059a06f409e889f01de047402b80730b02019404189550526011418486610c36187424282030582059c12588d701da014402a8059011e27144d780d113a1011600889db12aa24c44b781bd01a61e6c3cc85d500b60acc02a80590d362b344d781af075219a402884a515b900ce0198149002d00ce0018017004200443a8813d113d008600b81490006005c00881431071005e019811d000625943bd87790022268400b8045101e034c07780570c061d442c0806501060b24493894513360d540108563131100860de83b70102140c35386a90d62186c30e8621091e080c10282c103ca079c05f816702d2093425a84f303520082022c003002205144d040178066047400189650022175402280d301de015c3a8858100ee01944938945037a016c15980590d3615fc00b85210b9611140934017808e020c2b18016808b004400189a1028a203a019c00300222684012c13f10f9000e022808b0ea201fc0018011026a00940a480d3023a00440198563138500963a8813501de01cc02b80d30b02179c45f895302f2016c0c482b30d360c1c5668a9b034206bc0d38ac515be2a940b484b30049022e03f80030115023600884fc811700440a484fc80ff000c0228963023a01fc0698751124a06f41aa808d005e022a046c003008a01fc3a8892506aa258c30182c901a60474008899f08fe))) (q (q (ReplayFast.packedGroup 6 0x15544fa8009039a01dc00683810afe0454479400f8f2e1e5448686030592015c04180d301de0aac07b822105e604342168179125e00ac0308055011e273a005c59f0022267c06a8996800b000c00880010136001c002808d00161304225835100b21bcc12a88ee801723c400380010006004404d8005011a047423d832505e2002c234831d00b2167c178800b06a21bcc12a86ef04a21bac0b8801101ce005440f801301ee03ec08e812f00ee003a00ac011053e0c2411a84f0801f1c0c3f08815011e07fc414400b8022050c4174005823a000c00880010be6026c00387710eea267c029805110161594002894109420a0407282e3096202bc2aa86eb0dda265c13a809d02e2084c07083fd0cfa09f44c2824b063e030c21081eb025d00162b280111016014402987750ee2047407b800f132e11a400582f3012617d44c78273130a001418f8036801711a407080fb0022202c0288053023a11ec2cf892305ce06f411b815b0d8a00bc21a86eb130a0a9c0b88013058216cc0338979007e092c282855500960aa40fe8271001628ac1fd803c801f15942cf801108ba066c05780390db20a3415084db0382231c21b86c5059205d44914009939e09cc4e1400581c609ec18f828704c20fa2000c0070002001449d8051027a0112002c003000a00241f3800101a600440038031085e0adc49b867f0afe100c023800f0baa176c116835d044605ac03f81c30ee2250443c855503e6136c4bc840d0032263c1a483bf026e0bea007c0d3056e15fc49b83e7001e00442c6845d027a004443284b1032a1bcc2aa8255045200d4424400f8b3e11c400880530ede250443c89970962046422e86eb054e05c400e80ab0cfa16cc033849909ea01b4131897880130304000400592760006003805b001e0014003800300220004225814307ce176c00887050e061fc441780430ad206c422e846b00d21bac37988e30aaa05c412a800d023a22a401a80770a0a1f0c07a84eb048e08a4097822b044a10cc00481b6800300441ac8007001e014c008880b000a25041f38997002a175422e87750ee2167c0008231047e231c27582b50aa2005c2aa855f04da07840d985470a9a05dc28283a5087216d44c286e301021ab429789790176007a000c007001e014c008880b000a25041f38997002a1754208845d05c603942b487710b3e000427582b5048e154400b85550abe09b40f081b30a8e059428285b50db21b8c151849104fe04141f04001800e003c0298011101600144a083e7132e005417185690b3e001c008880b118e01244a082950baa0f9c4cb845d079e03943ba8771000600844c2850b0046263c1ec809912f2018c28e836f076a00041fe8405031e28c429e8a428047142c04080bb075619e43408191054618c413e82bf03cd008608e846b00ee03d400684d10041003608e800c8043164c1fb84e309ca13a4097804102a2018c10a8022802b104422e83cf0b3e004425882530dd61bbc1958b1502e219f403385b3130a141c00a85bf131d0056195841108ba1dbc3b9832d06620ccc4bc847709d210ac1e38353062a0f7c06480c70926021408d807b037e0d94037400f800a001c00a800f0099005600380050042000c17e814307ce004416d85db0fa61fc441787e10ad206c422e801500d21bcc3db855504aa108401a82290f85008600280070006004402980511016248c4a08359007608dc17e80210baa00a42a8826f024a01e2014c923046e092428a802902de2b22010c01107ce265c208845d079e248c0de82370ede1dcc2bc859f096200bc12986eb0dda2614153817104260b0403385b3005a09342aa855b0a0a141c463800b09d600845724005800a00444788358800b001c002805b80a2050c0264005800e000c0088005064a016402d835880b3004402c405b8ade0ab40a185db0b3e00443f08241037a00bc40f8705023a03ec07b836f00ee020c07e806110510016156856f0022014c405892306b206f4173823701f60014275805b0baa15442af826f04c209b4144817b00ba0684039810880bb004449182370eea1dc406683a5014e02242a384391309016e008892306b206f411b82e7055a15bc2cf802f130a047407d877501ee0dbc03b808301fa01844c7400581f611ec008892310160924463800512f2018c03980bc800b0ab42b784e9085617e4130826d000a27cc4f7819713e100fe40588c700920924491897900c602f44f680ca801f01442ed800f002224e401f891a8087167c3e9880b0fe2207c2ed83d2807f08d4052403b85c60c944a04031859e0b4443c4029837a2b3c11a8233118d0066174859f08ba006200fc3d9131d00660758569079e11c401f85c2800f052400c8007027e21a200cc1490032000c00389668033052400c859b000e01d200cc59f0bb2001c00f895f12c600640cd87f50db2180c0e08a3a803f001c49d8074800f016c00180110052026c02e8007003e021c2d080570c0603bc17e80650132052422c899d134e2654205819b076222e200fc08701a60884216811d0ac60d1c08b814912fd001e014805d000e007c0a480030022026c018889c803f001c0018011005217cc04d805d00ae180c07782c905fa019410a822b0292116400f86eb0de205c40fb86bd0a0a152c1d2846d0a0610544cc400780060044014809b00ba) (ReplayFast.packedGroup 4 0x180c039809b0be6020c17e806115ae03dc4e8824900aa023a003c011000a00040a189a0800b00140008003029226a2002c1490002009400089650b4600140018011127603bc02b8603134a026c16480650aca10544cd8455096e0ec41dc899312fa0264216822105f9001600d8001800600440038001000a25c400480d30016255c225800d13ce026c2f986cd052608bc4ee82690846099c0a584a8801b004400380050002000c004893b0019002e00280070022000c000800b11e2003609e88a0801700040018011000e001409e88a10002000c0088007000a00244888933046a12340698971023a24ec04d802f0ac6271a004c0010022000c003883b028600160008007000600444d14001800e0044002800b000204f442a40018022001c001800101360014006800b113a002417883510de6095409e8895009e23ba005c00d000a000c00880010be6026c003899f00a6014443c807100620464517800b0dd609a4153817104da02ac2d781db03b22992006c005004d002616784a2800b000c00880010136167c003811d000a03bc069860300ca0b24005800905e20d4448586eb02e2039c0354009800e000400180110136001407780650c060b24005803300ae034c08e847b0be6167c48689d908ba0904007895305fa065410a822b0132)) (q (ReplayFast.packedGroup 1 0x82c00388390012090409e889f127623c44f2809b12aa236c14980a8801327a44d0896f05a2168c105879b0f3224c411a81bd027a227c077893b00ae) (ReplayFast.packedGroup 0 0x40088003000a27a44d0896f05a2)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17502 : (runProg 6 (evenMask 217) (s17502,get4 s17502 0) p17502).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1.H3 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1334 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1551 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1562 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1564 := (m.upC 29 1 [25, 13, 61] (by decide))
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
  have Z1583 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1586 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1587 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1593 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1631 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1632 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1644 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2002 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2227 := (m.upC 42 1 [43, 46] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [28, 31] [16] 0 0 (by decide))
  have Z4515 := (m.poolC true [28, 31] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4571 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4581 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4583 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 24, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [30, 33, 53] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  intro h8 h16 h70 h78 h90 h94 h120
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u14 := (R u78 Z671 78)
  have u80 := (R u16 Z777 16)
  have u26 := (R u90 Z1307 90)
  have u30 := (R u94 Z1519 94)
  have u93 := (R u94 (R u90 (R u78 Z1551 78) 90) 94)
  have u96 := (R u94 (R u90 (R u78 Z1557 78) 90) 94)
  have u86 := (R u94 (R u90 (R u78 Z1562 78) 90) 94)
  have u126 := (R u94 (R u90 (R u78 Z1564 78) 90) 94)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have good : Claims4 f s17502 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z5011 u93 93),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1166,(R Z6727 u70 70),Z1166,Z1166⟩,(R u107 Z2238 107),Z3328⟩,⟨⟨(R u8 Z263 8),Z5282,(R u8 Z263 8),(R u8 Z263 8)⟩,⟨Z1397,(R Z7033 u70 70),Z1397,Z1397⟩,Z2456,Z3679⟩,⟨⟨Z568,(R (R Z5479 u86 86) u126 126),Z568,Z568⟩,⟨Z1630,Z7819,Z1630,Z1630⟩,(R u113 Z2725 113),Z4096⟩,⟨⟨Z984,(R Z5761 u96 96),Z984,Z984⟩,Z1981,Z3070,Z4604⟩⟩,⟨⟨⟨(R u1 Z38 1),Z5033,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1189,Z6806,Z1189,Z1189⟩,(R u107 Z2271 107),Z3498⟩,⟨⟨(R Z350 u72 72),Z5306,(R Z350 u72 72),(R Z350 u72 72)⟩,⟨Z1433,Z7405,Z1433,Z1433⟩,(R u113 Z2511 113),Z3737⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R Z5545 u96 96),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,Z1778,(R u120 Z2821 120),(R Z4246 u126 126)⟩,⟨⟨Z1021,(R (R Z5781 u96 96) u126 126),Z1021,Z1021⟩,Z2047,(R u45 Z3115 45),Z4728⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z5056 u126 126),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u8 Z1215 8),Z6864,(R u8 Z1215 8),(R u8 Z1215 8)⟩,(R u109 Z2313 109),Z3540⟩,⟨⟨(R u1 Z414 1),(R Z5373 u96 96),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R Z1487 u30 30),Z7485,(R Z1487 u30 30),(R Z1487 u30 30)⟩,(R u113 Z2554 113),Z3820⟩,⟨⟨(R u16 Z787 16),(R Z5667 u96 96),(R u16 Z787 16),(R u16 Z787 16)⟩,Z1856,(R u120 Z2884 120),Z4412⟩,⟨⟨Z1064,Z5827,Z1064,Z1064⟩,Z2080,Z3235,(R Z4942 u96 96)⟩⟩,⟨⟨⟨Z191,(R Z5247 u93 93),Z191,Z191⟩,⟨(R u94 (R u90 Z1340 90) 94),(R Z6940 u70 70),(R u94 (R u90 Z1340 90) 94),(R u94 (R u90 Z1340 90) 94)⟩,(R u109 Z2356 109),Z3614⟩,⟨⟨(R u90 (R u78 Z504 78) 90),(R (R Z5429 u86 86) u126 126),(R u90 (R u78 Z504 78) 90),(R u90 (R u78 Z504 78) 90)⟩,⟨Z1584,Z7595,Z1584,Z1584⟩,(R Z2651 u56 56),Z3877⟩,⟨⟨(R Z908 u26 26),(R (R Z5712 u93 93) u96 96),(R Z908 u26 26),(R Z908 u26 26)⟩,(R u45 Z1892 45),(R u90 Z2987 90),(R Z4544 u93 93)⟩,⟨⟨Z1111,Z5861,Z1111,Z1111⟩,Z2178,Z3274,Z4974⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z5015 u96 96),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1176,Z6742,Z1176,Z1176⟩,Z2242,Z3399⟩,⟨⟨(R u8 Z309 8),Z5289,(R u8 Z309 8),(R u8 Z309 8)⟩,⟨Z1410,Z7077,Z1410,Z1410⟩,(R Z2484 u80 80),Z3684⟩,⟨⟨(R u16 Z582 16),(R (R Z5492 u86 86) u126 126),(R u16 Z582 16),(R u16 Z582 16)⟩,(R Z1647 u30 30),Z2752,Z4112⟩,⟨⟨Z989,(R (R Z5766 u96 96) u126 126),Z989,Z989⟩,(R Z1993 u70 70),Z3076,Z4656⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5037,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1193,Z6816,Z1193,Z1193⟩,(R u107 Z2275 107),Z3506⟩,⟨⟨(R u8 Z356 8),(R Z5315 u86 86),(R u8 Z356 8),(R u8 Z356 8)⟩,⟨(R u90 Z1441 90),Z7417,(R u90 Z1441 90),(R u90 Z1441 90)⟩,(R u113 Z2516 113),Z3759⟩,⟨⟨Z724,(R Z5550 u96 96),Z724,Z724⟩,Z1782,(R u120 Z2867 120),Z4296⟩,⟨⟨Z1028,(R (R Z5788 u96 96) u126 126),Z1028,Z1028⟩,Z2051,(R (R Z3153 u93 93) u126 126),Z4923⟩⟩,⟨⟨⟨(R u8 Z158 8),Z5203,(R u8 Z158 8),(R u8 Z158 8)⟩,⟨(R (R (R Z1248 u72 72) u86 86) u96 96),Z6871,(R (R (R Z1248 u72 72) u86 86) u96 96),(R (R (R Z1248 u72 72) u86 86) u96 96)⟩,(R u109 Z2323 109),Z3557⟩,⟨⟨Z474,(R Z5379 u96 96),Z474,Z474⟩,⟨Z1572,Z7504,Z1572,Z1572⟩,(R u49 Z2576 49),Z3842⟩,⟨⟨(R u16 (R u8 Z797 8) 16),Z5680,(R u16 (R u8 Z797 8) 16),(R u16 (R u8 Z797 8) 16)⟩,Z1863,(R u120 Z2889 120),(R Z4476 u96 96)⟩,⟨⟨(R (R Z1090 u86 86) u93 93),(R Z5835 u126 126),(R (R Z1090 u86 86) u93 93),(R (R Z1090 u86 86) u93 93)⟩,(R u120 Z2089 120),Z3255,(R (R Z4955 u86 86) u93 93)⟩⟩,⟨⟨⟨(R u1 Z200 1),(R (R Z5258 u93 93) u96 96),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u90 Z1349 90),(R Z6959 u70 70),(R u90 Z1349 90),(R u90 Z1349 90)⟩,(R u109 (R u78 Z2362 78) 109),Z3620⟩,⟨⟨(R u43 Z530 43),(R (R (R Z5454 u86 86) u93 93) u96 96),(R u43 Z530 43),(R u43 Z530 43)⟩,⟨Z1588,Z7622,Z1588,Z1588⟩,(R u120 Z2671 120),Z3881⟩,⟨⟨Z954,(R Z5731 u93 93),Z954,Z954⟩,(R u109 Z1918 109),(R u43 Z3018 43),(R Z4560 u96 96)⟩,⟨⟨Z1148,(R Z5868 u126 126),Z1148,Z1148⟩,Z2206,Z3283,(R Z4992 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z5020 u96 96),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1180,Z6758,Z1180,Z1180⟩,(R u43 Z2246 43),Z3460⟩,⟨⟨Z342,Z5295,Z342,Z342⟩,⟨Z1419,Z7110,Z1419,Z1419⟩,(R u49 Z2491 49),Z3712⟩,⟨⟨(R Z614 u80 80),(R Z5502 u86 86),(R Z614 u80 80),(R Z614 u80 80)⟩,(R u113 (R u65 Z1720 65) 113),Z2787,(R Z4216 u96 96)⟩,⟨⟨Z993,(R Z5771 u96 96),Z993,Z993⟩,Z2012,Z3099,Z4674⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5044,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1201,Z6822,Z1201,Z1201⟩,(R u45 Z2299 45),Z3522⟩,⟨⟨(R u16 (R u8 Z362 8) 16),(R Z5319 u86 86),(R u16 (R u8 Z362 8) 16),(R u16 (R u8 Z362 8) 16)⟩,⟨Z1449,Z7426,Z1449,Z1449⟩,(R u49 Z2525 49),Z3764⟩,⟨⟨(R Z773 u80 80),(R Z5579 u126 126),(R Z773 u80 80),(R Z773 u80 80)⟩,(R u43 Z1801 43),(R u120 Z2872 120),(R Z4352 u86 86)⟩,⟨⟨Z1036,Z5810,Z1036,Z1036⟩,(R u8 Z2058 8),(R Z3181 u30 30),Z4929⟩⟩,⟨⟨⟨Z175,(R (R Z5212 u86 86) u96 96),Z175,Z175⟩,⟨(R Z1276 u26 26),(R Z6887 u70 70),(R Z1276 u26 26),(R Z1276 u26 26)⟩,(R u109 Z2327 109),Z3581⟩,⟨⟨(R u90 Z495 90),Z5396,(R u90 Z495 90),(R u90 Z495 90)⟩,⟨Z1576,Z7572,Z1576,Z1576⟩,(R u113 Z2605 113),Z3860⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5693,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,Z1879,(R u49 Z2902 49),(R (R Z4513 u93 93) u96 96)⟩,⟨⟨Z1096,(R Z5845 u126 126),Z1096,Z1096⟩,(R u109 (R u107 Z2129 107) 109),Z3262,(R Z4960 u86 86)⟩⟩,⟨⟨⟨(R u65 Z231 65),(R Z5268 u96 96),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u90 Z1357 90),(R Z6967 u70 70),(R u90 Z1357 90),(R u90 Z1357 90)⟩,(R u45 (R u43 Z2394 43) 45),Z3654⟩,⟨⟨(R u107 Z547 107),(R (R Z5466 u86 86) u96 96),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1593,Z7667,Z1593,Z1593⟩,Z2681,Z3885⟩,⟨⟨Z960,(R Z5746 u93 93),Z960,Z960⟩,Z1943,(R u107 Z3037 107),(R Z4570 u96 96)⟩,⟨⟨Z1152,Z6454,Z1152,Z1152⟩,(R u43 Z2222 43),(R u120 Z3307 120),Z4997⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z5027 u126 126),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1184,Z6794,Z1184,Z1184⟩,(R u43 Z2251 43),Z3488⟩,⟨⟨Z346,(R Z5301 u126 126),Z346,Z346⟩,⟨Z1423,Z7163,Z1423,Z1423⟩,(R u49 Z2505 49),Z3718⟩,⟨⟨(R u45 Z634 45),Z5527,(R u45 Z634 45),(R u45 Z634 45)⟩,Z1754,(R u120 Z2816 120),Z4232⟩,⟨⟨Z1005,(R Z5776 u96 96),Z1005,Z1005⟩,Z2021,Z3103,(R Z4702 u126 126)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z5049 u126 126),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1206,Z6833,Z1206,Z1206⟩,(R u45 Z2309 45),Z3533⟩,⟨⟨(R u16 (R u8 Z368 8) 16),(R (R Z5325 u86 86) u126 126),(R u16 (R u8 Z368 8) 16),(R u16 (R u8 Z368 8) 16)⟩,⟨Z1459,Z7464,Z1459,Z1459⟩,(R u49 Z2531 49),Z3774⟩,⟨⟨(R u16 (R u8 Z782 8) 16),(R Z5658 u93 93),(R u16 (R u8 Z782 8) 16),(R u16 (R u8 Z782 8) 16)⟩,Z1833,(R u120 Z2880 120),Z4388⟩,⟨⟨Z1041,Z5817,Z1041,Z1041⟩,(R u8 Z2067 8),Z3211,Z4934⟩⟩,⟨⟨⟨Z187,(R (R Z5220 u86 86) u126 126),Z187,Z187⟩,⟨(R Z1306 u93 93),(R Z6897 u70 70),(R Z1306 u93 93),(R Z1306 u93 93)⟩,(R u45 Z2332 45),Z3594⟩,⟨⟨Z500,(R Z5415 u126 126),Z500,Z500⟩,⟨Z1580,Z7580,Z1580,Z1580⟩,Z2626,Z3873⟩,⟨⟨Z883,(R (R Z5708 u93 93) u96 96),Z883,Z883⟩,Z1887,Z2958,(R Z4528 u93 93)⟩,⟨⟨Z1102,Z5854,Z1102,Z1102⟩,Z2155,Z3267,(R Z4965 u86 86)⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z5272 u96 96),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1365,(R Z6981 u70 70),Z1365,Z1365⟩,(R u109 (R u107 Z2420 107) 109),Z3671⟩,⟨⟨(R u107 Z556 107),(R (R (R Z5471 u86 86) u96 96) u126 126),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1618,Z7687,Z1618,Z1618⟩,(R u49 Z2694 49),(R Z4082 u96 96)⟩,⟨⟨Z970,(R Z5756 u96 96),Z970,Z970⟩,Z1966,Z3052,(R (R Z4581 u96 96) u126 126)⟩,⟨⟨Z1161,(R Z6718 u70 70),Z1161,Z1161⟩,(R u107 Z2228 107),Z3319,(R Z5004 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z5012 u96 96),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1169,(R Z6729 u70 70),Z1169,Z1169⟩,(R u107 Z2239 107),Z3339⟩,⟨⟨Z300,(R Z5283 u126 126),Z300,Z300⟩,⟨Z1407,Z7068,Z1407,Z1407⟩,Z2475,Z3680⟩,⟨⟨(R u16 Z576 16),(R Z5483 u86 86),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R u16 Z1631 16),Z7821,(R u16 Z1631 16),(R u16 Z1631 16)⟩,(R u113 Z2726 113),Z4102⟩,⟨⟨Z985,(R Z5762 u96 96),Z985,Z985⟩,Z1990,Z3073,Z4632⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z5034 u126 126),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1190,Z6808,Z1190,Z1190⟩,(R u107 Z2272 107),Z3500⟩,⟨⟨(R Z351 u72 72),(R Z5310 u126 126),(R Z351 u72 72),(R Z351 u72 72)⟩,⟨(R Z1434 u26 26),Z7411,(R Z1434 u26 26),(R Z1434 u26 26)⟩,(R u113 Z2512 113),Z3739⟩,⟨⟨(R u109 Z657 109),(R Z5546 u96 96),(R u109 Z657 109),(R u109 Z657 109)⟩,Z1779,(R u120 Z2822 120),(R Z4248 u126 126)⟩,⟨⟨Z1022,(R Z5782 u96 96),Z1022,Z1022⟩,Z2048,(R u45 Z3121 45),(R Z4732 u126 126)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z5193 u86 86),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u8 Z1218 8),Z6865,(R u8 Z1218 8),(R u8 Z1218 8)⟩,(R u109 Z2315 109),Z3546⟩,⟨⟨Z455,(R Z5374 u96 96),Z455,Z455⟩,⟨(R Z1488 u30 30),Z7489,(R Z1488 u30 30),(R Z1488 u30 30)⟩,(R u113 Z2556 113),Z3821⟩,⟨⟨(R u16 (R u8 Z794 8) 16),(R Z5669 u96 96),(R u16 (R u8 Z794 8) 16),(R u16 (R u8 Z794 8) 16)⟩,Z1858,(R u120 Z2886 120),(R Z4416 u126 126)⟩,⟨⟨Z1065,Z5829,Z1065,Z1065⟩,(R u120 Z2081 120),Z3237,Z4947⟩⟩,⟨⟨⟨(R Z192 u72 72),(R Z5248 u96 96),(R Z192 u72 72),(R Z192 u72 72)⟩,⟨(R u94 (R u90 Z1344 90) 94),(R Z6942 u70 70),(R u94 (R u90 Z1344 90) 94),(R u94 (R u90 Z1344 90) 94)⟩,(R u109 Z2357 109),Z3615⟩,⟨⟨(R u90 Z505 90),(R (R Z5444 u86 86) u96 96),(R u90 Z505 90),(R u90 Z505 90)⟩,⟨Z1585,Z7596,Z1585,Z1585⟩,(R u120 Z2659 120),Z3878⟩,⟨⟨(R Z932 u86 86),(R (R Z5714 u93 93) u96 96),(R Z932 u86 86),(R Z932 u86 86)⟩,(R u45 Z1904 45),(R u90 Z2988 90),(R (R Z4548 u93 93) u126 126)⟩,⟨⟨Z1114,(R Z5862 u126 126),Z1114,Z1114⟩,Z2202,Z3276,Z4976⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z5016 u96 96),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1177,Z6743,Z1177,Z1177⟩,(R u43 Z2243 43),Z3412⟩,⟨⟨(R u8 Z310 8),(R Z5290 u126 126),(R u8 Z310 8),(R u8 Z310 8)⟩,⟨Z1411,Z7078,Z1411,Z1411⟩,(R Z2485 u80 80),Z3707⟩,⟨⟨Z589,(R Z5494 u86 86),Z589,Z589⟩,(R u49 (R u1 Z1688 1) 49),Z2754,Z4120⟩,⟨⟨Z990,(R Z5767 u96 96),Z990,Z990⟩,(R Z1994 u70 70),Z3077,Z4664⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5039,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1194,Z6817,Z1194,Z1194⟩,(R u107 Z2276 107),Z3517⟩,⟨⟨(R u16 (R u8 Z358 8) 16),(R (R Z5316 u86 86) u93 93),(R u16 (R u8 Z358 8) 16),(R u16 (R u8 Z358 8) 16)⟩,⟨(R u90 Z1442 90),Z7419,(R u90 Z1442 90),(R u90 Z1442 90)⟩,(R u113 Z2518 113),Z3760⟩,⟨⟨Z750,Z5560,Z750,Z750⟩,Z1784,(R u120 Z2868 120),(R (R Z4330 u86 86) u96 96)⟩,⟨⟨Z1029,Z5790,Z1029,Z1029⟩,(R u8 Z2053 8),Z3169,(R Z4926 u93 93)⟩⟩,⟨⟨⟨(R u8 Z159 8),(R Z5208 u86 86),(R u8 Z159 8),(R u8 Z159 8)⟩,⟨Z1254,Z6872,Z1254,Z1254⟩,(R u109 Z2324 109),Z3559⟩,⟨⟨(R (R Z480 u14 14) u26 26),(R (R Z5380 u96 96) u126 126),(R (R Z480 u14 14) u26 26),(R (R Z480 u14 14) u26 26)⟩,⟨Z1573,Z7552,Z1573,Z1573⟩,(R u49 Z2578 49),Z3854⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5681,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,Z1870,(R u120 Z2890 120),Z4488⟩,⟨⟨(R Z1091 u86 86),Z5836,(R Z1091 u86 86),(R Z1091 u86 86)⟩,(R u120 Z2092 120),Z3258,(R (R Z4956 u86 86) u96 96)⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z5262 u93 93),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u94 (R u90 Z1350 90) 94),(R Z6963 u70 70),(R u94 (R u90 Z1350 90) 94),(R u94 (R u90 Z1350 90) 94)⟩,(R u109 (R u78 Z2364 78) 109),Z3639⟩,⟨⟨(R u43 Z531 43),(R (R Z5459 u86 86) u93 93),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1590,Z7628,Z1590,Z1590⟩,(R u120 Z2672 120),Z3882⟩,⟨⟨Z957,(R Z5738 u93 93),Z957,Z957⟩,(R u109 Z1925 109),(R u107 Z3031 107),(R Z4564 u96 96)⟩,⟨⟨Z1149,(R Z5872 u126 126),Z1149,Z1149⟩,(R u43 Z2213 43),(R u120 Z3295 120),Z4993⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5023,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1181,Z6783,Z1181,Z1181⟩,(R u43 Z2247 43),Z3462⟩,⟨⟨Z343,(R Z5296 u126 126),Z343,Z343⟩,⟨Z1420,Z7152,Z1420,Z1420⟩,(R u49 Z2495 49),Z3713⟩,⟨⟨Z615,(R (R Z5506 u86 86) u126 126),Z615,Z615⟩,(R u113 (R u65 Z1723 65) 113),Z2807,Z4220⟩,⟨⟨Z999,(R (R Z5772 u96 96) u126 126),Z999,Z999⟩,Z2017,Z3100,Z4676⟩⟩,⟨⟨⟨(R Z87 u70 70),(R Z5045 u126 126),(R Z87 u70 70),(R Z87 u70 70)⟩,⟨Z1202,Z6823,Z1202,Z1202⟩,(R u45 Z2300 45),Z3527⟩,⟨⟨(R u16 (R u8 Z364 8) 16),(R Z5320 u86 86),(R u16 (R u8 Z364 8) 16),(R u16 (R u8 Z364 8) 16)⟩,⟨(R u90 Z1453 90),Z7430,(R u90 Z1453 90),(R u90 Z1453 90)⟩,(R u49 Z2526 49),Z3767⟩,⟨⟨(R Z774 u80 80),Z5580,(R Z774 u80 80),(R Z774 u80 80)⟩,(R u43 Z1802 43),(R u120 Z2873 120),(R (R Z4362 u86 86) u126 126)⟩,⟨⟨Z1037,(R Z5814 u126 126),Z1037,Z1037⟩,Z2060,(R Z3182 u30 30),Z4930⟩⟩,⟨⟨⟨Z176,(R Z5216 u86 86),Z176,Z176⟩,⟨(R Z1278 u26 26),(R Z6888 u70 70),(R Z1278 u26 26),(R Z1278 u26 26)⟩,(R u109 Z2328 109),Z3582⟩,⟨⟨(R u90 (R u78 Z497 78) 90),Z5403,(R u90 (R u78 Z497 78) 90),(R u90 (R u78 Z497 78) 90)⟩,⟨Z1577,Z7574,Z1577,Z1577⟩,(R u113 Z2614 113),Z3861⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5699,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,Z1884,Z2942,(R (R Z4515 u93 93) u96 96)⟩,⟨⟨Z1098,(R Z5850 u126 126),Z1098,Z1098⟩,(R u109 (R u107 Z2139 107) 109),Z3263,(R Z4961 u86 86)⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z5269 u96 96),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1360,(R Z6970 u70 70),Z1360,Z1360⟩,(R u45 (R u43 Z2395 43) 45),Z3656⟩,⟨⟨(R u107 Z548 107),(R (R Z5467 u86 86) u96 96),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1615,Z7672,Z1615,Z1615⟩,(R u49 Z2682 49),Z3886⟩,⟨⟨Z962,(R Z5753 u96 96),Z962,Z962⟩,Z1949,(R u107 Z3042 107),(R Z4571 u96 96)⟩,⟨⟨Z1153,Z6474,Z1153,Z1153⟩,(R u43 Z2225 43),(R (R Z3313 u96 96) u126 126),(R Z5000 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z5028,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1185,Z6796,Z1185,Z1185⟩,(R u43 Z2252 43),Z3489⟩,⟨⟨(R Z347 u72 72),Z5302,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1430,Z7217,Z1430,Z1430⟩,(R u113 Z2506 113),Z3719⟩,⟨⟨(R u45 Z638 45),(R Z5537 u93 93),(R u45 Z638 45),(R u45 Z638 45)⟩,Z1768,(R u120 Z2817 120),Z4234⟩,⟨⟨Z1009,(R (R Z5777 u96 96) u126 126),Z1009,Z1009⟩,Z2029,Z3104,(R Z4704 u126 126)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z5050,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u8 Z1209 8),Z6842,(R u8 Z1209 8),(R u8 Z1209 8)⟩,(R u45 Z2310 45),Z3534⟩,⟨⟨(R u16 (R u8 Z370 8) 16),(R Z5326 u86 86),(R u16 (R u8 Z370 8) 16),(R u16 (R u8 Z370 8) 16)⟩,⟨(R Z1464 u96 96),Z7474,(R Z1464 u96 96),(R Z1464 u96 96)⟩,(R u113 Z2551 113),Z3793⟩,⟨⟨(R u16 Z783 16),(R Z5662 u93 93),(R u16 Z783 16),(R u16 Z783 16)⟩,Z1837,(R u120 Z2881 120),Z4392⟩,⟨⟨Z1042,Z5823,Z1042,Z1042⟩,Z2076,Z3220,(R Z4935 u126 126)⟩⟩,⟨⟨⟨(R Z188 u72 72),(R Z5221 u86 86),(R Z188 u72 72),(R Z188 u72 72)⟩,⟨(R u94 (R u90 Z1334 90) 94),(R Z6898 u70 70),(R u94 (R u90 Z1334 90) 94),(R u94 (R u90 Z1334 90) 94)⟩,(R u45 Z2334 45),Z3596⟩,⟨⟨(R u90 Z501 90),(R Z5424 u86 86),(R u90 Z501 90),(R u90 Z501 90)⟩,⟨Z1581,Z7589,Z1581,Z1581⟩,Z2628,Z3874⟩,⟨⟨(R Z904 u26 26),(R (R Z5709 u93 93) u96 96),(R Z904 u26 26),(R Z904 u26 26)⟩,Z1888,Z2963,(R Z4532 u93 93)⟩,⟨⟨Z1105,(R Z5855 u126 126),Z1105,Z1105⟩,Z2175,Z3268,Z4967⟩⟩,⟨⟨⟨(R u8 Z250 8),(R Z5274 u96 96),(R u8 Z250 8),(R u8 Z250 8)⟩,⟨Z1371,(R Z7021 u70 70),Z1371,Z1371⟩,(R u109 (R u107 Z2421 107) 109),Z3672⟩,⟨⟨(R u107 Z557 107),(R (R Z5472 u86 86) u96 96),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R (R Z1619 u93 93) u96 96),Z7747,(R (R Z1619 u93 93) u96 96),(R (R Z1619 u93 93) u96 96)⟩,(R u113 Z2708 113),(R Z4084 u96 96)⟩,⟨⟨Z971,(R Z5758 u96 96),Z971,Z971⟩,Z1967,Z3063,(R (R Z4583 u96 96) u126 126)⟩,⟨⟨Z1162,(R Z6719 u70 70),Z1162,Z1162⟩,(R u107 Z2229 107),Z3322,(R Z5006 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R Z5013 u96 96),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1172,(R Z6730 u70 70),Z1172,Z1172⟩,(R u107 Z2240 107),Z3366⟩,⟨⟨(R u8 Z304 8),Z5286,(R u8 Z304 8),(R u8 Z304 8)⟩,⟨Z1408,Z7069,Z1408,Z1408⟩,Z2482,Z3682⟩,⟨⟨(R u16 Z577 16),(R (R Z5486 u86 86) u126 126),(R u16 Z577 16),(R u16 Z577 16)⟩,⟨Z1632,Z7833,Z1632,Z1632⟩,Z2734,Z4104⟩,⟨⟨Z986,(R Z5763 u96 96),Z986,Z986⟩,(R Z1991 u70 70),Z3074,(R Z4644 u126 126)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z5035,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1191,Z6810,Z1191,Z1191⟩,(R u107 Z2273 107),Z3501⟩,⟨⟨(R u8 Z354 8),Z5311,(R u8 Z354 8),(R u8 Z354 8)⟩,⟨(R Z1437 u26 26),Z7413,(R Z1437 u26 26),(R Z1437 u26 26)⟩,(R u113 Z2513 113),Z3756⟩,⟨⟨(R u109 Z659 109),(R Z5548 u96 96),(R u109 Z659 109),(R u109 Z659 109)⟩,Z1780,(R u120 Z2823 120),Z4252⟩,⟨⟨Z1025,(R (R Z5786 u96 96) u126 126),Z1025,Z1025⟩,Z2049,(R u109 Z3143 109),Z4921⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z5198 u96 96),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1223 u56 56),Z6869,(R Z1223 u56 56),(R Z1223 u56 56)⟩,(R u109 Z2316 109),Z3553⟩,⟨⟨Z459,(R Z5376 u96 96),Z459,Z459⟩,⟨(R Z1489 u30 30),Z7491,(R Z1489 u30 30),(R Z1489 u30 30)⟩,(R u113 Z2557 113),Z3823⟩,⟨⟨(R u16 (R u8 Z795 8) 16),(R (R Z5670 u96 96) u126 126),(R u16 (R u8 Z795 8) 16),(R u16 (R u8 Z795 8) 16)⟩,Z1859,(R u120 Z2887 120),Z4420⟩,⟨⟨Z1068,(R Z5830 u126 126),Z1068,Z1068⟩,(R u120 Z2083 120),Z3238,(R Z4952 u86 86)⟩⟩,⟨⟨⟨(R Z193 u72 72),Z5253,(R Z193 u72 72),(R Z193 u72 72)⟩,⟨(R u94 (R u90 Z1345 90) 94),(R Z6945 u70 70),(R u94 (R u90 Z1345 90) 94),(R u94 (R u90 Z1345 90) 94)⟩,(R u109 (R u78 Z2359 78) 109),Z3616⟩,⟨⟨(R u43 Z522 43),(R Z5449 u86 86),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1586,Z7607,Z1586,Z1586⟩,(R u120 Z2665 120),Z3879⟩,⟨⟨Z936,(R (R (R Z5715 u93 93) u96 96) u126 126),Z936,Z936⟩,(R u45 Z1905 45),(R u43 Z3005 43),(R Z4552 u93 93)⟩,⟨⟨(R Z1116 u30 30),(R Z5866 u126 126),(R Z1116 u30 30),(R Z1116 u30 30)⟩,Z2203,Z3277,(R Z4977 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5018 u96 96),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1178,Z6745,Z1178,Z1178⟩,(R u43 Z2244 43),Z3417⟩,⟨⟨Z340,Z5291,Z340,Z340⟩,⟨Z1413,Z7101,Z1413,Z1413⟩,(R Z2486 u80 80),Z3708⟩,⟨⟨(R Z612 u80 80),(R Z5500 u86 86),(R Z612 u80 80),(R Z612 u80 80)⟩,(R u49 (R u1 Z1697 1) 49),(R u120 Z2763 120),(R Z4212 u93 93)⟩,⟨⟨Z991,(R Z5768 u96 96),Z991,Z991⟩,(R Z1995 u70 70),Z3078,(R Z4668 u126 126)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z5041,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1196,Z6819,Z1196,Z1196⟩,(R u107 Z2277 107),Z3519⟩,⟨⟨(R u8 Z359 8),(R (R Z5317 u86 86) u96 96),(R u8 Z359 8),(R u8 Z359 8)⟩,⟨(R u90 Z1443 90),Z7421,(R u90 Z1443 90),(R u90 Z1443 90)⟩,(R u113 Z2521 113),Z3762⟩,⟨⟨Z767,Z5572,Z767,Z767⟩,(R u43 Z1789 43),(R u120 Z2869 120),(R (R Z4332 u86 86) u96 96)⟩,⟨⟨Z1031,Z5795,Z1031,Z1031⟩,Z2054,Z3179,(R Z4927 u96 96)⟩⟩,⟨⟨⟨(R u8 Z160 8),(R Z5210 u86 86),(R u8 Z160 8),(R u8 Z160 8)⟩,⟨Z1267,Z6873,Z1267,Z1267⟩,(R u109 Z2325 109),Z3572⟩,⟨⟨(R Z483 u26 26),(R Z5381 u96 96),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨Z1574,Z7568,Z1574,Z1574⟩,(R u49 Z2579 49),Z3858⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5682,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,Z1873,(R u120 Z2891 120),Z4494⟩,⟨⟨(R (R Z1093 u86 86) u93 93),(R Z5837 u126 126),(R (R Z1093 u86 86) u93 93),(R (R Z1093 u86 86) u93 93)⟩,(R Z2097 u72 72),Z3260,(R Z4957 u86 86)⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z5263 u93 93),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u94 (R u90 Z1351 90) 94),(R Z6964 u70 70),(R u94 (R u90 Z1351 90) 94),(R u94 (R u90 Z1351 90) 94)⟩,(R u45 (R u43 Z2383 43) 45),Z3652⟩,⟨⟨(R u107 Z542 107),(R (R Z5464 u86 86) u96 96),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1591,Z7646,Z1591,Z1591⟩,(R u120 Z2673 120),Z3883⟩,⟨⟨Z958,(R Z5744 u93 93),Z958,Z958⟩,(R u109 Z1930 109),(R u107 Z3033 107),(R Z4568 u96 96)⟩,⟨⟨Z1150,Z5982,Z1150,Z1150⟩,(R u43 Z2214 43),Z3296,Z4994⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z5024,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1182,Z6787,Z1182,Z1182⟩,(R u43 Z2248 43),Z3463⟩,⟨⟨Z344,Z5298,Z344,Z344⟩,⟨Z1421,Z7159,Z1421,Z1421⟩,(R u49 Z2496 49),Z3715⟩,⟨⟨(R Z616 u80 80),(R Z5507 u86 86),(R Z616 u80 80),(R Z616 u80 80)⟩,Z1731,(R Z2809 u56 56),Z4224⟩,⟨⟨Z1000,(R Z5773 u96 96),Z1000,Z1000⟩,Z2018,Z3101,Z4698⟩⟩,⟨⟨⟨Z88,Z5046,Z88,Z88⟩,⟨Z1203,Z6825,Z1203,Z1203⟩,(R u45 Z2301 45),Z3528⟩,⟨⟨(R u8 Z366 8),(R Z5322 u86 86),(R u8 Z366 8),(R u8 Z366 8)⟩,⟨(R u90 Z1454 90),Z7432,(R u90 Z1454 90),(R u90 Z1454 90)⟩,(R u49 Z2529 49),Z3769⟩,⟨⟨(R Z775 u80 80),(R Z5584 u126 126),(R Z775 u80 80),(R Z775 u80 80)⟩,(R u107 Z1815 107),(R u120 Z2875 120),(R (R Z4364 u86 86) u126 126)⟩,⟨⟨Z1039,Z5815,Z1039,Z1039⟩,(R u8 Z2062 8),(R Z3183 u30 30),Z4931⟩⟩,⟨⟨⟨Z181,(R Z5217 u86 86),Z181,Z181⟩,⟨(R Z1279 u26 26),(R Z6895 u70 70),(R Z1279 u26 26),(R Z1279 u26 26)⟩,(R u45 Z2330 45),Z3589⟩,⟨⟨(R u78 Z498 78),Z5409,(R u78 Z498 78),(R u78 Z498 78)⟩,⟨Z1578,Z7576,Z1578,Z1578⟩,(R u113 Z2616 113),Z3866⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z5700 u126 126),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,Z1885,Z2946,(R (R Z4516 u93 93) u96 96)⟩,⟨⟨Z1099,Z5851,Z1099,Z1099⟩,(R u109 (R u107 Z2140 107) 109),Z3264,(R Z4963 u86 86)⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z5270 u96 96),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1361,(R Z6976 u70 70),Z1361,Z1361⟩,(R u109 (R u107 Z2409 107) 109),Z3658⟩,⟨⟨(R u107 Z551 107),(R (R Z5468 u86 86) u96 96),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1616,Z7683,Z1616,Z1616⟩,(R u49 Z2687 49),Z4056⟩,⟨⟨Z967,(R Z5754 u96 96),Z967,Z967⟩,Z1964,(R u107 Z3044 107),(R Z4572 u96 96)⟩,⟨⟨Z1159,Z6490,Z1159,Z1159⟩,(R u107 Z2226 107),Z3317,(R (R Z5002 u93 93) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z5030,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1186,Z6798,Z1186,Z1186⟩,(R u107 Z2269 107),Z3491⟩,⟨⟨(R Z348 u72 72),Z5304,(R Z348 u72 72),(R Z348 u72 72)⟩,⟨Z1431,Z7219,Z1431,Z1431⟩,(R u113 Z2507 113),Z3733⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(R Z5543 u96 96),(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,Z1772,(R u120 Z2818 120),Z4236⟩,⟨⟨Z1016,(R Z5778 u96 96),Z1016,Z1016⟩,Z2043,Z3105,Z4708⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z5054 u126 126),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1212,Z6857,Z1212,Z1212⟩,(R u45 Z2311 45),Z3536⟩,⟨⟨(R u16 (R u8 Z371 8) 16),Z5335,(R u16 (R u8 Z371 8) 16),(R u16 (R u8 Z371 8) 16)⟩,⟨Z1477,Z7475,Z1477,Z1477⟩,(R u113 Z2552 113),Z3794⟩,⟨⟨(R u16 (R u8 Z785 8) 16),(R Z5664 u96 96),(R u16 (R u8 Z785 8) 16),(R u16 (R u8 Z785 8) 16)⟩,Z1849,(R u120 Z2882 120),Z4400⟩,⟨⟨Z1044,Z5825,Z1044,Z1044⟩,Z2077,Z3232,Z4936⟩⟩,⟨⟨⟨(R Z189 u72 72),(R Z5225 u96 96),(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R u94 (R u90 Z1338 90) 94),(R Z6933 u70 70),(R u94 (R u90 Z1338 90) 94),(R u94 (R u90 Z1338 90) 94)⟩,(R u45 Z2335 45),Z3606⟩,⟨⟨(R u90 (R u78 Z502 78) 90),(R Z5426 u86 86),(R u90 (R u78 Z502 78) 90),(R u90 (R u78 Z502 78) 90)⟩,⟨Z1582,Z7590,Z1582,Z1582⟩,Z2648,Z3875⟩,⟨⟨(R Z905 u26 26),(R (R Z5710 u93 93) u96 96),(R Z905 u26 26),(R Z905 u26 26)⟩,Z1889,(R Z2970 u26 26),(R Z4534 u93 93)⟩,⟨⟨Z1107,Z5856,Z1107,Z1107⟩,Z2176,Z3270,(R Z4969 u96 96)⟩⟩,⟨⟨⟨(R u8 Z251 8),(R (R Z5275 u96 96) u126 126),(R u8 Z251 8),(R u8 Z251 8)⟩,⟨Z1383,(R Z7022 u70 70),Z1383,Z1383⟩,Z2435,Z3675⟩,⟨⟨(R u107 Z558 107),(R Z5473 u86 86),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R (R Z1620 u93 93) u96 96),Z7799,(R (R Z1620 u93 93) u96 96),(R (R Z1620 u93 93) u96 96)⟩,(R u113 Z2714 113),Z4088⟩,⟨⟨Z980,(R (R Z5759 u96 96) u126 126),Z980,Z980⟩,Z1968,Z3065,(R (R Z4584 u96 96) u126 126)⟩,⟨⟨Z1164,(R Z6721 u70 70),Z1164,Z1164⟩,(R u107 Z2230 107),Z3323,(R Z5007 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z5014 u96 96),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1175,Z6736,Z1175,Z1175⟩,(R u107 Z2241 107),Z3393⟩,⟨⟨(R u8 Z308 8),Z5287,(R u8 Z308 8),(R u8 Z308 8)⟩,⟨Z1409,Z7076,Z1409,Z1409⟩,(R Z2483 u80 80),Z3683⟩,⟨⟨Z579,(R Z5489 u86 86),Z579,Z579⟩,(R u16 Z1644 16),Z2743,Z4110⟩,⟨⟨Z988,(R Z5765 u96 96),Z988,Z988⟩,(R Z1992 u70 70),Z3075,Z4652⟩⟩,⟨⟨⟨(R u1 Z44 1),Z5036,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1192,Z6812,Z1192,Z1192⟩,(R u107 Z2274 107),Z3503⟩,⟨⟨(R u16 (R u8 Z355 8) 16),(R Z5313 u86 86),(R u16 (R u8 Z355 8) 16),(R u16 (R u8 Z355 8) 16)⟩,⟨(R Z1439 u26 26),Z7415,(R Z1439 u26 26),(R Z1439 u26 26)⟩,(R u113 Z2515 113),Z3758⟩,⟨⟨(R (R u78 (R Z719 u70 70) 78) u80 80),(R (R Z5549 u96 96) u126 126),(R (R u78 (R Z719 u70 70) 78) u80 80),(R (R u78 (R Z719 u70 70) 78) u80 80)⟩,Z1781,Z2833,(R Z4276 u96 96)⟩,⟨⟨Z1027,(R Z5787 u96 96),Z1027,Z1027⟩,Z2050,(R u109 Z3145 109),(R Z4922 u86 86)⟩⟩,⟨⟨⟨Z141,Z5199,Z141,Z141⟩,⟨(R u120 Z1234 120),Z6870,(R u120 Z1234 120),(R u120 Z1234 120)⟩,(R u109 Z2317 109),Z3555⟩,⟨⟨Z463,(R Z5377 u96 96),Z463,Z463⟩,⟨(R Z1490 u30 30),Z7493,(R Z1490 u30 30),(R Z1490 u30 30)⟩,(R u113 Z2558 113),Z3830⟩,⟨⟨(R u16 Z796 16),(R Z5671 u96 96),(R u16 Z796 16),(R u16 Z796 16)⟩,Z1862,(R u120 Z2888 120),(R Z4472 u93 93)⟩,⟨⟨(R (R Z1089 u86 86) u93 93),Z5831,(R (R Z1089 u86 86) u93 93),(R (R Z1089 u86 86) u93 93)⟩,(R u120 Z2087 120),Z3252,(R Z4954 u86 86)⟩⟩,⟨⟨⟨Z194,Z5257,Z194,Z194⟩,⟨(R u94 (R u90 Z1346 90) 94),(R Z6953 u70 70),(R u94 (R u90 Z1346 90) 94),(R u94 (R u90 Z1346 90) 94)⟩,(R u109 Z2360 109),Z3619⟩,⟨⟨(R u43 Z525 43),(R Z5451 u86 86),(R u43 Z525 43),(R u43 Z525 43)⟩,⟨Z1587,Z7608,Z1587,Z1587⟩,Z2669,Z3880⟩,⟨⟨Z941,(R (R Z5716 u93 93) u96 96),Z941,Z941⟩,Z1913,(R u43 Z3009 43),(R Z4556 u96 96)⟩,⟨⟨(R Z1119 u30 30),Z5867,(R Z1119 u30 30),(R Z1119 u30 30)⟩,Z2204,Z3280,(R Z4991 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z5019 u96 96) u126 126),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1179,Z6751,Z1179,Z1179⟩,(R u43 Z2245 43),Z3439⟩,⟨⟨Z341,Z5292,Z341,Z341⟩,⟨Z1418,Z7105,Z1418,Z1418⟩,(R u49 Z2490 49),Z3710⟩,⟨⟨(R Z613 u80 80),(R (R Z5501 u86 86) u126 126),(R Z613 u80 80),(R Z613 u80 80)⟩,(R u113 (R u65 Z1714 65) 113),(R u120 Z2772 120),(R Z4214 u96 96)⟩,⟨⟨Z992,(R Z5769 u96 96),Z992,Z992⟩,Z2002,Z3092,Z4672⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5042,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1199,Z6821,Z1199,Z1199⟩,(R u107 Z2278 107),Z3521⟩,⟨⟨(R u8 Z360 8),(R Z5318 u86 86),(R u8 Z360 8),(R u8 Z360 8)⟩,⟨Z1447,Z7422,Z1447,Z1447⟩,Z2522,Z3763⟩,⟨⟨(R Z772 u80 80),Z5578,(R Z772 u80 80),(R Z772 u80 80)⟩,(R u43 Z1792 43),(R u120 Z2870 120),(R Z4350 u86 86)⟩,⟨⟨Z1034,(R Z5809 u126 126),Z1034,Z1034⟩,(R u8 Z2056 8),(R Z3180 u30 30),Z4928⟩⟩,⟨⟨⟨Z161,(R (R Z5211 u86 86) u93 93),Z161,Z161⟩,⟨(R Z1275 u26 26),(R Z6886 u70 70),(R Z1275 u26 26),(R Z1275 u26 26)⟩,(R u109 Z2326 109),Z3575⟩,⟨⟨(R u90 (R u78 Z491 78) 90),Z5391,(R u90 (R u78 Z491 78) 90),(R u90 (R u78 Z491 78) 90)⟩,⟨Z1575,Z7570,Z1575,Z1575⟩,(R u49 Z2588 49),Z3859⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z5686,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,Z1876,(R u120 Z2892 120),Z4496⟩,⟨⟨(R Z1094 u93 93),Z5844,(R Z1094 u93 93),(R Z1094 u93 93)⟩,(R u45 (R u43 Z2103 43) 45),Z3261,(R Z4958 u86 86)⟩⟩,⟨⟨⟨Z218,(R Z5267 u93 93),Z218,Z218⟩,⟨(R u94 (R u90 Z1352 90) 94),(R Z6965 u70 70),(R u94 (R u90 Z1352 90) 94),(R u94 (R u90 Z1352 90) 94)⟩,(R u45 (R u43 Z2393 43) 45),Z3653⟩,⟨⟨(R u107 Z545 107),(R (R Z5465 u86 86) u96 96),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1592,Z7663,Z1592,Z1592⟩,Z2678,Z3884⟩,⟨⟨Z959,(R (R Z5745 u93 93) u126 126),Z959,Z959⟩,(R u109 Z1931 109),(R u107 Z3035 107),(R Z4569 u96 96)⟩,⟨⟨Z1151,Z6302,Z1151,Z1151⟩,(R u43 Z2216 43),(R u120 Z3298 120),Z4996⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z5026,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1183,Z6793,Z1183,Z1183⟩,(R u43 Z2250 43),Z3464⟩,⟨⟨Z345,Z5300,Z345,Z345⟩,⟨Z1422,Z7160,Z1422,Z1422⟩,(R u49 Z2500 49),Z3716⟩,⟨⟨(R Z617 u80 80),(R (R Z5508 u86 86) u126 126),(R Z617 u80 80),(R Z617 u80 80)⟩,Z1742,(R u120 Z2815 120),Z4228⟩,⟨⟨Z1004,(R Z5774 u96 96),Z1004,Z1004⟩,Z2020,Z3102,Z4700⟩⟩,⟨⟨⟨(R u1 Z91 1),Z5048,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u8 Z1204 8),Z6827,(R u8 Z1204 8),(R u8 Z1204 8)⟩,(R u45 Z2306 45),Z3531⟩,⟨⟨(R u16 (R u8 Z367 8) 16),(R Z5324 u86 86),(R u16 (R u8 Z367 8) 16),(R u16 (R u8 Z367 8) 16)⟩,⟨(R u90 Z1455 90),Z7433,(R u90 Z1455 90),(R u90 Z1455 90)⟩,(R u49 Z2530 49),Z3773⟩,⟨⟨Z776,(R (R Z5653 u93 93) u96 96),Z776,Z776⟩,(R u107 Z1827 107),(R u120 Z2879 120),(R Z4384 u96 96)⟩,⟨⟨Z1040,(R Z5816 u126 126),Z1040,Z1040⟩,(R u8 Z2064 8),(R Z3184 u30 30),Z4932⟩⟩,⟨⟨⟨Z182,(R Z5219 u86 86),Z182,Z182⟩,⟨(R u90 Z1283 90),(R Z6896 u70 70),(R u90 Z1283 90),(R u90 Z1283 90)⟩,(R u45 Z2331 45),Z3591⟩,⟨⟨(R u90 Z499 90),(R Z5410 u126 126),(R u90 Z499 90),(R u90 Z499 90)⟩,⟨Z1579,Z7577,Z1579,Z1579⟩,(R u113 Z2617 113),Z3868⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5701,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,Z1886,Z2952,(R Z4520 u93 93)⟩,⟨⟨Z1101,(R Z5852 u126 126),Z1101,Z1101⟩,(R u109 (R u107 Z2141 107) 109),Z3265,(R (R Z4964 u86 86) u126 126)⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z5271 u96 96),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1362,(R Z6978 u70 70),Z1362,Z1362⟩,(R u109 (R u107 Z2419 107) 109),Z3665⟩,⟨⟨(R u107 Z554 107),(R (R Z5470 u86 86) u96 96),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1617,Z7684,Z1617,Z1617⟩,(R u49 Z2688 49),(R Z4080 u93 93)⟩,⟨⟨Z969,(R Z5755 u96 96),Z969,Z969⟩,Z1965,Z3047,(R Z4580 u96 96)⟩,⟨⟨Z1160,(R Z6716 u70 70),Z1160,Z1160⟩,(R u107 Z2227 107),Z3318,(R Z5003 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z5031,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1188,Z6800,Z1188,Z1188⟩,(R u107 Z2270 107),Z3496⟩,⟨⟨(R Z349 u72 72),(R Z5305 u126 126),(R Z349 u72 72),(R Z349 u72 72)⟩,⟨Z1432,Z7237,Z1432,Z1432⟩,(R u113 Z2509 113),Z3735⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R Z5544 u96 96),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,Z1775,(R u120 Z2820 120),Z4244⟩,⟨⟨Z1018,(R Z5780 u96 96),Z1018,Z1018⟩,Z2046,(R u45 Z3108 45),(R Z4724 u126 126)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z5055,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u8 Z1213 8),Z6863,(R u8 Z1213 8),(R u8 Z1213 8)⟩,(R u45 Z2312 45),Z3538⟩,⟨⟨(R u8 Z376 8),Z5358,(R u8 Z376 8),(R u8 Z376 8)⟩,⟨Z1483,Z7484,Z1483,Z1483⟩,(R u113 Z2553 113),Z3800⟩,⟨⟨(R u16 (R u8 Z786 8) 16),(R Z5666 u96 96),(R u16 (R u8 Z786 8) 16),(R u16 (R u8 Z786 8) 16)⟩,Z1853,(R u120 Z2883 120),Z4404⟩,⟨⟨Z1050,(R Z5826 u126 126),Z1050,Z1050⟩,(R u120 Z2078 120),Z3234,(R Z4937 u86 86)⟩⟩,⟨⟨⟨(R Z190 u72 72),Z5230,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R u94 (R u90 Z1339 90) 94),(R Z6934 u70 70),(R u94 (R u90 Z1339 90) 94),(R u94 (R u90 Z1339 90) 94)⟩,(R u45 Z2337 45),Z3613⟩,⟨⟨(R u78 Z503 78),(R Z5428 u86 86),(R u78 Z503 78),(R u78 Z503 78)⟩,⟨Z1583,Z7592,Z1583,Z1583⟩,(R Z2650 u56 56),Z3876⟩,⟨⟨(R Z907 u26 26),(R (R Z5711 u93 93) u96 96),(R Z907 u26 26),(R Z907 u26 26)⟩,Z1890,(R u90 Z2976 90),(R Z4536 u93 93)⟩,⟨⟨Z1108,(R Z5860 u126 126),Z1108,Z1108⟩,Z2177,Z3271,Z4973⟩⟩,⟨⟨⟨(R u8 Z260 8),(R Z5276 u96 96),(R u8 Z260 8),(R u8 Z260 8)⟩,⟨Z1385,(R Z7023 u70 70),Z1385,Z1385⟩,(R u16 Z2455 16),Z3677⟩,⟨⟨Z565,(R Z5476 u86 86),Z565,Z565⟩,⟨(R (R Z1621 u93 93) u96 96),Z7818,(R (R Z1621 u93 93) u96 96),(R (R Z1621 u93 93) u96 96)⟩,(R u113 Z2720 113),Z4092⟩,⟨⟨Z983,(R Z5760 u96 96),Z983,Z983⟩,Z1969,Z3067,(R Z4588 u96 96)⟩,⟨⟨Z1165,(R Z6725 u70 70),Z1165,Z1165⟩,(R u107 Z2232 107),Z3325,(R (R Z5010 u93 93) u126 126)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p17502 ok17502)
