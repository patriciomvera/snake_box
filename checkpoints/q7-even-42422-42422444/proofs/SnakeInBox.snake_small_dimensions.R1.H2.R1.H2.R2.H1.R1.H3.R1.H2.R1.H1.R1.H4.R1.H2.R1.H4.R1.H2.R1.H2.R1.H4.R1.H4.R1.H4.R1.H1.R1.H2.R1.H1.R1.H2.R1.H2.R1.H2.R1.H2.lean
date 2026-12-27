import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1
import Mathlib
namespace Q7.Orbit123555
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
def fstPort (b : Bool) : Nat := if b then 0 else 61
def sndPort (b : Bool) : Nat := if b then 6 else 56
def common (b : Bool) : List Nat := if b then [2,4] else [57,60]
def exclL (b : Bool) : List Nat := if b then [1,8,16,32] else [29,45,53,63]
def exclR (b : Bool) : List Nat := if b then [7,14,22,38] else [24,40,48,58]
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
    (degree : ∀ p ∈ [0,61,6,56], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit123555
namespace Q7.Orbit123555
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

end Q7.Orbit123555
namespace Cert123555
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
end Cert123555
namespace Cert123555
open Q7.Orbit123555
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,61,6,56]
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
  if b then [11,13,19,21,25,26,28,31,35,37,41,42,44,47,49,50,52,55,59,62]
  else [3,5,9,10,12,15,17,18,20,23,27,30,33,34,36,39,43,46,51,54]
def which (s t x : Nat) := if x = 2 ∨ x = 57 then s else t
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
end Cert123555
namespace Q7.Orbit123555
open Cert123555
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
end Q7.Orbit123555
namespace Q7.Orbit123555
open Cert123555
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
end Q7.Orbit123555
namespace Q7.Orbit123555
open Cert123555
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 61 6 56 = [1,2,3,5,5,5] := by decide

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
end Q7.Orbit123555
namespace Q7.Orbit123555
open Cert123555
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,61,6,56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit123555
open Q7.Orbit123555 Cert123555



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
private def s9524 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 3391803) (lf 1053965465221333064) (lf 9518817198302440767492)) (node (lf 62125695672337) (lf 128654940913716) (lf 81366679191564) (lf 62125695672337)) (node (lf 57729796874249) (lf 139646433132568) (lf 57729796874249) (lf 57729796874249)) (node (lf 66528037642281) (lf 98961818550324) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 1474709) (lf 3391851) (lf 123151745466452) (lf 1474709)) (node (lf 991285) (lf 15033172052) (lf 855780690384781338) (lf 991285)) (node (lf 53332287348761) (lf 7527082315773431414812) (lf 53332287348761) (lf 53332287348761)) (node (lf 1974445) (lf 8053653562) (lf 1974445) (lf 1974445))) (node (node (lf 2885984291) (lf 3408255) (lf 9372026976508780085344) (lf 2885984291)) (node (lf 17047224511) (lf 85766739034136) (lf 1044939574134521918) (lf 17047224511)) (node (lf 696349) (lf 9372026939125384740892) (lf 696349) (lf 696349)) (node (lf 1657386792662138928) (lf 8265060184905422045248) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 32438613270563) (lf 123155772080156) (lf 855775192826560520) (lf 32438613270563)) (node (lf 15302492357) (lf 1080969471201902616) (lf 15302492357) (lf 15302492357)) (node (lf 15973810407) (lf 7527136367765052981292) (lf 15973810407) (lf 15973810407)) (node (lf 3195139) (lf 9371999937318829768768) (lf 3195139) (lf 3195139)))) (node (node (node (lf 581639) (lf 3547567) (lf 1080989262411497544) (lf 581639)) (node (lf 131954281685164) (lf 13690830906) (lf 855774093314916364) (lf 131954281685164)) (node (lf 5167996941) (lf 131948912230424) (lf 5167996941) (lf 5167996941)) (node (lf 131957033566376) (lf 105557948629050) (lf 131957033566376) (lf 131957033566376))) (node (node (lf 18143888236565) (lf 3457393) (lf 125352379449428) (lf 18143888236565)) (node (lf 335897) (lf 17046683732) (lf 8781695105466144456742) (lf 335897)) (node (lf 53332287332425) (lf 864776895999770652) (lf 53332287332425) (lf 53332287332425)) (node (lf 1957999) (lf 131948912214074) (lf 1957999) (lf 1957999))) (node (node (lf 88253503491431971867082756) (lf 11543085080) (lf 104457765486600) (lf 88253503491431971867082756)) (node (lf 12953567408) (lf 92367030124568) (lf 1044942872669372484) (lf 12953567408)) (node (lf 2080992) (lf 92367030386728) (lf 2080992) (lf 2080992)) (node (lf 203417570787378) (lf 1026926274868314176) (lf 203417570787378) (lf 203417570787378))) (node (node (lf 10994520702001000833058) (lf 139648446742556) (lf 104457765732360) (lf 10994520702001000833058)) (node (lf 57729259987013) (lf 5771952152) (lf 57729259987013) (lf 57729259987013)) (node (lf 66527500755045) (lf 94563637723180) (lf 66527500755045) (lf 66527500755045)) (node (lf 3211529) (lf 1026932871938015304) (lf 3211529) (lf 3211529)))) (node (node (node (lf 9961593105864873607174) (lf 3260747) (lf 128650914381896) (lf 9961593105864873607174)) (node (lf 1482916) (lf 983098) (lf 1044939574134423564) (lf 1482916)) (node (lf 131956429430988) (lf 123153356161048) (lf 131956429430988) (lf 131956429430988)) (node (lf 1630361895557480490) (lf 1053947873035026490) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 10738704532) (lf 3375481) (lf 1144042956669141076) (lf 10738704532)) (node (lf 8120705049) (lf 15301804132) (lf 104459510726698) (lf 8120705049)) (node (lf 66526426865689) (lf 85767544700956) (lf 66526426865689) (lf 66526426865689)) (node (lf 110621361574202983892762670) (lf 1080987063388209210) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 1376423) (lf 688152) (lf 104457765568520) (lf 1376423)) (node (lf 55530236715075) (lf 98961818288152) (lf 127550328864838) (lf 55530236715075)) (node (lf 1876069) (lf 8855464068462118993960) (lf 1876069) (lf 1876069)) (node (lf 8523800663) (lf 1144019866924777536) (lf 8523800663) (lf 8523800663))) (node (node (lf 24741897609229) (lf 126455112319016) (lf 104458571202568) (lf 24741897609229)) (node (lf 48933166964745) (lf 8053653528) (lf 48933166964745) (lf 48933166964745)) (node (lf 66527500754985) (lf 1144008871808499756) (lf 66527500754985) (lf 66527500754985)) (node (lf 3277083) (lf 123151745450056) (lf 3277083) (lf 3277083)))) (node (node (node (lf 5436219409) (lf 3318163) (lf 112158239785036) (lf 5436219409)) (node (lf 516119) (lf 16107044936) (lf 855780690384781334) (lf 516119)) (node (lf 48934106603593) (lf 774704902646890524) (lf 48934106603593) (lf 48934106603593)) (node (lf 1925325) (lf 123151745351738) (lf 1925325) (lf 1925325))) (node (node (lf 123708011454621) (lf 3219847) (lf 9371972933313251541088) (lf 123708011454621)) (node (lf 4362592315) (lf 131957099724906) (lf 855780691190202416) (lf 4362592315)) (node (lf 794709) (lf 85769960620060) (lf 794709) (lf 794709)) (node (lf 139654084813034) (lf 105558754000960) (lf 139654084813034) (lf 139654084813034))) (node (node (lf 97318121824421) (lf 98966515908636) (lf 4697833480) (lf 97318121824421)) (node (lf 55531042086981) (lf 105557948629016) (lf 55531042086981) (lf 55531042086981)) (node (lf 1603338648727093284) (lf 810742496564248620) (lf 1603338648727093284) (lf 1603338648727093284)) (node (lf 1720444884563640382) (lf 8855446067257749012544) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 4228243499) (lf 98967589650476) (lf 114354578571272) (lf 4228243499)) (node (lf 44535120437257) (lf 125351037141016) (lf 44535120437257) (lf 44535120437257)) (node (lf 66527500738633) (lf 8265006135112823734324) (lf 66527500738633) (lf 66527500738633)) (node (lf 3195179) (lf 8053751880) (lf 3195179) (lf 3195179))))) (node (node (node (node (lf 872488965) (lf 3473723) (lf 1080987063388209224) (lf 872488965)) (node (lf 91880723694654925561987088) (lf 12080578612) (lf 2818752524) (lf 91880723694654925561987088)) (node (lf 57730333745161) (lf 123151745466392) (lf 57730333745161) (lf 57730333745161)) (node (lf 62129453998121) (lf 1008905279020630068) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 1270031589472165906) (lf 3457387) (lf 131948912230484) (lf 1270031589472165906)) (node (lf 532521) (lf 15704342612) (lf 855774093852000292) (lf 532521)) (node (lf 66526426882121) (lf 810733700471226396) (lf 66526426882121) (lf 66526426882121)) (node (lf 1876173) (lf 139646433034298) (lf 1876173) (lf 1876173))) (node (node (lf 1351717) (lf 3473791) (lf 8855473108646722584676) (lf 1351717)) (node (lf 17047224511) (lf 1053928081825431576) (lf 8781695118660283990078) (lf 17047224511)) (node (lf 630813) (lf 864783493069537320) (lf 630813) (lf 630813)) (node (lf 1657386792259289136) (lf 8633995066380284166208) (lf 1657386792259289136) (lf 1657386792259289136))) (node (node (lf 58827831877675) (lf 128653330300956) (lf 91264431472648) (lf 58827831877675)) (node (lf 98531217785703672605851654) (lf 105561169854488) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 130857454854310) (lf 864785692092792876) (lf 130857454854310) (lf 130857454854310)) (node (lf 3293443) (lf 1144019866925072448) (lf 3293443) (lf 3293443)))) (node (node (node (lf 79791760605864921497911300) (lf 3162439) (lf 125352379449416) (lf 79791760605864921497911300)) (node (lf 3959857203) (lf 688186) (lf 104457765732364) (lf 3959857203)) (node (lf 5302214727) (lf 8053768216) (lf 5302214727) (lf 5302214727)) (node (lf 1925227) (lf 918839882200645690) (lf 1925227) (lf 1925227))) (node (node (lf 18143888236557) (lf 3482023) (lf 1144039658134208596) (lf 18143888236557)) (node (lf 991273) (lf 15033368672) (lf 855780690384781354) (lf 991273)) (node (lf 66526963769429) (lf 8265006121918684200988) (lf 66526963769429) (lf 66526963769429)) (node (lf 62129856929895) (lf 8053751866) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 99517413531813) (lf 12080021528) (lf 4697718792) (lf 99517413531813)) (node (lf 12953567392) (lf 94563771711512) (lf 936856480538820676) (lf 12953567392)) (node (lf 15101198496) (lf 92367030485032) (lf 15101198496) (lf 15101198496)) (node (lf 8523817079) (lf 1053947873035190336) (lf 8523817079) (lf 8523817079))) (node (node (lf 1417261) (lf 94569274638376) (lf 4697964552) (lf 1417261)) (node (lf 40136939708425) (lf 123151745351704) (lf 40136939708425) (lf 40136939708425)) (node (lf 57731273498697) (lf 1026915279752036396) (lf 57731273498697) (lf 57731273498697)) (node (lf 3211535) (lf 112158239719496) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1140957193) (lf 3342667) (lf 1144042956669141064) (lf 1140957193)) (node (lf 1482900) (lf 12885884992) (lf 81366679240724) (lf 1482900)) (node (lf 16107839692) (lf 1144039658134208536) (lf 16107839692) (lf 16107839692)) (node (lf 1949931) (lf 105561169854522) (lf 1949931) (lf 1949931))) (node (node (lf 1310877) (lf 3408249) (lf 1144046255204073556) (lf 1310877)) (node (lf 34638576050203) (lf 128658296356966) (lf 1044939574134423594) (lf 34638576050203)) (node (lf 66526963769417) (lf 85767678918684) (lf 66526963769417) (lf 66526963769417)) (node (lf 140203907735783) (lf 123153356161082) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 1884327) (lf 15033171992) (lf 4697800712) (lf 1884327)) (node (lf 46734412161093) (lf 105557411708952) (lf 1044949469739286608) (lf 46734412161093)) (node (lf 57731139018789) (lf 1026913082071089192) (lf 57731139018789) (lf 57731139018789)) (node (lf 1040503) (lf 1053947873035206720) (lf 1040503) (lf 1040503))) (node (node (lf 1351106279510458404) (lf 128654135607336) (lf 107756837699592) (lf 1351106279510458404)) (node (lf 57729259986953) (lf 139646433034264) (lf 57729259986953) (lf 57729259986953)) (node (lf 66528037642341) (lf 8855446056262632734764) (lf 66528037642341) (lf 66528037642341)) (node (lf 3326235) (lf 125351037141064) (lf 3326235) (lf 3326235)))) (node (node (node (lf 1812127763) (lf 3375461) (lf 1008918474770874444) (lf 1812127763)) (node (lf 319511) (lf 983112) (lf 104459510726678) (lf 319511)) (node (lf 66526426882133) (lf 8855211860285916020764) (lf 66526426882133) (lf 66526426882133)) (node (lf 1925293) (lf 125351037042746) (lf 1925293) (lf 1925293))) (node (node (lf 12886220956) (lf 3416479) (lf 8855491120846208843872) (lf 12886220956)) (node (lf 8523358271) (lf 15704457322) (lf 8560145030894435418160) (lf 8523358271)) (node (lf 794701) (lf 1144000075715379228) (lf 794701) (lf 794701)) (node (lf 139654084813030) (lf 105561169920064) (lf 139654084813030) (lf 139654084813030))) (node (node (lf 128104447402149) (lf 10469457948) (lf 855774093314916360) (lf 128104447402149)) (node (lf 15302492357) (lf 105558753935384) (lf 15302492357) (lf 15302492357)) (node (lf 1892455) (lf 8264952087519248678956) (lf 1892455) (lf 1892455)) (node (lf 210015244697662) (lf 1008911877701107776) (lf 210015244697662) (lf 210015244697662))) (node (node (lf 7449468971) (lf 131952938975276) (lf 5906153480) (lf 7449468971)) (node (lf 48933166948361) (lf 128649974677528) (lf 48933166948361) (lf 48933166948361)) (node (lf 66527500738601) (lf 98961684234292) (lf 66527500738601) (lf 66527500738601)) (node (lf 3522861) (lf 139646433132616) (lf 3522861) (lf 3522861))))) (node (node (node (node (lf 2483134469) (lf 3522875) (lf 123153356161096) (lf 2483134469)) (node (lf 106114751766697) (lf 12885426234) (lf 2818785292) (lf 106114751766697)) (node (lf 1486230763086635074) (lf 125351037157400) (lf 1486230763086635074) (lf 1486230763086635074)) (node (lf 132506789404841) (lf 98964100251700) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 1270046982769172498) (lf 3244399) (lf 8053768276) (lf 1270046982769172498)) (node (lf 532505) (lf 16107044948) (lf 855774094120435748) (lf 532505)) (node (lf 48934106505241) (lf 85766739279900) (lf 48934106505241) (lf 48934106505241)) (node (lf 1876141) (lf 1144026463994478650) (lf 1876141) (lf 1876141))) (node (node (lf 55528894308389) (lf 3539327) (lf 1080989262948466788) (lf 55528894308389)) (node (lf 2080959) (lf 85769960259608) (lf 936856480001867844) (lf 2080959)) (node (lf 1567305452520833052) (lf 864783495485456424) (lf 1567305452520833052) (lf 1567305452520833052)) (node (lf 132507191877809) (lf 9371864829330008408128) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 58827831894059) (lf 131951865233436) (lf 936839987327189000) (lf 58827831894059)) (node (lf 44535120453701) (lf 1144019866924613656) (lf 44535120453701) (lf 44535120453701)) (node (lf 15571148966) (lf 8265006130714777223212) (lf 15571148966) (lf 15571148966)) (node (lf 3482023) (lf 112155823800392) (lf 3482023) (lf 3482023)))) (node (node (node (lf 42333143932933) (lf 3211591) (lf 1144039658134208584) (lf 42333143932933)) (node (lf 483379) (lf 15033172026) (lf 855780690384781324) (lf 483379)) (node (lf 62127843434569) (lf 139646433148952) (lf 62127843434569) (lf 62127843434569)) (node (lf 61030076604459) (lf 105558753935418) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 15944730714125) (lf 3391859) (lf 1080992560946430036) (lf 15944730714125)) (node (lf 991257) (lf 126459138850916) (lf 104458302767146) (lf 991257)) (node (lf 66526426865737) (lf 864776898415689756) (lf 66526426865737) (lf 66526426865737)) (node (lf 69826572574827) (lf 139646433132602) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 125906229469349) (lf 475160) (lf 81368558239752) (lf 125906229469349)) (node (lf 12953452704) (lf 864790088797028376) (lf 1044942872669519940) (lf 12953452704)) (node (lf 7181475939) (lf 1008898683561574440) (lf 7181475939) (lf 7181475939)) (node (lf 8121147479) (lf 1080969471202066496) (lf 8121147479) (lf 8121147479))) (node (node (lf 26941055131685) (lf 98967321215016) (lf 855780690384781320) (lf 26941055131685)) (node (lf 48933703852103) (lf 125351037042712) (lf 48933703852103) (lf 48933703852103)) (node (lf 66528037642343) (lf 1080958476085788716) (lf 66528037642343) (lf 66528037642343)) (node (lf 3260687) (lf 1144026463994478664) (lf 3260687) (lf 3260687)))) (node (node (node (lf 3288473613) (lf 3391829) (lf 131949449314376) (lf 3288473613)) (node (lf 12148048020) (lf 139650862661696) (lf 720657307058569236) (lf 12148048020)) (node (lf 1531272257522401300) (lf 7084306414808068325404) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 1974507) (lf 112155286896698) (lf 1974507) (lf 1974507))) (node (node (lf 1286292) (lf 3473785) (lf 123153356161110) (lf 1286292)) (node (lf 1414164371814629418) (lf 131956831289446) (lf 1071961172301299754) (lf 1414164371814629418)) (node (lf 66526963769369) (lf 1053928081825792028) (lf 66526963769369) (lf 66526963769369)) (node (lf 140203773485287) (lf 1144039658134208570) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 1384489) (lf 983064) (lf 91262015455240) (lf 1384489)) (node (lf 55530505183301) (lf 4832313368) (lf 55530505183301) (lf 55530505183301)) (node (lf 1603338648727339076) (lf 8855473075661373751336) (lf 1603338648727339076) (lf 1603338648727339076)) (node (lf 1693419988264484952) (lf 8412724209487914467392) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 11812577444) (lf 131952670539816) (lf 936856480001851400) (lf 11812577444)) (node (lf 48933703852101) (lf 5772050456) (lf 48933703852101) (lf 48933703852101)) (node (lf 62129454227529) (lf 1008900882584829996) (lf 62129454227529) (lf 62129454227529)) (node (lf 3195173) (lf 128649974677576) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1220629) (lf 3391845) (lf 1026932873280389196) (lf 1220629)) (node (lf 532533) (lf 13690896460) (lf 1071984262045827094) (lf 532533)) (node (lf 48934106603545) (lf 810733698726395932) (lf 48934106603545) (lf 48934106603545)) (node (lf 1974501) (lf 128649974579258) (lf 1974501) (lf 1974501))) (node (node (lf 15033704604) (lf 3359103) (lf 1053965466160939104) (lf 15033704604)) (node (lf 8523341883) (lf 16107110512) (lf 882809986475393086) (lf 8523341883)) (node (lf 794653) (lf 8855491083462813499420) (lf 794653) (lf 794653)) (node (lf 139654017663206) (lf 1144019866924679232) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 127554691580068) (lf 112160655638556) (lf 91262283989000) (lf 127554691580068)) (node (lf 1671365) (lf 1035933474257109016) (lf 1671365) (lf 1671365)) (node (lf 61029942616135) (lf 864785690750566444) (lf 61029942616135) (lf 61029942616135)) (node (lf 17114718399) (lf 8634103152771341254720) (lf 17114718399) (lf 17114718399))) (node (node (lf 1450033) (lf 11543707692) (lf 114355115524104) (lf 1450033)) (node (lf 57729259970569) (lf 131948912214040) (lf 57729259970569) (lf 57729259970569)) (node (lf 57731139051561) (lf 918833285667848244) (lf 57731139051561) (lf 57731139051561)) (node (lf 3211569) (lf 123151745466440) (lf 3211569) (lf 3211569))))) (node (node (node (node (lf 73735) (lf 3350935) (lf 1053967664244621384) (lf 73735)) (node (lf 132503030833321) (lf 589882) (lf 87963749056524) (lf 132503030833321)) (node (lf 1486246156383641666) (lf 128649974693912) (lf 1486246156383641666) (lf 1486246156383641666)) (node (lf 1080992019110461608) (lf 1008905280631341108) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 1286173) (lf 3285391) (lf 123153356161108) (lf 1286173)) (node (lf 991297) (lf 983124) (lf 855775194571587622) (lf 991297)) (node (lf 66526426882073) (lf 1080949679992553500) (lf 66526426882073) (lf 66526426882073)) (node (lf 1679533) (lf 125351037141050) (lf 1679533) (lf 1679533))) (node (node (lf 55528894341157) (lf 983047) (lf 91262015340552) (lf 55528894341157)) (node (lf 1581121) (lf 864783491727163416) (lf 107758045675588) (lf 1581121)) (node (lf 2089185) (lf 1035920280117641256) (lf 2089185) (lf 2089185)) (node (lf 16175145169) (lf 1008911876090396736) (lf 16175145169) (lf 16175145169))) (node (node (lf 58827831861283) (lf 10469965852) (lf 1071947978161569800) (lf 58827831861283)) (node (lf 48933166964805) (lf 5637734424) (lf 48933166964805) (lf 48933166964805)) (node (lf 1908841) (lf 9371810775139363586092) (lf 1908841) (lf 1908841)) (node (lf 3178761) (lf 1008918473160097864) (lf 3178761) (lf 3178761)))) (node (node (node (lf 42334217805837) (lf 3227975) (lf 126451891093576) (lf 42334217805837)) (node (lf 1482805) (lf 16107044922) (lf 882809985133166604) (lf 1482805)) (node (lf 62128917192777) (lf 1053965465221333016) (lf 62128917192777) (lf 62128917192777)) (node (lf 1630363545429098538) (lf 1026926274868150330) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 18143888187405) (lf 3252619) (lf 128650914381908) (lf 18143888187405)) (node (lf 8120705077) (lf 131956697071716) (lf 104458571202602) (lf 8120705077)) (node (lf 48933972287513) (lf 918820090991411228) (lf 48933972287513) (lf 48933972287513)) (node (lf 62129856929871) (lf 1026943867054456890) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 125356406538405) (lf 12885426200) (lf 91262015422472) (lf 125356406538405)) (node (lf 5033746499) (lf 98961684070424) (lf 114355115524166) (lf 5033746499)) (node (lf 7181492323) (lf 8486529186987256873000) (lf 7181492323) (lf 7181492323)) (node (lf 991351) (lf 105561170018368) (lf 991351) (lf 991351))) (node (node (lf 26941055131661) (lf 125355600674856) (lf 104458302767112) (lf 26941055131661)) (node (lf 44535120453641) (lf 131948912115736) (lf 44535120453641) (lf 44535120453641)) (node (lf 62129454243881) (lf 94566053740588) (lf 62129454243881) (lf 62129454243881)) (node (lf 3326223) (lf 5772050504) (lf 3326223) (lf 3326223)))) (node (node (node (lf 5435957261) (lf 3277149) (lf 139646433427528) (lf 5435957261)) (node (lf 516135) (lf 15301640264) (lf 91265370996758) (lf 516135)) (node (lf 53332287348821) (lf 756690507358601244) (lf 53332287348821) (lf 53332287348821)) (node (lf 1925349) (lf 5637734458) (lf 1925349) (lf 1925349))) (node (node (lf 2080595991) (lf 3187075) (lf 1026943868396666976) (lf 2080595991)) (node (lf 1564735) (lf 15436021862) (lf 855780690921766960) (lf 1564735)) (node (lf 66526426767385) (lf 1080949679992668188) (lf 66526426767385) (lf 66526426767385)) (node (lf 131957436268774) (lf 139646433427514) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 7046766601) (lf 92369446043676) (lf 104457765601288) (lf 7046766601)) (node (lf 55531042054213) (lf 5771837464) (lf 55531042054213) (lf 55531042054213)) (node (lf 1603338648727339044) (lf 1080956277599633448) (lf 1603338648727339044) (lf 1603338648727339044)) (node (lf 2089087) (lf 8634085138372831739968) (lf 2089087) (lf 2089087))) (node (node (lf 3288719403) (lf 11275272232) (lf 107758045659144) (lf 3288719403)) (node (lf 57729796874309) (lf 123151745450008) (lf 57729796874309) (lf 57729796874309)) (node (lf 62129454227497) (lf 98961684119604) (lf 62129454227497) (lf 62129454227497)) (node (lf 3309861) (lf 131948912214088) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1278101) (lf 3539301) (lf 1053954471044661324) (lf 1278101)) (node (lf 434201) (lf 13691191372) (lf 87963749056538) (lf 434201)) (node (lf 66526963769431) (lf 7084360458003596869660) (lf 66526963769431) (lf 66526963769431)) (node (lf 1974477) (lf 131948912115770) (lf 1974477) (lf 1974477))) (node (node (lf 15033958561) (lf 3383707) (lf 9371999954911015813216) (lf 15033958561)) (node (lf 1573055) (lf 17046683768) (lf 8560172060188781084734) (lf 1573055)) (node (lf 696397) (lf 9371999917527620468764) (lf 696397) (lf 696397)) (node (lf 1657386792662138960) (lf 918839882737614912) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 32438747504683) (lf 10469670940) (lf 792724797103849480) (lf 32438747504683)) (node (lf 1867973) (lf 1053947873035026456) (lf 1867973) (lf 1867973)) (node (lf 57731273252903) (lf 1144008871808286764) (lf 57731273252903) (lf 57731273252903)) (node (lf 17114710206) (lf 9371972915721065496640) (lf 17114710206) (lf 17114710206))) (node (node (lf 62126769446957) (lf 12080070708) (lf 127550328864776) (lf 62126769446957)) (node (lf 48933703852041) (lf 8053751832) (lf 48933703852041) (lf 48933703852041)) (node (lf 66528037642313) (lf 8265060178308352278580) (lf 66528037642313) (lf 66528037642313)) (node (lf 3359035) (lf 8053768264) (lf 3359035) (lf 3359035))))))
set_option maxRecDepth 524288 in
private def p9524 : Prog := (q (q (ReplayFast.packedGroup 6 0x115422e8009003600dc0ee846100f202cc01281f303e207b40088107002a005c0c5845f038a1192002c45d031a119a000c149018a052415f802d001201141418291017a1144224847108ae11a400d809b019e1184028805500b2116c002804100e200040fa804880b311a42248059009611b4037827c808b023c158809d052605f41488277009e02f4022845a829300b40b3816d0292077c0b082b1057a05dc13b825102fb0814007416183be0ac415d82bd050605dc13b816102f703640074161857a05dc13b817502b60a4c148800901721124238845708a211a408580cf0036018c03380e304fa083402581e1000a116a0a4c0bf0562003c0d0817c818709ec15c8063051d0266059846e805b05ec22c844b02ce058404c81490186080c133802d003e11320c1c283013e09520b0c45908d611bc0598290813302640ee816082fb08ac15e409988de0264229417b856e05ae158816b053505c61e3813d065105be09c838482db06d40b04169817a023405a4159835a063a005c013001501b6036815902d20d440b6834e82d305a40b9835482b305c40bd8181088501b6036834906a605d41ab406d80da10540be844480db060c0b74069808201b403440cd817a0eba064c17301ae04b40ac84db046d02de03b80b70191032e0d681cb019602dc105824303ca03320f7c0cf0216002401b81ef03da0412064c07d019103ce02580908107020c04a40e981e611dc074847e84a30274149423984a208e20fcc2a703f104ae0958139027e0f9a171c2e307c50c0e05580ad058d01ce031807286030d8c09c836485fb02b416c42e381720eda074c0e908f50b2605d82c884b70f3c09c83da823f047c12d42c9817a0e4a054c0a9025f028c05282c881530d1405482e2824b02f41c6411d824e0bf208cc125023204bc08e83fe85f7029417d42f5825a04dc17a4125884a0bfc09283f882330bc408c830a854f028415341c1815a0bea03bc1ad00ee025201ac0a7079900860108034819b03340e042f9815a0be2166c0ad06250aae09c83c8855302b418742a7814e02b416642a5814e0d0a151c0a707c10a860568300853b10dc09c84288497092c1c34295814e0f2a146c0ad05b50a2e0ea84db005d09d605380a505fd09c609c843084db05340c7423d847a10ba134c13902760df2131c383027e0dfa09ac135027204ec20c4135884e04fc20d412b87ca04ec1f841218256098a081c1350206047c17f8121084904d61348263026909a6210842702460fc2131c11b025a0ff209ac405023210d208fc135023e04cc1744261807e00ca12dc25b024e04dc1fe425b85d6048c18142518142092e04e83da8493029c1b1423d827210f20dbc179036d08ee05b80c883b3074c05d81d88473029c1bc423782fe0752094c0d7097d045e0d684d8820704a4095811707fd03ce0798102819b01f4066416f82de05b40c0834682df0d240b7840e845b006c01b81ea824304740908127084d085e03184d48207085c26381030991085e07d80fd09a103ce07580f301e213320dbc0d702ab05340aa41ab81aa05e40aa40958396075200ec01d0129061e00781a1035606940c341ab801e0684116821700a2003c0d082370156066c1388273036e06ac24e809b095108de13b80a904a9085e00781a1042e08b615e80ab04e9085e007821702e606040d2826e842f003c13b8177034a0ac206cc085009601d2007c00f01b20a34101825b02820a2a06cc1390515003e1168203042e09f4133800f033e0af40a38199018a0afc0dc82390575003e14f800f046e018c15d819705620a7c0a382a701c2031415f80d9017a123a11bc4830132122c0a380c4845b085c1558139054d085e0ab822d046e08ec11e81410542051c06282a9017a085c11fc143033e0a7210bc2a903160a940dc8216847b055c1168237047608f4151819902860a7211ec157045a08dc0a0823b84c2097c09f825d04760664131423b827e09740cf82650316051c0628269037208e605e8216846f080c0568252845f02b4050824a845b04e405682508377064c0ca81ba82af02b4124402f829a055a015c063005300bc014802b005a1252014c02f090200a42434203807200ca0fbc1f7040508ae0ba829a805f121424f802f0925089e05c80bd0529079e08581e6844705ec0b9827484330284055826c83f30a4c04e8282810708bc11840778382079411a406980ee020c0fc8068842f018c0d684b48427026424b420b835a0762104c04d0129081e01c80ca840b02140644191829a06420f3c0cf01e6038c0f3800a838b07140db408b811602d2005c0070015038e00480e283fb082410241fb841207ea0fbc22b044507d610c81f6828b089c0a241e1847207820f1c23903e9051610b81448003078c00041e183c200020fcc1fd03f107b61038212802307b400841e78416079a0f7c1ef0021072611d822d039107ae000801103d6078210ac241040308ec10041db847608520e8c1d103b508be11f823d09bd07fe11f81fe845300e4066420f845e083a0fec23903f907c611381f0841708dc10541eb847207aa110c23b044107960f2822889b3072c0ec84d903a91386026809083bf06cc0ef44df8396076a26ec1d303b5052e01c814a89b708cc10ec23b0439136611884d7847e08f20e1c07f0385135604680b90169) (ReplayFast.packedGroup 6 0x40e781d504660a8c100821d036e01ca00ac17b028e01440008015004e073c0ea823503ca012409c810f0796070c124404984a602c41eb40278026009c00081cf03aa08cc11a821d044207940248071029a05540db81ab01a2021c1248191020a08440a2810f03860a32047c0a7015a0b7a039c0a700e5021e124808705f60f2a043c063014e0e32006c1cf03aa08d40f2823304420a2c0a68117035a01dc0ac80bd001901ee2188141067d00de008803680f310c41d683d1042e0dc203ac42d08660db400c83a880e701941e8403d807a108c098830880e3029c15583d480db0284134826280d7001409f83c501720e92033c0ad014e0b92009c0a7002501961b1838d00320f2a030c38b00320f0a00fc01f0125017e02f806101420c8a030c14301420df202fc141027e0284190405d814e02b416e4059814e02b41704057815a029c1634053814e0f6201dc0a707bd00e601c82cf024e0e0201cc11b02620b4201bc3dd04160f7a006c00d037d0096001802500b20ce2012c003004a101409c83f8804b013c02880248007000c01b80ad058200ec0a0819f07c900de028804f004a02b4175813905cd00960628206800701440018417081610541d083f9017a074c09f83eb03321044105814d00560902001c039004a014402980570396017401b83f7017a000c0fe824500bd000e0b4803b07ca06641fa81a700c6000a01bc02500a6050401b405d80ce0e5a02bc3fb02620bca029c05300ae072c04a823109ae01741fb80bd00bf082c1fa803b03320f9202ec05f017a025411884d70396082c0a083350332018202bc05107f6050419d405380ae0e5a012c025007302b4176817305dd00960128065009d009601280510072014c04a823109ae02f426e405387f6073c09f81d507da08cc0cc805d082500e6028840d07e6102405e8117080e04fc0cc83e8804b01441cb839f00a6019c1d1813f02720e541cc806b00720092033c13105a900e601c80cb00cd01ae08b806783320e72032c203020501660a083f8806f01641984025806e00941c44037817200da029c0530741016619c811b0665014602c819f00a101860a0813f065d014602883f9028e04e4202405180a20fdc0a381390805017e0a0833680a3016414b828702e6051c081805f07de0734028819907ea0a2c021809080bf04e41fe81cd02e60754119802b029a0664200405d829a00aa02cc1470255015e0a08324808301040174053873605cc1cf40418082087a028c0a106f5013e02782fd0775013e05380a505e101260d7810d037d011626184c1031a12ca020c1fb00e500fe01f80a301560cb201fc317014e0c5201ec11b023900ee0a1813f066100de05d83a2802705c40a08139065500460088012806702f40e8402d805a046200dc0a7025d005e00d801701e203b407384748037006c01980fb01ea11e2019c4c501fe11ca00dc01b098d00c605f81de8037006c267402d805a048c17a402d805a049c09883ee805b0b9c08d82e8805702340e44029875604e41d94025817202f41de4023831e07dc05a40218472092a00dc01701f211ea00cc06302d1005e00b847701de132a00bc0e501d611f200ac121026e04cc17b401387be02e41da4011817602f41c7400b80160d7405e8366801702ec05c835e800f0b241714005875a02e41e8400386d2050418c4001800a004400c8197000e000414080030062096401481a500c609e2000c005000600640d28007032e054400a80050002005c0c082090025001e00d800700160a1200dc01104fd004e018825704d600ac0094019802a000400c817902e60a6200cc001002a0abc0bf8296802f00c413280c30051002e0058000802b00140018031002a050411f401584be04fc0cf825c802709cc0cb826e80230004047822e801b0064034400b81620932003c001001e05ec0d081a5000e09bc0c082ae800f088c0004005800a007c0498005007600f40a3800b0342066c0d281b9000e0044062817c800f0684042800680170014007803a800b059c0008005007202b4053824e800f059c028816300d9001601f802102f601440b28186800700cc00f40018006060c0008053001a059c02e804d02d5000e15b800182b6060c006805500020a4400380f3001e09f400282930172064c15d80630916000c00984af03ce12b2003c001001a060c148815b011e0154003806b01b2012c0d28293017e01d415880b9010e066c0d382bd05760a7c0ba80150016019c08484ae802b0ac424480e102a6123a005c0130006002c0f481e30092128c0f384a4800f0a44003800f04fa001414980b9002a0af4044807f094212ac25b848d09721264030805f0216033c0098003045900560d4819503660aec15f806302d208540ec401180ea0694027400d8002015c13b40018002003400481a5033a0222006c001001a0694002400d8002065c004824705760a4c14880170172115c234844908e211b4228806500ce005408580cf006e006c0f7801103d607c40068022802f11ac04c8458801306940074005801e02fa000c001005a002400b8005037606f2002c05308c60014233815d03260aca004c05303ae002400b845d08c60014233810b019e057403d81b1055a0acc1128195041e0ad40ba80e28013002400bc15f056d0026029844f00a6118c067810b088e)) (q (ReplayFast.packedGroup 5 0x6e1ba813906dd00660b78386801f0024005800f003208a4042821880330074036400b8002006c00a800b003600640a380668037007400d4019804a00640104025801200860508021017a00e40414021863a05041bb400b80420284053800a804708ec0454007800e01b200dc00700bd0066002803f02820062003c009000d006605582a4802b0024009c0050152001e0558057000b00140038009004a051c09c83db014a0c42003c007028e0012003c0190012004a002c005033e0244026804b000a065400480c10006001c06d804f005a0052002c009018203cc00d8001004e06640448005000e008c13e400580020304002802302ad00161138005027e0a2200dc0910012030402d801a804f000c0dc8026803700b400d40278002030415d8007008900660048260800b001405d8124802b12f42588019004e005406980d70839009e06a80d70831009613a83ce804712cc25d806f0921007e0a082fe802f0d2c09c834c8013005c0d180df0011005e06e80098012005c00ec1a7001d005e00f8017003a044c0a5401d805a005c0888023003a04aa011c01702f6062200ec01d004603dc07c847e804711f407e84d2802f067400b819f01b5005e00b801f040600b40cf80e90255005e0cf81c7003e080c00b812a803b1334265810108ed006e00d809b012e126a00dc213094d006621780d3083d00561d3806306d5004600883bf02760f1a008c139027e0f02006c35902720d6a005c13d063d000e053800b0006006c1814003811e029c0e7800103aa08cc0e782a700060174056814f00560b4a005c00b026204b416c400b85b604dc1dc400381e613840bd800b030a00c40cf802d0006036c00081cf03aa08cc1008011014e019409f800c80230304000803b00d604a403c400d80c20d82005c00b000200340e7803d03aa08cc100805900ea04e40a0801104060c9c19e831b00320d02008c3730876110400c83b0801b05ec005814700a604e401a400b802a0034012805500020044013800b0406008c02481c080170004008800b039e075411981db006e0a5406b80c90086007408a402780020044013820300f601441664023816e045a008c123026e0c3416b82cb060a0c1c04680bd00c606b40a68022801b009400a811f00aa00cc00880c7000200340e0813905510036006811705f204e40664033800200cc0288271087d01460e781d5046608740db82a0806710ac09c84388023073c00081d50462135c00580a707a600cc1c8400b812a08cc11081cb022e06b403b8011001609b4040828b00fe018c0344049828202b416140378002025411884d70396029c01b40278076) (q (ReplayFast.packedGroup 2 0x28c04e80048003001c000800304b500160008007000600640028016800f06640034001801e00040048018800300040d1813480030a74000800d008e04d40cc8029047a00bc0318041043601f40ff8022801b001c0d3800d001e006a003c007026900360068011014e04d2006c1a70602006c00a80af0019) (ReplayFast.packedGroup 1 0x80030012001400382c48013001400f80078006002a002c015015a027c14140038406004c0fc40018002))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok9524 : (runProg 5 (evenMask 217) (s9524,get4 s9524 0) p9524).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  intro h27 h28 h46 h64 h69 h76 h91 h94 h100 h109 h124 h128
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := posOk (f:=f) (i:=69) ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mpr h69)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u69 (R u65 Z20 65) 69)
  have u67 := (R u69 (R u65 Z24 65) 69)
  have u73 := (R u69 (R u65 Z28 65) 69)
  have u81 := (R u69 (R u65 Z29 65) 69)
  have u97 := (R u69 (R u65 Z30 65) 69)
  have u5 := (R u69 Z194 69)
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u71 (R u69 Z318 69) 71)
  have u79 := (R u71 (R u69 Z324 69) 71)
  have u87 := (R u71 (R u69 Z325 69) 71)
  have u103 := (R u71 (R u69 Z326 69) 71)
  have u75 := (R (R (R (R (R Z540 u67 67) u73 73) u76 76) u79 79) u91 91)
  have u92 := (R u28 Z1394 28)
  have u45 := (R u109 Z2295 109)
  have u110 := (R u46 Z2348 46)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u30 := (R u62 (R u46 Z3193 46) 62)
  have u68 := (R (R (R (R (R Z189 u66 66) u67 67) u72 72) u76 76) u100 100)
  have u70 := (R u71 (R u69 (R u65 Z221 65) 69) 71)
  have u77 := (R u71 (R u69 (R u65 Z231 65) 69) 71)
  have u85 := (R u71 (R u69 (R u65 Z232 65) 69) 71)
  have u101 := (R u71 (R u69 (R u65 Z233 65) 69) 71)
  have u125 := (R u126 (R u121 (R u109 Z3156 109) 121) 126)
  have u111 := (R (R (R u109 (R (R Z2345 u77 77) u101 101) 109) u110 110) u125 125)
  have u105 := (R (R (R u109 (R (R Z2346 u77 77) u101 101) 109) u110 110) u125 125)
  have u47 := (R u111 Z2401 111)
  have u122 := (R u121 (R u105 Z2952 105) 121)
  have u123 := (R u121 (R u105 Z2956 105) 121)
  have u113 := (R u121 (R u105 Z2961 105) 121)
  have u89 := (R u121 (R u105 Z2963 105) 121)
  have u118 := (R (R u126 (R (R (R (R Z3210 u94 94) u110 110) u122 122) u125 125) 126) u128 128)
  have u93 := (R (R (R (R (R Z1498 u77 77) u85 85) u89 89) u94 94) u125 125)
  have u41 := (R u105 Z2083 105)
  have u106 := (R u121 (R u109 (R u105 Z2115 105) 109) 121)
  have u107 := (R u121 (R u109 (R u105 Z2121 105) 109) 121)
  have u108 := (R (R (R (R (R Z2292 u76 76) u100 100) u106 106) u107 107) u124 124)
  have u99 := (R (R (R (R (R Z1813 u67 67) u97 97) u100 100) u103 103) u107 107)
  have good : Claims4 f s9524 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3591,(R Z5689 u100 100),(R (R u1 Z18 1) u5 5)⟩,⟨Z1198,(R u69 Z4300 69),(R (R Z6889 u70 70) u85 85),Z1198⟩,⟨Z1837,(R (R Z4867 u76 76) u106 106),Z1837,Z1837⟩,⟨Z2684,(R (R Z5373 u106 106) u107 107),Z2684,Z2684⟩⟩,⟨⟨(R (R (R (R Z490 u66 66) u73 73) u76 76) u106 106),Z3803,(R (R Z5754 u106 106) u107 107),(R (R (R (R Z490 u66 66) u73 73) u76 76) u106 106)⟩,⟨(R u28 (R u27 Z1398 27) 28),(R (R u69 Z4564 69) u106 106),(R Z7344 u77 77),(R u28 (R u27 Z1398 27) 28)⟩,⟨Z2249,Z4941,Z2249,Z2249⟩,⟨(R u126 (R u118 Z2813 118) 126),(R (R (R Z5530 u93 93) u100 100) u124 124),(R u126 (R u118 Z2813 118) 126),(R u126 (R u118 Z2813 118) 126)⟩⟩,⟨⟨(R u1 Z817 1),Z3882,Z5851,(R u1 Z817 1)⟩,⟨(R (R (R Z1602 u79 79) u91 91) u93 93),(R (R Z4739 u76 76) u100 100),(R Z7785 u101 101),(R (R (R Z1602 u79 79) u91 91) u93 93)⟩,⟨(R u62 (R u46 Z2367 46) 62),Z5055,(R u62 (R u46 Z2367 46) 62),(R u62 (R u46 Z2367 46) 62)⟩,⟨(R (R Z2900 u54 54) u64 64),Z5601,(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩⟩,⟨⟨Z1028,(R u69 Z4096 69),(R Z6809 u68 68),Z1028⟩,⟨(R (R (R Z1763 u66 66) u97 97) u106 106),(R Z4835 u76 76),(R (R (R Z1763 u66 66) u97 97) u106 106),(R (R (R Z1763 u66 66) u97 97) u106 106)⟩,⟨(R (R (R Z2660 u99 99) u113 113) u123 123),Z5236,(R (R (R Z2660 u99 99) u113 113) u123 123),(R (R (R Z2660 u99 99) u113 113) u123 123)⟩,⟨Z3319,Z5649,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3620,(R Z5695 u100 100),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R Z1232 u72 72) u87 87),(R (R u69 Z4380 69) u93 93),(R Z6950 u70 70),(R (R Z1232 u72 72) u87 87)⟩,⟨(R u46 Z1933 46),(R (R Z4873 u76 76) u107 107),(R u46 Z1933 46),(R u46 Z1933 46)⟩,⟨(R (R Z2718 u100 100) u124 124),(R (R Z5509 u93 93) u100 100),(R (R Z2718 u100 100) u124 124),(R (R Z2718 u100 100) u124 124)⟩⟩,⟨⟨Z653,Z3829,(R (R Z5777 u106 106) u124 124),Z653⟩,⟨(R u28 (R u27 Z1402 27) 28),(R (R u69 Z4588 69) u106 106),Z7632,(R u28 (R u27 Z1402 27) 28)⟩,⟨Z2253,(R Z4981 u106 106),Z2253,Z2253⟩,⟨Z2825,(R (R Z5548 u93 93) u106 106),Z2825,Z2825⟩⟩,⟨⟨Z885,(R (R u69 Z3984 69) u76 76),(R (R Z6722 u68 68) u70 70),Z885⟩,⟨(R (R (R Z1654 u92 92) u94 94) u128 128),(R (R Z4766 u76 76) u124 124),(R Z7801 u99 99),(R (R (R Z1654 u92 92) u94 94) u128 128)⟩,⟨(R u111 (R (R (R Z2452 u79 79) u103 103) u107 107) 111),(R (R Z5136 u100 100) u124 124),(R u111 (R (R (R Z2452 u79 79) u103 103) u107 107) 111),(R u111 (R (R (R Z2452 u79 79) u103 103) u107 107) 111)⟩,⟨(R (R (R u57 (R Z2948 u41 41) 57) u58 58) u61 61),(R Z5611 u106 106),(R (R (R u57 (R Z2948 u41 41) 57) u58 58) u61 61),(R (R (R u57 (R Z2948 u41 41) 57) u58 58) u61 61)⟩⟩,⟨⟨(R Z1044 u5 5),(R u69 Z4120 69),(R (R Z6820 u68 68) u85 85),(R Z1044 u5 5)⟩,⟨Z1821,(R (R (R Z4840 u76 76) u100 100) u107 107),Z1821,Z1821⟩,⟨Z2668,(R (R Z5248 u100 100) u106 106),Z2668,Z2668⟩,⟨Z3352,(R Z5657 u100 100),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z3666,(R (R Z5703 u100 100) u124 124),(R u7 (R Z317 u5 5) 7)⟩,⟨(R (R (R (R Z1336 u89 89) u92 92) u94 94) u122 122),(R (R (R u69 Z4416 69) u93 93) u124 124),(R Z7007 u70 70),(R (R (R (R Z1336 u89 89) u92 92) u94 94) u122 122)⟩,⟨(R (R Z2077 u100 100) u103 103),(R (R Z4887 u76 76) u124 124),(R (R Z2077 u100 100) u103 103),(R (R Z2077 u100 100) u103 103)⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z5517 u93 93),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R (R (R Z699 u70 70) u77 77) u94 94),Z3858,(R Z5785 u106 106),(R (R (R Z699 u70 70) u77 77) u94 94)⟩,⟨(R u28 Z1413 28),(R (R u69 Z4688 69) u124 124),(R (R Z7656 u85 85) u108 108),(R u28 Z1413 28)⟩,⟨Z2258,(R (R Z4992 u100 100) u106 106),Z2258,Z2258⟩,⟨Z2851,(R Z5569 u93 93),Z2851,Z2851⟩⟩,⟨⟨(R (R (R (R Z964 u67 67) u81 81) u87 87) u91 91),(R (R (R u69 Z4012 69) u76 76) u106 106),(R (R Z6755 u68 68) u75 75),(R (R (R (R Z964 u67 67) u81 81) u87 87) u91 91)⟩,⟨Z1715,(R (R Z4790 u76 76) u107 107),(R (R Z7828 u99 99) u108 108),Z1715⟩,⟨Z2560,Z5180,Z2560,Z2560⟩,⟨(R u57 Z3030 57),(R Z5616 u106 106),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z1082,(R u69 Z4172 69),(R (R Z6850 u68 68) u101 101),Z1082⟩,⟨Z1827,(R (R (R Z4847 u76 76) u100 100) u124 124),Z1827,Z1827⟩,⟨Z2675,(R Z5276 u106 106),Z2675,Z2675⟩,⟨Z3446,(R (R Z5665 u100 100) u106 106),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u7 Z344 7),Z3756,(R (R Z5715 u106 106) u124 124),(R u7 Z344 7)⟩,⟨(R u28 (R u27 Z1347 27) 28),(R (R u69 Z4504 69) u100 100),(R Z7239 u75 75),(R u28 (R u27 Z1347 27) 28)⟩,⟨Z2244,(R Z4925 u100 100),Z2244,Z2244⟩,⟨(R u126 (R u118 Z2806 118) 126),(R (R Z5525 u93 93) u100 100),(R u126 (R u118 Z2806 118) 126),(R u126 (R u118 Z2806 118) 126)⟩⟩,⟨⟨Z800,Z3868,Z5842,Z800⟩,⟨(R u27 Z1554 27),(R u69 Z4712 69),(R Z7699 u101 101),(R u27 Z1554 27)⟩,⟨(R u62 (R u46 Z2360 46) 62),(R (R Z5000 u100 100) u124 124),(R u62 (R u46 Z2360 46) 62),(R u62 (R u46 Z2360 46) 62)⟩,⟨(R (R Z2875 u87 87) u103 103),(R (R Z5588 u100 100) u106 106),(R (R Z2875 u87 87) u103 103),(R (R Z2875 u87 87) u103 103)⟩⟩,⟨⟨Z997,(R u69 Z4060 69),(R (R (R Z6772 u68 68) u77 77) u99 99),Z997⟩,⟨Z1729,(R (R Z4826 u76 76) u100 100),Z1729,Z1729⟩,⟨(R (R Z2586 u54 54) u58 58),(R Z5198 u106 106),(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,⟨(R (R Z3233 u61 61) u64 64),Z5635,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u7 Z1143 7),(R u69 Z4192 69),(R (R Z6864 u68 68) u99 99),(R u7 Z1143 7)⟩,⟨Z1831,(R (R Z4862 u76 76) u106 106),Z1831,Z1831⟩,⟨Z2680,Z5345,Z2680,Z2680⟩,⟨Z3519,(R (R (R Z5670 u100 100) u106 106) u124 124),Z3519,Z3519⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3594,(R Z5690 u100 100),(R u1 Z36 1)⟩,⟨Z1203,(R (R u69 Z4308 69) u124 124),(R (R (R Z6905 u70 70) u75 75) u85 85),Z1203⟩,⟨Z1838,(R (R Z4869 u76 76) u107 107),Z1838,Z1838⟩,⟨Z2685,(R Z5375 u106 106),Z2685,Z2685⟩⟩,⟨⟨(R (R Z621 u5 5) u45 45),Z3806,(R (R Z5758 u106 106) u107 107),(R (R Z621 u5 5) u45 45)⟩,⟨(R u28 (R u27 Z1399 27) 28),(R (R u69 Z4576 69) u106 106),(R Z7532 u99 99),(R u28 (R u27 Z1399 27) 28)⟩,⟨Z2250,(R Z4942 u106 106),Z2250,Z2250⟩,⟨(R u126 (R u118 Z2815 118) 126),(R (R Z5531 u93 93) u100 100),(R u126 (R u118 Z2815 118) 126),(R u126 (R u118 Z2815 118) 126)⟩⟩,⟨⟨Z864,Z3884,Z5854,Z864⟩,⟨(R (R (R Z1603 u79 79) u87 87) u93 93),(R Z4747 u76 76),Z7796,(R (R (R Z1603 u79 79) u87 87) u93 93)⟩,⟨(R u62 (R u46 Z2368 46) 62),(R Z5117 u106 106),(R u62 (R u46 Z2368 46) 62),(R u62 (R u46 Z2368 46) 62)⟩,⟨(R (R Z2904 u54 54) u64 64),Z5604,(R (R Z2904 u54 54) u64 64),(R (R Z2904 u54 54) u64 64)⟩⟩,⟨⟨Z1032,(R u69 Z4108 69),(R (R Z6812 u68 68) u101 101),Z1032⟩,⟨Z1788,(R (R Z4836 u76 76) u124 124),Z1788,Z1788⟩,⟨(R (R Z2661 u113 113) u123 123),(R Z5237 u106 106),(R (R Z2661 u113 113) u123 123),(R (R Z2661 u113 113) u123 123)⟩,⟨Z3325,(R Z5652 u124 124),Z3325,Z3325⟩⟩⟩,⟨⟨⟨Z164,Z3642,(R (R Z5696 u100 100) u124 124),Z164⟩,⟨(R u57 Z1242 57),(R (R (R u69 Z4384 69) u93 93) u106 106),(R (R Z6973 u70 70) u85 85),(R u57 Z1242 57)⟩,⟨(R u7 Z1990 7),(R (R (R Z4874 u76 76) u107 107) u124 124),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2719,(R Z5510 u93 93),Z2719,Z2719⟩⟩,⟨⟨Z654,Z3830,(R Z5778 u106 106),Z654⟩,⟨(R u28 (R u27 Z1403 27) 28),(R (R u69 Z4668 69) u124 124),(R Z7634 u85 85),(R u28 (R u27 Z1403 27) 28)⟩,⟨Z2254,Z4984,Z2254,Z2254⟩,⟨Z2826,(R (R (R Z5549 u93 93) u106 106) u124 124),Z2826,Z2826⟩⟩,⟨⟨Z901,(R (R u69 Z3988 69) u76 76),(R (R (R Z6724 u68 68) u70 70) u99 99),Z901⟩,⟨(R (R (R Z1655 u92 92) u94 94) u128 128),(R (R Z4775 u76 76) u107 107),(R Z7808 u108 108),(R (R (R Z1655 u92 92) u94 94) u128 128)⟩,⟨(R (R (R Z2506 u108 108) u110 110) u128 128),(R (R Z5155 u106 106) u124 124),(R (R (R Z2506 u108 108) u110 110) u128 128),(R (R (R Z2506 u108 108) u110 110) u128 128)⟩,⟨(R u57 Z3019 57),(R Z5613 u106 106),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z1076,(R u69 Z4124 69),(R (R (R Z6822 u68 68) u85 85) u99 99),Z1076⟩,⟨Z1822,(R (R Z4842 u76 76) u100 100),Z1822,Z1822⟩,⟨Z2669,(R Z5271 u106 106),Z2669,Z2669⟩,⟨Z3384,(R (R Z5661 u100 100) u124 124),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u7 Z335 7),Z3670,(R Z5704 u100 100),(R u7 Z335 7)⟩,⟨(R (R (R (R Z1337 u89 89) u92 92) u94 94) u122 122),(R (R u69 Z4464 69) u124 124),(R (R Z7056 u77 77) u85 85),(R (R (R (R Z1337 u89 89) u92 92) u94 94) u122 122)⟩,⟨(R (R (R Z2079 u72 72) u100 100) u103 103),(R Z4893 u76 76),(R (R (R Z2079 u72 72) u100 100) u103 103),(R (R (R Z2079 u72 72) u100 100) u103 103)⟩,⟨(R (R (R (R Z2771 u85 85) u101 101) u113 113) u125 125),(R (R Z5519 u93 93) u124 124),(R (R (R (R Z2771 u85 85) u101 101) u113 113) u125 125),(R (R (R (R Z2771 u85 85) u101 101) u113 113) u125 125)⟩⟩,⟨⟨(R (R (R (R Z702 u70 70) u77 77) u94 94) u110 110),Z3859,(R Z5787 u106 106),(R (R (R (R Z702 u70 70) u77 77) u94 94) u110 110)⟩,⟨Z1461,(R u69 Z4696 69),(R Z7658 u85 85),Z1461⟩,⟨Z2259,(R (R Z4993 u100 100) u107 107),Z2259,Z2259⟩,⟨Z2856,(R (R Z5570 u93 93) u124 124),Z2856,Z2856⟩⟩,⟨⟨(R (R (R (R Z969 u67 67) u81 81) u87 87) u91 91),(R (R u69 Z4024 69) u76 76),(R (R (R Z6757 u68 68) u75 75) u99 99),(R (R (R (R Z969 u67 67) u81 81) u87 87) u91 91)⟩,⟨Z1723,(R (R Z4813 u76 76) u93 93),(R Z7844 u108 108),Z1723⟩,⟨Z2576,(R Z5181 u124 124),Z2576,Z2576⟩,⟨(R u57 (R u27 Z3031 27) 57),(R Z5621 u107 107),(R u57 (R u27 Z3031 27) 57),(R u57 (R u27 Z3031 27) 57)⟩⟩,⟨⟨(R (R Z1098 u30 30) u54 54),(R u69 Z4176 69),(R (R Z6856 u68 68) u99 99),(R (R Z1098 u30 30) u54 54)⟩,⟨Z1828,(R (R Z4848 u76 76) u100 100),Z1828,Z1828⟩,⟨Z2677,Z5295,Z2677,Z2677⟩,⟨Z3449,(R (R Z5666 u100 100) u106 106),Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u1 Z398 1),Z3775,(R Z5736 u124 124),(R u1 Z398 1)⟩,⟨(R u28 (R u27 Z1349 27) 28),(R (R (R u69 Z4508 69) u100 100) u124 124),(R (R Z7261 u75 75) u108 108),(R u28 (R u27 Z1349 27) 28)⟩,⟨Z2245,Z4934,Z2245,Z2245⟩,⟨(R u126 (R u118 Z2807 118) 126),(R (R Z5526 u93 93) u100 100),(R u126 (R u118 Z2807 118) 126),(R u126 (R u118 Z2807 118) 126)⟩⟩,⟨⟨(R (R (R Z805 u72 72) u76 76) u79 79),Z3875,Z5847,(R (R (R Z805 u72 72) u76 76) u79 79)⟩,⟨(R u27 Z1560 27),(R (R u69 Z4716 69) u124 124),Z7703,(R u27 Z1560 27)⟩,⟨(R u62 (R u46 Z2362 46) 62),(R Z5001 u100 100),(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩,⟨(R (R Z2876 u87 87) u103 103),(R (R Z5596 u100 100) u124 124),(R (R Z2876 u87 87) u103 103),(R (R Z2876 u87 87) u103 103)⟩⟩,⟨⟨Z1000,(R (R u69 Z4068 69) u93 93),(R Z6797 u68 68),Z1000⟩,⟨(R (R (R Z1759 u97 97) u100 100) u106 106),(R (R Z4828 u76 76) u106 106),(R (R (R Z1759 u97 97) u100 100) u106 106),(R (R (R Z1759 u97 97) u100 100) u106 106)⟩,⟨Z2613,Z5201,Z2613,Z2613⟩,⟨(R (R (R Z3234 u47 47) u61 61) u64 64),(R Z5636 u124 124),(R (R (R Z3234 u47 47) u61 61) u64 64),(R (R (R Z3234 u47 47) u61 61) u64 64)⟩⟩,⟨⟨(R u7 Z1145 7),(R u69 Z4244 69),(R (R (R Z6865 u68 68) u99 99) u108 108),(R u7 Z1145 7)⟩,⟨Z1833,(R (R Z4864 u76 76) u106 106),Z1833,Z1833⟩,⟨Z2681,(R (R Z5353 u100 100) u106 106),Z2681,Z2681⟩,⟨Z3534,(R (R Z5671 u100 100) u106 106),Z3534,Z3534⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3596,(R (R Z5691 u100 100) u124 124),(R u1 Z41 1)⟩,⟨Z1219,(R (R u69 Z4372 69) u93 93),(R (R (R Z6920 u70 70) u77 77) u85 85),Z1219⟩,⟨(R (R Z1893 u5 5) u45 45),(R (R Z4870 u76 76) u107 107),(R (R Z1893 u5 5) u45 45),(R (R Z1893 u5 5) u45 45)⟩,⟨Z2699,(R (R Z5380 u106 106) u124 124),Z2699,Z2699⟩⟩,⟨⟨(R (R Z625 u5 5) u45 45),Z3821,(R (R (R Z5759 u106 106) u107 107) u124 124),(R (R Z625 u5 5) u45 45)⟩,⟨(R u28 (R u27 Z1400 27) 28),(R (R u69 Z4580 69) u106 106),(R Z7533 u101 101),(R u28 (R u27 Z1400 27) 28)⟩,⟨Z2251,(R (R Z4967 u93 93) u100 100),Z2251,Z2251⟩,⟨(R u126 (R u118 Z2816 118) 126),(R Z5541 u93 93),(R u126 (R u118 Z2816 118) 126),(R u126 (R u118 Z2816 118) 126)⟩⟩,⟨⟨Z879,Z3886,(R Z5860 u124 124),Z879⟩,⟨(R (R (R (R Z1605 u79 79) u87 87) u91 91) u93 93),(R (R Z4749 u76 76) u124 124),(R Z7798 u99 99),(R (R (R (R Z1605 u79 79) u87 87) u91 91) u93 93)⟩,⟨(R u46 (R Z2370 u45 45) 46),(R Z5125 u124 124),(R u46 (R Z2370 u45 45) 46),(R u46 (R Z2370 u45 45) 46)⟩,⟨Z2914,Z5607,Z2914,Z2914⟩⟩,⟨⟨Z1038,(R u69 Z4112 69),(R Z6813 u68 68),Z1038⟩,⟨Z1819,(R Z4837 u76 76),Z1819,Z1819⟩,⟨(R (R (R Z2663 u99 99) u113 113) u123 123),Z5240,(R (R (R Z2663 u99 99) u113 113) u123 123),(R (R (R Z2663 u99 99) u113 113) u123 123)⟩,⟨Z3335,(R (R Z5653 u100 100) u106 106),Z3335,Z3335⟩⟩⟩,⟨⟨⟨Z265,Z3644,(R Z5697 u100 100),Z265⟩,⟨(R u57 (R u27 Z1248 27) 57),(R (R u69 Z4396 69) u93 93),(R Z6983 u70 70),(R u57 (R u27 Z1248 27) 57)⟩,⟨Z2036,(R (R Z4875 u76 76) u107 107),Z2036,Z2036⟩,⟨Z2735,(R (R Z5511 u93 93) u106 106),Z2735,Z2735⟩⟩,⟨⟨Z657,Z3835,(R Z5783 u106 106),Z657⟩,⟨(R u28 (R u27 Z1404 27) 28),(R u69 Z4676 69),(R (R Z7653 u85 85) u99 99),(R u28 (R u27 Z1404 27) 28)⟩,⟨Z2256,(R Z4989 u124 124),Z2256,Z2256⟩,⟨Z2827,(R (R Z5550 u93 93) u106 106),Z2827,Z2827⟩⟩,⟨⟨Z905,(R (R (R u69 Z3996 69) u76 76) u93 93),(R (R Z6741 u68 68) u99 99),Z905⟩,⟨(R (R (R Z1658 u92 92) u94 94) u128 128),(R Z4786 u76 76),(R Z7813 u108 108),(R (R (R Z1658 u92 92) u94 94) u128 128)⟩,⟨(R u57 Z2512 57),(R Z5176 u124 124),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨(R u57 Z3021 57),(R Z5614 u106 106),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z1077,(R u69 Z4128 69),(R Z6830 u68 68),Z1077⟩,⟨Z1823,(R (R Z4843 u76 76) u100 100),Z1823,Z1823⟩,⟨Z2671,(R Z5274 u106 106),Z2671,Z2671⟩,⟨Z3386,(R Z5662 u100 100),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u7 Z337 7),Z3708,(R (R Z5705 u100 100) u124 124),(R u7 Z337 7)⟩,⟨(R (R (R Z1340 u92 92) u94 94) u122 122),(R u69 Z4468 69),(R Z7070 u85 85),(R (R (R Z1340 u92 92) u94 94) u122 122)⟩,⟨(R (R Z2160 u41 41) u58 58),Z4908,(R (R Z2160 u41 41) u58 58),(R (R Z2160 u41 41) u58 58)⟩,⟨(R u126 (R u118 Z2800 118) 126),(R (R Z5521 u93 93) u100 100),(R u126 (R u118 Z2800 118) 126),(R u126 (R u118 Z2800 118) 126)⟩⟩,⟨⟨(R (R (R (R Z703 u70 70) u77 77) u94 94) u110 110),Z3862,(R (R Z5800 u107 107) u124 124),(R (R (R (R Z703 u70 70) u77 77) u94 94) u110 110)⟩,⟨(R (R Z1469 u30 30) u61 61),(R u69 Z4700 69),(R Z7659 u85 85),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2261,(R Z4998 u100 100),Z2261,Z2261⟩,⟨Z2862,(R Z5576 u93 93),Z2862,Z2862⟩⟩,⟨⟨Z970,(R (R (R u69 Z4044 69) u76 76) u124 124),(R (R Z6766 u68 68) u77 77),Z970⟩,⟨Z1724,(R (R (R Z4814 u76 76) u93 93) u100 100),Z1724,Z1724⟩,⟨(R (R Z2581 u54 54) u58 58),Z5184,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,⟨(R (R Z3092 u58 58) u64 64),Z5632,(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨(R (R (R Z1123 u70 70) u85 85) u94 94),(R u69 Z4180 69),(R Z6858 u68 68),(R (R (R Z1123 u70 70) u85 85) u94 94)⟩,⟨Z1829,(R (R (R Z4859 u76 76) u106 106) u107 107),Z1829,Z1829⟩,⟨Z2678,(R Z5296 u124 124),Z2678,Z2678⟩,⟨Z3489,(R (R Z5668 u100 100) u106 106),Z3489,Z3489⟩⟩⟩,⟨⟨⟨Z440,Z3776,(R Z5741 u124 124),Z440⟩,⟨(R u28 (R u27 Z1395 27) 28),(R (R u69 Z4516 69) u106 106),(R Z7292 u75 75),(R u28 (R u27 Z1395 27) 28)⟩,⟨Z2246,(R Z4938 u93 93),Z2246,Z2246⟩,⟨(R u126 (R u118 Z2809 118) 126),(R (R Z5528 u93 93) u100 100),(R u126 (R u118 Z2809 118) 126),(R u126 (R u118 Z2809 118) 126)⟩⟩,⟨⟨(R (R (R Z806 u72 72) u76 76) u79 79),Z3880,(R Z5848 u124 124),(R (R (R Z806 u72 72) u76 76) u79 79)⟩,⟨(R u27 Z1566 27),(R (R u69 Z4724 69) u124 124),(R Z7772 u108 108),(R u27 Z1566 27)⟩,⟨(R u62 (R u46 Z2364 46) 62),Z5051,(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,⟨(R (R Z2877 u87 87) u103 103),(R Z5597 u100 100),(R (R Z2877 u87 87) u103 103),(R (R Z2877 u87 87) u103 103)⟩⟩,⟨⟨(R (R Z1020 u68 68) u92 92),(R u69 Z4080 69),(R (R Z6806 u68 68) u85 85),(R (R Z1020 u68 68) u92 92)⟩,⟨(R (R (R (R Z1760 u66 66) u97 97) u100 100) u106 106),(R Z4833 u76 76),(R (R (R (R Z1760 u66 66) u97 97) u100 100) u106 106),(R (R (R (R Z1760 u66 66) u97 97) u100 100) u106 106)⟩,⟨Z2619,(R Z5222 u93 93),Z2619,Z2619⟩,⟨(R u111 Z3257 111),Z5639,(R u111 Z3257 111),(R u111 Z3257 111)⟩⟩,⟨⟨Z1182,(R (R u69 Z4248 69) u124 124),(R (R Z6874 u68 68) u108 108),Z1182⟩,⟨Z1834,(R (R Z4865 u76 76) u106 106),Z1834,Z1834⟩,⟨Z2682,(R Z5363 u106 106),Z2682,Z2682⟩,⟨Z3546,(R (R Z5673 u100 100) u107 107),Z3546,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3613,(R Z5694 u100 100),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1221,(R (R (R u69 Z4376 69) u93 93) u100 100),(R (R Z6934 u70 70) u85 85),Z1221⟩,⟨(R (R Z1897 u5 5) u45 45),(R (R Z4872 u76 76) u107 107),(R (R Z1897 u5 5) u45 45),(R (R Z1897 u5 5) u45 45)⟩,⟨(R Z2714 u124 124),(R Z5401 u124 124),(R Z2714 u124 124),(R Z2714 u124 124)⟩⟩,⟨⟨Z652,Z3823,(R (R Z5772 u106 106) u124 124),Z652⟩,⟨(R u28 (R u27 Z1401 27) 28),(R (R (R u69 Z4584 69) u106 106) u124 124),(R Z7601 u108 108),(R u28 (R u27 Z1401 27) 28)⟩,⟨Z2252,(R Z4976 u93 93),Z2252,Z2252⟩,⟨(R u126 (R u118 Z2818 118) 126),(R (R Z5545 u93 93) u106 106),(R u126 (R u118 Z2818 118) 126),(R u126 (R u118 Z2818 118) 126)⟩⟩,⟨⟨Z882,(R (R u69 Z3966 69) u124 124),(R (R Z6718 u68 68) u70 70),Z882⟩,⟨Z1606,(R Z4755 u76 76),(R (R Z7799 u99 99) u108 108),Z1606⟩,⟨(R u111 (R u109 Z2430 109) 111),(R Z5133 u100 100),(R u111 (R u109 Z2430 109) 111),(R u111 (R u109 Z2430 109) 111)⟩,⟨(R u118 Z2916 118),(R Z5610 u106 106),(R u118 Z2916 118),(R u118 Z2916 118)⟩⟩,⟨⟨Z1041,(R (R u69 Z4116 69) u124 124),(R Z6817 u68 68),Z1041⟩,⟨Z1820,(R (R (R Z4839 u76 76) u100 100) u106 106),Z1820,Z1820⟩,⟨Z2666,Z5246,Z2666,Z2666⟩,⟨Z3351,(R Z5656 u100 100),Z3351,Z3351⟩⟩⟩,⟨⟨⟨Z267,Z3645,(R (R Z5700 u100 100) u124 124),Z267⟩,⟨Z1288,(R (R u69 Z4412 69) u93 93),(R Z7001 u70 70),Z1288⟩,⟨Z2047,(R Z4885 u76 76),Z2047,Z2047⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z5515 u93 93),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨Z663,Z3854,(R (R Z5784 u106 106) u124 124),Z663⟩,⟨(R u28 Z1407 28),(R u69 Z4684 69),(R (R Z7654 u85 85) u101 101),(R u28 Z1407 28)⟩,⟨Z2257,(R Z4991 u100 100),Z2257,Z2257⟩,⟨Z2828,(R Z5566 u93 93),Z2828,Z2828⟩⟩,⟨⟨(R (R Z914 u66 66) u81 81),(R (R u69 Z4000 69) u76 76),(R (R Z6751 u68 68) u75 75),(R (R Z914 u66 66) u81 81)⟩,⟨(R u1 Z1672 1),(R (R Z4789 u76 76) u106 106),(R (R Z7823 u99 99) u108 108),(R u1 Z1672 1)⟩,⟨(R u57 Z2518 57),Z5178,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨(R u57 (R u27 Z3022 27) 57),(R (R Z5615 u106 106) u124 124),(R u57 (R u27 Z3022 27) 57),(R u57 (R u27 Z3022 27) 57)⟩⟩,⟨⟨Z1079,(R u69 Z4168 69),(R (R Z6849 u68 68) u99 99),Z1079⟩,⟨Z1825,(R (R Z4846 u76 76) u100 100),Z1825,Z1825⟩,⟨Z2673,(R (R Z5275 u106 106) u124 124),Z2673,Z2673⟩,⟨Z3390,(R (R (R Z5663 u100 100) u106 106) u107 107),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u7 Z338 7),Z3746,(R (R Z5707 u100 100) u124 124),(R u7 Z338 7)⟩,⟨(R u28 (R u27 Z1346 27) 28),(R (R u69 Z4492 69) u100 100),(R (R Z7223 u75 75) u108 108),(R u28 (R u27 Z1346 27) 28)⟩,⟨Z2243,(R Z4919 u124 124),Z2243,Z2243⟩,⟨(R u126 (R u118 Z2803 118) 126),(R (R (R Z5522 u93 93) u100 100) u106 106),(R u126 (R u118 Z2803 118) 126),(R u126 (R u118 Z2803 118) 126)⟩⟩,⟨⟨(R u7 Z716 7),Z3866,(R Z5841 u124 124),(R u7 Z716 7)⟩,⟨Z1553,(R (R u69 Z4704 69) u124 124),(R Z7698 u99 99),Z1553⟩,⟨Z2262,(R Z4999 u100 100),Z2262,Z2262⟩,⟨(R (R Z2874 u87 87) u103 103),(R (R Z5586 u93 93) u124 124),(R (R Z2874 u87 87) u103 103),(R (R Z2874 u87 87) u103 103)⟩⟩,⟨⟨(R u28 Z990 28),(R u69 Z4052 69),(R (R Z6770 u68 68) u77 77),(R u28 Z990 28)⟩,⟨Z1726,(R (R (R Z4817 u76 76) u93 93) u107 107),Z1726,Z1726⟩,⟨(R (R Z2582 u54 54) u58 58),(R Z5190 u124 124),(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,⟨Z3211,Z5634,Z3211,Z3211⟩⟩,⟨⟨(R u7 Z1132 7),(R (R u69 Z4184 69) u124 124),(R (R Z6859 u68 68) u108 108),(R u7 Z1132 7)⟩,⟨Z1830,(R (R Z4861 u76 76) u106 106),Z1830,Z1830⟩,⟨Z2679,(R (R Z5330 u93 93) u106 106),Z2679,Z2679⟩,⟨Z3495,(R (R Z5669 u100 100) u106 106),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R (R (R (R Z488 u66 66) u73 73) u76 76) u106 106),Z3783,(R Z5748 u124 124),(R (R (R (R Z488 u66 66) u73 73) u76 76) u106 106)⟩,⟨(R u28 (R u27 Z1397 27) 28),(R (R u69 Z4548 69) u124 124),(R (R Z7295 u77 77) u85 85),(R u28 (R u27 Z1397 27) 28)⟩,⟨Z2248,Z4939,Z2248,Z2248⟩,⟨(R u126 (R u118 Z2812 118) 126),(R (R Z5529 u93 93) u100 100),(R u126 (R u118 Z2812 118) 126),(R u126 (R u118 Z2812 118) 126)⟩⟩,⟨⟨(R (R (R Z809 u72 72) u76 76) u79 79),Z3881,Z5849,(R (R (R Z809 u72 72) u76 76) u79 79)⟩,⟨(R (R (R (R Z1600 u79 79) u87 87) u91 91) u93 93),(R (R u69 Z4732 69) u124 124),Z7774,(R (R (R (R Z1600 u79 79) u87 87) u91 91) u93 93)⟩,⟨(R u62 (R u46 Z2365 46) 62),Z5053,(R u62 (R u46 Z2365 46) 62),(R u62 (R u46 Z2365 46) 62)⟩,⟨(R (R Z2899 u54 54) u64 64),(R Z5598 u106 106),(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩⟩,⟨⟨Z1025,(R (R u69 Z4084 69) u106 106),(R Z6807 u68 68),Z1025⟩,⟨(R (R (R (R Z1762 u66 66) u97 97) u100 100) u106 106),(R Z4834 u76 76),(R (R (R (R Z1762 u66 66) u97 97) u100 100) u106 106),(R (R (R (R Z1762 u66 66) u97 97) u100 100) u106 106)⟩,⟨Z2623,(R Z5234 u93 93),Z2623,Z2623⟩,⟨(R (R (R Z3259 u123 123) u125 125) u128 128),Z5642,(R (R (R Z3259 u123 123) u125 125) u128 128),(R (R (R Z3259 u123 123) u125 125) u128 128)⟩⟩,⟨⟨Z1197,(R (R u69 Z4260 69) u93 93),(R (R Z6879 u68 68) u108 108),Z1197⟩,⟨Z1836,(R (R (R Z4866 u76 76) u106 106) u124 124),Z1836,Z1836⟩,⟨Z2683,Z5366,Z2683,Z2683⟩,⟨Z3589,(R (R (R Z5678 u100 100) u107 107) u124 124),Z3589,Z3589⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p9524 ok9524)
