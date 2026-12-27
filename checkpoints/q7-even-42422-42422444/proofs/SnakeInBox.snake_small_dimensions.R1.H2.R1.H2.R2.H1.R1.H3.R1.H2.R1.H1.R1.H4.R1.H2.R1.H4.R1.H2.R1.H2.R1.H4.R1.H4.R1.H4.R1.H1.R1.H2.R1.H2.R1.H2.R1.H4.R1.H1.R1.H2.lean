import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1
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
private def s36292 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3285391) (lf 57349) (lf 57349)) (node (lf 53328528777233) (lf 8265123213309972791320) (lf 53328528777233) (lf 53328528777233)) (node (lf 57729259986953) (lf 1026932871938015304) (lf 57729259986953) (lf 57729259986953)) (node (lf 66528037642341) (lf 8781370836397368541204) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 756683911430455428) (lf 116557561364508) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 7046766631) (lf 1080989262411497500) (lf 7046766631) (lf 7046766631)) (node (lf 7449862223) (lf 1053962167626055770) (lf 7449862223) (lf 7449862223)) (node (lf 16175186128) (lf 8781415875692177211418) (lf 16175186128) (lf 16175186128))) (node (node (lf 10805715081) (lf 9060679738) (lf 10805715081) (lf 10805715081)) (node (lf 62125695688749) (lf 1080956277599633448) (lf 62125695688749) (lf 62125695688749)) (node (lf 14564352199) (lf 7305604282303086018568) (lf 14564352199) (lf 14564352199)) (node (lf 3293453) (lf 909834883848290372) (lf 3293453) (lf 3293453))) (node (node (lf 2214797321) (lf 981868287690506264) (lf 2214797321) (lf 2214797321)) (node (lf 11732696719070564040734) (lf 8633995060882726027318) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 15101321375) (lf 7231799293808627335180) (lf 15101321375) (lf 15101321375)) (lf 3473723))) (node (node (node (lf 1597573) (lf 3187075) (lf 1597573) (lf 1597573)) (node (lf 2886000675) (lf 819747494782369820) (lf 2886000675) (lf 2886000675)) (node (lf 50032947060803) (lf 119854821228616) (lf 50032947060803) (lf 50032947060803)) (node (lf 61030076604459) (lf 7969930269934786052116) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 80999653353768227677749252) (lf 1026913083346157608) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 792726454291169416) (lf 819747495990444072) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 62128917192721) (lf 1144042956669255786) (lf 62128917192721) (lf 62128917192721)) (node (lf 1859795) (lf 792721502327144480) (lf 1859795) (lf 1859795))) (node (node (lf 14161207443) (lf 9329115208) (lf 14161207443) (lf 14161207443)) (node (lf 1080961229026295952) (lf 8053538860) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 66526963769429) (lf 7453232278088559411208) (lf 66526963769429) (lf 66526963769429)) (lf 3375389)) (node (node (lf 972861642219094152) (lf 9371702677753190219800) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 5033746499) (lf 9371927874227233570870) (lf 5033746499) (lf 5033746499)) (node (lf 1585320401457315920) (lf 7674566187574735667212) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3342663))) (node (node (node (lf 2483134469) (lf 83572212072472) (lf 2483134469) (lf 2483134469)) (node (lf 88255274378863047984037892) (lf 954863182198259740) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8043708269824413548682) (lf 8855392030659290234956) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 62129856929839) (lf 7305658333195195957270) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 647199) (lf 119856096297004) (lf 647199) (lf 647199)) (node (lf 1053937981793255562) (lf 918826688061177896) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 1080987069898670224) (lf 5903588682303826657288) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 3113082) (lf 7305703376888051138596) (lf 3113082) (lf 3113082))) (node (node (lf 954846693886673028) (lf 1008926172627337306) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 4228309015) (lf 1080987063388209196) (lf 4228309015) (lf 4228309015)) (node (lf 123709622493337) (lf 7453376393276635529224) (lf 123709622493337) (lf 123709622493337)) (lf 3227943)) (node (node (lf 18143888236557) (lf 8412535036313332006936) (lf 18143888236557) (lf 18143888236557)) (node (lf 55531042021381) (lf 112155286896698) (lf 55531042021381) (lf 55531042021381)) (node (lf 6778806307) (lf 7969786150348663422988) (lf 6778806307) (lf 6778806307)) (lf 3539285))) (node (node (node (lf 581639) (lf 1008889885857349643) (lf 581639) (lf 581639)) (node (lf 11342766243) (lf 123151745351708) (lf 11342766243) (lf 11342766243)) (node (lf 114912724033677) (lf 8634085149367948017748) (lf 114912724033677) (lf 114912724033677)) (node (lf 16040943791) (lf 972859989864153110) (lf 16040943791) (lf 16040943791))) (node (node (lf 7600842271574581133446) (lf 981884783385329718) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 4228243499) (lf 8634031081983163662376) (lf 4228243499) (lf 4228243499)) (node (lf 46734814781461) (lf 5903633718300100444168) (lf 46734814781461) (lf 46734814781461)) (node (lf 3227907) (lf 7305703380186586021930) (lf 3227907) (lf 3227907))) (node (node (lf 12282175639) (lf 125353654681700) (lf 12282175639) (lf 12282175639)) (node (lf 8120623145) (lf 1080963973643714614) (lf 8120623145) (lf 8120623145)) (node (lf 120410617757850) (lf 6124985642184786214924) (lf 120410617757850) (lf 120410617757850)) (lf 3326257)) (node (node (lf 6375596055) (lf 1080947480969412632) (lf 6375596055) (lf 6375596055)) (node (lf 12027628456416746422278) (lf 1053962166686400570) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 1603338648727093284) (lf 675621314945531924) (lf 1603338648727093284) (lf 1603338648727093284)) (lf 3391845)))) (node (node (node (node (lf 548869) (lf 3408241) (lf 548869) (lf 548869)) (node (lf 10625756950164884619280) (lf 8412724187497681911832) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 57730333745221) (lf 1144026463994478664) (lf 57730333745221) (lf 57730333745221)) (node (lf 66527500738601) (lf 7969732111551181389844) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 106507) (lf 8053293063) (lf 106507) (lf 106507)) (node (lf 57727649128485) (lf 131949449314332) (lf 57727649128485) (lf 57727649128485)) (node (lf 16040730831) (lf 1026943868396666976) (lf 16040730831) (lf 16040730831)) (node (lf 16174940336) (lf 855768598575562778) (lf 16174940336) (lf 16174940336))) (node (node (lf 14027071633) (lf 112159514787912) (lf 14027071633) (lf 14027071633)) (node (lf 11215841098488869093392) (lf 918834384642424876) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 14564253847) (lf 6125039683181291503624) (lf 14564253847) (lf 14564253847)) (node (lf 3260687) (lf 972885278631592004) (lf 3260687) (lf 3260687))) (node (node (lf 88520954929301) (lf 1080947480969052184) (lf 88520954929301) (lf 88520954929301)) (node (lf 17114325175) (lf 8043735279319965663286) (lf 17114325175) (lf 17114325175)) (node (lf 17114587355) (lf 675616916899020812) (lf 17114587355) (lf 17114587355)) (lf 3244351))) (node (node (node (lf 1335435) (lf 3416479) (lf 1335435) (lf 1335435)) (node (lf 15235063971) (lf 954855485616750620) (lf 15235063971) (lf 15235063971)) (node (lf 99739700883462732043010058) (lf 123153356161096) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 13355992207350703931434) (lf 5903651740395191353366) (lf 13355992207350703931434) (lf 13355992207350703931434))) (node (node (lf 112709673787525) (lf 92367030124551) (lf 112709673787525) (lf 112709673787525)) (node (lf 96768366002312) (lf 8264961092519480180776) (lf 96768366002312) (lf 96768366002312)) (node (lf 101553901350691461298454544) (lf 936825696562053132) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 8523817079) (lf 7969930276531855818784) (lf 8523817079) (lf 8523817079))) (node (node (lf 1220629) (lf 1080976068271767559) (lf 1220629) (lf 1220629)) (node (lf 3959873587) (lf 123151745351724) (lf 3959873587) (lf 3959873587)) (node (lf 66526426865689) (lf 7305676339897124077576) (lf 66526426865689) (lf 66526426865689)) (lf 3490077)) (node (node (lf 50031738724379) (lf 954846689523761176) (lf 50031738724379) (lf 50031738724379)) (node (lf 15235326147) (lf 1008906380142968886) (lf 15235326147) (lf 15235326147)) (node (lf 123710025179345) (lf 7453223273088327909388) (lf 123710025179345) (lf 123710025179345)) (lf 3342667))) (node (node (node (lf 10000343173) (lf 819738698689216519) (lf 10000343173) (lf 10000343173)) (node (lf 125355601207458) (lf 1053942375476805660) (lf 125355601207458) (lf 125355601207458)) (node (lf 8634058124478159274122) (lf 8412724216084984234060) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 13503584176538449985582) (lf 7969759134248457289750) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 1187975) (lf 8053424139) (lf 1187975) (lf 1187975)) (node (lf 26941055131661) (lf 1053934678895558696) (lf 26941055131661) (lf 26941055131661)) (node (lf 6107586627) (lf 7453115184498247565320) (lf 6107586627) (lf 6107586627)) (node (lf 14093884496544902529086) (lf 7969849213937586257956) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 116558434312324) (lf 119856096542810) (lf 116558434312324) (lf 116558434312324)) (node (lf 105015642841255) (lf 125352379449388) (lf 105015642841255) (lf 105015642841255)) (node (lf 50033349713947) (lf 891787499989942280) (lf 50033349713947) (lf 50033349713947)) (lf 3162411)) (node (node (lf 1279039888305635340) (lf 9371765728147973521432) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 125908377182403) (lf 125351037042746) (lf 125908377182403) (lf 125908377182403)) (node (lf 15369789603) (lf 7969876222341210996748) (lf 15369789603) (lf 15369789603)) (lf 3391835))) (node (node (node (lf 1630343) (lf 1026904287253135384) (lf 1630343) (lf 1630343)) (node (lf 12282290339) (lf 8053653532) (lf 12282290339) (lf 12282290339)) (node (lf 112713499443340) (lf 8855464092651374805076) (lf 112713499443340) (lf 112713499443340)) (node (lf 17114718383) (lf 7453205266386399789082) (lf 17114718383) (lf 17114718383))) (node (node (lf 3288473613) (lf 1026920779927552054) (lf 3288473613) (lf 3288473613)) (node (lf 7449600047) (lf 8265123222106065813544) (lf 7449600047) (lf 7449600047)) (node (lf 1531270608053633044) (lf 7231799291609604079624) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3350935) (lf 7453367404769078444074) (lf 3350935) (lf 3350935))) (node (node (lf 6715326495144419672198) (lf 128652189565034) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 8120508441) (lf 954863182198407222) (lf 8120508441) (lf 8120508441)) (node (lf 69825498701903) (lf 7231790286609372577804) (lf 69825498701903) (lf 69825498701903)) (lf 3473717)) (node (node (lf 12819112095) (lf 8265060162915189489688) (lf 12819112095) (lf 12819112095)) (node (lf 1468216364241534982) (lf 1053967664244621370) (lf 1468216364241534982) (lf 1468216364241534982)) (node (lf 125909249589412) (lf 7010456383720266088468) (lf 125909249589412) (lf 125909249589412)) (lf 3539301)))) (node (node (node (node (lf 286739) (lf 3424627) (lf 286739) (lf 286739)) (node (lf 15100813471) (lf 9371954879332323426328) (lf 15100813471) (lf 15100813471)) (node (lf 48933703852041) (lf 1053958868151468104) (lf 48933703852041) (lf 48933703852041)) (node (lf 62129453998121) (lf 8781415872393642328084) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 1155211) (lf 92361929850887) (lf 1155211) (lf 1155211)) (node (lf 3288670217) (lf 918826688060948520) (lf 3288670217) (lf 3288670217)) (node (lf 14966972615) (lf 1144037459111116896) (lf 14966972615) (lf 14966972615)) (node (lf 974899) (lf 7969930273233320935450) (lf 974899) (lf 974899))) (node (node (lf 1543675923) (lf 123151745351691) (lf 1543675923) (lf 1543675923)) (node (lf 11216124826914660876304) (lf 1026920777309929516) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 14966907031) (lf 6272631650169745866760) (lf 14966907031) (lf 14966907031)) (node (lf 3211543) (lf 936857581124190278) (lf 3211543) (lf 3211543))) (node (node (lf 119307280507017) (lf 6715371531134182948888) (lf 119307280507017) (lf 119307280507017)) (node (lf 1564849) (lf 8855392018564662329398) (lf 1564849) (lf 1564849)) (node (lf 17114587343) (lf 7010456379322219577356) (lf 17114587343) (lf 17114587343)) (lf 3350935))) (node (node (node (lf 1597603) (lf 3539325) (lf 1597603) (lf 1597603)) (node (lf 12013887651) (lf 100059182366748) (lf 12013887651) (lf 12013887651)) (node (lf 113813212455107) (lf 125352379449416) (lf 113813212455107) (lf 113813212455107)) (node (lf 129207851638955) (lf 7305604289999667413014) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 112159649513604) (lf 1144006672784883719) (lf 112159649513604) (lf 112159649513604)) (node (lf 32438613270563) (lf 819747499211669544) (lf 32438613270563) (lf 32438613270563)) (node (lf 132506252353741) (lf 936838890701586468) (lf 132506252353741) (lf 132506252353741)) (node (lf 8121147497) (lf 6494001601647080685604) (lf 8121147497) (lf 8121147497))) (node (node (lf 46731190542357) (lf 981901276328181844) (lf 46731190542357) (lf 46731190542357)) (node (lf 12282388627) (lf 139646433034284) (lf 12282388627) (lf 12282388627)) (node (lf 66526426767385) (lf 765686710423339016) (lf 66526426767385) (lf 66526426767385)) (lf 3244321)) (node (node (lf 85232590957989897410068490) (lf 83570937135128) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 14161633475) (lf 1026920778652483638) (lf 14161633475) (lf 14161633475)) (node (lf 123709958062288) (lf 6494001588452941152268) (lf 123709958062288) (lf 123709958062288)) (lf 3244369))) (node (node (node (lf 11074117765) (lf 83572212318232) (lf 11074117765) (lf 11074117765)) (node (lf 125355601207428) (lf 4832313372) (lf 125355601207428) (lf 125355601207428)) (node (lf 42336231399437) (lf 1026932873280389196) (lf 42336231399437) (lf 42336231399437)) (node (lf 132507192090799) (lf 792716004769005590) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 1302667) (lf 100059450884107) (lf 1302667) (lf 1302667)) (node (lf 1351104630041640972) (lf 7822338313941447966760) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 14295916739) (lf 630578721601978376) (lf 14295916739) (lf 14295916739)) (node (lf 17114710238) (lf 8191327236412815376420) (lf 17114710238) (lf 17114710238))) (node (node (lf 10256524826167014998022) (lf 1053965467167572064) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 104465887019174) (lf 139646433427500) (lf 104465887019174) (lf 104465887019174)) (node (lf 12765696388194831515674) (lf 8191264170624869285896) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 3440941)) (node (node (lf 2214846491) (lf 1026904284635545624) (lf 2214846491) (lf 2214846491)) (node (lf 125908377182341) (lf 139646433034298) (lf 125908377182341) (lf 125908377182341)) (node (lf 15772442819) (lf 909804097522712588) (lf 15772442819) (lf 15772442819)) (lf 3211615))) (node (node (node (lf 79791760533807327459983364) (lf 83571944390680) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 26940786663461) (lf 116556286296092) (lf 26940786663461) (lf 26940786663461)) (node (lf 5436465223) (lf 1080980466855444564) (lf 5436465223) (lf 5436465223)) (node (lf 62129856913457) (lf 6493992588950267789338) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 5435957257) (lf 100064618807350) (lf 5435957257) (lf 5435957257)) (node (lf 16040468655) (lf 8855446054063609479208) (lf 16040468655) (lf 16040468655)) (node (lf 117112149942421) (lf 8191029983444245594120) (lf 117112149942421) (lf 117112149942421)) (node (lf 3211529) (lf 7969930282029413957674) (lf 3211529) (lf 3211529))) (node (node (lf 18143619768329) (lf 139647305891960) (lf 18143619768329) (lf 18143619768329)) (node (lf 11585104751532957909034) (lf 1053942375476953142) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 12913288357932668928030) (lf 7969660049559096819724) (lf 12913288357932668928030) (lf 12913288357932668928030)) (lf 3178809)) (node (node (lf 14966579355) (lf 9371864807339775852568) (lf 14966579355) (lf 14966579355)) (node (lf 48933166964805) (lf 1080992560946430010) (lf 48933166964805) (lf 48933166964805)) (node (lf 16040878247) (lf 8781343814799604269076) (lf 16040878247) (lf 16040878247)) (lf 3342697)))) (node (node (node (node (lf 1106053) (lf 3424633) (lf 1106053) (lf 1106053)) (node (lf 1008894837821472912) (lf 1053925883742339096) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 99135164195684672269221896) (lf 1008926169741606984) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 13282196222757233557544) (lf 882786897804951572) (lf 13282196222757233557544) (lf 13282196222757233557544))) (node (node (lf 1155085) (lf 92368305340456) (lf 1155085) (lf 1155085)) (node (lf 97318121824421) (lf 1080956277062205480) (lf 97318121824421) (lf 97318121824421)) (node (lf 53331750395977) (lf 1080989262948466788) (lf 53331750395977) (lf 53331750395977)) (node (lf 811091) (lf 738678306798600224) (lf 811091) (lf 811091))) (node (node (lf 12013707411) (lf 125353654517832) (lf 12013707411) (lf 12013707411)) (node (lf 11879653521) (lf 4832313388) (lf 11879653521) (lf 11879653521)) (node (lf 122060287819926) (lf 7453223270889304653832) (lf 122060287819926) (lf 122060287819926)) (node (lf 3326231) (lf 972891875701358672) (lf 3326231) (lf 3326231))) (node (node (lf 119307817394313) (lf 8264898033328603856920) (lf 119307817394313) (lf 119307817394313)) (node (lf 12752126112) (lf 8412697182392592056374) (lf 12752126112) (lf 12752126112)) (node (lf 53332690018385) (lf 6051252709085342334988) (lf 53332690018385) (lf 53332690018385)) (lf 3211591))) (node (node (node (lf 1409359877) (lf 3506559) (lf 1409359877) (lf 1409359877)) (node (lf 55528357437477) (lf 8053424156) (lf 55528357437477) (lf 55528357437477)) (node (lf 129206375243971) (lf 131949449314376) (lf 129206375243971) (lf 129206375243971)) (node (lf 129207784521898) (lf 6272631657866327261206) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 647185) (lf 9328607276) (lf 647185) (lf 647185)) (node (lf 90068884478223274941366282) (lf 1008898681950650408) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1080987069898670284) (lf 118755511042136) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 1040507) (lf 7305676355290286866468) (lf 1040507) (lf 1040507))) (node (node (lf 5704425477) (lf 116557293224020) (lf 5704425477) (lf 5704425477)) (node (lf 303125) (lf 116556286296108) (lf 303125) (lf 303125)) (node (lf 103972048137830297449857048) (lf 7453367386077380771848) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (lf 3195173)) (node (node (lf 119857371897994) (lf 7527091320773662916632) (lf 119857371897994) (lf 119857371897994)) (node (lf 55530505183301) (lf 9371999931821271629878) (lf 55530505183301) (lf 55530505183301)) (node (lf 123709555343520) (lf 7674611223571009454092) (lf 123709555343520) (lf 123709555343520)) (lf 3391829))) (node (node (node (lf 13221798021) (lf 954846689523597323) (lf 13221798021) (lf 13221798021)) (node (lf 10846928731713944436742) (lf 139646432919580) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 1495237412451287052) (lf 1144026463994839116) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 140203907735759) (lf 7674755344256643710998) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 1695879) (lf 100064886849590) (lf 1695879) (lf 1695879)) (node (lf 3288719399) (lf 918826691014000680) (lf 3288719399) (lf 3288719399)) (node (lf 1728659) (lf 6493920521460625080328) (lf 1728659) (lf 1728659)) (node (lf 140203706269886) (lf 7305703377987562766374) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 100615582834835) (lf 123154631426144) (lf 100615582834835) (lf 100615582834835)) (node (lf 855784546461073558) (lf 981884780365168694) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 120410684874907) (lf 5534689831825006821388) (lf 120410684874907) (lf 120410684874907)) (lf 3211569)) (node (node (lf 2080595991) (lf 954846689523990552) (lf 2080595991) (lf 2080595991)) (node (lf 1026937276495052932) (lf 116556286296122) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 57731139018789) (lf 999876090070286348) (lf 57731139018789) (lf 57731139018789)) (lf 3440993))) (node (node (node (lf 92919001325701) (lf 9328492572) (lf 92919001325701) (lf 92919001325701)) (node (lf 3288670247) (lf 1053965465221333020) (lf 3288670247) (lf 3288670247)) (node (lf 6375989323) (lf 8634103167064992415834) (lf 6375989323) (lf 6375989323)) (node (lf 1657386792662138928) (lf 8781397861293667696666) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 9731940489) (lf 119856096297018) (lf 9731940489) (lf 9731940489)) (node (lf 12819226791) (lf 8855464068462118993960) (lf 12819226791) (lf 12819226791)) (node (lf 972894631594852500) (lf 6125012661583527231496) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 3326217) (lf 7674737355146901635140) (lf 3326217) (lf 3326217))) (node (node (lf 48929945346057) (lf 83566776254488) (lf 48929945346057) (lf 48929945346057)) (node (lf 69823216705591) (lf 7822338321638029361206) (lf 69823216705591) (lf 69823216705591)) (node (lf 140202833862875) (lf 5682272791614206427148) (lf 140202833862875) (lf 140202833862875)) (lf 3309881)) (node (node (lf 8191210140627843104918) (lf 8634031073187070640152) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 57729796874311) (lf 139646433427514) (lf 57729796874311) (lf 57729796874311)) (node (lf 15973761190) (lf 7453205263087864905748) (lf 15973761190) (lf 15973761190)) (lf 3457387))))) (node (node (node (node (node (lf 90117) (lf 3309935) (lf 90117) (lf 90117)) (node (lf 53328528744465) (lf 8412697165899917639704) (lf 53328528744465) (lf 53328528744465)) (node (lf 48933703852101) (lf 1053954470104891464) (lf 48933703852101) (lf 48933703852101)) (node (lf 62129454227529) (lf 6272631656766815633428) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 756688309476966532) (lf 119856096296988) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 57727112241161) (lf 125352379449372) (lf 57727112241161) (lf 57727112241161)) (node (lf 14027448523) (lf 1080983765390327898) (lf 14027448523) (lf 14027448523)) (node (lf 16175186096) (lf 7305703371390492999706) (lf 16175186096) (lf 16175186096))) (node (node (lf 11879456905) (lf 8053538827) (lf 11879456905) (lf 11879456905)) (node (lf 26941055115281) (lf 9372026945722454507560) (lf 26941055115281) (lf 26941055115281)) (node (lf 14564352151) (lf 7453178234893030866952) (lf 14564352151) (lf 14564352151)) (node (lf 3162383) (lf 7969930296323065118788) (lf 3162383) (lf 3162383))) (node (node (lf 48930482233353) (lf 1008889885857382424) (lf 48930482233353) (lf 48930482233353)) (node (lf 96114251522628260181950494) (lf 8855355989767643299894) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 140202833862863) (lf 7453160222693544607756) (lf 140202833862863) (lf 140202833862863)) (lf 3506491))) (node (node (node (lf 1204359) (lf 3219847) (lf 1204359) (lf 1204359)) (node (lf 11208532131) (lf 92362869375004) (lf 11208532131) (lf 11208532131)) (node (lf 58829979623499) (lf 1026943867054456904) (lf 58829979623499) (lf 58829979623499)) (node (lf 13355992209000575549514) (lf 936830093333495828) (lf 13355992209000575549514) (lf 13355992209000575549514))) (node (node (lf 81000833945388945089052676) (lf 1053934681110429736) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 96768366002340) (lf 7527091329569755938856) (lf 96768366002340) (lf 96768366002340)) (node (lf 101553310987325458780586000) (lf 1144046255204139120) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 1859763) (lf 882793494874718240) (lf 1859763) (lf 1859763))) (node (node (lf 12013756563) (lf 139647305891912) (lf 12013756563) (lf 12013756563)) (node (lf 1466419) (lf 139646432919596) (lf 1466419) (lf 1466419)) (node (lf 53332287332377) (lf 8191102041038283653128) (lf 53332287332377) (lf 53332287332377)) (lf 3391773)) (node (node (lf 972865490711134344) (lf 819738698689380376) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 13356277955) (lf 8412724203990356328502) (lf 13356277955) (lf 13356277955)) (node (lf 1585320401457315872) (lf 7969714092754625363980) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3408201))) (node (node (node (lf 4630683653) (lf 756688309341978648) (lf 4630683653) (lf 4630683653)) (node (lf 125905424130211) (lf 981884780365135900) (lf 125905424130211) (lf 125905424130211)) (node (lf 8634004080183119200394) (lf 954875279242330188) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 69826438324303) (lf 6494019608349008805910) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 647215) (lf 125353654517804) (lf 647215) (lf 647215)) (node (lf 128654538793098) (lf 954855485617012776) (lf 128654538793098) (lf 128654538793098)) (node (lf 1080987069898653840) (lf 6124949611188743929864) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 2089087) (lf 7453277329477995986980) (lf 2089087) (lf 2089087))) (node (node (lf 116558434312338) (lf 1026940571136852058) (lf 116558434312338) (lf 116558434312338)) (node (lf 3691307031) (lf 123153356161068) (lf 3691307031) (lf 3691307031)) (node (lf 123159866671256) (lf 7674737322161552801800) (lf 123159866671256) (lf 123159866671256)) (lf 3260711)) (node (node (lf 15944730714125) (lf 8633895965198249279512) (lf 15944730714125) (lf 15944730714125)) (node (lf 97926681079912863791333380) (lf 116553870278714) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1876195) (lf 792710507210866700) (lf 1876195) (lf 1876195)) (lf 3227993))) (node (node (node (lf 1122439) (lf 1008889888743620632) (lf 1122439) (lf 1122439)) (node (lf 100617059377319) (lf 125351037042716) (lf 100617059377319) (lf 100617059377319)) (node (lf 114362968260804) (lf 8855446078252865290324) (lf 114362968260804) (lf 114362968260804)) (node (lf 140203773485263) (lf 6051252716781923729434) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 1187857) (lf 981884783653765174) (lf 1187857) (lf 1187857)) (node (lf 7449468971) (lf 8855392010868080934952) (lf 7449468971) (lf 7449468971)) (node (lf 48933972254741) (lf 6124994647185017716744) (lf 48933972254741) (lf 48933972254741)) (node (lf 3252619) (lf 7969786166841337839658) (lf 3252619) (lf 3252619))) (node (node (lf 100615985488019) (lf 1144039659006836836) (lf 100615985488019) (lf 100615985488019)) (node (lf 335897) (lf 100063611666486) (lf 335897) (lf 335897)) (node (lf 999919527894007962) (lf 6272559594774731063308) (lf 999919527894007962) (lf 999919527894007962)) (lf 3375413)) (node (node (lf 6375858207) (lf 83570937364504) (lf 6375858207) (lf 6375858207)) (node (lf 12027628456416746422278) (lf 119854821228602) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 125909316706469) (lf 5903651739295679725588) (lf 125909316706469) (lf 125909316706469)) (lf 3424613)))) (node (node (node (node (lf 155659) (lf 3457393) (lf 155659) (lf 155659)) (node (lf 10625756950164750401552) (lf 8634085116382599184408) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 48933166948361) (lf 981901273039798344) (lf 48933166948361) (lf 48933166948361)) (node (lf 57731139051561) (lf 738671709728833556) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 221195) (lf 8053293067) (lf 221195) (lf 221195)) (node (lf 2751766537) (lf 139646433427484) (lf 2751766537) (lf 2751766537)) (node (lf 13893198023) (lf 9371972933313251541088) (lf 13893198023) (lf 13893198023)) (node (lf 1007735) (lf 7969885237237047148570) (lf 1007735) (lf 1007735))) (node (node (lf 14027202705) (lf 116557561364552) (lf 14027202705) (lf 14027202705)) (node (lf 11216124826914795126824) (lf 954863182198259756) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 14967005383) (lf 6493974564656153624584) (lf 14967005383) (lf 14967005383)) (node (lf 3293455) (lf 8781623064364780814404) (lf 3293455) (lf 3293455))) (node (node (lf 84122774184073) (lf 83570937004056) (lf 84122774184073) (lf 84122774184073)) (node (lf 17114325167) (lf 8265096208204882935862) (lf 17114325167) (lf 17114325167)) (node (lf 14967070879) (lf 6051225687487578062860) (lf 14967070879) (lf 14967070879)) (lf 3277119))) (node (node (node (lf 1597579) (lf 3441021) (lf 1597579) (lf 1597579)) (node (lf 11476983971) (lf 1008898681950502940) (lf 11476983971) (lf 11476983971)) (node (lf 99740291179273090748661770) (lf 1144037459110920264) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 131407411962059) (lf 6051225692985136201750) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 79174300680324) (lf 92368037412904) (lf 79174300680324) (lf 79174300680324)) (node (lf 96768365985928) (lf 8412535045109425029160) (lf 96768365985928) (lf 96768365985928)) (node (lf 123709085573325) (lf 76974069186572) (lf 123709085573325) (lf 123709085573325)) (node (lf 8121147447) (lf 936836690403262496) (lf 8121147447) (lf 8121147447))) (node (node (lf 1946329107) (lf 1080976070084001868) (lf 1946329107) (lf 1946329107)) (node (lf 3959840803) (lf 125351037042732) (lf 3959840803) (lf 3959840803)) (node (lf 66526963769417) (lf 7453250292487068925960) (lf 66526963769417) (lf 66526963769417)) (lf 3522845)) (node (node (lf 50031738740763) (lf 981868287690637336) (lf 50031738740763) (lf 50031738740763)) (node (lf 13624729795) (lf 9371954895824997842998) (lf 13624729795) (lf 13624729795)) (node (lf 123710025179297) (lf 7674584201973245181964) (lf 123710025179297) (lf 123710025179297)) (lf 3457357))) (node (node (node (lf 11074084997) (lf 819738704125280280) (lf 11074084997) (lf 11074084997)) (node (lf 1026913085091496068) (lf 1080963973643681820) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 1679437) (lf 8855446073854818779212) (lf 1679437) (lf 1679437)) (node (lf 16175194347) (lf 765694407004733462) (lf 16175194347) (lf 16175194347))) (node (node (lf 1302673) (lf 9329115180) (lf 1302673) (lf 1302673)) (node (lf 24741897609229) (lf 1080956277062434856) (lf 24741897609229) (lf 24741897609229)) (node (lf 6107586579) (lf 7674476113383164837896) (lf 6107586579) (lf 6107586579)) (node (lf 14093884496544902398014) (lf 7674728330355460833316) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 1237015) (lf 1144034161448697946) (lf 1237015) (lf 1237015)) (node (lf 105015642841239) (lf 1144039658134208556) (lf 105015642841239) (lf 105015642841239)) (node (lf 12765696389844703002698) (lf 8781541966586139164680) (lf 12765696389844703002698) (lf 12765696389844703002698)) (lf 3195179)) (node (node (lf 1279038238836817932) (lf 83567716024344) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 125908377247941) (lf 128649974579258) (lf 125908377247941) (lf 125908377247941)) (node (lf 1925347) (lf 882782499758440460) (lf 1925347) (lf 1925347)) (lf 3440987))) (node (node (node (lf 1122313) (lf 1053925885017407512) (lf 1122313) (lf 1122313)) (node (lf 12282355879) (lf 112158239719452) (lf 12282355879) (lf 12282355879)) (node (lf 114362968211596) (lf 1026937271326900308) (lf 114362968211596) (lf 114362968211596)) (node (lf 9372026984762365821102) (lf 7674566195271317061658) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 5435957261) (lf 1053942377691824182) (lf 5435957261) (lf 5435957261)) (node (lf 11879702699) (lf 981877085797302312) (lf 11879702699) (lf 11879702699)) (node (lf 1531272257522401300) (lf 7453160220494521352200) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 3482023) (lf 7674728333653995716650) (lf 3482023) (lf 3482023))) (node (node (lf 1253401) (lf 1144042957541720170) (lf 1253401) (lf 1253401)) (node (lf 1405189058061467672) (lf 981884780365283382) (lf 1405189058061467672) (lf 1405189058061467672)) (node (lf 69825498701855) (lf 7305577262904345001996) (lf 69825498701855) (lf 69825498701855)) (lf 3506485)) (node (node (lf 14966595743) (lf 8412634115505134338072) (lf 14966595743) (lf 14966595743)) (node (lf 1630403) (lf 1080989262411497530) (lf 1630403) (lf 1630403)) (node (lf 125909249589412) (lf 7453178241490100633620) (lf 125909249589412) (lf 125909249589412)) (lf 3178857)))) (node (node (node (node (lf 548883) (lf 3252619) (lf 548883) (lf 548883)) (node (lf 10805780625) (lf 8855464059666025971736) (lf 10805780625) (lf 10805780625)) (node (lf 57729796874249) (lf 1080980466318344264) (lf 57729796874249) (lf 57729796874249)) (node (lf 66527500509225) (lf 7969786154746709934100) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 1269899) (lf 92368305225768) (lf 1269899) (lf 1269899)) (node (lf 7046832169) (lf 954855485616783400) (lf 7046832169) (lf 7046832169)) (node (lf 16040714439) (lf 8855491123045232099428) (lf 16040714439) (lf 16040714439)) (node (lf 1007715) (lf 936833391868379162) (lf 1007715) (lf 1007715))) (node (node (lf 1812127763) (lf 123154631229512) (lf 1812127763) (lf 1812127763)) (node (lf 11879702697) (lf 1080963973643681836) (lf 11879702697) (lf 11879702697)) (node (lf 122060287918278) (lf 6493992579054663139336) (lf 122060287918278) (lf 122060287918278)) (node (lf 3227927) (lf 972886378143219782) (lf 3227927) (lf 3227927))) (node (node (lf 88520954912905) (lf 756688304174596120) (lf 88520954912905) (lf 88520954912905)) (node (lf 1564833) (lf 954863184614424630) (lf 1564833) (lf 1564833)) (node (lf 17114587295) (lf 7453178237092054122508) (lf 17114587295) (lf 17114587295)) (lf 3547567))) (node (node (node (lf 7158066364012550996100) (lf 3359103) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 15235113123) (lf 4832198684) (lf 15235113123) (lf 15235113123)) (node (lf 120410416455883) (lf 1144039658134208584) (lf 120410416455883) (lf 120410416455883)) (node (lf 130857656139978) (lf 7969687076654419230742) (lf 130857656139978) (lf 130857656139978))) (node (node (lf 139275) (lf 1144006672784883723) (lf 139275) (lf 139275)) (node (lf 58827831877675) (lf 9371765736944066543656) (lf 58827831877675) (lf 58827831877675)) (node (lf 123709085556881) (lf 90168208719908) (lf 123709085556881) (lf 123709085556881)) (node (lf 8121147481) (lf 7231871364596804927524) (lf 8121147481) (lf 8121147481))) (node (node (lf 5704458261) (lf 1026937272601968724) (lf 5704458261) (lf 5704458261)) (node (lf 100067571941522) (lf 112158239719468) (lf 100067571941522) (lf 100067571941522)) (node (lf 12691792317210304249880) (lf 7305703361494888349704) (lf 12691792317210304249880) (lf 12691792317210304249880)) (lf 3277089)) (node (node (lf 120407194820755) (lf 1143997876691894296) (lf 120407194820755) (lf 120407194820755)) (node (lf 15235375299) (lf 9371972910223507357750) (lf 15235375299) (lf 15235375299)) (node (lf 123709958062240) (lf 747674510937079820) (lf 123709958062240) (lf 123709958062240)) (lf 3293521))) (node (node (node (lf 13221601413) (lf 83572212432920) (lf 13221601413) (lf 13221601413)) (node (lf 1368103) (lf 123151745237020) (lf 1368103) (lf 1368103)) (node (lf 44535388872717) (lf 9371972922318135263308) (lf 44535388872717) (lf 44535388872717)) (node (lf 17114734831) (lf 7453367393773962166294) (lf 17114734831) (lf 17114734831))) (node (node (lf 1433739) (lf 100064886734902) (lf 1433739) (lf 1433739)) (node (lf 1351106279510409228) (lf 8265060171711282511912) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 14295916691) (lf 5534689829625983565832) (lf 14295916691) (lf 14295916691)) (node (lf 17114710206) (lf 972867686445547556) (lf 17114710206) (lf 17114710206))) (node (node (lf 10256632912558071889926) (lf 1080987064931844192) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 104465887019158) (lf 100060390441014) (lf 104465887019158) (lf 104465887019158)) (node (lf 104576584825607806998102042) (lf 7969930263337716285448) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 3457325)) (node (node (lf 2214846487) (lf 1053925882802421784) (lf 2214846487) (lf 2214846487)) (node (lf 1026937276964839618) (lf 1053954470104891450) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 15772442787) (lf 7969930265536739541004) (lf 15772442787) (lf 15772442787)) (lf 3277151))) (node (node (node (lf 79791760605864921497911300) (lf 83570936971275) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 2751782949) (lf 1144030862041055260) (lf 2751782949) (lf 2751782949)) (node (lf 6376005711) (lf 1144030862041350228) (lf 6376005711) (lf 6376005711)) (node (lf 62129856716849) (lf 7305649328194964455450) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 3288604689) (lf 100064887242806) (lf 3288604689) (lf 3288604689)) (node (lf 11745452199) (lf 1008898683561574440) (lf 11745452199) (lf 11745452199)) (node (lf 119311307415701) (lf 675614717875765256) (lf 119311307415701) (lf 119311307415701)) (node (lf 3227913) (lf 7674728336952530599984) (lf 3227913) (lf 3227913))) (node (node (lf 2214797335) (lf 756688302966538264) (lf 2214797335) (lf 2214797335)) (node (lf 11585104751532957909018) (lf 1080963973643829302) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 12913288357382577569822) (lf 8191020978444014092300) (lf 12913288357382577569822) (lf 12913288357382577569822)) (lf 3211577)) (node (node (lf 12819095703) (lf 8043735262827291246616) (lf 12819095703) (lf 12819095703)) (node (lf 57729259987013) (lf 128650914381882) (lf 57729259987013) (lf 57729259987013)) (node (lf 15235342503) (lf 6051252713483388846100) (lf 15235342503) (lf 15235342503)) (lf 3359083)))) (node (node (node (node (lf 1138821) (lf 3449251) (lf 1138821) (lf 1138821)) (node (lf 1335331) (lf 1080947481506611224) (lf 1335331) (lf 1335331)) (node (lf 99135754491495030974873608) (lf 1026940568519524424) (lf 99135754491495030974873608) (lf 99135754491495030974873608)) (node (lf 13282196226605859799080) (lf 7969885233938512265236) (lf 13282196226605859799080) (lf 13282196226605859799080))) (node (node (lf 24740957921293) (lf 92368305455144) (lf 24740957921293) (lf 24740957921293)) (node (lf 92919941079177) (lf 92367030157352) (lf 92919941079177) (lf 92919941079177)) (node (lf 62127843418185) (lf 9372026978707803340900) (lf 62127843418185) (lf 62127843418185)) (node (lf 811059) (lf 6494001599448057430048) (lf 811059) (lf 811059))) (node (node (lf 14161191059) (lf 128652189450312) (lf 14161191059) (lf 14161191059)) (node (lf 16174686377) (lf 119852807700524) (lf 16174686377) (lf 16174686377)) (node (lf 122059885166742) (lf 738665112659066888) (lf 122059885166742) (lf 122059885166742)) (node (lf 3195163) (lf 8781623070961850581072) (lf 3195163) (lf 3195163))) (node (node (lf 720660063086346376) (lf 8412471985918548705304) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 1597507) (lf 8634058111277509328950) (lf 1597507) (lf 1597507)) (node (lf 53332690018337) (lf 6272613637970259607564) (lf 53332690018337) (lf 53332690018337)) (lf 3227975))) (node (node (node (lf 2483101701) (lf 3539327) (lf 2483101701) (lf 2483101701)) (node (lf 6778331173) (lf 100059450884124) (lf 6778331173) (lf 6778331173)) (node (lf 129207314784459) (lf 1144046255204073544) (lf 129207314784459) (lf 129207314784459)) (node (lf 1071985919098699946) (lf 6493992586751244533782) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 385035) (lf 9060286508) (lf 385035) (lf 385035)) (node (lf 90068884532267569981440010) (lf 1026913080728567848) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1008921229322190992) (lf 5460866824533992112136) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 1007723) (lf 7453250307880231714852) (lf 1007723) (lf 1007723))) (node (node (lf 117108257235091) (lf 116556286296075) (lf 117108257235091) (lf 117108257235091)) (node (lf 169328146415636) (lf 1144030862041055276) (lf 169328146415636) (lf 169328146415636)) (node (lf 15101272277) (lf 7674728314962298044424) (lf 15101272277) (lf 15101272277)) (lf 3227941)) (node (node (lf 119857170497674) (lf 7822239225953552613400) (lf 119857170497674) (lf 119857170497674)) (node (lf 42336097181701) (lf 1080963974181027894) (lf 42336097181701) (lf 42336097181701)) (node (lf 1859683) (lf 7969759128750899150860) (lf 1859683) (lf 1859683)) (lf 3424597))) (node (node (node (lf 73735) (lf 954846693215076376) (lf 73735) (lf 73735)) (node (lf 10846928735012546469894) (lf 112155286896668) (lf 10846928735012546469894) (lf 10846928735012546469894)) (node (lf 1495239061920055308) (lf 8634058127770183745620) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 140203907735727) (lf 7969903249436533407766) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 1433759) (lf 918834388870463542) (lf 1433759) (lf 1433759)) (node (lf 4228259887) (lf 8043735271623384268840) (lf 4228259887) (lf 4228259887)) (node (lf 14698569923) (lf 7674512142180183867400) (lf 14698569923) (lf 14698569923)) (node (lf 3162371) (lf 7969786164642314584102) (lf 3162371) (lf 3162371))) (node (node (lf 10268893331) (lf 1080989264223535204) (lf 10268893331) (lf 10268893331)) (node (lf 450601) (lf 1008906378532044854) (lf 450601) (lf 450601)) (node (lf 122060489244874) (lf 5682263784414951669772) (lf 122060489244874) (lf 122060489244874)) (lf 3244337)) (node (node (lf 4228112411) (lf 1008889885857742872) (lf 4228112411) (lf 4228112411)) (node (lf 8412670172895966150788) (lf 1144030862041055290) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1603338648727339076) (lf 1071933684510949388) (lf 1603338648727339076) (lf 1603338648727339076)) (lf 3490145))) (node (node (node (lf 92919001391241) (lf 100064618266652) (lf 92919001391241) (lf 92919001391241)) (node (lf 26940786663433) (lf 1080987063388209180) (lf 26940786663433) (lf 26940786663433)) (node (lf 7449731147) (lf 8855464095949909688410) (lf 7449731147) (lf 7449731147)) (node (lf 1657386792661942320) (lf 7010528444612839030810) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 10805715085) (lf 125353654517818) (lf 10805715085) (lf 10805715085)) (node (lf 16040452263) (lf 1026913082071089192) (lf 16040452263) (lf 16040452263)) (node (lf 117112082825364) (lf 6272586614173472079880) (lf 117112082825364) (lf 117112082825364)) (node (lf 3178765) (lf 7969885260326791331908) (lf 3178765) (lf 3178765))) (node (node (lf 5972893719) (lf 83567715778584) (lf 5972893719) (lf 5972893719)) (node (lf 69823216705583) (lf 8043699250522946633782) (lf 69823216705583) (lf 69823216705583)) (node (lf 123710025195679) (lf 6051207673089068548108) (lf 123710025195679) (lf 123710025195679)) (lf 3359035)) (node (node (lf 1318945) (lf 8855392002071987912728) (lf 1318945) (lf 1318945)) (node (lf 44535120453641) (lf 954875276826345544) (lf 44535120453641) (lf 44535120453641)) (node (lf 15168225446) (lf 7674566191972782178324) (lf 15168225446) (lf 15168225446)) (lf 3539307))))) (node (node (node (node (node (lf 155653) (lf 3342703) (lf 155653) (lf 155653)) (node (lf 10625473221738958618640) (lf 981868289704280088) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 57729796874309) (lf 1080976068271767624) (lf 57729796874309) (lf 57729796874309)) (node (lf 62129454227497) (lf 6493992585651732906004) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 756688309946753158) (lf 123154631229468) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 3288670245) (lf 1144039658134208540) (lf 3288670245) (lf 3288670245)) (node (lf 14027448519) (lf 1144034160576233562) (lf 14027448519) (lf 14027448519)) (node (lf 132507124760752) (lf 7969786158045244817434) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 14026940553) (lf 9329115194) (lf 14026940553) (lf 14026940553)) (node (lf 62125695672361) (lf 1144006672785539112) (lf 62125695672361) (lf 62125695672361)) (node (lf 14967054535) (lf 7969687068957837836296) (lf 14967054535) (lf 14967054535)) (node (lf 3211535) (lf 936856481612562500) (lf 3211535) (lf 3211535))) (node (node (lf 5972959257) (lf 1026904284635299864) (lf 5972959257) (lf 5972959257)) (node (lf 12819292335) (lf 918834387595395126) (lf 12819292335) (lf 12819292335)) (node (lf 140202833862815) (lf 7674521151578461880332) (lf 140202833862815) (lf 140202833862815)) (lf 3522875))) (node (node (node (lf 1335431) (lf 3375485) (lf 1335431) (lf 1335431)) (node (lf 11476967587) (lf 92363808899100) (lf 11476967587) (lf 11476967587)) (node (lf 58829979639883) (lf 1053965465221333064) (lf 58829979639883) (lf 58829979639883)) (node (lf 13355992209000575549482) (lf 972858890352525332) (lf 13355992209000575549482) (lf 13355992209000575549482))) (node (node (lf 81000834017446539126980612) (lf 1080956277062172679) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 792726454291169416) (lf 7822239234749645635624) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 101553901283135817486237712) (lf 666609718919331852) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 1728691) (lf 7674755349754201849888) (lf 1728691) (lf 1728691))) (node (node (lf 14161240211) (lf 981896878281670732) (lf 14161240211) (lf 14161240211)) (node (lf 450611) (lf 116553870278700) (lf 450611) (lf 450611)) (node (lf 66526426865737) (lf 747672311913824264) (lf 66526426865737) (lf 66526426865737)) (lf 3440925)) (node (node (lf 972865490711117960) (lf 83566776385560) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 13624713411) (lf 8634085132875273601078) (lf 13624713411) (lf 13624713411)) (node (lf 1585320401457250336) (lf 720652913172807692) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3195211))) (node (node (node (lf 4630814725) (lf 756688309610414104) (lf 4630814725) (lf 4630814725)) (node (lf 125905424130181) (lf 1008906378532012060) (lf 125905424130181) (lf 125905424130181)) (node (lf 8634058124478226456714) (lf 8855419052257054507084) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 13503521126143666798638) (lf 7453250300183650320406) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 81605370723245044590002182) (lf 128652189450284) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 128654337392778) (lf 1008898681950765096) (lf 128654337392778) (lf 128654337392778)) (node (lf 1728595) (lf 6493884492663606050824) (lf 1728595) (lf 1728595)) (node (lf 69826438225983) (lf 7969786163542802956324) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 954846693886673028) (lf 1053962168901124186) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 34638307581975) (lf 1144037459110920236) (lf 34638307581975) (lf 34638307581975)) (node (lf 1794139) (lf 7969885227341442498568) (lf 1794139) (lf 1794139)) (lf 3309863)) (node (node (lf 18143888187405) (lf 8855256894083166552088) (lf 18143888187405) (lf 18143888187405)) (node (lf 117111747289283) (lf 119852807815226) (lf 117111747289283) (lf 117111747289283)) (node (lf 15772459235) (lf 7231979437793722482700) (lf 15772459235) (lf 15772459235)) (lf 3277145))) (node (node (node (lf 1237127) (lf 1026904284635267079) (lf 1237127) (lf 1237127)) (node (lf 11745435815) (lf 128649974579228) (lf 11745435815) (lf 11745435815)) (node (lf 936861435992506508) (lf 1008922872817385556) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 140203773485231) (lf 6272613645666841002010) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 1140957193) (lf 1008906381149601846) (lf 1140957193) (lf 1140957193)) (node (lf 4228243495) (lf 954855488033030184) (lf 4228243495) (lf 4228243495)) (node (lf 1531272257522516036) (lf 6272568599774962565128) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 3260675) (lf 792726999885283370) (lf 3260675) (lf 3260675))) (node (node (lf 12282159251) (lf 1080992562758418538) (lf 12282159251) (lf 12282159251)) (node (lf 991273) (lf 1144014369366425654) (lf 991273) (lf 991273)) (node (lf 1826911) (lf 6493920523659648335884) (lf 1826911) (lf 1826911)) (lf 3391797)) (node (node (lf 10805829787) (lf 1143997876692123672) (lf 10805829787) (lf 10805829787)) (node (lf 1468213065706651654) (lf 1144034160575987770) (lf 1468213065706651654) (lf 1468213065706651654)) (node (lf 15369781444) (lf 6051225691885624573972) (lf 15369781444) (lf 15369781444)) (lf 3457381)))) (node (node (node (node (lf 286731) (lf 3482023) (lf 286731) (lf 286731)) (node (lf 10805829785) (lf 8855446045267516456984) (lf 10805829785) (lf 10805829785)) (node (lf 57729259970569) (lf 1008922871206674504) (lf 57729259970569) (lf 57729259970569)) (node (lf 66528037642313) (lf 7969741118750436147220) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 352267) (lf 9329115164) (lf 352267) (lf 352267)) (node (lf 7046766629) (lf 92362869407784) (lf 7046766629) (lf 7046766629)) (node (lf 14966972619) (lf 1053965466160939104) (lf 14966972619) (lf 14966972619)) (node (lf 974947) (lf 891797395594592282) (lf 974947) (lf 974947))) (node (node (lf 7674638256168252833928) (lf 119856096297032) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 91882494582086001678942224) (lf 981884780365135916) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 14967005335) (lf 720650714149552136) (lf 14967005335) (lf 14967005335)) (node (lf 3326223) (lf 1071964470836527172) (lf 3326223) (lf 3326223))) (node (node (lf 88520954929289) (lf 1143997876691763224) (lf 88520954929289) (lf 88520954929289)) (node (lf 17114325151) (lf 8412670160794827784246) (lf 17114325151) (lf 17114325151)) (node (lf 140202699612367) (lf 6272586616372495335436) (lf 140202699612367) (lf 140202699612367)) (lf 3309887))) (node (node (node (lf 1335443) (lf 3473789) (lf 1335443) (lf 1335443)) (node (lf 12013854883) (lf 1026913080728420380) (lf 12013854883) (lf 12013854883)) (node (lf 99740291233317385855918090) (lf 1053967664244621384) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 131407411962027) (lf 6272586621870053474326) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 918813498284261508) (lf 92367030124555) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 1400875) (lf 8633895973994342301736) (lf 1400875) (lf 1400875)) (node (lf 132505178595533) (lf 738671711003901972) (lf 132505178595533) (lf 132505178595533)) (node (lf 8523800631) (lf 972865487422292000) (lf 8523800631) (lf 8523800631))) (node (node (lf 46731190509587) (lf 112158239719435) (lf 46731190509587) (lf 46731190509587)) (node (lf 3959840787) (lf 131948912115756) (lf 3959840787) (lf 3959840787)) (node (lf 53332287234073) (lf 7969759126551875895304) (lf 53332287234073) (lf 53332287234073)) (lf 3178785)) (node (node (lf 50031738707987) (lf 1008889885857513496) (lf 50031738707987) (lf 50031738707987)) (node (lf 14161600707) (lf 8634103147273783115830) (lf 14161600707) (lf 14161600707)) (node (lf 123710025113761) (lf 7969732107153134878732) (lf 123710025113761) (lf 123710025113761)) (lf 3490125))) (node (node (node (lf 13221568645) (lf 819738698689216523) (lf 13221568645) (lf 13221568645)) (node (lf 1026913085091496068) (lf 100063611633692) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 44535388921925) (lf 1008918474770874444) (lf 44535388921925) (lf 44535388921925)) (node (lf 140203907735787) (lf 7305703369191469744150) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 1433745) (lf 139647305891884) (lf 1433745) (lf 1433745)) (node (lf 26941055082509) (lf 92367030386728) (lf 26941055082509) (lf 26941055082509)) (node (lf 1745107) (lf 7969624018563054534664) (lf 1745107) (lf 1745107)) (node (lf 14093884496544365527102) (lf 882795693897973796) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 30238650343447) (lf 1026943869403299936) (lf 30238650343447) (lf 30238650343447)) (node (lf 100617327796375) (lf 128650914381868) (lf 100617327796375) (lf 100617327796375)) (node (lf 12765696389844703002650) (lf 7674755336560062316552) (lf 12765696389844703002650) (lf 12765696389844703002650)) (lf 3260715)) (node (node (lf 1279039888305586188) (lf 954846689523875864) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 117111747289221) (lf 131948912115770) (lf 117111747289221) (lf 117111747289221)) (node (lf 1859779) (lf 7674755338759085572108) (lf 1859779) (lf 1859779)) (lf 3473755))) (node (node (node (lf 40134926082057) (lf 1080947482781679640) (lf 40134926082057) (lf 40134926082057)) (node (lf 6715398561535624495238) (lf 1026937269984591900) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1695823) (lf 9371972926716181774420) (lf 1695823) (lf 1695823)) (node (lf 1974385) (lf 7969714100451206758426) (lf 1974385) (lf 1974385))) (node (node (lf 2214731785) (lf 1080963975187660854) (lf 2214731785) (lf 2214731785)) (node (lf 11879702695) (lf 8412724196293774934056) (lf 11879702695) (lf 11879702695)) (node (lf 119311307530437) (lf 7674521149379438624776) (lf 119311307530437) (lf 119311307530437)) (node (lf 3514795) (lf 882798992432857130) (lf 3514795) (lf 3514795))) (node (node (lf 18143619768341) (lf 131950456012912) (lf 18143619768341) (lf 18143619768341)) (node (lf 34638576050203) (lf 1008906378532159542) (lf 34638576050203) (lf 34638576050203)) (node (lf 69825364451407) (lf 7453151215494289850380) (lf 69825364451407) (lf 69825364451407)) (lf 3522869)) (node (node (lf 10671579287) (lf 8855355973274968883224) (lf 10671579287) (lf 10671579287)) (node (lf 1695943) (lf 125352379449402) (lf 1695943) (lf 1695943)) (node (lf 15369535652) (lf 7674539170375017906196) (lf 15369535652) (lf 15369535652)) (lf 3228009)))) (node (node (node (node (lf 548899) (lf 3375481) (lf 548899) (lf 548899)) (node (lf 15100813465) (lf 1026904285978066968) (lf 15100813465) (lf 15100813465)) (node (lf 57730333745161) (lf 116556286296136) (lf 57730333745161) (lf 57730333745161)) (node (lf 13282196226605860028488) (lf 792714905257377812) (lf 13282196226605860028488) (lf 13282196226605860028488))) (node (node (lf 1400971) (lf 819747500218302504) (lf 1400971) (lf 1400971)) (node (lf 57727649128457) (lf 1008898681950535720) (lf 57727649128457) (lf 57727649128457)) (node (lf 16040845519) (lf 1053967665184194660) (lf 16040845519) (lf 16040845519)) (node (lf 1007699) (lf 8191327230915257237530) (lf 1007699) (lf 1007699))) (node (node (lf 10134659219) (lf 125351037042695) (lf 10134659219) (lf 10134659219)) (node (lf 132503030849705) (lf 100063611633708) (lf 132503030849705) (lf 132503030849705)) (node (lf 122060287918230) (lf 7010501413119470108680) (lf 122060287918230) (lf 122060287918230)) (node (lf 3277079) (lf 7969930299621600002122) (lf 3277079) (lf 3277079))) (node (node (lf 119307817394325) (lf 756688305114120216) (lf 119307817394325) (lf 119307817394325)) (node (lf 12819243169) (lf 9371900852629469298742) (lf 12819243169) (lf 12819243169)) (node (lf 9371954918371161129118) (lf 7674539165976971395084) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3195205))) (node (node (node (lf 1089541) (lf 3383707) (lf 1089541) (lf 1089541)) (node (lf 1351717) (lf 116553870049308) (lf 1351717) (lf 1351717)) (node (lf 129206509478091) (lf 1080992560946430024) (lf 129206509478091) (lf 129206509478091)) (node (lf 130857656139946) (lf 693636812966674454) (lf 130857656139946) (lf 130857656139946))) (node (node (lf 253969) (lf 1144006673658003496) (lf 253969) (lf 253969)) (node (lf 58827831861283) (lf 92363809046568) (lf 58827831861283) (lf 58827831861283)) (node (lf 132505178579089) (lf 972891876976427088) (lf 132505178579089) (lf 132505178579089)) (node (lf 8121032793) (lf 7305658340891777351716) (lf 8121032793) (lf 8121032793))) (node (node (lf 46731190509573) (lf 1080980468130512980) (lf 46731190509573) (lf 46731190509573)) (node (lf 417829) (lf 1144026463994478636) (lf 417829) (lf 417829)) (node (lf 12691900407449987481624) (lf 7453277314084833198088) (lf 12691900407449987481624) (lf 12691900407449987481624)) (lf 3293473)) (node (node (lf 86871821664394) (lf 819738698957897752) (lf 86871821664394) (lf 86871821664394)) (node (lf 1613893) (lf 8855491097756464660534) (lf 1613893) (lf 1613893)) (node (lf 123709957996704) (lf 7010528436916257636364) (lf 123709957996704) (lf 123709957996704)) (lf 3342673))) (node (node (node (lf 11074183301) (lf 918817896196046872) (lf 11074183301) (lf 11074183301)) (node (lf 88858040197222780681601030) (lf 128649974464540) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1495239061920104516) (lf 1053954471044661324) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 16175194319) (lf 7674728322658879438870) (lf 16175194319) (lf 16175194319))) (node (node (lf 1695883) (lf 100060390408199) (lf 1695883) (lf 1695883)) (node (lf 1433647) (lf 8412634124301227360296) (lf 1433647) (lf 1433647)) (node (lf 1794259) (lf 5903624711100845686792) (lf 1794259) (lf 1794259)) (node (lf 17114579134) (lf 8781623046772594769956) (lf 17114579134) (lf 17114579134))) (node (node (lf 10256632915856673923078) (lf 123153356161031) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 100617260679318) (lf 918834384642457654) (lf 100617260679318) (lf 100617260679318)) (node (lf 122610245066907) (lf 936823496263729160) (lf 122610245066907) (lf 122610245066907)) (lf 3522861)) (node (node (lf 4228128799) (lf 83570937249816) (lf 4228128799) (lf 4228128799)) (node (lf 954875284410613892) (lf 112158239719482) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 1876069) (lf 936825695286984716) (lf 1876069) (lf 1876069)) (lf 3318163))) (node (node (node (lf 79791760605869319544422404) (lf 83572212826136) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 22542605918217) (lf 119854821228572) (lf 22542605918217) (lf 22542605918217)) (node (lf 7449747535) (lf 1008926171352268890) (lf 7449747535) (lf 7449747535)) (node (lf 62129454063665) (lf 7969732114849716273178) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 5436088337) (lf 1144014369970962486) (lf 5436088337) (lf 5436088337)) (node (lf 12819226795) (lf 9371954888128416448552) (lf 12819226795) (lf 12819226795)) (node (lf 118761551708356) (lf 5903651732698609958920) (lf 118761551708356) (lf 118761551708356)) (node (lf 3260681) (lf 7969876249829001691198) (lf 3260681) (lf 3260681))) (node (node (lf 48930482233367) (lf 83565836730392) (lf 48930482233367) (lf 48930482233367)) (node (lf 11585104749883086422042) (lf 100063611781174) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 15101321435) (lf 666609717644263436) (lf 15101321435) (lf 15101321435)) (lf 3227961)) (node (node (lf 14966579351) (lf 8265096191712208519192) (lf 14966579351) (lf 14966579351)) (node (lf 40136939708425) (lf 1144042956669141050) (lf 40136939708425) (lf 40136939708425)) (node (lf 16040648871) (lf 6272613642368306118676) (lf 16040648871) (lf 16040648871)) (lf 3391851)))) (node (node (node (node (lf 1204357) (lf 3506553) (lf 1204357) (lf 1204357)) (node (lf 2617548835) (lf 1143997876692516888) (lf 2617548835) (lf 2617548835)) (node (lf 1663051) (lf 1053962166686400584) (lf 1663051) (lf 1663051)) (node (lf 108807751488355205353373736) (lf 7674755343157132083220) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 24740957888517) (lf 981877087072370728) (lf 24740957888517) (lf 24740957888517)) (node (lf 97318121824393) (lf 1144006672784916520) (lf 97318121824393) (lf 97318121824393)) (node (lf 62128917192781) (lf 1144039658134372452) (lf 62128917192781) (lf 62128917192781)) (node (lf 679987) (lf 747685506053357600) (lf 679987) (lf 679987))) (node (node (lf 10403111059) (lf 131950724382792) (lf 10403111059) (lf 10403111059)) (node (lf 132503030800529) (lf 125351036928044) (lf 132503030800529) (lf 132503030800529)) (node (lf 1777753) (lf 8781388844198808289288) (lf 1777753) (lf 1777753)) (lf 3277083)) (node (node (lf 7969714099905612644488) (lf 8855193843688383250456) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 4765294659) (lf 8855419040162426601526) (lf 4765294659) (lf 4765294659)) (node (lf 53332689952801) (lf 7010483400919983849484) (lf 53332689952801) (lf 53332689952801)) (lf 3260743))) (node (node (node (lf 4630585349) (lf 100064886702087) (lf 4630585349) (lf 4630585349)) (node (lf 6778363941) (lf 100060390408220) (lf 6778363941) (lf 6778363941)) (node (lf 129207314800843) (lf 139646433427528) (lf 129207314800843) (lf 129207314800843)) (node (lf 1957999) (lf 7231862349700968775702) (lf 1957999) (lf 1957999))) (node (node (lf 647179) (lf 9328721964) (lf 647179) (lf 647179)) (node (lf 129204361715875) (lf 92367030272040) (lf 129204361715875) (lf 129204361715875)) (node (lf 1080978823360118928) (lf 5534653800828964536328) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 1007707) (lf 7969759141945038684196) (lf 1007707) (lf 1007707))) (node (node (lf 117108257235077) (lf 116557561659476) (lf 117108257235077) (lf 117108257235077)) (node (lf 1499191) (lf 119854821228588) (lf 1499191) (lf 1499191)) (node (lf 14564368537) (lf 7969876220142187741192) (lf 14564368537) (lf 14564368537)) (lf 3162407)) (node (node (lf 981871590588432522) (lf 8043600154838469885976) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 55531042054213) (lf 9372026953419035902006) (lf 55531042054213) (lf 55531042054213)) (node (lf 7181475939) (lf 765688909446594572) (lf 7181475939) (lf 7181475939)) (lf 3473749))) (node (node (node (lf 188423) (lf 981868290979348504) (lf 188423) (lf 188423)) (node (lf 10846928735012479320070) (lf 116553870278684) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 114912724082885) (lf 981901275053113428) (lf 114912724082885) (lf 114912724082885)) (node (lf 17114718443) (lf 909809595080851478) (lf 17114718443) (lf 17114718443))) (node (node (lf 1695903) (lf 954863185621057590) (lf 1695903) (lf 1695903)) (node (lf 7449485359) (lf 8265096200508301541416) (lf 7449485359) (lf 7449485359)) (node (lf 14698569875) (lf 7969660047360073564168) (lf 14698569875) (lf 14698569875)) (node (lf 3187075) (lf 7674728331454972461094) (lf 3187075) (lf 3187075))) (node (node (lf 100615985504407) (lf 125352379449351) (lf 100615985504407) (lf 100615985504407)) (node (lf 450585) (lf 1026920777309962294) (lf 450585) (lf 450585)) (node (lf 122060489244826) (lf 5903624713299868942348) (lf 122060489244826) (lf 122060489244826)) (lf 3260721)) (node (node (lf 6375596059) (lf 1026904284635660312) (lf 6375596059) (lf 6375596059)) (node (lf 1026937276964839556) (lf 1008926169741606970) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 1603338648727339044) (lf 5903633724897170210836) (lf 1603338648727339044) (lf 1603338648727339044)) (lf 3514795))) (node (node (node (lf 6198790635083801870468) (lf 100064886702108) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 57727649128487) (lf 123153356161052) (lf 57727649128487) (lf 57727649128487)) (node (lf 6375989319) (lf 1026940569861783642) (lf 6375989319) (lf 6375989319)) (node (lf 1657386792259289136) (lf 7305676349792728727578) (lf 1657386792259289136) (lf 1657386792259289136))) (node (node (lf 11879456909) (lf 128652189450298) (lf 11879456909) (lf 11879456909)) (node (lf 16040583343) (lf 9371972902526925963304) (lf 16040583343) (lf 16040583343)) (node (lf 118761551593620) (lf 6493947543058389352456) (lf 118761551593620) (lf 118761551593620)) (node (lf 3195149) (lf 891820485338775620) (lf 3195149) (lf 3195149))) (node (node (lf 2214797333) (lf 918817891967795224) (lf 2214797333) (lf 2214797333)) (node (lf 11732412989545260630046) (lf 8265060179407863906358) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 15101321423) (lf 6272568601973985820684) (lf 15101321423) (lf 15101321423)) (lf 3391803)) (node (node (lf 53328528793629) (lf 954846691940007960) (lf 53328528793629) (lf 53328528793629)) (node (lf 57730333745223) (lf 981896874993221704) (lf 57730333745223) (lf 57730333745223)) (node (lf 15973531814) (lf 7969714097152671875092) (lf 15973531814) (lf 15973531814)) (lf 3162479))))) (node (node (node (node (node (lf 286725) (lf 3375473) (lf 286725) (lf 286725)) (node (lf 10625756950164884652048) (lf 9371927857734559154200) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 44535120437257) (lf 112158239719496) (lf 44535120437257) (lf 44535120437257)) (node (lf 66527500738633) (lf 7010501419716539875348) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 1138699) (lf 131950724382748) (lf 1138699) (lf 1138699)) (node (lf 26940786647049) (lf 128650914381852) (lf 26940786647049) (lf 26940786647049)) (node (lf 14966989007) (lf 8855464099248444571744) (lf 14966989007) (lf 14966989007)) (node (lf 132507124760752) (lf 7969849208440028119066) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 11879587985) (lf 139647305891898) (lf 11879587985) (lf 11879587985)) (node (lf 62125695672337) (lf 100060390408236) (lf 62125695672337) (lf 62125695672337)) (node (lf 14967054487) (lf 693629116385280008) (lf 14967054487) (lf 14967054487)) (node (lf 3244303) (lf 8191327254005001420868) (lf 3244303) (lf 3244303))) (node (node (lf 5972893705) (lf 1053925882802176024) (lf 5972893705) (lf 5972893705)) (node (lf 12819292319) (lf 9371864823832450269238) (lf 12819292319) (lf 12819292319)) (node (lf 14967070927) (lf 7969669056758351577100) (lf 14967070927) (lf 14967070927)) (lf 3162431))) (node (node (node (lf 1204363) (lf 3391869) (lf 1204363) (lf 1204363)) (node (lf 12013838499) (lf 918826688060915740) (lf 12013838499) (lf 12013838499)) (node (lf 58829979607107) (lf 1080987063388209224) (lf 58829979607107) (lf 58829979607107)) (node (lf 13355992209000575352874) (lf 1071938082557460500) (lf 13355992209000575352874) (lf 13355992209000575352874))) (node (node (lf 81000834017453136398098442) (lf 1080956277062172683) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 92919873962120) (lf 8043600163634562908200) (lf 92919873962120) (lf 92919873962120)) (node (lf 101553901350691461298487312) (lf 738667312957390860) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 15168323762) (lf 909815092638990368) (lf 15168323762) (lf 15168323762))) (node (node (lf 7748434236364146507923) (lf 1008918476045942860) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 483379) (lf 119852807815212) (lf 483379) (lf 483379)) (node (lf 48933972287513) (lf 6494019600652427411464) (lf 48933972287513) (lf 48933972287513)) (lf 3473693)) (node (node (lf 1269787) (lf 83567715909656) (lf 1269787) (lf 1269787)) (node (lf 14161584323) (lf 8855446061760190873654) (lf 14161584323) (lf 14161584323)) (node (lf 1585320401054597152) (lf 7231862344203410636812) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3244363))) (node (node (node (lf 9463472261) (lf 83572212203544) (lf 9463472261) (lf 9463472261)) (node (lf 92370051022980) (lf 1026920777309929500) (lf 92370051022980) (lf 92370051022980)) (node (lf 8634058123378647646346) (lf 981896877006602316) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 13503584177088541343790) (lf 7674611229068567592982) (lf 13503584177088541343790) (lf 13503584177088541343790))) (node (node (lf 1187979) (lf 131950724382764) (lf 1187979) (lf 1187979)) (node (lf 26941055131685) (lf 1026913080728682536) (lf 26941055131685) (lf 26941055131685)) (node (lf 6107603027) (lf 7231754255613330292744) (lf 6107603027) (lf 6107603027)) (node (lf 14093884496544902529118) (lf 792723701350400036) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 116558232961156) (lf 1080983766665396314) (lf 116558232961156) (lf 116558232961156)) (node (lf 93696104730988573316399126) (lf 1080989262411497516) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 52232909840411) (lf 8191246156226359771144) (lf 52232909840411) (lf 52232909840411)) (lf 3326247)) (node (node (lf 1279039888305635348) (lf 819738703118647320) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 125907840311491) (lf 123151745351738) (lf 125907840311491) (lf 125907840311491)) (node (lf 15369789635) (lf 7674728317161321299980) (lf 15369789635) (lf 15369789635)) (lf 3359067))) (node (node (node (lf 1368199) (lf 1026904284635267083) (lf 1368199) (lf 1368199)) (node (lf 12282306727) (lf 131948912115740) (lf 12282306727) (lf 12282306727)) (node (lf 114362968260748) (lf 9371954912317672259668) (lf 114362968260748) (lf 114362968260748)) (node (lf 17114718415) (lf 7010483408616565243930) (lf 17114718415) (lf 17114718415))) (node (node (lf 2214731789) (lf 1008906381418037302) (lf 2214731789) (lf 2214731789)) (node (lf 7449468967) (lf 9371900844932887904296) (lf 7449468967) (lf 7449468967)) (node (lf 1531272257522515988) (lf 6493929528659879837704) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 3318163) (lf 8781505956480817807402) (lf 3318163) (lf 3318163))) (node (node (lf 12282224791) (lf 128650914381835) (lf 12282224791) (lf 12282224791)) (node (lf 991257) (lf 918834384642572342) (lf 991257) (lf 991257)) (node (lf 69825498701915) (lf 7010429357724455305228) (lf 69825498701915) (lf 69825498701915)) (lf 3424565)) (node (node (lf 10805829783) (lf 7822338305145354944536) (lf 10805829783) (lf 10805829783)) (node (lf 1468216364308684806) (lf 123153356161082) (lf 1468216364308684806) (lf 1468216364308684806)) (node (lf 15369781412) (lf 6272586620770541846548) (lf 15369781412) (lf 15369781412)) (lf 3506533)))) (node (node (node (node (lf 548875) (lf 3359091) (lf 548875) (lf 548875)) (node (lf 123705863954585) (lf 1008889887468552216) (lf 123705863954585) (lf 123705863954585)) (node (lf 57730333810761) (lf 1026937269984591944) (lf 57730333810761) (lf 57730333810761)) (node (lf 66528037642281) (lf 7969759133148945661972) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 614411) (lf 139647305891868) (lf 614411) (lf 614411)) (node (lf 57727112224777) (lf 92363808931880) (lf 57727112224777) (lf 57727112224777)) (node (lf 16040714443) (lf 1080987063925211232) (lf 16040714443) (lf 16040714443)) (node (lf 974931) (lf 7674755346455666966554) (lf 974931) (lf 974931))) (node (node (lf 1204243) (lf 123151745351687) (lf 1204243) (lf 1204243)) (node (lf 11216124826914795094032) (lf 1008906378532012076) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 14161600663) (lf 6125057697579801018376) (lf 14161600663) (lf 14161600663)) (node (lf 3162391) (lf 7969930297422576746566) (lf 3162391) (lf 3162391))) (node (node (lf 119307817394327) (lf 756688303235072024) (lf 119307817394327) (lf 119307817394327)) (node (lf 1144019320927797406) (lf 8634031089679745056822) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 140202699612319) (lf 6493947545257412608012) (lf 140202699612319) (lf 140202699612319)) (lf 3326271))) (node (node (node (lf 1597587) (lf 3506557) (lf 1597587) (lf 1597587)) (node (lf 15235080355) (lf 92367030124572) (lf 15235080355) (lf 15235080355)) (node (lf 99740291233317385788735498) (lf 1080989262411497544) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 131407411765419) (lf 6493947550754970746902) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 112159850864778) (lf 92368305848360) (lf 112159850864778) (lf 112159850864778)) (node (lf 32438747504683) (lf 8855256902879259574312) (lf 32438747504683) (lf 32438747504683)) (node (lf 132506252353743) (lf 693636814241742870) (lf 132506252353743) (lf 132506252353743)) (node (lf 66528440295513) (lf 1071944679627227168) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 1946361877) (lf 112159515148364) (lf 1946361877) (lf 1946361877)) (node (lf 12282388643) (lf 8053653548) (lf 12282388643) (lf 12282388643)) (node (lf 66526963769369) (lf 8191120055436793167880) (lf 66526963769369) (lf 66526963769369)) (lf 3211553)) (node (node (lf 85231410240267290920763402) (lf 1026904284635430936) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 15235342531) (lf 8855464076158700388406) (lf 15235342531) (lf 15235342531)) (node (lf 123709622460577) (lf 738667311682322444) (lf 123709622460577) (lf 123709622460577)) (lf 3178833))) (node (node (node (lf 10000375941) (lf 819738704393715736) (lf 10000375941) (lf 10000375941)) (node (lf 125355399856260) (lf 1144014369366392860) (lf 125355399856260) (lf 125355399856260)) (node (lf 44535388921869) (lf 9371954907919625748556) (lf 44535388921869) (lf 44535388921869)) (node (lf 132507192090831) (lf 7969786155846221561878) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 1695889) (lf 100064618299446) (lf 1695889) (lf 1695889)) (node (lf 1351106279510458404) (lf 1144006672785145896) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 14698586323) (lf 8190984947447971807240) (lf 14698586323) (lf 14698586323)) (node (lf 140203773386943) (lf 936838889426518052) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 84022336846697872777953286) (lf 1026943869671735392) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 105015642742935) (lf 131949449314348) (lf 105015642742935) (lf 105015642742935)) (node (lf 12765696389844702937114) (lf 7969903241739952013320) (lf 12765696389844702937114) (lf 12765696389844702937114)) (lf 3375405)) (node (node (lf 1302559) (lf 981868287690752024) (lf 1302559) (lf 1302559)) (node (lf 125907840311429) (lf 8053653562) (lf 125907840311429) (lf 125907840311429)) (node (lf 1859747) (lf 7969903243938975268876) (lf 1859747) (lf 1859747)) (lf 3490139))) (node (node (node (lf 79790579942186610048679940) (lf 83570936971271) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 1384489) (lf 1053958868151468060) (lf 1384489) (lf 1384489)) (node (lf 5436465227) (lf 1053958869091172436) (lf 5436465227) (lf 5436465227)) (node (lf 62129856913489) (lf 6272631660065350516762) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 3288473609) (lf 1080963975456096310) (lf 3288473609) (lf 3288473609)) (node (lf 12819243183) (lf 8634085125178692206632) (lf 12819243183) (lf 12819243183)) (node (lf 119311307530389) (lf 7969669054559328321544) (lf 119311307530389) (lf 119311307530389)) (node (lf 3178761) (lf 8781559999676346351658) (lf 3178761) (lf 3178761))) (node (node (lf 1677910037) (lf 131950724448368) (lf 1677910037) (lf 1677910037)) (node (lf 32439015923739) (lf 1026920777310076982) (lf 32439015923739) (lf 32439015923739)) (node (lf 12913153249393756454942) (lf 7674512144379207122956) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3424567)) (node (node (lf 12819095707) (lf 918817894920978456) (lf 12819095707) (lf 12819095707)) (node (lf 44535120453701) (lf 1144039658134208570) (lf 44535120453701) (lf 44535120453701)) (node (lf 16040878279) (lf 7969687075554907602964) (lf 16040878279) (lf 16040878279)) (lf 3309929)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3408249) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15100813457) (lf 9371972893730832941080) (lf 15100813457) (lf 15100813457)) (node (lf 99135754527527676485877828) (lf 1144030862041055304) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 13282160193960214593576) (lf 7969876226739257507860) (lf 13282160193960214593576) (lf 13282160193960214593576))) (node (node (lf 1663115) (lf 819747500486737960) (lf 1663115) (lf 1663115)) (node (lf 7046766601) (lf 1026913080728453160) (lf 7046766601) (lf 7046766601)) (node (lf 1712209) (lf 9371999957110039068772) (lf 1712209) (lf 1712209)) (node (lf 1007667) (lf 972862188887408666) (lf 1007667) (lf 1007667))) (node (node (lf 10403094675) (lf 125351037042699) (lf 10403094675) (lf 10403094675)) (node (lf 16174686383) (lf 1144014369366392876) (lf 16174686383) (lf 16174686383)) (node (lf 118761350283414) (lf 7305649318299359805448) (lf 118761350283414) (lf 118761350283414)) (node (lf 3293463) (lf 8191291228506517274698) (lf 3293463) (lf 3293463))) (node (node (lf 119307280490633) (lf 7822176175558769311768) (lf 119307280490633) (lf 119307280490633)) (node (lf 1450145) (lf 8265123229802647207990) (lf 1450145) (lf 1450145)) (node (lf 1843297) (lf 7969687071156861091852) (lf 1843297) (lf 1843297)) (lf 3162439))) (node (node (node (lf 872488965) (lf 3408255) (lf 872488965) (lf 872488965)) (node (lf 3020234789) (lf 125351036813340) (lf 3020234789) (lf 3020234789)) (node (lf 120410282221763) (lf 128650914381896) (lf 120410282221763) (lf 120410282221763)) (node (lf 130857655943338) (lf 7674566193072293806102) (lf 130857655943338) (lf 130857655943338))) (node (node (lf 385041) (lf 100064886702124) (lf 385041) (lf 385041)) (node (lf 90067113590792198824411146) (lf 954855485616898088) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 132506252353681) (lf 114357464531024) (lf 132506252353681) (lf 132506252353681)) (node (lf 1693419988264484952) (lf 747687705076613156) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 5704491029) (lf 116556286296071) (lf 5704491029) (lf 5704491029)) (node (lf 417813) (lf 1008922871206674476) (lf 417813) (lf 417813)) (node (lf 12691900407449987383320) (lf 7305793433487435923464) (lf 12691900407449987383320) (lf 12691900407449987383320)) (lf 3326241)) (node (node (lf 981871590588432522) (lf 819738699897421848) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 46734412161093) (lf 1053942376416755766) (lf 46734412161093) (lf 46734412161093)) (node (lf 1013431976446263456) (lf 7453250294686092181516) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3375445))) (node (node (node (lf 13221666949) (lf 954846689523597319) (lf 13221666949) (lf 13221666949)) (node (lf 10846892702916925472774) (lf 8053538844) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 1495239061920104460) (lf 1080976068808933452) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 16175194287) (lf 882787997316579350) (lf 16175194287) (lf 16175194287))) (node (node (lf 1302663) (lf 100064618414134) (lf 1302663) (lf 1302663)) (node (lf 3288719403) (lf 8855355982071061905448) (lf 3288719403) (lf 3288719403)) (node (lf 1728707) (lf 6051198663690790535176) (lf 1728707) (lf 1728707)) (node (lf 140203706269886) (lf 1071946878650482724) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 10256632915856606773254) (lf 123154362990688) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 104465886920854) (lf 954863182198292534) (lf 104465886920854) (lf 104465886920854)) (node (lf 122610245001371) (lf 972852293282758664) (lf 122610245001371) (lf 122610245001371)) (lf 3178801)) (node (node (lf 6375612447) (lf 918817891968155672) (lf 6375612447) (lf 6375612447)) (node (lf 1026932878448541828) (lf 1008922871206674490) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 55531981545509) (lf 972854492306014220) (lf 55531981545509) (lf 55531981545509)) (lf 3408225))) (node (node (node (lf 79791760605869320014209030) (lf 1143997877564981272) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 57727112241189) (lf 1026943867054456860) (lf 57727112241189) (lf 57727112241189)) (node (lf 5302214727) (lf 9371954915616207143002) (lf 5302214727) (lf 5302214727)) (node (lf 1657386792662138960) (lf 7453232287984164061210) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 5436219409) (lf 9328721978) (lf 5436219409) (lf 5436219409)) (node (lf 16040452267) (lf 8634103139577201721384) (lf 16040452267) (lf 16040452267)) (node (lf 118761551708308) (lf 6051225685288554807304) (lf 118761551708308) (lf 118761551708308)) (node (lf 3293449) (lf 7969930293024530235454) (lf 3293449) (lf 3293449))) (node (node (lf 1677910025) (lf 819738698689249304) (lf 1677910025) (lf 1677910025)) (node (lf 1564735) (lf 1144014369366540342) (lf 1564735) (lf 1564735)) (node (lf 123710025195727) (lf 8781316788803793485836) (lf 123710025195727) (lf 123710025195727)) (lf 3277113)) (node (node (lf 14966841503) (lf 8412670144302153367576) (lf 14966841503) (lf 14966841503)) (node (lf 48933703852103) (lf 131949449314362) (lf 48933703852103) (lf 48933703852103)) (node (lf 15973761222) (lf 7010483405318030360596) (lf 15973761222) (lf 15973761222)) (lf 3441003)))) (node (node (node (node (lf 1335429) (lf 3539321) (lf 1335429) (lf 1335429)) (node (lf 2885984291) (lf 92361929850908) (lf 2885984291) (lf 2885984291)) (node (lf 58829174317131) (lf 1080983764853276744) (lf 58829174317131) (lf 58829174317131)) (node (lf 1925227) (lf 7969903248337021779988) (lf 1925227) (lf 1925227))) (node (node (lf 42334217805837) (lf 1008898684568207400) (lf 42334217805837) (lf 42334217805837)) (node (lf 97318121808009) (lf 819747495050919976) (lf 97318121808009) (lf 97318121808009)) (node (lf 62128917192777) (lf 1080992561483350122) (lf 62128917192777) (lf 62128917192777)) (node (lf 13651140118577370775602) (lf 8781415878990712094752) (lf 13651140118577370775602) (lf 13651140118577370775602))) (node (node (lf 12013723795) (lf 9060679752) (lf 12013723795) (lf 12013723795)) (node (lf 16174686353) (lf 128649974464556) (lf 16174686353) (lf 16174686353)) (node (lf 53332287332425) (lf 6494001586253917896712) (lf 53332287332425) (lf 53332287332425)) (lf 3293467)) (node (node (lf 972865490711134356) (lf 756688308335345688) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 5033730115) (lf 981884782378696758) (lf 5033730115) (lf 5033730115)) (node (lf 53332287299617) (lf 7453205258689818394636) (lf 53332287299617) (lf 53332287299617)) (lf 3293511))) (node (node (node (lf 1409392645) (lf 83571943637016) (lf 1409392645) (lf 1409392645)) (node (lf 6778298373) (lf 918834384642424860) (lf 6778298373) (lf 6778298373)) (node (lf 129207314768067) (lf 8265096220299510841420) (lf 129207314768067) (lf 129207314768067)) (node (lf 69826572574827) (lf 738672809240461334) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 385055) (lf 116557561364524) (lf 385055) (lf 385055)) (node (lf 95668988559498) (lf 1144006672785031208) (lf 95668988559498) (lf 95668988559498)) (node (lf 8855446076609906966672) (lf 5682227753418909384712) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 1007675) (lf 765702103586127908) (lf 1007675) (lf 1007675))) (node (node (lf 83572884127876) (lf 1144030862913814612) (lf 83572884127876) (lf 83572884127876)) (node (lf 4228309031) (lf 1026943867054456876) (lf 4228309031) (lf 4228309031)) (node (lf 15101272217) (lf 882780300735184904) (lf 15101272217) (lf 15101272217)) (lf 3211559)) (node (node (lf 18143888236565) (lf 8264961083723387158552) (lf 18143888236565) (lf 18143888236565)) (node (lf 55531042086981) (lf 1144014369366933558) (lf 55531042086981) (lf 55531042086981)) (node (lf 6778806339) (lf 8781415867995595816972) (lf 6778806339) (lf 6778806339)) (lf 3490133))) (node (node (node (lf 319495) (lf 1008889885857349639) (lf 319495) (lf 319495)) (node (lf 100616656707747) (lf 119852807815196) (lf 100616656707747) (lf 100616656707747)) (node (lf 114912724082829) (lf 8412724220483030745172) (lf 114912724082829) (lf 114912724082829)) (node (lf 16040943823) (lf 7969930271034297679894) (lf 16040943823) (lf 16040943823))) (node (node (lf 1695919) (lf 954863185889493046) (lf 1695919) (lf 1695919)) (node (lf 3154468903) (lf 8412670153098246389800) (lf 3154468903) (lf 3154468903)) (node (lf 1744981) (lf 5682272789415183171592) (lf 1744981) (lf 1744981)) (node (lf 3195139) (lf 7969930279830390702118) (lf 3195139) (lf 3195139))) (node (node (lf 10671562903) (lf 125352379449355) (lf 10671562903) (lf 10671562903)) (node (lf 991287) (lf 1053942375476838454) (lf 991287) (lf 991287)) (node (lf 122060489179290) (lf 6051198665889813790732) (lf 122060489179290) (lf 122060489179290)) (lf 3309873)) (node (node (lf 4228112407) (lf 1053925882802536472) (lf 4228112407) (lf 4228112407)) (node (lf 1630279) (lf 1026940568519524410) (lf 1630279) (lf 1630279)) (node (lf 1603336999258325028) (lf 7674521155976508391444) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3375461))) (node (node (node (lf 684626317392527492) (lf 9328721948) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 2751782921) (lf 1144037459110920220) (lf 2751782921) (lf 2751782921)) (node (lf 7449731143) (lf 9371972930014716657754) (lf 7449731143) (lf 7449731143)) (node (lf 132507191877809) (lf 7969759136447480545306) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 14026940557) (lf 131950724382778) (lf 14026940557) (lf 14026940557)) (node (lf 1450033) (lf 1053934679835361320) (lf 1450033) (lf 1450033)) (node (lf 14967054547) (lf 7010456377123196321800) (lf 14967054547) (lf 14967054547)) (node (lf 3244301) (lf 7969903274725300846660) (lf 3244301) (lf 3244301))) (node (node (lf 1677893641) (lf 954846689523630104) (lf 1677893641) (lf 1677893641)) (node (lf 11732696719070832476190) (lf 8412634131997808754742) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 17114603743) (lf 6493929530858903093260) (lf 17114603743) (lf 17114603743)) (lf 3440955)) (node (node (lf 53328528777241) (lf 9371900836136794882072) (lf 53328528777241) (lf 53328528777241)) (node (lf 48933166964745) (lf 1008918473160097864) (lf 48933166964745) (lf 48933166964745)) (node (lf 130857051930790) (lf 720657311219318804) (lf 130857051930790) (lf 130857051930790)) (lf 3260783))))))
set_option maxRecDepth 524288 in
private def p36292 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xe0c3a0c74110261e223d4c7910f513dc60258f70a0ff022407482cd0082028283ec11102da053a83dc09303e241b2040c06301013d2e0258f4aa0f3079c07050778446092a798c0951e6141d60268f3aa0e70b340748fb68e1304047e9407f80c601fa062c709018901fe29f807ea0e3042c837c48501c141b6085906b890e038239ec73d014941a60469008a0cf3f3c3775025a04a0822832c3a1208d3f767ee80c4a0c70b7c7dc506182163f627efc7990f4b208c3d24fd9812a0bac0704445812e1112381c05b018a1c0c41086ef00e6001c7dd4f678d8a15ca3cdc0c51fbe0542383c0c50e061c1c41088130dde1e6c7ec80708f2f3d9c3cb505f869e0e3a82ec53b07a9416e07e90588893025c224505980ce0bb4070505780ee402c104505383b6022c8295055868a1d12829c11320a30d14804504f8b2e15c2822c0ef08ee41121f1c46f00b60e841f1504d80b60f8e1fd83e2a0971ebc252470d8e1a0312824c05b02e20542823c621085d3d1e2ce8f46a08b0a54200904380b61b8a820c703018940fe06287031042401a7ddcfbb04ad40f60bb8744a077016c13a803b00dd40e61b6837ca06f1bcc3ad503582e203b413d82d90e8940ce02d803d081a01c2818c59d09513f160e7902e8e8b016c7f687d50e8a095400880071f893fb602d86f70e2e3fb27eecfdd04b540be36283808f1720043c54fc9818a3f241044fcb802e03147e586de8f431e443d0473d8e7a0312816c225048d1c1638280c49e8f03142548f470e0540ae8058204a053088c12342b786da0ada7d5c0671f55409e41b877d90521df2812cfe10e61408e35485671ef13ffe04880fd1ffd408610a85b88dcf1b9c3da4a6fa04204bc0998a6ea04327e409b8986a03f0bb4136501d8d82205c41488268ddb1bb43df4fab85da3eaa3e4c8290f91206640d88188e171c2c06247b990521ee280dc1ef071d40661b389c2a02f0ca41bc83729f6303ec7d85015831a020a809c48901c1404624a85948dd303e4374474990421d22807c5a90a2d40364098740a0171cc4379c8130de5402602e80c51fbe055a803c757061d1dee41a877aa00b1d2c7f4830c8dfb208c37e50039f6a0c32799c69f0d823ccc40746cb90661b2a800cf8f10671b0479988329fff01440554ffd90461d2a7eecfdd0e813fce02f8ff29ff30ee47ae473d8e06208437d46e98122011c05546e7818a1ba438646dd8e7a1d1436e86e70dde1e7c7fc4ffb8e0e0312371c0c50e061c1c36e86e30dde1e6c7fccfd900e53fde409879a9feb1d143ea879e9fe7088412b4ff187420fa27f7c1771f653d8e0248f628e270174077829102ee031438187070dba1b8c37787131fdb01bc002814e9fd71bf47f4c8230eb13f9e04b8fe5890603827f1cfdf01893f6e7ed80c49fc3204c3894fdf8e263f7640987069fb71c247af814e8ebf1b9c3af4fd980120f8a7d8c0911f611c3e410870e9faf017401d80ed02e23ece03780c51f661bba38ec8010e393f067e0873c9fab07640a74fd380c601fa7e8c8210e7901f6031807c8e37208c38d4fcf90421e5a7e6c0c50e363f2e41187049f933ecc39641b9812606e27e3c11502d11c5638a88010e853f160a7806f1f871c3c7e0c8210ddd094604a82509eaf025c7ab4fbf8dce1d127dec2f906a91fd641487f49f771d1406286e70e15094617a82c28493092400f8250837b024c0de4fb9844209520dec11d03793ede1848fb5818a1d5c7d9c8210e053ec602780aa9f5f032c066838e9f5b019c17c8fab844609b2041c0630105202e33c86eb8dd6202a7d4c6a90d92205640a86b69f4f008401882469f4b01347a04fa382060c827d0c09303793e7e32986d29ef314ac24f860d1ef13d667ac877a903b08b411786a68ddb1bb440e4f9d80f6068a7cdc1ff0b453e660b083549f2f06a40e34f8f8d523e323b2c8290ec9169636085a51f1e209a7cac22900653e4e35686ca9f2316843dc8f8f90521f5a7c6c6b90d953d6641a87628ecf1b047ac87669023204434f4f8b896a1a1a3ddc81b0f753e2609186a69f0f1edc3e3c8350f8d3e162a6869f0f96206c40847258e4a3e0e40d87669f030c7c18b80e09eff0bd415f4f7d85e60b027bdc3cb08c5201e35c86c70cee20cc41a88069ef31adc2d084c39032206c3ec44b98972033c2614f77803a00bc1ea4f75844a0afa7b9c5110a16049a7b8c06302060a7c03e4f4587563d127b7c09709160eac2244f6d822a04fa7b5c30d1ed31cf47b3c8210ead1e1e41087869ecb033c06e82189ec7018c080819300fd3d863ce8f5f90021c5206cc0d501b200ca7aec5e11eb71b043f18f59903620aa114c22704521a9a7abc48d08913d3e03181091e9d3d5624a80e09ea704040f3818d04313d4608080631e9f066403f4f4d8b5a121c2604f4b80c6040c14f80809e931e5c7a3c8210f5d3d1604b848b08813ce604b83a51e713d0e24284c09e83018c08280809e7f07ac2d68f3d890e165279dc063020a01fa79cc45d0906110279bc6bd08463cd62a586c10f8e3cce41a88249e630bdc1614f2f84560afa796c6bd0846189a795c8170fc320a43f04f29859e3c9e3608753101a20b2792c6a50adb099c1aa45538d7a15b42a9847b0d8d3c8e35e84230aa1205640a8f21906a20ca0dbc125036d3c7e26884d300653c7624d849f1899) (ReplayFast.packedGroup 6 0x48c0da51598f061f3c2a7515785ea3dd28aac5c50bcd454e35f8825064e1dec1ba501da03a1ada8a8c32706e94536047808d2299453e24384b701c145362de8628a297131c2a8501b85ea406a393c7ab0e4d452602f879f1fee3efc7fd9147801a095a8a2c08f08f61f728a1c09101f603828a0c01d048d0e0e1b68382a27f111422483a508d544f614a913b8742100489cc3e1226f419c039513583d604248354f6180ba20b47b08156a26700fc02e80e72262209c37dc70f0df544c60e280a0a25f00f40778295081a01ca896c5cb0c6544ae01e83f522530f848338070815b011c0565127823a37e2892c587224713542ad455583da04740da41b78aaa06da890c5cb0cd5447e3378644a23b0d040a7511b8d4e08a401985c7049d446626a85750ab5445e0b485070349445608b911383ca06d2888c40f0d6a186a887c1b5037204942ad5005858e087c802508d8ba64232886c5ef0d4d442e1a2837c875f15fc2d843ad875e0eb43534fc19f82095a884c4cd09e9441e32c86d09f8f07447e351058ece0cea881cfd121d944062bf86d4a1ff1be43da84a8a1fb07d40b450fb8cc61b4287cc67f1a9943de00d8080a1eb17142f250f38c9a18da7b6c0491ed943c63a190ef9ebe0552876c33f20c541e60329078a1d70bbc0fb906c9eab07dc7aa50e98cd6439e2e58638a1cb040c7e9464f8c9e0382871c05907a940ae0f98065205543863968204a1bf012c04050dd803a3f4a7e3c03703823f1a86dd0c506e1436612b801507c1435e19e825aa1ab0d2c35350d385b219c43224f5585fa3d52868c5c50c71433e2e585faa19b1c5412d4f6d83163db2865c3431fa943261938370802f3d7c00b50c7890a12ea862c77b1049430e1d183d4a18300c41eb50bfa1721bda85ec41100ed3dae16c86711ed6095a85dc2570e8e1e841f2504b8fba412a85cc75f061d42de31c85c50ba6093a1b7c36f1e6542d6114824ea1670e741f050b1822a05a2857c11302a1401616b9005057142b67ad85dea1570d0c83187151fa942a63e3854aa14f03e404050a58de601da851c3a307ad428623887dca13f012c384509d86ce211a84dc3a9074e1a9a84cc06f1f863f5284bc57f0da1425641986c6a12704040c9804900f94206415907d8fb61682839c109097541c63d6882aa0cb012c7e9505782e23f52829c0ff01554136028908aa08f096c822cff507c1410635a836aa06b016c82b5031811241ca39ec0890e793eee02f8fba9fbb017c7ee46cb8d721b2a80bc0491fa5400604790448dbb018436e4fd783a63f5a7f8c05f21010ade04682b69f5311cc8184f9385b60c3a7b3c08f208d20d60479064906312047b3482f85ca414a416c4791fe120a635c9000904f074c83e482380d241c2410c1d32091206e0e99034902711c482648118d7e405a406c6b91f51201635c8f9280e7016c039406f80b601ba03ac05b00e901c602d807080ef016c03b46278d76189a314c6bb0c51189635d86248c471aec311454f8d7a153a2a5c6bd0a9506be04581ae84ab017c12a40a58112029215cc08d057106c604581b087cb01841f240a181120282215c08f08550f8603083e087d301841f443e780c20f9a12cc05f04b1097602f825c84af017c12b425b80be096a0abc05d02ad054602e815082a701740a9415580ba05520a7c05d029d10a60478428885b023c21640a38112028a053c089014d200e24e84548577023415d442f811e10ba363c6b90d8d0dc635f83708aa31af42a8454d8d7a15321bac6bf06e90dce35f83728d931ae436446cd8d721b32400c81b10211dbe40d876e8fc7206c3f147fd9052209a391c8290e451b8640986e08fdb204c3f647c390261f0a3bac8130ee91cee409873a8fbb208482046db90421b6a3c9c8210ff91e163c987848edb1e4c3b647558f261d52395c7930e551f6e3ee87da8f9f1f743e747bf8fba1efa3d6c7dd0f591ca63ee87288ff320343fc47ab901a1eaa3f2c80d0fc91a7e41a869e8fe720d43f947918f2220123f8c7910fe11ed63c887b48fab1f5440147ef8faa1fba3bcc7d50ef11f4e40087d28f8b20043e2477790021dda399c8010e651b7e41186de8f2b208c3ca473990461ce2360c8310d8120ae41786c0904f209c3604825904a1b02407c82d0d811b9641586c08d3f203c34f40178dca005a370c6e1002d1b7e36f80168db71b6c00b4fc781da016c7e3437d86da076c170837ca0c7017c8314fd5822601747ea501f80ce407a7bec0951ef93dfe04a8f7e9eeb02547ba4f43820a3d0a7a6c1091e99110604b844081630244058426d80ce09b2221c0970885111e04b8446857f025415f42c1812a0b02161c09505853cbe04a8f2e858b0254162416980ca05a2042c063010902b604880ac815f024405741b7812606da0dac093036906ee04981baa12301347a8508f808e03e47e9502b85fa404a7e3d02b00dd06260f3806503123f1a82bc59f0822415a846c5d100651d4e4068752a11703ec055c091015537e603281e7031a05a26cfcd9f038206fc6b64d9f9b3e070c6fc508985b6421e07983089fd30cfc3a0474b9fd21d2a842c5af098116ae0f585ab04313ee613d8fb8a107165481ec4d50ac140e608484bc8f1b1f543c64fb981de40f23a0c2e500be076c81c87411f711d161a18744a1030b940ed836d1f72)) (q (ReplayFast.packedGroup 6 0x25c049855e884310846c2844d1b01108622784511ca90cb6714818119bd0cae24f8d94826b1274840412d802e23ca04dd1c10b45005e0728097116e48241af887d11ce48ec00b911911c5005e46f883d0d7e02440438095012606a426386c1104a1cac3e387f32296153404d88db013e10846c68d79039607241588135025a005c413409b88f206a441e8091010e0254049921311de488447582b3084e3634716920f013602740f0869b065a0cac31286df0c821c1291dc88111c606a491d523d8596072a91dc6bf0d821db404b8095064e0d9c907884f0566150410a88eb033e434409488e9047a0cea91cc4cd0afe145291bc215028148d679086c8a443025c04a90d1012200ac00d92209dcf0de4773522986823672906c7bf09c9482690688b70d7e0394914835f11be1b04440872b11c606a490492350b2e03440638093109e08640ff81c702de38a291ac091012a024c29e8d971cfe0b241658e851cea0e5c7a581a2a467159441452318a562432917c63d0d9148a629092230f7e48a2916c31b2457192c3415229812e024c09b84e7098a131c1af856111c5489e31e922586ee1b4a911c6bf105522de1af88b6a4430f64234521f8fca1da290ec53b2319486e6f981c11abd45b68b686c0a43308dc11e88a0a42f0acc9075213812e02442588466a42316f42ee4df58566366a6f3c097012615e42af4d9b812a379c6cd81c1038637d26cdcde7012202546b181bf1b35363e0488095012606a404f8de91b1e0b1c6c64897898e139a440c0970126225a42dc881025e04dc42d4881908204cc44052078b7a0acc73dc4230c5139c63b687c09bd3024404a80931b1639bc1648e70912f133c2b04727856639ea072c0d301a2234c393921101ca0e3c86d86bf111a23cc4a483290352481a3b7c4cd0a7a13da072c091012a024c44688f30652484c73d8d9106e61dfc3c18f830ede1f3c072812911960b2c19d43478aca1b52072c09311e6009c068816902d6052c44b8de91bf233fc07283470d1e1ab44b890db0daa252490ac5650a99039604880931b22039401f80951cf60b7c13f82211f8201ba909c1a9207a2522908c8d30e4e40f44a4888d03520ddc479832906f225c436988cb241e0acc32e89689b2b203c3758676897f25bc4ac80d5018e0244049892f097e3652907c6bf218a0dd2905c2b306ea1894902c7f90f01480e30189209017202c4074d95893a027c6ca4e65901e1f942ed4de7812202540498d8d1cca07146f351f98ff2189289dc477227545768ae8624a3d320cc36451e7901e1bac33d50f38a7e47ba86dc097012613542c485629ccf025c04a90f29b3b1afc86d48978122024c6ce8e668e4f4834469802701a205a48f3832723d2063c29e853f0d7e06a43938377240d1c9e06a80c707321c9c260831b06be0d9444b47278352025c048846706be237c47388d911b622dc24c83b7026e1c9a8f4d03d2409479e81e91e9240937de10a91ee9b3b479c6fb81c31b3947a6068802724064634469816923f208541af920a9ccf47a4733520b90fa237c0d4920b0a4a23628fcd203231a234c049920d03520d7c46f91f9026e37ba906c35f10f9482e04880931bde39b40e28d96a41314ac46c5207a18a0dca901d03d240648161af88e2a40704a446986bf06be21f40d488b7064e20ac36087290eda1e140e5833b05960dd2900c4c108cd47fe2b3854ca07b025c049903ca3fb0d7c46c51fb926214844a051f991be148447346ed8dda139a8fbc1c5037e36528fac0970122119a8f9c6eb101d47c68bd84e4a3df15fc2d951ed8d6e205c8f5c7e10ffa1a4c2ee48d391a60d7c48251e99bd207146c851e7837e07046b34da38386368a819d03323cb3f0c0a74ad195be2b441dc8ac2a1b70acc86d4233846208cc35351e3811a0b5c38551e188ee0e841f48fdf085d1b6e02f821d0db5477e23d83a107d14776089879aa3b746bc22451d9811e11e43ee51d785ca078c7fd417982f205528eac5990ae1474e08391d183d203828e7c10703d603828e6c2eb1ee9472e080804b00f947262de85dea38f113c2268d68a38b35c40bc8d58a387042407d8d6ea26f11c41fd913707cd17be28285ef0da13fae0208feaa3831f6c41551bf812a0bd407051bd8c6a3dba8ddc1110226356a3cdc05d0f3546e602c803285730b5c10f82c7057146de23f83e09fd7113c16680a51fd60c328dac01f010146ce339830e9fc7074c7f181548e4f027c22d872703953b9e159863f1dcd46c60248080a35f13542ae4149822e06d20a1c149003a050a8d6c63f0d9146ae39187d68fef133c27a43dd8bb61f8c3fb43d387a600841ee51a9901e1bac33e51a7874a0f528d2c51d2319468e2b385a2a343133c27b519f8f721f842ed869909c9467626784faa337133c8ccc3cb09f5465e0b0851aa32b0c6c3415193899a13e28c8cf2705a1463e40787f90c51463626684f6a31712c48c4c31b0d11461e3f9874ea30b10ec2b05183879617aa8c0c4b10b7145fe0b08352a2fb139c8bdc7bf105545e62e28632a2ef10ec2ad51758e5220aa8b9c3b509e945c60b0853d0a2945be2e480328a9f159c2a7516d8e56072a8b5c4c70f961eec2735169893a115a8b3c5c90b8e00ca8b2c4cf0ab5458e0f781b4a2c312dc2da465b8cb603828afc137039545763fc880ea2b7) (q (ReplayFast.packedGroup 6 0x7cc82f482780ba209a096c6bf0259011e02390a6836f07c40db4f2f85e63cba978c3d709e94bbe045808d22a14bb624e85a0a5d71ae440752e98d7e203a973c23d05a14b961c486d2a5c7202433c47078e0e000c0079128a25744ac12c52e18d4617ea96fc17124e94b761a188d6a5b71a941aa5029809640a27d5c2991f554b661ce83e4a5af03fc0575089858e422236ed12b0db94b5610e827304a94b4e24a81f70d9e1652921c22124854b462c491aea54b01540a34e6d92fe25ec292898a9b474a946d18e6ca59b180c96652cf87f64a7a307d2cd1862183c56352cd8c22183457d52cb877e0ef456052c9818603048788254a58f055406083e681f308741728254815b03e405652c5899e1572961c1f102914b06353909b257f173c01948158d52205436352bd93920d7c50e4f7d84563df294ec2e5067e3f7275aceb504f64a7295dc10101094ae60c080ed00dd4ade02284050bb20f0a95ac48d0aae1652959c5d1087218ca51bd2b3046e08ec51b52b3943e08f451652b180a602aa957c04d1fa54ab626384e4a557131428d4271843a09c28e0d1c10b4d4aa62ab8fa0a54f074c079879aa54b07140df8d96a54707840a852a188ba3ce48d083d4a53f4a7c203840d1e214a7e77c84131df94a7613a8ec0a537071407380a2a5330b647ee52978d4213ea94ac27d05b203cc8a483e9001e005492d52938a864a4626684faa51f01a403385faa4f70fe493d528d804600640a38541027d4a2e1a2881a8dcf0b3405244a78dce129a944c0ef04f60b64943c7dd0f361bbc002806ea50b08847dd5283a43e17827f9c2df1fe54a0600983e884e309c492d527f82ea074c104527d85920b346884d278596349a665cd4d08a2332a93dc3f31a7549e62e185e6a4ef1a8428b527585ca4152939c1d31ab149c6387814ea33313348cc526f8d521b1a8eec43b0c653f7e7ef842899eb07648ee4cc1a4de33040e18cf4a4df07140df8cbea27308f42f0512b802a001c89c4ce180ca018c6704ed9873a44aa75aceb5050e3b62936c06900ca133428b51218bf644842fe4ce19bba33840be8cd382e6334a670c0651bba018c66acce102de33526eec18102fe05dc6ee507d84ba1c540ab48399f1a41f441c4d0b80d2019c32985fc9a13342413e8d0a9d370a0c14a8e9a9f233e44272526b80d2019c934c5c30bf53ac6033926905220a2c758526980ce018c68f82851a1d499e033806507120d5a932c21d0f3e3efc3f7825906be1862931c01f04d9498637a879d07f60f840048070a4bf18bc31885f6a4bb09e4187525b85b23eea3a2c1770e891b7636e8256a4b30e741f883e0a4af087492ac2e704ad494e0268082a4a3172c31d4e9d9d4209ec74e505f85f2417a927c3a50881493640e826ca497151c0d8524983b2044c0ab524780ba078438543b389ae0ecc35352458232007c09f524385be0972920c05707ad48fe0ef8156a24b10cc892523b87a201542f54ef3842e3bca91cc389220148a62aa8514a42f15fc84b91010a7648748f7923903120d2c266910d0a25483e0d3841d0abd4826156841d0c75469e40787f90c453f0689f84669f0b1fcc3b14ef3896616d2775c41d0c4529b67758985026629b2775c12f026e27da773c9a3013e25da76ec8170fc2176a765c6bd065206a47c24eb38ca61b42723c4cd0d4d39162de85da9c7b0e2436a4e298772181c2ed4de9899e16b42d7855d222a46826e3c1e9237d371635486b689c31a6427085de9b6b1eb43f34d918bce179402c91a69b03027c473c80f0f56116a46fc63f07bb16f41ee862291a7159c2a54803a0e2200a43ec181030e169a31bc053016112fe7e08072825b1ae435d89071cce23f200bc8d3097e04b400b80d501a6034404a88cb111a18dc909896f10fa25244408de724420e3c4b8866b1dce25a243ec8cb111a0ca40d488db242e25a231bc0e501a6034404b8091012a024c497809f0c6e0acc4b490d110fa25240d48d790682172c6c8863b0cba0e3a43ec961125e034c06880910056006c4408de7127a0f6c1c78971077e0de46e2463781ca034c0688091012a024c6c68d7d03520d044a48db51bce0e3a25fc12d0652005c0728097012a232c43e8881129218dc49784bf12d20acc21192291c8912fe00b812d065221f431b88811292232c446892f01ca034c06880910126027c0d48d79097e0d04733838f1b2118de44089491196035406380970122006c04a802911be25a4868863712c2119c260867f111a093c0d4823d1bd1237e46582b31102252490781a9111921f600b88cb025a039443e88db12d225bc4ac80d5018e130404a88df093e248246dc097012a439a43ec01711b6256409680e5127a360446580d3012e025401489210a3e38a4136887d21a225a46e388ef12e20acc19487b70ef6239c912837090fb22bc490893d119600ac00d802912c20f6412583bd10f938a68ca88e70c9625a2473c8ef11cd371e04b809109ca0ed42344d81812e024c26284c70ac22522477c32911d70de46ce48db802e232c09680e511b5239e329897090fb08e443e48df86520acc6ce83411c8d236e497893d12b2035406980c7012200ac00d8095005224841ea84bb09320edc46d8eeb1b8e09b416482cb1de60a6476548db89320edc76e83431ca921f671e83431d6520f611c85e08c83) (ReplayFast.packedGroup 6 0xd744cf50fd8a2e43f428954798b7a38a2a3bc6a90d562ef2a3ac23d04762a6a311c5bd0c4551ce1549065054551c630386090c022b2aa34c3bf28d151be2bf8eb2a8db08f45a753158fc24c52a35d437104951a61de8c06a42b1f1c90a5467896612ac070546586ce28229d9c35f27652e661af8b98a8c708f49af91c8a673111499c5461991e180c6144f238d763c8aa2fc6a7257f173495f53d7876a4f5aa2ec3c509f5516e34e854ca8b304a4a2c47378f6a1cda9fdc36727f550a62b29428a8b30ed427e4ab386be2acaa2bc3ed0bfd51562b38a04a8a7194c759868321d61a02a28c5910da13cae35b8f2b2421513ea1b8762a70b08f49c250a9a1521f7aa26c5650d95512e347854ca89312748e054478b7a18929dec6bb277931e635e86bb18f147e640785bd23f148361df920c9dff145428b84910b2937261db8f031dfe113c6e4544589361152a21c5e500b2091aa20c52d182950fe06e84baa87b0bdc3694445891a1112a1dc3050cf150e626b86a6a86f1f1c2a654358f961eec9565433893a12646095431876e47c2a17c7ef0c3150b635c86bb194150ae2468442a85318f436845e98b8617a2a13c4c708461ef628f83b70932139422a87ab0f794dae9b58b38a84b131c2a654238c7e19daa10c04d0549507e34791f0a83b170c35351ff898e47faa0dc2450bd95046a0893fea8331484292852913b5316e35e86bb18b5505e7b78512a82b1ab4364541386be2da2a08c5230a4e30a2a07c49f281b0c148d44c6798ce14ac60b540b860a0b3aa04cba90a3e2dd2a03c35f155150160c48514a80731d42638c64a8032e2c2928b6ca7ff283c4f1851f13f948060488097018e035490053fd80ca018c0d053fb86be268a9fcc06300ce0aa29fbc6ab20394fd61bb8398a7e707ec9f8c2ff07314fbe31f8814a6733dbc22293390a354fb61bb86d4a6834d042344f23904a1f1c79148f586be23d29f5c3a508854fa61ae8ba8a7cf18fc93753e586be4f2a4d9c36713654f8e1b392bca7c3127424c8c1ea7bf099c2e185f8a7bb0d7c5ce53db8a3a13f29ecc48909814f5e26284f4a7ab0d7c5c453d386be2e829e8c36713794f3e1af8baaa79b08a412353cb86ce26fa9e4c6c50cf54f1e295860d260d4e4e35e9392a78b127404f8456a78708f47ae53c1a78218043068c2ca783324c3038c34a77f07fc0e346978d2e0cea9cfc23d273d4ef67ad8e44a77708f411d8a94a7733e0c9dbc69b06754ed62e786a6a75b1a849d653b386ce27029d8c35f06ca2aaa9d7c4990b414eb613485fea757103c20483fd1df14e7e3728f830fc60cec9cf85dea7530d745c253a1899e4e829d3c35f16f94e962e482430bcd4e8e2e185e4a74313d48d083a524814e7e1da812909f54e7629e8a14a73704a49ccc51d09ed4e5e267805900aa13ea906ce450fcf48343f3539586be2eca9c9c4c723e14e461af8b0ea71f0d7c583538d847a4d3a9c5c7ef0f3d4e2609b935d23914e1e34e833aa70b08ec54e5383803e407a8b7c5ed0bce0f3c8b753818d721b02273c4e706754dfe0b08514a6fb0c6c343537b896216d29bcc5250c0e4c1a9bbc4b10b614dd6258868088b311646da85dea6e718f4340537186be2e529b7c05101614db61af8b8ca6d70d7c5855369842a16ca9b3c09f08b14d9624b8688a6c70c9419d536187aa17aa9afd21f06754d763f387e90eda1efc700ce0106754d6e13385fa9c031a742744df19be238040e08d76a6b3069c8d753578906110a9aac76b0eda1efc360869509d145ee8bd84eaa6a704dc8be53518756122c221534f8d7616f49a6cf5b0bb9469e35d85bd234d4d2e22e848309ea13442678448a65b0334067932ca69306a4531534786be0d94557534586be0d9455653438c02181c53353418892120c235533fa67e308c2988a08a67f14ac29789dc8987168c26186b6a67b18043018c36a6770d7c5d75115a22a16ca99cc0dd02d14cde1b28ae6a66b0d745cf533389ae00ca998c4eb09ca0ce4270532f8d1a1ada996c2c100621122995c35f17214ca6290852518554c9e29085251849309e2908525184d4c9630686b6a6470ed42f25321846a17aa273c69d09cd4c7e08484c0a63b180433c531b891e19aa98cc4c722f613a298bc49f23814c564048676a6270b943a2498d826e04cc4c65311898e234a8a5c4d90d4d3e1e263914b1f0e1392825c0f720954c3e7c187caa61b12b42478686a6172a2409b8c70a6130d7c5d14fe380ba3f8a8c7c6bb231d4c1e35c93058ffa205c6e253038d161ff2980c51f0a4229a297fc51f0a4230c297ec51f0a4230da97dc8170d6d4be609b8a8693230d7c1b3836513214bde0fd8398927304dc46ec93906be237297ad0270d91498635d85bd231d45b609b916ca27b11dc89e511783ea445a81ac0f12069497607892609d3b0b6c92e474584fe1d1274dce9b1d394bce07b91b2a3af017c8eb51d588e6475289bc0f1226d3d860f08f6087070b841c1511f88fe447a7b5c27d1ed53ee616c8fb8a59f125c96746e780821b9a93dc40124f5492e0ee924aa3a711fc1f3513185de474a6fbc53f1bed00fe01f9130a23b077c88e42b785c20ada7d4c0f51f513e4e0798f92906b11dc41a483183c620c2416c061105940a614d9028a56b066495d52a983e24ad294dc1f12551429e01f929aa0bf)))) (q (q (ReplayFast.packedGroup 6 0x3cf60fa8f3caab337e400e9014aaaf08ac179826caaab042c14e8080aaa7495c3a387f10c2d499693283e0aaa345241f0954f801e00547dd542b874a50aaaa6c48108ea1682aa5c4810c9155262bc855caa8f05840d1554586ca2a42aa1d4ff28823e62aa0c46f094954fe02c824eaa67099407054ff8b9a0fac2fd54a38c0247b68f6868d0d164d3275ec48d088129e6352851494ef18fc98a921094a7099c1ab488594ee28ac5298a7914f6221453e49838bca528c22e8ebc910b08d41af8367148a260c44f8885064e1aa418d9537232a1a2431e84892a660ddc1c286c929f2038441b81050eca0aa419d834f29fd54ce1cc94f904c654ca53cca2b14fa0d7c5228a792a7e0ddc1338a7d06ce260c1af9499148954fe354953d8d7247a2a9dc267293129e631e863f14f2099ca9cc5cb0bf129de5158a7d24f229dca9e953914f61804a9d82ff062654fc5228367130629ec35c87fd101219e431e863f14f2099c31a82bf04623e62a9dca2b2a760a8aa9fc35f14f954e653e8885113e0d7c1b38a452a72260aa9eca7d0d460d7c1b38a4513063e64a9dca2b14fa0d7c1338a44aa730c6c344868305460aac24482fb020a0384a9bc20d2a6b0e1c1cc553386ae0e647a982a8aa6303dc2398fb6a82f3d5ca0b552f80b236ea891c58922453f960f2809302123f92a96c29b044609b295bc44d256d54ae368901aaa5311f492c552788e24962835c10500c607dc8355525812a0bcc070552388ee54861d083e0a14f047494d482783c2055a37dd0a70df6209aa8fc5c50c6954760fd8395068e168aa8dc7b90f45546612782a4aa2f03bc039551186ba23c293bc1a3027d49ae20e8632a017019c032835690970d7c1b3884a9e570c9c1b948e186be23824abd00b00e1254e1fa8f04929b018c01180191299254609b84ea929b051c0d048e580d2019426a85890a35227ea88889f00ce018c472895306360aa2472c9572a22227c034806700ca018c947926b054e172c93b9515129a08d44a8851d11ca18043558f2aaa2b019c03295138d460d52376c6ed0d6d54461b28956a5e708cc1604fb985ba4bca1c1c1db070505b61a18fb8822305b408846e781d21b9a01fc0e7007d2f9635c8be497eb1ae45fa4fc585d23f12932c28d24c93f6e02e8fdaaa1f0cfc07c411183a60442a86c407007a01c292ec7430dea01bc0038256a25305c492e83fb1ebe20840098005225133d60458cf4aa1712c43258442aa13012c7ca55079eee050280ccbb706ce4062a82c6690da540664e1901921e5540ea298f9eaa033e0434354ff8252066aa7ec51d0b7153ee2c285b4a9f3042480954f7842e53c2a7ac54109ed40665db82152031196e32c865aa9e70bc48e754f1871a0e2c07054ef8a824da2a76c5790b6931862ba9327182214ac630499786ce0d944cb54eb8ace2012a74c0cd019e19aaa73c6351e5e17faa72c091012e11a2a71c093012e1582a70c16524ed537e7e982aaa9bb099c0b28354a9b751048a546418126025c06890830c8105660ac8354a6ff05849bf94d98d4a0d4aa6bc3ed0caa17daa6ac3cb0bc9506e1e7941aa96b171c1e485e4a94f0f44a0d5435a86a14ac2978852a86b218c2988912a8131a8c1a95401898e13a2861c5650b65065e0cb82a89d7b17146c88ebc9dab49e42e182670bf609148614ed1a8025022764cec91da23b52988d43526214d8612382231f3141c615991529f0b0acc1674f078aea46ba77acf850c492fd635f86bb17e92f9635e86bf17c93b8e1e484d109f53b1632586349d873cbc2fc4ebda96a4d826d4cda91d860b2475d47bd89321ef422a869520e137067838ef49b77025ca534dad9b5a3b8c6e082cb1d8936b66d682c7059a36ea6d6cdad05923af2768c6c51da13c2ea2094d09e0f3c1c3628f0aa9a70bac16154d189aa1a9aa67c2eb05e218d2a66c5c524f2192c8e68634a9970bac15f54c985660dc2a1fc0cb287d40b62e285e7205a01642f254c7844a0b12a62c6a3044e510aa61c2b31e5153060d1816103e60e3aa5fc1ed023a05a28a0c02d228152f631e8682a94f0e940194bd7a94e2f1c2928bd6a94f1484a535361a6c245e2a5ccc73297232429b0c5c52946007c01893608f1f1e443c754bb82a2002c3ee411182220542a5ccca1187a3164a138c84a95f0d941b389a087630ec4220533380ca04849995401a80214aca5754b78c7a18d2a5ac5c522f218e411294a293270db44c954b3868a3fc2a58d42b0ac152be5b48b6d0a422dd2a4dc68929361a0aa56cacd15e6126456c54aba8821a9aa54c3271b39529e2958bc2a94b0d5409086a6a94718e432882bea9432ca42908b24a05b171431c902d0bcd51061979440a93f2cbc5a1851f167152760ad819aa937122425d5441866200caa08d41113b214bc60654118a5214844ed528980be4a229ffd41127fe5104632549189b20cc43535329a922319e9948c66a93305841ab54978a2652563528350a927465c2a15409a8122e4aa48cc3d18e6147c648548f86661a9a383c0610e0d52362a391e08237046408d86a6a9170cc41a85489864e0c945ad5487893e4f845fe548589b6110aa41c2f10da544fe1de8c388863119c89f84311ead5206a4085250a52269aa40cb250a6226a24fcc9f90a4a14a44ef49f9982214c44fc547f898e51aaa3ec35b28f7) (ReplayFast.packedGroup 6 0x170c08d8d1d027d04660fd921d09e6027407381bd014e04640d18840823307ec90e84f30b6615d42c08d4f0b2e0274073820b0e621f0c7f081bd09e2029c26f8e2d1a0a14d4718810f0276046471981d302a138ce35385c319e6181c4c24e3183f60e8c034805700664b040d192449a0b33bc68281d3215d38b608b8fa09a9f039c0de81fb243a13cc05381a3013a25ea6a3c1fb243a13cc2dc805708ba0e9473c8d1d1a8e0f5a683c5c51a0d351e2e2811b027d34760fd921d09e6039c0de80a703450af6020935f00de40ec75a83ff1db5081e33082bd0c6906f60fd921d09e616cc2dc809d01ce029c2cb81bd04161cc43978ff70de61bf410385751e71341ea67906c840f13cc2d981f509e2081c0a48560840f13cc2dc85b303ea0454032849709e2015c683839905fe04fc1038d1d0c7a0bc48368883110e1af48f34d1d8732081c08581f50a220194243816101ca1bfc8368033062608a425e844b0796028c51b80371a39081e0fa8065090e081c7c04d0789e616cc08a851100ca13c402b8099072204fc29c82071a0e0e1417e82f90dfe00cc1148d47006e01bc75a935f01420ffc6d64d479a4e347668e8d189a4f010483f8d270141347668e91df1a2d341e8f794c0840f058400b41bd830a07ec2dc85b303ea15d479c851101ce06f40c085971a8a353c1d084771a0a0744103873119ff3fdc1f4432d84660afa184cd470a8e350204ec09d243902962a28fa0813b027407380a7038202940fd84f30b660e4402b859725860cb42888115027e05ac1848d071a0114e61198f7e8613070407380370a720ffc741829100de1bd437b87330ebe082405f830905920b3473e91571ce514e601b81c101ce3a14148806f0dea1bdc399875f041202fc73a432da586015c0e080e703f6068c196813f005a043c7bf8539006e33fc7428e7f05220b2416b806f1c5740dc1844cff865a105471a810f01ce074c718927e8a730cb40738cdf1a0a33f467d846124fe557416b87350ebe0d6c184432da04a34140b88e32814b027471681c101ce029c0fd85970732042c90e805709e616cc24392c30b0233fc0ea8d071d0e04fc01680270046043c08a853910463e0418984bd048e112c05281730659029607382090e621cbc7f086fd02a202947154e8783f6068c2888e8a99ff4b0c67f8e87082a3a22745ce8b1a0210547464539a586070408781150a7205cc0e980e7041238c63988fe102a1341e71883ff07fa341a718cd0508023a5a4abc28700dd14e666f8e3307fe38c2299c733041102760fd921d09e616cc02b80e7014e165c961809d038205ac09f8115204a255a04ec0e7014e07ec90e84f30b664b0c2cb84df013a4d7c37a87c50a6607049f5409d813a039c05381c103f6487427985b3258613c402b859709be341429c81d504121cc43e1853291770ddc97b453999fe0e4467e955d134e22ec45e835f0276068c1b28b07151e0d3c1a5911b0541027607380a7038207ec90e84f30b664b0c2cb84df013a05ac9f585390f861f1439886f5041207549af8cff072233f4597955d85920b3467d915719ed4fae0738d05006e01c437a86f70e661d7c10480bf03aa3a1c1c88e85052239d618482c9059a39fc8ab8e74a6bf00dc038409d89e6015c0e080e7027e00b408a8957013a40960c1817519bd027626f9025134e14e41e5809d0f8a54fc4ee86f5047a01c467b495781ce3414719803703a605c44ab8208a68708f4a5152af8196037425e502593ae027c4d34fb78a8206927dac4231bd539e624193ea9cef10742ad4e2d83f638b272ec09f13612a0600e8a809cb70ca41b94e5186ce2782725c1f10369334e0be81fb1bba334a724c05900660f24a9f4e2f869e0e62053c1fb014e0414716c53b0b7132be16e8fb51f712a0601783d68dff00c40178333213511860e99025029d06be04682d7058e3eda053c1fb255e15042d980a70aaa4b0caae40a783f64abc0b58e770a8216e42cb84df231a062c23086ff03a2082439887c3014e361c29a86b51b11029e0fd92af02d6165c37f81d104121cd43af872f0dfa1c6c39887c30e5a15042dc85b30aea3ce48c6818b025216048f78e771f4a125c1da84df038232bc22584b10796029c73c80a3000200145f281af150238b45348a830c063d72716ce2d101e1bac71793430c1a298a717c67d0cee0c048a24e2d9cb61ad472e4a8194ce2a0454483270c0e4d7c89c4caf82d609bc2438063097a19b418d8399237e32bc7278b231c9132be29a86b51c963944591c2d7061d1bfe0fd92af0a8216e423085b3231a062c2c091ef02d639dc7d2826f090e1594031859709be38cc6578d790dfe12f4336831b073238bc1bb91bf1c5a0b5c164830f0eb61f0c29a86b3104a1b2c3bd8f2b16451bfe0fd92af0a8246340c5816b1cee16e42308d790b6638cc2c084cd090e165c26f844b07961bfc715955f845254fa37fc063014a1bfc3e185350d6a38d2373c21d04ad118623080ac814b1b9c0208e2f014a3f641658e2c9cf3070402080a29cef07ec0e9859704121cc43968fe102aa4abc0a585410b723e94aae85b3090e018c19e955f0732005c961906b1eaa0b5417c8e7708ba465425e4e7780ba05440898e77228a0d0c73c4e77868639daaafc33d1f4a121c0318313002e1604070555d8a82067aaadc1050109)) (q (ReplayFast.packedGroup 6 0x25e21edc9610612099c84185fc8613031c87b40eb81aa034c890408787b603ac043814b06121a8428d43098bf633dc6a080d301a20c221edcd4119ee034c06880970126158435085fb06130e3c1338d4b12c1021e1848097012200ac00d8087085232f467580eb0a8a22041ed83d919d10f6e1d0847707e611447ef83e081d710a46a0830901aa0344015801b0b2a143407585a907b249ec49040eb92c20f6c075450d899a14ec28b44299a820354068802b00361434283903d0b2a25841ed92f101d50f6e9098d0081d724f44b083090056006c1ed892f077e24841fe8d3c810f33dc6a08097012a024c0438cfb1a563394697854719bd021e67b8d41012e0244049842919be021c6648cbf0a8e333a043cd4119ee0c2406980d1012e024c3d38d031aa211f40ee838f01aa034c04b8087067a0d3c2fe87c31a420a0416f8fdd01d203ac87c8d348f4f350467b83090f4e337e06980d1071e025c049834f0bf61a842b189488f4f0e8423b80d301a2024c1f4879f1f7e0e3c19e834f248633e42a38d2288530c2404b809319be33c4675854708fa0e8468a842919fe1e9a68ac09719d6024465e802b0036112c22883d719d134467fb83e099ef258400d80950052024c00b92f7120a22bc126823b1a2a33dc1b68d10a5ef099c2fd8e738d460d426a5c8af0c1624826a0c9611a8223cc84192e49a830cf400b48ff918e259415988fe9a53172c739430992c2025469480971a82236c4b486211a960c24841c6531a03480c4b74309812a34a404b8d410c42352c4b080d501a60c248749213125e340449083b91a6d3406015801b125e0f6c211888112910c2606a80d1012e024c84180931a02025c184894909aa158a94bc031005e0cca941c13b02b614f40d0527f87964a5c8c1527d8d761ff293bc02f09b649162b08e4b0ab515de21985770ab547be04a809721a1479e2c486d0a33f1b248138f2aa2e30d0c230511b8b3a075c1045107941e12744f748158aca2052867c4350c6536d62499078967f4eec59f823715d9178622d8db50bc143061b28994a16f0d944cd445f88be03fc24184bca15f440484b83af23de0e2c1c694f8a153419c03a507f841e16042d95047826e29a281bc591220d409653e813718c93fd663592ff1911317e2928c5e9dc3308c97f8c0e98bf14ac62f4edb847a2852762c13314e13b0671686809d73195ca7c4eb58cae1a0a657c0f7195d3a3619382b306e93a2e35686b906f247a2744c5cb0c693a1e2e5865d0c69218e4318a0e9d0b08e49084a0b85f24932500c11b0065218e9f288631c6a282a431c9ad140228244318a0d0c024e32741c5890da939fe26784f71cfb1584961855a9ceb467c97d4e738cba17da727c01f2181393602780b0996f0ee44ed4863913e218ca814a01996e170c2f283cb13ea0f3c1e383b5141e218c44f941906be4e4c4df8f0b140138d632e92e4996f32dc44f88632a062834507860d13b532de4ed889f10c6540c50689e9093612e471a86eb196e203a71ac89f10c6540c4f48a0d093619dc31e8a0f06ca26649ef93e49c670f2c27a4e31a9b600ca716c49529e538ae2c986d49b6719742fc4da989aa0ec220bc4172a364ab26a7c0ef052a19d45914d47837a0a1c7154d33aa6e0e2436983990426196a698c4cd02c2145a58ec56724dd2a3658e823b151934b626691709a4f131c2de83bf0bb6108c8544d1fa43a14ec68ec05709e934661bc832906e1345e2e58ec49a0b192c8964cfd867e33be172825a99cf096c4c4cff525b1261e1729046930311fc36e497d8d6a2b624bcc26705451b1e2b38f210f8e512c3634973a9e21b524abc60127791f0e867866a8e5f35c46f781c11bf91b6e3058c988a6b258411e88ca841709ec6d941bd8076255a08cc29500ed029e01d80708003039c053921d09e606f4020800081470bf4335409d8e661d72020c17303020614677400183f6039c053809d243a06f42cb820b0e621cbc37e8d471a9e046427985b90b66121c39686f3258601040518057025214d4000826f034625e44ba832712fa0cec85b8763130e1dec15991511f8e1b6a000c53503f6039c053809d243a06f42cb820b0e621cbc37e8d471a9e046427985b90b66121c39686f32586010405187c305aa25cc4be80a1006e00040e88cf692fb02646d6897d1a260ffc760497d859249f41ff8eb892e713cc02b81fb228249da3e1c53503f6039c053809d243a06f42cb820b0e621cbc37e8d471a9e046427985b90b66121c39686f32586010405184f10ac202643e18398907f09ec92e47c380ae07dc0d18981027e210441f8975005e4504a338da912fa0f5c21190d1130d1b6e6968d2907fa34c229ac1fb01ce029c04e921d037a165c10587310e5e1bf46a38d4f023213cc2dc85b3090e1cb437992c30082028c02b85348003022400080370fba345c23b8d188a6b068c1cc813f057b00b47bf40a389e616e408585b3090e04a41da80a3097a0f2c0d1897913122614193833b0c064a0a051c31b0346262c1b289728083010405080a308960af408584bd0636068c11b8972857b0104050907f011214d415e8d2719fa34d46998f2f02260e8436d8d1e857b0b2c11a8099057a3cbc6d683ff1dc114d67278ce707fe393208cc1190746487402b80e7013a165c105872f0dfa00dc051844b07ae) (q (ReplayFast.packedGroup 6 0x3d3c21486a923d110a62148d9b111d10661ba8087076a1a2424b812d0d7a039429f85150aca1ad43fe88290f4610644914853842a0e622a4c375010e03940969195002e214c46686a90a91214e32983748a9322e48ca863d119a099ca4c887906ee06a48cf43db810e0f6c30388bd025a0dd404383db0c121af404b801b012a00a4049823d049e214c68b88a30b7a226419382b31d7639bc2a486b11e65214e00d8029049e0f6c043860706ea0c6c4bc91fc8e5f0c6c15543db8e5e0dd4043801b00520c6c127897907b51cbe043836511410dd642a91ef010e0dd44b2860d12350dd61ba891d0e5e24d409680870a4a4e4c428c5c326450dd6043860d10a223dc043860d24f208d409686bd05662094407877b0fe61d4c7c286710c4a1a6c1ba81a910fd2146043860d11791cbe397885123de246c09681931212108c45e86bd101e1eac43f80e5010e025c048809f278a244c35a85411b9d214648e872f832647bc09680870c1a1cbc443412d804e006c0968147010e22044288853110204b409491ef128a1aec93c82350ece0cec19388f890a32204428412da07a04b242ec6bf0d7623f242ac855010e181c306895a90ab021c48e860112310f6e1af88e8825b021c428812d2426215449891fb07b6250c8f789450d764e8c1da917b026e220a1edc3db010d2156043819312860f6e303890c825b21541ed885103f60394043885d10da04b44a0835f0136238c435c5651a5921761ed821501c9215649283db03f602444988883026e230404f8727194a45d2428c851010d1c9e04f813703990f6e81e88831b361c9c46d91ef07b62302393d03d010e1c9c429c9430c12214c44e4727a07a039404387271296220c6cd889b23de251431086bb0ffa20dc35486c906ee0d7c1b288e32a762272393c0e5010e2154393921d24622502393c0910126220c29e872690ab024404988831136366c8f789450c4224c409b86531be1214e00d80290636093c4bc801690a3251c306890c8e5f231c47f872f12552106159872f812e024404a8093013e36dc6c68423035223f2393cda30e5d039639380e5010e009c00d88511102210409f889b19be21540c988690c0e214a42ac09510ba21542118d1710d5226e04b80910126367c44d8e69038a364a420c08706ce2102428c0270036051439380e5010e025468b8367108221ac4238df510a1226e04b80910126367c6f5472781ca021c44d860d0e4e006c013813f10fe47bc6cd836710d62144159884690db1ad40434193879653920a0c23524f103960438141032621b407280870c02183465f886919bf0d9c0434cbf90a624342e185e5076a0f2c48585292725236e04389470c02250a436c0e5010e025c013801b012604fc46d91ef10da0d9c420885110ba215443581a91f6921b60a0808710da1834429812f10fd21b6436812f110d236e0a08727810e064c04386010e4d226e043819386ce21b20a0c0d1018e08640c98141003600a4127808711b6226c30986071141226e04389190c12226a46dc0c70036537a0c9c141010e0c6c0c986090e4f0d9c434419386ce21120a0c027003604fc909802b00364e8c90e83d481cb034406380931e0e0862043c0d1018e021c393895901ca064c4a488db043221d4440893d0a46050465f81ff1119050644080270036050265fcdfd0262223246dc0970126140428285628327223407288750e4e25640ff80d1018e08640c98875004e006c049813f025e378a0c9c1a912090396072892f11b622044a4872712b2021c04b80910056006c0498cbf12421264266853d231a13d444683d723de25a42118e8f1e2a373420a81c11a9a064c7524cbf818e431a072c72711b6220406a80d1018e47d40728595098225c67cf8653197d039646d84cd0a7a34b4072851491b71c9c49e88db12e2337c67487271d664802674c969125e256467490db129133a6a13892099bf236c4b889690d8624f43938959010e035406380950126337c2fa86530d9e25bc49084c10a3e184424f85110a0a397c7788e911dee52cc76f4cdf99be25bc4ac80d5018e025c04a89210982147c24f85051de23c6c3108f1499bf3e7c65fc3910d0525c632e87c291b7236c39389710c830354320497192d224f44a484c712b225c42b3809701223cdc497846729ca125c1da89210a3e3e42419c2cb05923812393c7271196484c49780951a2e25a40488093111a027c48282b31b1a06a44a480931e0d1c9e465890512de1c9c1bb9101197e25c4446896f01aa034c048802700360254049861f056618fc3358e811b7e06a40e181c11292384474f8881246d1c9e4468095002e2414049883325ca379c1c4865d129225a40d48726906724144b78833197f25a48f78cbe906725bc4b886bf01aa034c04b80950126187c159863f0cd63a0477788330c7e024c36685471e0e25223e1c097012a4942286c6a30bed021e286808700d60354069801704ce337c97b85fd06360e243e14ce584ce0aa266fc01b0052099c9349518999f027c22d4cbfa40625824b5c401253d241e90d8de48f4f366473181c31be514360438297115d10a648382b312d50f6e47c82b31289021e04380170b8617ec1338309a4f2006c0148246810f021c00b40eb9abe17646b44087810e0f6c184842904ce03aa214c0870612006c014831b049e) (ReplayFast.packedGroup 6 0x1de489a8d671aba0e047c9836b20821aa4403439b8a3a49646b4804d1aea0ff4a9183e11ada0e6c9504e1d82f60b641a18e1d043a4b546bb92c90e861d1c7e88f5f0f421bbc92488c102a605546ad8d5d0026001405a81df03c2024c1f0806f1ace35cc6f18cbb05fa41ac6b74e1d85ba11fc6a6834304b61d0c3a38f5f0f424a040a94df1873a378c23883e10bb201143d086f90f3e1fbc6f187c5197618546b286750c2d1f1607880728c2b14646b890911ad20e740cc8de308e23dc46af80eb051a49946b0829d0bd20f844cd879f06ce50ba29bc5191ae242446b4839d033235dc67b866f1aca3dc43e28d5e8a33040403185371ad20e746f886151aca012c6af85191aee19bc3e2c28d1b4514666af8d69073a0f7c28e80871bc611c41788e2d07c21e643ca92b71ada123c83c85188a6f01343e285371c23378c6f5c47107cd1f160268de308e235dc1f38cf71aca19bc30a801302021e743cf8f5f0fde44441378281051a01f480a8d611abe05ac6ac8fab067a054a30acde30f8a35dc8db866f0f3e1fbc88886b504de0a0414686151ac2357c2ea90768f8b378c23883e10a6f021c0808de300c611c43ce879f1fee3d7c7df87b10a6e1f146b28deb1be51f16080806305e238b489880e120f235cc6b381e51ab246ec1a088268a6f3fdc3d8879f1f7e1e743e281011bc611c424a8d730b3237cc6b286b50a6e05ac7b8807d1abe09bc14e8d612a1e37d61ca8d669be703dc33a84a89be333dc6bb86751bc603dc6f8848f1ada22747a495229be333dc6bb8675010e04046f1806301ee11c4a93879f1fee3efc3d884a91bd716646b981eb01c20b5417b82fb1ac63584110827d04ad378e1fd83f707de32ec6eecd71212235a26e7c62f1ef936fe1488b229b63498c0404da39ad203ac1f991b72716185a6cfc29d270602026cdc29700e9366631091e09b2705cc7ea4d8d873e223c6b44d7f811a4a126bdc5071ab13546046808f1ac635b424191be84a718f412983df0bf9353613e8d749a9733dc6ba4d4181ee0b9c13d83fb130134d66b48d2f88ba39e2686c0f303ae3432695c063020a34967aa8d23810e35d2690c47708e235b46b7809720d5345622e8d6899ff18f417f8d151a1a03cc6ae868319fd3456338827d05b2343c6ad81d90a223562687cd0f1ac63fcc3a387910c8a187c3108d6d0aae3dba687c49103ee018c8df81011aba074c2aa8d58946b02d413e8ff30e8e1e4466a861f0c4235b451a8f6e99bf086c1108d6305ea0b0266ac67104fa021c16c90d308ea12046b78d7319aa001c1108d6305ea41ac66f8cba99ab19c413e82d919aa095a686c67104fa0b64680808d001a358c12b82f50e8e0b0c3c8861f0c89340616c8fbb04e208846af91571ac5226e25f889a946b073c0608d01092e28d48e18d5d03a2075c6874a358756122c03486710c7a09f404382d9237e358c1108ff31ed61d0c3a38fd1058e3d7c3c886ef1abe191430f935108ba35a48978cbb20ca28d426a816b1ab254241a1810f02a534060608d6f19ee35ac6868d151a02359a68ac1e303b6343e6b985571ab534361d5848b0ce23d14224844b0c3e129486987d50f6534066b78cf71ad634046ad81d903ba34266ac8d038a2235ca680c5571ae607846ac811d22c512fe001800d097d1c0e047846f0e0505b60b68d5899ff03dc7a68d6e99f735648e2905499f30e4c6b381db03be356c8538d5899ef33dc1498fb899ef0fe4238875b19e33fdc1f34ceb9aca0b74339826f01ee0fec85c8ce98f3e1bdc8db800900e5337e85f807299ab40343ad830e99a707cc66981690a0e00746b883f707fe35bc79d8cba99a7334465d81911ae20ff46ba4cd187fe33162838d7099873d2c65fc2731abd2f8617484750a2214246b98d710d8a078c5e8c64723aa1f4c3ff4a359aee14442848d731ae2120451a8d6705d21b140f186470ffe1f4c2b885970b3635748c6818d128528d66bb81f3020a121403291bf1ac60b8c2888d73090214246b8850f1aea021c07082f905de35842fc8d650442172c13e82570e8e1e4432286211ada476c9a8811d08ba54246b48d5f01d61024aa949f5810e19bc3388d6f1aca0bbc4114965873a11fc1f449479efa34a482f431d863a1a2408282aa928b251469e83fb1e0525161f783f51aa5238e35d88e292874ffc4a0d411283214c429589f4926b140435349318a162072495c92b05960b1c6bf492b9af60b2471d4925931a27fa48eca7906a523fea20835291fb059c28a48f991f204bc0998a3491f326a409b897491c71af435f8be091b7236c70e84511add236e229844d1ad923360b88154918f46c40cf48c183a6055245cc4710b3e0fdc25448a380ae051a44ec44d2a81226e17382830e05226656185211589223e0268080910f12047eb48838c9654e243cc8791d6e0a5c687487985160a34692486d8762110494b86a68417082c4368cc504fa330a436c283052a36c2105cdc30416334242ace9b1a1234322a4d4c5049110a6587823d174510662ca864101c10f6e35c86bf17a10e5e6ee8cd319a90dd61fd83ef1a7d065e2028f0e825b36441e940e5872e16d2043c3db0612005c1ba91950ca60dd41ed8549232a18f418d868901ca47bc09686bd0a8a021c068801b2746099c154926900d60f7c0b094991e4a0ddc20c8eff032e))))) (q (q (q (ReplayFast.packedGroup 6 0x339c6b590f71ac602146f8c22105b235d413e816b031a35641a182550e861ddc8204ce79aea09f495a8d7105b214641fe8d6f1f4a35a46f8818d1ab20d0c6734df19aea09f495a8d710a3235bc7d28d69073a0ff416c91cb1abe087485d4c05820230140cc8084980b0bc46b08d75010e04046f8839506ae36d46024df19ae235d41ca8d67067e0a0435a8ab0980b018c1ab9015003638b4a4b45378202433404090cd05f207a4080806304de0a6c14e8d5f1aca35d40438c0501c235ac29b84891ade37766f885191bb914de6bb85370ce235bc7a784831ae235b435a83fd2a464e2c30d50cd85f207a4031801b009601346af8d69219a09bc14e8d651aea30146b5839d1be235bc890d4f91aee19c46d150cd9aea01346b4804b1abe3014075828d0bd235ac1f98ac6980b018c08081e9010e0be407084851ade124c6bb866f091635b42488d7308da0e546b28685052603dc8668d71212235a423291c7080a3012866c40f0b3212a43d887ed22213dc686681548e7719bc88840f99bea06647b88d751abe0a3439d80f91ad51cee0cc8d75212235a423e839d0c2a0fcc6b789872ab60a746b040f99aea3dc46af828d02061cec0428717053a3efc07c8d608e7701a40ef805d2492055491f8d5b02d605cc0bb810f001600140088d5d197639bc84881e5020235cc83280851abe09bc89087890f1a1cec80680f91ac20a746ba8d6501d60b6c12082c71ac6549423684850e1603dc6b7512182ee32ec0b98d5d020205ac0428fd3003e41940f2809303be052c1bb91211aca0a746b0835705ca0e043628d771f420ccc26a910ca24301a417f82db07021b146bb849301c2099415150f982f6055287bc4930202018c04a8dc705ee359c070907905ca07946ac8d5b068a492438b8fbf25aa3dd46af50dd9ab237e40c690dca17f03cc6ae827901ee35bc05b80e300c63fcc12d8d63012a0cfc1a18d671ab2371c81584851aee33fe1298d6a97c335dc339847501ee0b545f08d5900ba077c83e8d6105e617cc6b191e30faa191432386210d8a35b46b991bd0a0a33fa83ec1df00ba0d140068ffb20124034008825c801b002c006907ca0970234110827124b6357c137827b21be32ea67fc2ad0c8614442ba8d590aae356c67f8d6503b246ec8d085451ae2023416a894302d64a9c0a88d5d0e221c6c0d8836d0726359a67fc2d505da0bbc6b08d67044231861a2825d0e2a492251ac6732095190e6bb847f090211ec6b58d731ada14146b88e890a0a3dbc8c685750b124ca43218c61186e323428f8c6e84eb35841108d711ab209d46b382fd03c235cc37386a10a1617fa373cd5903c235cc06082211ae209d46b382ef1aca0bf46bb85171aea33fc51a8415197509d616a80cd03be0d1412e87431ebe05540bc816b1fa632ea053cd7105aa013402c8cbb1abe47140788411014e1bbc7e890bf1ac60bcc6b082750dcd42fe6af90bf1ac20bb41328d65058e0a1c54750c7898235ba3a4c1d303aa1bc66ac834f1acd0ae604685f51ad601846ba80e3019e032c06680c7057232ec08281011de235bc6ae8d6508e219d416b82c70512400c18681d70ec235cc3da8d7b117235c215cc21f046a17d46b58d7501c6033c01d8401051e01cc89d86ef0de21bdc6b68749218e1ce43af8d6505ae0b1c15c8241061a187c0758675074a35bc22e8442a18f042c6b790c721b711c423a8d6b21a717d46bb50c7821635bc01d90c7226e35aa863c1071aba038c02d808d0bea35dc1718fd70fba35640eb8d02a17f087c16f827504ad23360378fc31199429e0b5817102d2356284dc5f10d4d420e7e790778bea35ac1f39067880235d2830cd71030e1ad44cf4f4788e63d1a237c06908dd3e263a28d6088df06dc24881f7237e11bc6b68557265a3e843188f8888df12440fb91bf08de41562828d70a07b187c160446f81c60174237808f018a1ccc0ba859f04113f8e7c88fdf8e863d7c7dac34302a93e46173834304b53d36009801502a21c5412b4f498f3a1e7c7af8fbf1e77054478dc01104ad32fe137810521be32fa3d7c7b10f5e3f84a5d4ef7818e0202778c063020603826c9c33d069e364c6ac4eef87f60ffc6b785a91ae13b7e0ea82db0fb93aee200829707c2419c03b4eb783aa023417080c50f160df4752c1b51ab53a7e31782c09d3702341708ffa9d230b6416f8d6520c2358a747c77905fa35da740d09b237139e603381bd00de357c01a8223007a00cc84d8d68998b061c6624e6f833204042d54d7b83a635ea734c34f1ac1398e7fb95229c770fe46ba4e1d832235c26e7c28f1a4300ec89d422f8446357c11791b4900f358c6af8d65058e3482117c22f045a24d408081050206201c6b24d2185122a5a403c22b1ac60b1c6b88d6f1aba167c49885b71aea0a2454a439b850a0e6a3bcc47d1a4235ca1cdce1d1ac205ec4038779016e02fc06182d705ba05546b18d771ebe1bd40de8cbb073635bc1fb95231b9e35b2403c0670f3a1e847af86f9249223040a981551ab6357400280b503be0784049806f1ace35cc65d82f9020241ac7aa8d750a6e35ba3bcce1d1ac205ec3bc8cbb01de0ffc0de86ef0e1e4b1a3bcc17b0ef211c41fb80f707c2003c7f18d5d0a3235d23bcc06702f635bc1cd80c108fe11dc23e81551aee35b46b9871705f6025c690878d0ebe) (ReplayFast.packedGroup 6 0x35dc085848920b1201e200828322551ffe081829d010235d4025804d0bd201346b4804b01d6357c6ac80451aba1d2414e82ed010e0cf40b9828d1336067c563840507e635bc6b585f5104617cc6bb8505126a05546b983490e2e359c3f5c78d1f891e5614e8fa51aea55540258d5f01d617a41468afb0d6a0d9c6b8819113351e3e1458d5e8e97041c83c473b807644da30dc0f10302446a30ac66f1ae916be6b4839d1b4514de14e8d4b1ac90ff61fc8df28737087412c839b0e850f0e1468d74861701840228d5d03a605cc23880f5061635841a083df07361e741e18fe11d36358c11582f30582497c6ba8d6d07f254821e1c045118235721cdc0451aba05cc0e990ee86170d0410e827305ca09543a1900d1ebe3fec005814e81f30a741cc40459aea03dc29b8d6701f235ac18583fd0536357c6ee8d6f008a0e6c6b480eb07e60f0c6b88f4f003a17b46fc8b6f0a330d046ac43c381ee0ff414d8d5f073635a407c8d6b008a0c2c6ba8ddd1ade14dc6b380870202018c86e83410c350e6e07b83fd053a359414d8d5f01f235ac29b8d6721221c246b8818d1ab20d041cd404581f235ac1858d7501ee0ff414d8d5f1bba35bc29b808700c6098c89a804521224dfc384404581ee0ff413180f91ad60c2c6ba829b1abe37746b7829d1aca021c0318d69073a01146ac81e72241011607b83fd0536357c6b4804501f235ac1ce8d7507e603ac031830b1bba35bc0438263226a35cc23e85371ace078c19e829d1aca0b6c080861b1ae20f842d787990f3a1e543c583c30702112c36284bb091235da1fecd7501f235ac18592b51ae20ff407b85371ace1464aac8d5906822a8228ccd7506164ad46b886b501f235ac28c8d6f1f4a185407585e915f5186e0ef90f907361c646b287a105da54a489a8d728c2b0cf407c8d6b1aea0c2c95a8d710a3235bc7d28d6901ee14dc6b3804b044640541268d590baa077c87c87170fde301207cc0f9061709bc6ba8101051a087e86f8d5e81f303dc6ba8087020203e40f3818d0e1235a410f8d65053a0bb482c92b51046122c6b8846511b625f210fc1011aea021c07b80f90c3635dc0c687090a6e359c338830b043e1852185cd751aee19c416d82ff1ad211b42488485091635cc6b786851ada119446d81e3080a023c4948a34843f03dc14d8d5f0a6e359c16d81e71aea021c080806301c254941318d63224e0b1c10f8d5b06161d2c15b461b85f636d230ac0f9031a4aea07cc0f70a6e359c6ba8d5901f235cc7378d710c360d0430a461b81ee39bc6b885371ace1dc438781df068243e207cc0f90bea03da30ac17b208103e607b85371ace35640ef8d751aee0ba4362848101f20a746b283410ce20e043c7864681f335dc24080f70a6e359c36282e90aca35640ef8d75256a35c407c8615090a35bc3378bd08c2b120407b85371ace1b141748d75010e040403190592a4a359433886470ffe1f4c8ea8d6f1f4a437c13ac0eb0bda201a07cd2b501ee14dc06d822f123a09b207bcd750202358439d826f0c3609d46b88199212239bc6b980f71ad643dc7a890651ac600d46af80eb044214247f98d590e7e1ce412082c71aca0d0c07c40f784ea35c47378d73212235a430d873b04de35846ba80870202018c1f9839d08fa0f843cf8ff71f7e1ec47f98d6305ee1fac6ac81e720f253e42478d6f1ada18546b280f70cea22723f5cd610e7609bc6ba82751ae242446b483f3073a39bc6b9847d07c21e7c7df879d1ebe0d0c12c8011104d09d630d873b04de35846ba80870202018c13a8d69081231846b784890fd635ac1ce89891ac6371c17b8d67226a41e46b98d5908fa0d144c349899ac235d43f58d6b04ea35a4204873b04de26247f94c618c3635846ba80870202018c28c8d6b092643dc6b182df04423354070907903d207946ac8d6718c2356a66ac61b0e7609bc6b08d7505fa0bc46b38d6501ee19d419f8e9d1ed2418a3f5c61b09261cec6ba808702021fac6ac818d20f2419417882a28fd735d413a8d69081204043f5906501d617a40bd89dc8fd7358430d90f71ac6124c39d826f1aea021c0b58df11aca42ac1788d5b03ca3bc213ac61b1ac235d4384818d1ab20d0c35a82751ade14642078d6b21ee358c6f88d6516ea0e54a4c42759aea1c2435a8d61031a35641a182751ad60ff45ba92e11f3109d630d8709031a356439d816b009a14741378d611aea021c87b8d631be23fcc7ef8d65039e09d4411461b8e7609bc6b08d75010e018c6bb861b009a1c240b5818d1ab20d0c7c887431ebe17e435086a302a6043c9604709809a1c2230dcd751ac235dc173873b04de35a485d90cd1ae21024673829f1aca1ad430d87eb1fa21e4c67e8257217e359c66f861f19a943366bb90bb1ad235d46b0873b04de06648668ce7080a35bc2d79292a19b066484f50bb9ad235d46b0873b04de19b433786711ade359414f8d5f01d6495c3a387a10fe230146b88e6f0b5e35cc7a184811ad60fcc8594c0588121ad430c473b9ac204046028d77010a42ec6b28d7505ce06640c68d711ab20a0435a834304b61d1c3f890cd1f4a1cec6b750cd9ad2102430c8f4b01d542ee6ba82e704fa19c495a8d71257606346ac86b50686096c3a387f12222186c6b784091f4a35a2673cd5f01d6554a602cd61020230146b292b51ae2)) (q (ReplayFast.packedGroup 6 0x3296443870f13410f0e443870f07861d6c37980b31976011417f89a10731301633684c0932707d40f88d59237644721e1c3c3132635ac2fa8d7502f235da4c9c993197602cc379805b110e1c3c0e789a11ace0b6c6ba8e6f1ae611f47fd800f1d75264e443870f01ae0f0c06d8045053635746ba8d5f02f235dc4c98d63045617d46b580611342359c160862f1ada023c23b8ede9343073c0f981ef1f223562443c0d7039e1bbc3968757016632ec022829d1aba359407982090b2e221a4c9c2d7058e421a443c3c301ae35d414e8d65008a357407981791aee036c13085f51ad6221c7c98b231ace358c0f781f70582497c6ad8d730c3e52346b6488781ba032c3368675218d1fae6b480eb180905e616e8cd4816735d406b83c302f2359414c8d5f00764ae403a8d5d0802079c6b58d590bea02cc6bb417981ae03bc08c8415080235c46b585f51aee14240598d5882c7079c0f28d591faa356a06bc17901ae32ec6d8815d02c5067636289a082c7032c04240d782f2079c6ae818101ae05e40f38d5d01da016c0fa8d7303e6359c1e181cf0196036c03786f70de61d7c0b1826d2aae088c6b18d5f21123a6c6b2848108e60c846bb867f1add058e0b3817881af05e406d80d701a200ec01e8d5f1ad2088c136834d02c63a020bcc3c31ab206746bb87eb110e05e23f5cd751b620cf40228d5d033a35dc6ac83c3039e1ffc6b280f305ba19c40b98155061e1d7c38b41799ab20f0c0e78cbb1a8e1fac0768ce71ae205e47af86f500ee10546ba419d9ab20f0c0ce8df11326288e0bb8cba9327356402281731ab90676065801f0102356465d8a23197635640fd817119ce06744c94a2382ee1fae6ae81e91ace07ac6b981e51ab60f0c06d8a2304da37c419e8d771faa1fac38b4a239aba07a46b381e51ab60f0c652822b1ac60db451191750399339e65d83c301da05c47a78d771be2088c6af803b00de1bbc3878ce7039e07bc7c8d1bb02a13d3e65d817101da0f0c0e78989110e3d3c001800500763f6c6af82dd05c63d466b291cd1ac53d3e0b883c3110e03b40e78f4f00de002c8f24f4f9a8e016c1e181cf01da221c84c8fb31ab60ba40f78d669b63032c06d8db08787036c6fc8f4f2a5a0f0a7a7c26f1bf23d3c6ac80cb02ba01f402583c38786357a7a7cf511e9e37e27a8c26f01b609b400f80cb010237e27a7c14b1aea1ffc74ec2931ac937e66ba8297197537c66ba85f51ad6032c6f88df9197610044ca4e6f83ea07dc0f58d59022635726fccd7500fa494c02585e901d6266a6f8c0db04da05746ac8d75067a073c0aa87191ebe1e8437a8df11976100403a800907c937c606d826d02ba1ffca9b49939976073c1118d5f00761e3c4c98d6703d207cc0f78d5d1ab246ec076806f1bbb3f0c0a849939976088c3c7822b1ac637746ae81e51326356a6eec22b1ac60b841bb8cbb04461e3c0468d5f0076016c0e780ed1f6637746b98d7503ea044c6ac4ddd88fa373e2fa8d6a9b8f079c0c28d5c9b6b1f4c3ce4da39ae247140c181e71ab9351e0c08d5d03ce31860bb8d58931311fc24087879ad60e0e2828d72816709bc05981e903de07dc6ae8d5b1ae62624045817119be32ea059c26f039e359c17480b3008a0a746ae8d751aca05cc33880f306820c3c3ad87571fc21e1c7ea83811ab61b1463040b39ace09bc65d83830116000c00580b31ab607946ae817100de28d6377870f22390e0e65d81771976359c1748ce71aba07940f58d5b1ae612041c1803b1abe0a6451a80ef1ac90e0e0f58d730d8a12040f291bb1ab60ba4137805d039e3ecc0778d650682447438b878d0706358c11594ca99cf044c6ba498983de07dc6ad8d730116262466fc481053a35d46b282dd0ce203cc85c9246931307dc6b9848103de356c65d80ed19ea25f64c48d74910f0cf406580db04da555c1118d631abe023417188cd110e25f465d48cd8682359a147c00f07d1044e65d82971ace0d0465d80ed039e044c6af803b1199044e0898d77197603b46b385f51ad6100414780771ae61bbc0f8870f20ae356a630c1f11ae52f4665d82951ace0b6c0768bd11abe00ec6a382c71ac608ac2fa82c11ad618bc89d8d6c822732ec07681131ab607c44c482971ace0d046b38d730d8a03b40e78fed0f1a0e02147c0ed039e032c06d840108fa1c1c89482e905b635bc6bb8d650cfe0a6419041139ace26240898d6b08fe28d2089c1fb0296069c0fc89310226359c4c48cbb146a11ec6b68c611abe00ec147834121313356338830e98c30eac0e780d7010e32ec5e8833d206635a402c8dbb288217cc8a54bd183f63eac1cc4a358226022c0e783411fb5262606e80cb01ae32ec05b82e305d20b746b18d671aca371c0f981ef1aba35648dd8171239a357c01d828f00de1bbc38788208e070b9c141846d0922121424586471ae635bc6b6841301e21c0c2b584a8930f100485483e6910f07a40fb8d5d110e35ca4bec2612369251e0408cba92530b8c15c8d76918302dc4608d651f56373c6af48c188020e8406183e10f421be41ef80b705ae04646b18177128e35623cac0871182359c4948d63018602dc16a810b20b2208c2418d6b1ada0e843ca8cbb126a555c7d5826f1a42357a49ac34f1ab205dc75d4795853a555c3ca87fe91830b6c17488c092530b5c17188c19aca) (q (ReplayFast.packedGroup 6 0x35942b281d70b6e11cc07885f51aea3584207891104e118be2fa8d608c37124c05982f11a463bc2299c2d901e6074c10e82570e863efc3e985051ae611cc923859d1afe023c6b18d6d0c5e3dbc2a2856e895303c46b08d6b043a49543a387b5008a357430a88b888df0bc4809446181da060c03842778e8e3f443d086ef07c2002403a4275853a17f2120c08d058e400a0b1c105090e035c0228d5d00c602cc6ba808701c2058c6b280f3048234ac17d82f71ace35846b181d501ee3fcc3a1900d0e661d6c1048b230b2e3012120cd651aea04146b58d770ce209047d290df1abe0a242d742419aea018c08280b3010e03841328d6b1aee07ce1298d6082c7018c2438105016635d404380e120b20bc42fe415585f20e6206bc491008a357403180b30a0a14446b88d5901ae35842fa8d771aea021c0f681551ade0414a99816282ab11d40aa41ed81660b5416e81ec82c735d40438063016604147d290df2a4a416413a415583a60174078859f0cde103c3d784a881af35d40aa80d71ade12440228d5d0166021c07b816305aa0b640f6cef11ac9058e2888d5903a604b46b380f11afe33d46b1846f1ab505560228d5d0a2235640e980c31aea03dc1a18f70825b0d148788cee81ef09dc13e8d5f1e96359206bc0451aba12442888d5903a6018c059810501ae35dc6958d751ace021c1a280e102aa0bdc07ac7171ac63efc92140d7808a35746ac81d3197e3f8a05dc4131ae902ce06b8d6f017611cc6b9812d1ad641540598d6101ae35bc05d84731ae607dc6b381f51ab20d140f58d5d03e246ec078859f02ea118205dc0d71ade03c407a8d5d0176359c0f98d5902e607dc6b9859d03de46ec05991711ac102ee06b8d6f01e202ec07a8d5d025a35ac0598d6100be073c17280c50e6603dc6ac81f51ae6167410485091b8e35c207bc0b31ac2035c6b780f102c502ee06b8d6f01e202cc6b0808b0176356c0f681ef1ab241f46b340f581ae35bc07880b31ac2073c07b81e703d232ec6ac93131acd03c607880f519a904b60598d61025a35640f98d6705ca035c6b781e71aba03d41208cbb07f611c41cdc27f0db909060598d6100be035c6b7812d1ab2079c6ae80f508e207b46ad808b039e07cc6b382e51ff63fdc065824103223f4c0268d6904b70fbc859424181ae35bc0968d5903ce35740fa8d730b3a35c42db824107ee057c4ed42419ae204b46e38d58825b035c6b7812d1aba03d423882411ace07bc6ad825b02e633d212dc0b31ac20b646b280d71ade04b46ae847101ea44a465d80b31ac23d2c6af827306860e6a120c0d71ade04b46ae847101ea02cc6b0816385ca41f2096c0d71ade11c40598d6101ee07940f48cbb1ab6359c078882e81af02cc6b08d750502058c0968d6501ae32ec0598d611e96357ca87821d1ace07cc6ac834304b1058e06b8cbb008a35740598d61039e1d0c7af81631ab205cc7da416383e6359c12081631ae109060598d6103e6359c0f68d5b01ae32ec06580db03223f4c7f4801f057e358a0b1c7430eee1d1c6ba80d7197602cc6b0816320ea05ac19f904082c7035c65d812d1aca3d2c3f887eb1ae904b606b8cbb1aea02cc6b0827d01ba032c09684c10b2e058c120825b19fa359a12dc16b0b2e01146ae80f3016635840f981ef1ab246ec8b8424182d601146ae80f3039e14cc3a14163819604b495780b31ac20b646ba827d01ae32ec06d90751fa64194075801f006a357c10e82570e7e1ce412082c71ac60b0430d8468825b19b40598d6101ae32ec6ba827d02c604b417f82a282c701146ae80f30166358416c81cf019641940b5830f0eb61d747f0900d0e6608240b18d730b3635c40c88f3b1ab1058e0fb89931acd04b60598d6105b235d413e80d71976073c0658fa5010a437c6b480eb02d6357c10e85ed158e10246b881911ab23f7c12b40d79aea02cc6b0828301ae03b46ae81e703d235646b383451a8e058c38b8fbf19dd035e12d80b31ac20a0c0e780d71ad61004aa882e51ace04b44d08fc300ed035e6a380d6825b07a40f98d5d02e2356206bc12d1ada023c0598d610506035c6b9825b039e221c81d806f1abe001c7dd925b05be3d42443c08f0166358437786f30e1e475c6b381f303de35648658d5a825b02cc6b0828301b604b46b4803d081a01cc3778fd11fe6358c30d8f6f09aa4bca30dc5cb0c5e17e2096c45d287e4d4490e85cb0259096e0598d610506037406580b90c3635dc06b8d7308fa11e46b58d6d0756096c2068d6908ba50fca8584bc84b7186c6bb80b901ae35cc23e8d6b04b61bbc23c8d6d075601dc0398da3006a00f46b4845d20ba50fa06bc0b31ac2073c0fa81f703d6356406b8d668c3702e406180b31ac2073c24089891ae607d40fb8cfb1acd096e7e8870f018602cc6b08ff304ae096c6b1821b0022186c6ac83451ace07a44108d5c8c37036c0fa8d7308f20f0e74f8d6c81af4b7c6ae40b38166035c6ae804503ce318465d41138802373a06bc0b301ae07ec0898cbb053a05cc6ac81f30731044e0c080b381ae073c443870f0786359414e8d7519763294737805b0166359c6b986f50de61ccc6d88d5d01da0824089861b0b2e35646b781ed1ab6022c6f8867f1aee25f42408ffa9be3037406584c09b63079c28c816287870f0c673c0f301de33566ae80451975) (ReplayFast.packedGroup 6 0x5941c7481381163f74aa8833d19a51ea67ee833d071d10ae013802301660e6c07080e30472359c13a8d6100be04746ad808b0242047c15c802f0d861b3c3538d7303ba10ac6b684790e0b151c06287d30ae510be013839b04ea35846da8d74885718ac690439b84ea35841cf82751ac210bc1cd8d63044211b408e8d5b01160ae42158d6b092235cc0ee8fba88571c146b782751ac210bc1cd8d6308da017c08e8d5b01160ae42158d77092a123c6b98d6d03ba38ec7318ffa88570884236811d1ab60ae400e92550e8e35fc3d081dd085635cc1d0848d1ad91c16217839b1ac611b413a8d61023a356c15c84871ae607746bf442f84ea0adc217462d872a3572217c0f11ade12142fe439f9a9a359413f8cc319750e6e23682751ac204746ad82b9073e07740e88d731aba124424380451ad635bc65d8de307350e7e23682751ac2017c08e8d5b01160ae4385870d0faa1ea43168d77073e122c2418d6b1ade10bc30f911f1ae910be01682c0885711b406783e110260fdc65d8e1d1fa50e7e08e8d5b01160ae423682751ac2017c38687a90c5a00b41608d6d1aee11b404582b900be1c343d48ffb1fee1c2c3ea861f22f20e7c2a38d730922121c6b58d6f074219141f0849b08550e7e236802f003a10bc216839f08960f5c6b4462d88da00b42498495091e35ac6b98d6d0a8e0e846e3423984ea358402f811d1ab6022c15c810f005a076c11c82b719d61c74316846d09261254247870d1ad635cc6b687a90a8e492c1d0836d0e0a10ba316cceb0e3a08e415b811d1ab609d46b08121023e009c016910d1ad635d46da8e690c5a358a734c1db0572043c017822106da35fc7f981b108ee1cfc2a28d6d1ffa112430f82ba9b6b02cc13e82831aca3bc465d462d8c5a0b02690c55d089132fe65f86a699d708e415b811d1ab6076c13a8d6100be022c090811f057203146758d731a4211c46ccc5111ad5348608f8121047204746ad81db01160ae413a8d6100be0adc0628027004602cc23680e119d635cc3a1802d1ade41b40828d65197609ec8868d6b08ee35b47f98e9f1ac533ae23e910d1ad50ade01180270166038c07880e1091235ba11cc11d1ab6008c01380b31aee08e407180f101c235bc2428487090635ac6b98d6d0a8e0ada382c61f0582358a15bd1df1b6a20c211ccd77023a356c0ed837704ea358402f808b0242047c15c810f005e007401686a70b96170c1608d6304420db438282b7057618846b6874d018a35fc38e826f0362092c2a28d5f1eae08e46b986d90d8a2fba3a6c11f023a120423f8d731ee635aa382c08b0572043c3a68ffd0e3a1c140d8847f08f615146b58f6f1ad90df6385878d06f91e6623f826f0a6e32ec1fd904284eb0594090811f04ea18c66b582e38be61a9a13ac121023e00b484d8d7704da04746ad82b907be0b8c13a8cbb0f3218c40ee8d73091a121c6b68d6f1a4233aa3ccc47f005a03c46b78483090e35b46b98d750742151c20083e11b321e646b187a51b8f40f42174631a13609d465d8d7708fe09bc045863084eb35dc23f806107be09bc045804504ea35746b28d7503a203cc3858cef8ebe05e2171c121023e00b484d8d7704da008c01380b301c20b8c65d8537020a35ba171c027004602cc07080e30242047c016909b1aee11fc136826f023a356c04582b905c618c6833904285c7009c01180b301c207740e88d731aba470c8e78cea857333bc1718d770572356408f812121350ae601382d5004602cc15c82e31aee00b46778dc70cbe03846ba864b04da18c46b580bf021e39a47378cbb02ee0542737c045053a041403d8d5d1aca35bc0b9867507f22782734c02705aa008c05982b905c635dc32f80e11aea18c46b580c3016e1c647af87a10dea37c41fc83e69be335bc8e1810b020a35746b28cbb02e2100408c4dc785c635dc67783310be2452a6d1d06700ed0b8e15c863d05c644b2690cd6b04da3eac13782751abe32ec6908d7485c70b8c6b1863124be0ae2318ccef0bea35dc01382d5004602cc6d18d6d09160384677802d05ba3594318831904d918c66d18d6d05720b8c6b18631292136c60118027020a41ba6d1c41d057233bc2fa912c857333bc15c8d7705c6351e7be8d6285730ae4333848f1ada12546b984931ad633bc16a810f005a02cc1608d6305c2359c1c7905f067a34ae7b08d58857333bc06180b705aa00bc00e8023004e00b405980e10582358c16b82e11aca359c7788107197635742f885f5057235d46b58d5f1f560cf4a55834f126a060414b81251ab2002484c8d5a99df35841728d6705be0af46b14cd585ce35dc05984891d2118b631686a6997f123c31591da8e070b9c14182570e8e1ed43c88702994b173c31e850f103a17e24edc32f275a4ed24d0c05d00be39a46ac499388ea11fc23d8d6f1ad635b404b8822822735740718d6502e2074c19e80b30522264c0a78f5f0dea01dc0898d749327043c0da91ba92fb09bc0598d75010e268418c90588027077c379805d01e23a6c6b186ef1f9e052c00580130fba0b9416d8d611aca25f44c98cba9343124c39d8d6a932717d44098d6a92fb0a743ff9556910f03c43f5c0bb00e11d760ef805d01e2000c0048005029e1c647f087a1102635ac2fa8d7708ea0ba47fd473984f6545a138c0451aba35c42cf84970c36)))) (q (q (ReplayFast.packedGroup 6 0x8e417c864900ba01c46b587151ade11c40628f5f1b2618b238ac1a700e2047401180270166042c23781508c9301c408e82b702a108e611c8d748c63076415c808b021e40221bec11d1ab2022c0ec82b900ba0df211ccd67034e01c46b5811d1ab2008c01380b302a20bec15b823908da11c40708d6f238637c408581051aba1bbc6b28cbb0e1e415c0b8833d17a108e608e8071034e054417d82b71ab20764045805d0572043c0628f5f03b6055a0a8c50d0bee1a84093407180e205440ed8d6682a304746ac805d02a219246b086151ab6076415c808b1aea17d46bb823904ca01c419e8023004e02cc4fa838f0d861b4432384910f220384071870c8c2b048c09282e2848304741a18d58847301c408e8d59048208e228ccce704f635fa120c24119760544038833d023a356402e802d0bea407caab826d1aee35d46b28d6305f219c467382951ace077c8f1875f16450906038811d1ab2233408e8d59008a35740e9815100e20cf402e82b90166146413786311b6235bc07886491ac217d414d829d1aee05cc6af8d650c2a035c1208caf1ac6022ca958d5a8c9304746ac834300e118c606682ef04ca0bd46b28d611ac6339c825451980e20cf408e8d59003a00b404080cd04da08e20a8c071023a356428c88cd02a232ec2368023004e02cc31880e1237e0bf43214631820a035c6b784731ae514660a88cbb008a357408e81731ab1054608e8d590a3205dc0a8451988da01c419e8027005a02cc28c80cd1aea0a541418d6520b2358228cc26f04da35841cdc2831ae9054628c80b9018204746ac82b9021e01dc0a88f5f24ba35842fa8d771aea26241cd4519821e030408e8ddd1ab110ae6b391bf1ac5097608e8d590046009c05990eb0216359c82c83451ac108e61a18d6080e301c42488d73023a356423681e1090a35bc078810f0572122c6b6808f1fb605ac067801d1fa6288a038c11d1ab20ae400e80b300e235bc11c8cbb008a36c40828d5d01023f4c0e9826f04ca05ac7b88d60847308e46b284d9023a3564087825d0a0a35cc0f081571ebe05dc673811d1ab20ae441f8d6105c617d40918d771ab6120467a425d8472359467384d9023a35c428a91c508563d7c37a8d75082a046211cc0711ade008c01380b30472042c2378fd90c8501c608e8d59057203c43248d730a0a35c43828cbb0c6210ac8e284111aca1c5c7af85191f7e1bd46b08071000e0972382c04501ae05d46ae46318c9235cc2828d71023a10ac7af91c508221bd4318464981e2136408e8d590572043c0f084732012022c0068d5b1ac2048c171463199ce04646ba4519816608e4176899321a510be2178072897f09ec39c842f800e0952215c11d1ab2043c28291c502a50dfe14184bf1fb908e608e8d59021e08e417682ef05d635846b38d63247e09d638a9242847304746ac82b9021e008c01380b301c2208c77880e3020e35bc65d8d5d02e2074c0a78fdb1ebe000c37a87ea83b7047428c41218e3e1e34885411d8572043c017811d023e04846ad808b0472076c13a8d7705e20bf417b82fb1aca359c6b18d6119ce0db402f837f1ad614446b98cbf1ada492c23c8fcc86ff08e413a8d7705e2359417d8d6104f20bf46b382f71ac643b411c82751aee0bec6b0805f023a356c17e8d6705ee358c1b6822105e2359467381db01be022c15c810f005e1cfc8068ffd0e363fec15d81b108ee187c1bf4275847209d46b282ef05d60bb46b38d631ac210ac39f833f248510ae08e8d5b047209d46b282ef1ace0bac6b1836d05da358411081db01be0ae4087802f1ffa1c6c15d81b10c3e18841bfc545089235b213ac121023e09d46b08631021e04746ad823904ea358417c8d6705e6358c1b681db19ce022c15c842b1976016c23f80c50e3a06c42a2878b05220bfc1bf8caf0d861b146b783991e7e35ca215c23904ea358417c804527e109d611c80cd003a09d4137827b128d09d60ed8239023a356c04582b904ea35cc2408ce71afe358c17a929d1acd0e6e20a8d7084eb09d423f8d9884eb017c67381db047204746ad808b05721c2c7df82751ace076c08e8d5b01164a7213ac2f51ac6088492a41db8472037c066811d1ab60ae40118027016a07740e881db1ae635746b38f55008a44c417c8d77197635946b0827b0a2235ac6688980847304746ad86491ad608e40ee8d028473009c01180b3073603843828d5d238610ac6bb874b1aca11d421780e30472359c13a8d61023a356c0458d008e0b10ac6bb874d023a356c0e8842b1aee10bc013802301660e6c07080e304ea358402f808b057200b438587d50e0a35fc6e34705823a356c0e886c304ea358408e8d5b01160ae4013802301660e6c07080e3085e08e43d48d668c931c146b6842b1aee10bc013802301660e6c07080e30472359c13a8d6100be04746ad808b02420ae4017847f19d635740e8870b10263f743ea8d21067a187c32486c3071d1c162158d77085e009c01180b30736038407182751ac2017c08e8d5b01160ae4016847b19861b0c3828d6b19d635740e8870b1afe1f546e3cd63207a1922675c0e3008a470c669cde3130232ea382ccc30d8610ac6bb847b004e008c059839b01c2038c13a8d6100be04746ad808b023e0ae47b98d7303ba1c12661c0b30472330c6b3442b816608e46b3842b1987) (q (ReplayFast.packedGroup 6 0xbec6b28d7719ce0a540bc4113821611ba087ccbb0172030406181131a4602cc08782f120d9044e0338f88821f357465d8d6501ea11b405980e1021e358408e8113197603d40b88bd11ae904766ae8cbb021e358407a86cf023a04849548d6d08ee373a090c0b30d9e03d40b880b900e246ec410838f1ebe0d2437a82911cf104760a5846d016616a4a3385f51ad611dc6b68da90a2d043e05c80c101861d1207ac2fb05fa35849458d6680e300bc0388d6b0242356c091812501ea11b423f847d08ee35dc6b98d6d0aae112431586a681eb04846ad811d1ab20ae40878023004e02cc0a88d7301ea055c6bb82b7092a03840a68d6f238641ec0828d5d1aca32ec0b892a6829b03d40a88d7302ae35dc15b81b1023a356415c810f029a35740e98238829b076c07a81571aee0adc0a88d730362054c6b080711ad604746ac805d0572008c01380451c5a378c65d8d650dc609043cf87a11f7e1be425f814d00ed09060388d6b1bc6055c6bb81511ae6076c0228cbb023a356415c805d01ea06c415b86e32a4633e46b641db82ae35dc0a98d6102a235cc011802704de076c6ae80451c5a32ec13d8d6483b703d40ab8d77056e05446b981b100e235ac08e8d590572043c00e81d32252076c3cd415782a235cc07a81b10242356c0388d6b023a356415c810f003a008c01380b302ae359483d8d6f048209bc12e8d5d03a644a465d8ef10206123403e8d6d02d6023c3cd425d81ea05446b981571aca04746ac81531ac206c415c907d1be9090607a81511ae6008c0908d5b02ae359483d8d6f00e235ac0a98d61036204746ac82b9024e074c6ae804519a5055e0388d6b02a635840a88d7301ea06c408e8d590572008c0138d4d024e074c6ae8045226a32ec6a08d6e81eb054c6b080711ad604746ac82b9048203d41478d7720fa359c17782f51aca358c6a68d4b1fe635bc3a387a123be25946b68f391ad103d606f81531ac205446b9811d1ab2043c05a80f119ce35bc6b2825d05d603d40ab428f82a6358408e8d590572043c17e82f71ace358c0ef834520d109060a98d6102a235cc0908d5b023a356415c810f0aae35b40478241051e35dc17e8d6703be4142147c2410242356c0a88d730aae35b42a281531ac201c46b5811d1ab20ae483e91e11ace188417a8d628483037c0a88d73023a356408780b501e2339c6b78d6504ba0bc417581571aee358c38887a50481076e0b580831975054e0a982f31ac6023415c82ed1aca339c08e8d5905f2359c0ef810f03b608e46ae42418242356c0388d6b0a8a155c41a8d6c83b7011465d815305da3594673811d1ab20be46b381df05e6358c04680cd02a235cc15c810f0f3605ac2d591c482a704846ad81250246054c84d8d7682a7076c0a88d73036201c46b5811d1ab2043c016824119760fec1f3879d0f423d7c37c828f04da0cf40bb8152851f01c46b583fb023a3564137827582ee01da120c0711ad60474016853704da35d43ff8cf71ac9076e0a88d73036204746ac8023004e02cc6b79135090e357407081d3020a32ec0b881511ae604846ad80711ad604746ac82b9021e1e6c383808f07ea35b46b485571e7106c601180270166038c07880e1090e35ba0a8c0711ad604746ac802d036235840ed82f902a20cf4136826f0482339c6b28fab053a357c6ba8cbb007605dc4c342418242356c2b281db02a20cf401681b11ac20be40928123213654ac6b1808d1aee09b408e8d5903c201c46b5805d0572043c011879b0e1a1e643d08d6f105a35b40b98fe51ab905460d88d6103b60be408e8d5903c201c46b582b9021e209c38c87a102a209020edc1b11ac2359c0ed827519ce3594176815084eb359c0388d6b021e04746ac81db104e1c643d081e1057209061479008836309040d88d6504ea04746ac81e10572043c0a8800d201109d608e8d59021e0bac1778d631ace0d1413a8826856f00b4046808f0786358a11cc1730f3506c6673811d1ab207840388d6b05723534093d1492a9e0fa2090c121047235dc0938d61023a35640ec82b9004e02cc17882b703623bc43a28cba836308e46bb811d1ab2076404580711ad6017415c846d091e12243868d6d1ade1e841d08e3b07c1048608e8d59024e35841a18d650242049c6b080711ad604746ac8023004e02cc0d88d6706fa11b4238877901c2470c65d881b1ab90df66b28ce7023a18c46ac41b18242339c0938d61023a356441780711ad604746ac8023004e02cc236847101c235bc08291c319764a2c6ae412199ce08e46bb81271ac204746ac81d900e235ac087802f0166037c17e82f71ace358c1a2836d02420df40d8847d08ee11c42a28d731ada35bc2248665202213648074239824e35840388cfe82a301c46b5811d1ab2043c01180270166038c07880e11ade121c2418d731ec235b2093c1a7023a00b411c82f902a209b419884d9024d05460d3811d00e2054438a8d6f034e08e417c8649023a35640ec80711ad6043c011802701661224a7c8d7501c235746f881050dde32ec38790488e2b09bc38a8d65034e08e417c8649023a35640ec808b00e235ac02e82b908e21c2c3af8d750cea0c3a38ac1a704720be4324811d1ab2076404580711ad60ae401687151ade1c5c80f8fab0f320a746af8d7712fa32ea38bc08b023a35640ec82b9034e) (ReplayFast.packedGroup 6 0x358c6b3808d0442075492d847708fa35b46b9929b1fd2356a04ec1911ad600346b7826f1aea01146ae867105ba07cc2d7907502d6058c6b981d702ea02742ac41f3853607ca0c8c00d1ade35ac673826f1aea165c0c8816b20ea35a41f9839d04a635dc0bc8797236d094e6ba8597020a339c04380630166122407082d505f60bdc6b08d631fe640343ad8c05061d06466b581911ab200346b7810504de35d40438063016609c4129808d011e358c6b6848301c2549417b85fc84e311f40b18d7284a701146ae82531ace0b6c030810519ce35d476f875702ea05e433693d91aed094e030810519ce35d404380451aba018c0598d51205635dc33882dd08fe05d43ac87570f4a1e4c3ee864703ae07443618d731ab63cf424392a90a8a46fc6b688351ac5064617f8045073201146ae81d3001a35bc0828ce704de018c0598d510322358466a834304a63a3c7ee41918166018c0828d5104de35d404380451aba0be483580e11ae6122466f8d76801b09bc0228d5d001a35840c88d5903a605cc14782711ad50a3e6ba867519ce01146ae830b04121cd43af8b231f260a3c6b1430b808a35742ce80d71ae509c60068d61008a35740c88d5902e6074c14d8d5f19ce35d4043806319ee0c2c6bb8d6704e216746b98f55063a39ba138c3f908e2082439b8df2832301146ae800d1ac235d433a826f00e202cc15c819102d21d241a78d6705b63e4c21787611ad61ed423883fc83230ae40228d5d001a358414d8d5f1aea19d4673826f02d606446b8840f0d6a09c46b588b90f621ecc3f6875f0c3a08f418842719aea35c42078497008a357406b8d730b6e11cc0eb82711222243c6578d76801b35d433a826f008a357416c800d1ab20ae405e8d6b02ea1d843da85091ae2103c7d48d0282eb339c18740bd85b211c41fc8df30f623fdc80690d8801b0b64673826f1aea01146ae81d3001a35ac23883f92aa100362cf80451aba074c16c805f1aea19d4673826f001a02f46b8903f08e60e0a05ec00d008a35740e982d900be35d433a8ce7081e3d1c3828d72801b01146ae81d305b2017c6738d75017a00346b8840f02ea1ebc6f9400d811e35b41d5808b1ab602346b180bd008a35740e982d919ce35d4043806300e214142809509001a41f46af833d1ace14cca95459f808a35740e98d750b3a167c6b98d710b5602f428292951ad516ae0228d5d0b3a35cc0e982d900be35d433a8ce704de05cc06b830f1ad642843ab455999ce082229bc0451aba075c6b98d7b094b058c0c2c1851ae111be24782f11de110be6ae80f1092e14242888d711ae616dc0c2847310c2217c7e442b9808a35742ce859f0571096e238825a875b01146ae8471092a35cc71d859d047108fe6b58d6105b20184078846d1a9635dc24784951ada35cc04783a11c760eb403880b303ae07846ae8d59008a32eca91879f0f423efc37c8077085e05ac11f446183ae35721d6cd111ff50df60f081e30de103b60c0874901da0cf402d807101660df46b28eb7075a35bc1e1903508e211cc3c38d7087870a5c6ba43ad821602cc2368d2320b10df617f88ba85831bbc3878fd502950ae66b882b78a0e35ca147c22b1efe359a13bc7490411097601d80e308c201cc6ae8287020e3592120c27b05b2339c03880b30de6403403b84bf02d6471411fc33d02d108e66f98d74836335640ef8cfa831f17142f5416d82da32ea0a9d02f1acd02e6032806b19ce35940788d6f017202dc0598087025a208c0ab8d6b0f3e10047df87ef02a635c414b86b5130e186401a80070076175412b8d5f1ac2088c14c824c82a703b46ae818f02a506766308d59010e339c6b280f11ade02cc035812d104635ac20080b9016a02dc0ce8d7320da121c0338d611b6a3d347a483e0833b31846ac808719ce35940788d6f016601ac09688231ad6100405c83e708021e743d08f5f0df24a8c0028d9a82a7021c6738d6501e235bc059806b025a208c6b580ed1aba02e407183951ace0a5c0d88d6100ce054c237906d1aee35cc36b819c83630a5c200827719f904b665d8ce71aca0bc417682eb1aee35846b182831fe61d1c3d0812d1ad610048e9412d9976339c6b282ed1ac20a0c1788d7705d6358c7f98fd10dde1d1c3f887430fa60bbc6b380ed1aba04b40ed816b031e35c40d886b5082a186403a85d5047e00d46af8ca50499076e03880b302d2144419e8d730d8a20c47f88545024904b66ac8ce71aca0bb46b0828305de359c05a8177025906c665d81531ac2339c6b2826f00ca33f43a387a10626055e05980e301e235bc0438ce71aca11bc6bb882301c235ac2418121074235b20a9c08719ce35940788d6f016e038c059806705da0a7482c846f20da208c65d84831aee35cc6b58d6d0d8a0e84090879f0faa552c30f86211ac608ac160415185da09b41a78d5902ee05446b580b3073a054c6bb89931db203b4316415380ce02cc6ba8153010e044c6b7415381e211c449a415185da09b41a78d5906920cf40338071016617d41d682e31aee35d43ff8993010e27d465d8823006605dc14b8d6f006a03c4209888721321bdc37c8d5b0fde1ed48888617094a35c42ea844b02a235a446d848b0ab211020a8c4ed07a505368968f7c8297458c6ad41259f42356a090c401236d047605980670dee1d7c04380e120b2))) (q (ReplayFast.packedGroup 6 0x44ec6b684830e7635ba02fc2e7010e003465d80b301be11b402f80611ad6208c6b7866f0e0608846b191cd043a357a030c4010db9017e0068cbb00e202cc0ce815701721e7c0b58fbf21ae05a2022c08701660bc407080b3010e044c6b7800d1976123c6b684931ad60f8c3d086f90f3e3efc7fb808f092a35cc236841301e201146b0805f078601ca02fc00d197601c4002803d007635a46af8fab04463a0419e834d1a5501160068cbb00e202cc14191d7100e01dc6b3833d214e18b2006c045001a01f46b2400d81ae35ac0068d7500be02d46b7405f808a035c6b5805f1aee35d40438063016611c41fc867501d60bec070848f075a35b43d883a11a2101166ba81031aca0a4c6ba81031aca04146b780d71ad60fe423880451ab20ae403040459aea040c6b281051ade035c6b583f908e20114030cdf319e21ec2022c05f1aee02f46b085f1020a35bc0818d6501c6035c6b5800d1aea01146ae85970b3a35cc03082d705b6358c6b3955725a60d24a68406183a60fe4238806101ee3f3c3ee800f07c103de33a9006817b035c6b58d75020a35bc1fc84710206359407180cf019a021c0228d5d1b6a0b6405e82b924e65542075cd6101ae017c6bb8d75010e018c059827d01d60384244823f1add03ae6ba827d00be35dc0228d5d05ee0bf46b18d671fe63da47c9407d81ae35ac02f8d77001a35d404380451aba018c059811305e211bc6b780e11ada03c423883f9092a0e846b983e103ae16743ce8ff70e661ec410484a302d6471c026807c81af35d402f8d770c36359406b81051ade19d4673808700c601c42fa8d6105b209f4075875b0ec240343da8257043608746af804b00660e8c1d58d691ada101444e40eb80be35dc30d8d651aea17d46b0827d05b2035c0828d6f0cea05d206bc05f1aee186c6b28493001a35d404380451aba018c05980e105aa0bec17b82fd1ac2358c6b3827d0442095c806875b2112087a05bc2c70619027616e8ffa80bf02746b78d7500be35ac00680b59f4a35a41f9800d1f4a04146ba90df1abe03ac14685e9158d027602f8d6b1aea33dc6b281030cde00347a5888f1abe0a342d7405f801a35d402f80cf090a122c6b78d6d013a35947a5888f1ad211948e385e901d61014600409d80be122c6b6808f008a35742488d7303ae12146b7859d1aea19bc078846d019e18f400682ff05ba1a1404e88a5094e223c8e3409d819e00346ba8289043d017e6ba805f1d3a017c6ba80870166040c82c80f71ac1017e6ba80870166017c6b0809d1aca040c82c409d801a017c6b0822f008a357404e8d73016a359c0ea80d71ade11d405b40d7801a0414042816b02c502de6ba867105fe18f40068d6f0d0a229c4528cae816b35d433882ff0c7a003404380451aba0be4835826d1ade1a143a489a108ea02d204ecd750ce20bfc04381ed0c7a00340228d5d00c602cc24081d7013a359c17c80e104da04144d08d6f0d0a02d64538cae813b12043628f930c8e1e4c3ab405f9aea021c0f680451aba02746b981d7016a359c05b8d6519ce19c402f8f92816f02746b980b51ace1b140228d5d03ae12046ba808703da018c05981031fb2358c7f98d7f0e861d1c07887d30f2235bc323866d209e130205ac4811aea021c0228d5d016634346b282ef1de102766ba808703da01146ae80b3013a03040ea81d11ace356c4fa8d0e813b35d404381ed013a3594673867102ea017e02f8d75010e018c038875b0eae40348a2825724ae35b410d8d5f0756012c019409d9aea021c03180b302063f647788d6305de359c19f8ff30e7e1e94081800d00e202cc3a08d5b1f4215142ab8d6d08f636347b3400d9aea021c0228d5d00c602cc137800d1aca0a7c081829d1abe358404e80b7016a03c46b781131aee495c3a1878b01ae121441182ef062a13046b3833f07021b146b981630b52061206bc00d1aca02cc6ba808701ae0c4c77840d79ad609bc0068d65053e357c14e8d61016635d40438063013a03c46b781131aee495c3a387a10906477c6b6409d801a359414f8d5f053a358410e826f1aea021c0228d5d00c602cc04e8ef108da035c05f8cd505ce0b9416f8d6f1aee359c6b1861b08de12546b58d6d1ae60fe41d0859d07c21e743cf87d31f7e096419e85710ade1b0c2a3901b1ab5035e6ba8087016600346b2809d1de211b414e8d6104de01146ae806301ae35dc089861b092a35bc6b58d7307f2075caa840d79aea021c059800d1aca0274778846d053a358402f829f1abe09bc0228d5d24ae403406b8ffb03ae35cc2438d7b092235bc2548d7081af18f40478d6d091617f204ec00d1aca0a746b0826f008a357416a82f105de0bac6bb8d671ac607546bf8475090226246b784a51ae500361378d75010e018c0598ce7001a35bc082809d090a038416a81911aee07cc14d90651ac205ac02f853701ae05e46b9875b0ebe120480691470e1507ce6ba81911aee021c031800d1ade0414059809d090a038417f826f008a357c0f981551ac107ce6ba867105aa339c0228d5d043a095c7b5900d058e1d6c6b18f9305ea359a0c8cd75010e018c0068d6f020a02cc04e848501c20bf46b382fb1ac20bdc6b1826f00e23fa4752409d801a35bc0828ce704de35d404380451aba018c03880b31ad602746bb848901c20bec17b82fd1ac2) (q (ReplayFast.packedGroup 6 0x1f2030c05f1ad6003465d8d65016601c4022816905220d3c6b382db1aea02cc0388169001a32ec133800f056e418202fc0b300e201140b4834d0a1e0b8a022cd65000e038c06680c9018e003465d807102c201846b585090a1e14446b8881d249a35cc2fa826f07d635dc0198d75090200d4338805f008901860b0816b1aca001c07180cd001a32ec03086ef037a357c111826d04de368a030cfcf02c235940068cbb00c235cc23e800f05ba41dc6bb400f88fa3f3c00380e3001a32ec02d83e707d20fec00791c308c21f72030c007001a01c488b8e11238501168e181a4800f035c0308d6b000e12446b981e1017a3562003c0071ade01846b58069001a32ec02280b71ac209ec67380b301e2359c8df8d631fe63f4437780a70a1235c40c390bc814f003465d8045016e358413d80071ade02cc0308d6b00d203c46b391bf1ac63fcc7e886ef017235a406b8d5903b207846ad8d730126142c28280e1014e1b9a05ec0071ade02f40308d6b016e3584022800d197614242888d711ae610442cc82410f6208e2078c0d700c203c46b540d781ae358c04a80071ade01846b58069008a02cc07a91bf01c2359c17b8be081eb003465d805b008a339c05b8d6105b201846b5848b1ada09ec2488d7323b21d5c0038d6f092646cc6bb40d7817a011405b8d6105b2003428c8cba817300f420387c4800f02f40308d6b00d2011405b8d6105b2003465d827b19ce02cc24280071aea021c07082f71ac635fc00380611ad601a424280b31aea021c07082fd01e9001e06b8d6d1aee01846b58485016601a400380f5237e358c31080b71ac2088405e804505b2003465d827b00e23fcc39f87471ffa1e943c882bb0c8a19b425e844b085a15140d58124800f035c6b6808f00c235ac24280bd00d2011405b8d6105b2003465d827b19ce02cc6bf842b017a011405b8d6105b2003465d827b19ce016c03880b31f763f74003833d068a3ecc05c8d5881eb359c078c1df03c6342206bc0b700c235ac0228d7701ae359c05e8d6105b2003465d827b19ce41f46ac85090a2235c46b981e31aea105444d40eb801a061c65d40d780c235ac24280bd00d2003465d8045016e358413d8ce7016646fc6b180d71fe6412c6b48fd1007a1bbc39c840b1ae214242828d5903c235ca05ec0b300c235ac03480f108da011405b8d6105b2339c0068cbb04f602f407581b11ace46fc32140f181e235cc02280b71ac20b64673800d197609ec05e80eb0362359c0308d6b00d23492078c045016e358416c8ce7001a32ec13d80bd01d606c46b380611ad601a40598473090211e46b78d771ada0bf47f340eb817a356423680611ad601a4022800d197602cc4c48d7701d635cc23984791ade35b47f380f50cae42146ae40eb80c214146b540bd80c235ac034800d1976011405b8d6104f601c405980bd02d20cf428785090a2235c46b98473090211e46b78d771ada35d469183ab1fce105417b8d6320c63f443778739225e00d46b49441258102f60308d6b00d2003465d8045016e358413d8ce7016605ac28485111ae235cc239848108f235bc6bb8d6d1aea348c7f38415023240ac17b86ef1ace440c6b1406180c2030405e4061801a32ec0228ce7016e358416c827b00c235d205ec0eb00ca03c423b847d1ada02f46b940f1808a02dc6b082d9001a32ec13d8ce7024d02f605e8d6f090e003465d80b31fce03c41fa8eef1a2a12ea078c045016e358416c800d197609ec67389811aee0bdc6b18ff30e8e3f443d086ef07ca002439c40eb808a02dc6b0800d02d902f605b8d61001a32ec022827b05b211c467383fb0db902de05e82fb1aee011405b8d6f0ce60bfc0068cbb1aea1a1414a841304ca2b2a05bc0bd05e6358c17d8d77008a339c0068cbb1aea0a5433880eb1abe401405b861f0c421d6c6b686f31a5e44bc6b440eb808a02f417d8d771aea19c40068cbb052a0bcc6b1806700e2088c07582652a5e35a420680f11a2e2b2a078c00d1976339c6978d69225e1bdc3af8dbe81d7088c022800d19760a5405e82f31ac60bec6bb80df01a6019c0388d6d0c4204748978d6900b200cc1d183a91ad618ec20082651591035e05a8d171a5d02f6022800d197602f46b5829101ad02f605e8d6f00ce02cc2428d2301c1035e0068cbb20ce02f46b780671aea0114673800d197602cc04380e1091235dc6778ce8817b019c0598d75010e03846ba80bd07da35aa05ec00d1976011467b8d77091e197c6b683e30f3e1d7c6a78d46816f0b5c05b40459aca01146ba40b588ba12f203ec3fb0f8901ce8538d5c80bf10442cc90ff0f890116022806900ce01949708355008a01a4033800d197635ac2008d6100ca4b746ac4045801a32ec14b80451aee021c0068cbb016601cc6b085fd05ce017c7ec80e11ac604b4177808d1fe6359c3a1900d1fa21f4c377807d00ee05ac0ed8d59238a077c1a2898906fd01f60068cbb082a35c4282898923ae35ca039c0451aee021c0068cbb00e202cc82c846d07da35ac286840100fa35bc24184870f2a35b46b983a102421e8437c80b51f56357c01d807300ea067405cc16b02d102d60068cbb074204843ce878b011e100419e837d208606741a7815280fb003465d8401010e01c407880731abe088c7408d6904b600f43d086f90f8901ce0068cbb0076) (ReplayFast.packedGroup 6 0x2c6b189291abe3eac1118299069200f2005c0131ace00446b0800b001235640068cbb000a35740b8800701c601c411591631ab6426401a803b1abe0a641234013800e042c6b780111ac2002c0048d59001a32ec0028d5d02e2000c06180bf01c60ba43ae8d7700de1bbc00992708023000c03882e51ace052c0048d590006001c0648cd51ade002c0068cbb000a35740b880e321963d7c37a80bb00ed002e0068df8800b000c003800d1976041c6b282d905b635846b3800500220a1c0058d5e800b000c00381071aca0b746bb82d91ac2030c0068cbb000a001c8e1800d1976041c6b2800f1ad60fec0048d5901c609d2007c00305ba35dc16c862e800b420c37740038012356400380e3001a32ec00180c1001e001402f91c2801f01846b2800d197609ec0078d60800b00346ae80091ab232ec0228d61000a1bbc3878fd11e362082002cd5d008a35840048d59001a32ec0b88061000e3594071806f000a20fc7af8820808b00246ac800d197605c40308d65000601146b5800701c617d46ba8d771312016c6b8875b082a4292007c00f0005018600180c10012356400380e3001a32ec0858d6f00bf436c7c4405b800e038c0bc404580123564003800d08e211fc23e8d6f238635dc0878d72801f003465d800f1aca0a546ba400f800e0334059810b132635bc6bb84711b9d002e003822304de0324063800d197601c41a48e81052235a40a88d648007001c06480c7001a32ec038800b00063584007826f00220d24148828b1aca357c111803d802a05446b4401184de003465d8fad0f1d003e0048d59001a32ec0bb800f001235640ec8d5b001601c48b1400f8016000c6b08011001e359400380e3001a32ec02d8fb3006a00f401d80a71ad10046038808b0295000e0068cbb001235640bb800b0006017c3774003873e001c071800d197601bc02280030021017e38780091ab201c4865814a808b001c0048d5903a635748e181e11ae6038c0068cbb00ee378c20890551ad500460088d65001235640069289197500460048d59000e038c0068cbb020e35740e98744801f00246ac8007020e35740e980e3001a32ec02d9286801700246ac800701c6003465d8d6703be00446b281071aba05c40058d61073649d2005c0091ab2003465d8007002235940838d5d02e2003c6b380e31f56357c01d80451fae01bc0058a34808b003465d8fab1abe00ec00380091ab2041c6ae8171021635bc0ef80e300b609bcaab8d631d361bcc4434011801e003465d8011050e09ec0308d5f04463582008c00701c6003465d805b001235646b381df008a3fec8068fe100be35841a28073002248fa02fc00f001235646b381df001a32ec02d800701c601143ee86ef00be35a403e80350076029e6af8223000e0324063800d197601c40198dbb074635b46b590011ae901f60048d591ace077c0068cbb00b6001c07180451fdd017e0068cbb007a017a022c00f1ace00246ac80070192003465d8071011a023c001800b1ac635b40228d5f044a54bc6b4806100be1bbc3878177223901ce1a2825480c3001c066800d197609bc13d826d1ac1017e00380e3001a32ec03880b3017201bc8e18072808b359c0068cbb001235640bb800d1976002c0048d5903be001c07183410089003e0078d66808b053c7e181bc801f003c0458d5b00e202cc0da400f801235640ef800d19760cf400787131ac900561118e80801f001c071800d1976016c0048d5903be3fec7f0833d00e202cc0838d5d20ae3a92004c007001a32ec00481071aba06040228d61001a32ec13f80451ac2003c7e88015067a418c6b180070012041c6ae810b1ade03340068cbb29960cb410d850304aa35c405f9034808b003465d80070012041c6ae8015069e359c0768d6304d2532a00ac0b300e205a40038009020e003400a800f1f9e001c004810b1ade003465d83fb1bd500560d285091ad5003e0038009020e35740858d6f01c6003465d807101661bbc0078d61002a35c428485031ad620741fd8045203e429c1378076808b001c004810b1ade041c6ae80151ae2141c6b9859d001e358439680e3001a32ec0c08276802b001c0068cbb0012003c6b086ef020e35740858d6f01c6032406380710822060c12e950d1abe35a47d58223069a3a02007c6ef001a32ec13f80070012041c6ae810b1ade038c0068cbb001e35c42848d6b07f6060403b400f8822060c03b4009801235ac2848d711aca01146b082d9001a32ec13d800701c600542088d6f2386003c6ae87330306497200ac0091ad614446b985091ae2003465d8d65008a358412087310f62003c6b784730b3208e2007c0091ad614446b985091ae235940068cbb000e04246ae818303ae166c2ac40099aca01146b082d9001a32ec13d80090dde3f3c7e8800f04ae00541f2400f80121bbc6b280451ac20b640068cbb07fe35c4283800f1ae500260068cbb1aca01146b0827b000e038c03880b3001205a40b58da28013003465d8d65008a358413d800701c60cf40048d730a0e35c41ff80eb00ed002616c800d197609ec003847d00be075c6ae91c31bc601f425f80092089017e00380e3024d01166b2800701c6031c0068cbb00b601c4059804502d20d3c1a68d6705b60a4402f8d6b00c21bbc73c8cc5030235cc6ae847d06fa470c6f186e30006)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x18542ae45afa4f20f622d5c6d1071d16a61d185a924f20f5a2d4c44908cd0fce02683f304ce02021f9c3a3009a018c063944104d217cc2ce419787e6065a1f7cf091e260fbc78c431d92a204dc18e459f8ce219cc755459da87238c22c6c2fb04d915c617484f889b71a9c210c4dd09b600ca087c421021e360c2298e5880131b542d980090b6115be95288a30bd515661dc94448aaf06745f34547896e1a1a29bc6b90d7e2fe2299c5d10ba60ba21d8c3b11d7a05842e8886c8a333c3477686211e0114362928521165113ce0318049140113ae0d9858b235d12fe26a8514895320cc00144a7962a0d744d844a582161302251c4b10d12119c07e847e836f06dc96184f689171a8c2fc447f88ce4ac4231447d80f60a8223bce330d42460a238ce71112d11be233841d1f0d11b60f881b8843f1dfc3c187bb0e521f3c44b821f0b365092230c4c703521afc005917d0b36030a217c4cd053610ba227c1290edd10de12d868f2039054e29085bd22f601f40a985d9017110be266876f0a7a0b2417483a309e910b629088968503181c140442b8672528a200c56702490f861f08a5687fb160447e43fb931a24940978a7287eb0ab474443e98c7e36521f3c02f0042051a1f2c2ad1a2d0f8e330912c824b06a409243b19e8a0ec428b43a181a651041d043e1826e2f621e1ca3b026e2d5a1d6ca59026e2f6a1d5c53f20fd0ea67bb88a287433ef447f439f9e7e133428a439d873a04bc762439d93fa04dc4c5430b8a760c2c90e439b86ce28421c1d0c510210e063fe87d7076e126428f917b0b4e0714473437f89621a221bec4d50b124b4418a83750aaa17bc28d43438aea0d0a1bac4d50b1248a4968434d8aca4d621a2c1a70aca2044813880485c70b8c1aa434389aa48a48d7433f89d639c40ce431d9ce20cea18ac4d50b124b4436a86a7062307bc8ad430f8a0e15548d7430da6763262185cf070aea4452179c64d23cd0bb61bc880485d70d7c5b642e9827604f4019400982120022143c1e3050d0b9e1fc837485cb10dc93b42df842a3eda15cc2b91f3d0b660818d9e85ab024482d42cd8b9636ca103c5cf040d0b2629e8d30858f133468f42c186625292074c0e91fd50aee32a950a8573342ca2942b7871650f2077c0ef22790a7e1af947c85370cbc9da42998a020b8c2fc429580aa3e52147c13f0286015c3fb4289841a0e6205ac48301690a1e174902e808b01144a283ff07ee0fc469d4045808a0a1c20584031a850a1e77c84111a6d01160228efa85070efc2908e7481eb148407a42818dca40743f1868d1c5109f629593af0fae1f643f08819265e38a207ac4c710564e4c3e780f50a9509eea0f80b884ef1ff424f87d71b2a50a42d042759f5617e2138c65325c9098e80e86b70d263b7212ec1290185096e0d4946a84b3125433542578b86460a12ac06107ad094e29f9368801312240044241a202002484b423f87a6385a029c46700a6422a11cced5274508be268806128b908ae1da8d80844b0f2c9d142218b0a160c7c086cf0cb6085c1cc4045808a3c3a10fc137038d08762ee921f0339086e242810500c60bb4aaa8d9f003644c489a891c8413443c2af41f383e603842c7897283e7163487d41ed813e3c9c16941e18cba44b20efc11f0665076e31f93151c8907667608688823304644958d7c83a350142d941bd8a2e045487e41b180ae13cca83419d864e0cea0c8c3771cb506161bc8b20830705847d3807728824d820bcc58902eb13548bb4171847a1f843b293b70bb905b628f83bd2661058e2dd868d245e18d20abc157143214f46374157a31a31ba0a9c80f0d823ccc3f2876d09c20cea0a8c52302660544099910482a31a748be40bd9ce617e205dc0bd0175053e30186011879052e267843b1cfa13ea098c43b1cf904b6a788e2b0cb5049e2c186670da104967c78121906e1df43e4945b06e5047669d844f1a71043e2108e52821b04340878ad4823302644958e39059a390a087cad1021a0edc563410da5962b4207dc0fb015d041e35f87fc81f3193497240f7831a0d5a07ac44d210103c607c835681db084c7ce40eb84c60e14a4c40d78c4a48141b840c98bca43d42e39340818745d47cb40c1959e182461940bfa90e4f8462240bd850221e205dc87904fe09cc68d403180620afc16282f7256502e6290901c816f127433b40b39a0a345c7a2925e814f1944327409d879a13ea03ec68f0d1645f203bc05500960682039c31b04ce0a8c1548f99044e012c12740719b3a2c9a037c13122f901860178021027d017e5a78b43093a2cca002c0051b8636bc1638dbc80b7016c6ef817f19d9016e0b7817719b501164a284071a8900560338014807b0c9c11e8e8d05664b9c0e1833a807713347194013813e4642008c63d2a3d003e1598d18801b10ec31c400b8d7a51fa004c2fd23a1001e079809c800b001477282cb1d8d001616682c91d7d000e0048d5900162334005833d002235840018007000a3eac6af89291ac60c64aab400580160cf40088d61001235640068cbb000a35740b880030186001c0718d65021a0b5c0078d631ad635d44608d6d1db2497c69a400b801235640068cbb000a35740b88003000e038c038800b1aca0b6c0078d671ad635d420082c10231002e0088d610006001c06480c7001a32ec03880131ace) (ReplayFast.packedGroup 6 0x2f5a275c1fb0b4913760f08f451a5113662e5865d0c7511d61e8923b09f502c6058863700a2063a006c5cb00190fce60a946918610f8611e89dc87b700648464371803215e46f3800904fd0b9e8238c1485b314f48d0427f8af21b4213cc2ad002109ce32e86d084db0d7c5a94265887645dc2af84dd0369086e1ed86bf0d762f2c35e8bc50cba479a0f4c6d50da20ddc31e83710d3618920ccc6bd1e6906561e284f4823b0d9c57d406582164162012c11d198d008e29594a2803300640118025027e0194012884b2a2a4a3a033c6bd1b0101960128871032a019c0328ce1072a0d5ca88406982e63f1a031c68b0d2a1bb2012c0230032009413c93fc804b147403480250d7e2402012c069004a22ac0338063054e08d43728f83033204a40ce8900833301a403180650336247c0ca802511560c6c4b681fb042a4c5c44f406984e6066410d851d032a07a4136889f11ba099447a86a906be0654012889511ae0c6c03488ec84db227c0ca926711ba09fca8e87d70f720994136427fa4ce2374012806500c6066c094826d0f821db4033806306be225446782a7046a0672136c8e524ce10b44704195804a09b49fc88ab04e60194031819503360d7c44a8393201506560ca827e83334a340cc426d80ce018c154802504d909fe0328063004600640cd82798436051a136c26d115509ce032926d129909b61b3884280d314ac03480650c1a3de43768565255509961af893910f506660328063042a066a012c36504de00941ad819903d223c210dc53d24d9083e9769429016d07a61c8900a804b006401282468333066413f8eb083831af437241bf876a1fda0ccc0631d6209cc13c8d12831b0d7c51e416d8fbe1fa43bd87550eda00f20afc3b90bc105560aa8d5512a63c420adcc2d1b3a2caa0abc6330c720bdc1964155a59e0b9c6a441538d7a3d72096c11b09e20a52023c5c90446179a01fc12d29e21b4a00fc5f3205200fc0df8105003e0124040955504ce09842e984f2803f00fc0df801f033206342fa821b0d05007e01f85f5003e0a74341401f807e06fc08283ed00c6020400d801f02be41640aa80e0803f00fc2fa801f05b21a0a00fc03f07da06fc08280810036011c2fa902907e6018c13580e10d060fb40cf853f0976141419e844b1d66067c29f853d003e05ac2f4838729960d4c0fc8d170646069c5fa815702da0d940ad823d0c2a181c5648ac5144a2b0c09b815282b72a4c0ad8a8e82db05b41b28a9682db07a40e082b302d907a61b28af68383454c0b6c3651575055e0ab8c95169241c45f6415797ea203c41588250d821f943df877b0eda05b411e81c106762a1c09b815682db2ce4597816d1685070611e8e8d07c20cea0dfc5f50d01056e30383bd0bdd03a60748906823304640e181c11bf5046600181bf1b4100fe03181e900f2098401f80910066099403d85f307e60fb40ad80e1023209b423a84c1041e14fc0cf447588c602b2136c09109e504662f981e900f209842fa83ed007e0244031807b04ca038408c803283a706a48a9414d97ee180c5e7403f83d209841328267053a01ec03c85f30bea40a403183ed04da00cc070803f02333cbc27591bc807f17d40a685f303d201e481485f5053a099c1f6826d04c201ec13283f303a609bc2f4803f02320d3e14c86070c020be61af8b7285334cec306828d86be2dba08cd02907e617a41f685f50be618ec0f4826f00f201ec14e826704c209940e9826d00c600fc02e803302b60a345a4811904ce40a41f985e917620c941a08d9d17d90a3681483f30bd20fb42fa85f30c7607a4137807900f60a74133826104ca074c136806301c200fc02e803302b60a343018b75165e0c9408c83411b3a2f3a146cb4f151208f41cc81ef09e62fdc07482b31c0501769e08c95267a327a01fc0630066056c2798005033e01fc2828f4300ba00fc23a8e2684db02542e841d38bd2018c0c68f630332464c0e98095012e021c3e18005118a230c45e88bf077a14620e9c03301c213640f5851481d31e9c0e281bf1b1501761368005007f00fc6e18da51baa36246ed8dd11bb201740e982dd011e54c201fc03f1d423abc74c8eab1d4e167c16e80e8807f00fc380875f06723b5c7638fb91d9d09b60018e231c4e37846ff8e15011201740e98cae83d309b41358fa304da09ac0318501051a04040f482f8851b09b413485f30b5609b4280834f033e17d41a485f305310436146810c8b57012477b84f28a0309b413580632a6e0e6408082f98102006c1f680e084db011c2f985f520520fcc2f482d92aae183c002850104da0e6484982150c6a13f47a1846b26a216bc768835f293d09b62fa82f904da007c04080cb126216aa280c1990a02282c1cc46159d32382c71f86fb1b5d183e30a94710c1e30bc3098af88c2b185461c86db16011856966860f0c0a2b322f7c5ef1c3117c6286949e8bdf372c75191331cad16de6478c2718c516be6d6936b0b5e37245478365165d16beaa28b328903027c001447588ea120423d8f168b53032c85843f38b520fcc16c804d2052018c1d185af099a14f42db813b103a00cc2e9c095012217460438005116e232a2d4c04d074640a4031808320ea3f4c84780c7019e17cc13084f30b6e14142d445b7a31a16ba2d4c3a3006613642f985f50b6e16a479786348b6f)) (q (ReplayFast.packedGroup 6 0x19cc10d86c50d821db436c89e3025e19140ce8bce8db3086c360876d0eaa20943bd835f0db61b649728367134e00f432e89de8db70d9c4db46d986ce272a362ca6906ce25ea357c7df0fe6511a339cc310ca224641af836516de2b1c1c48e3d25ca12543398319062603840fa8a528ce724641448399042603ac0704453899a18ea004c0090da1113632e86d8821f16440704025821e05dc0128ccb089a114c664467186ce2652337c389002e185a32dcd5702ee3982328cc3106ce2772327c6ff07ad192615382a3009a4392323c2a31de20a9a322c23d165d00fe81b803e825b03f40574019803204b226dc01909b5108600c842080130064004459d803216722b8c0190ae114ce00c8532885f0064217429580320a52174c01905d10e8600c83a08483006412041838032060a0f9c01903e5076600c81d88c87006495f463b8032517a318c0192a85029e00c80a6807f006401f41138032044a317c01911fd18b600c94aa8c5700648b3441980321062312c01912e5187600c8d068c370064724461980323ae230bc01929e1185600c94f68be70064a7c45f1803254022f7c0190cb5178600c8dba8bbb006478545d38032519a2e8c0192881172600c916e8b5f00648df45ab8032450a28ac019229d128600c8f5488c70064836445580323e02070c01901c100ce00c8032884f006478f43dd877e275a141c65d14c908862bc9549290a157a0d5c5891d65063637287e30f764cc2038c019024e25ca02ec3bf05061a3434787e70bb5014e1be805300ba305400c890b06ce0d7c1b289d916d2118c561405d8032017402980710356109c2f8818d206e0f742909301184224840d4803f096a0c7c343863d0c9a088461b43dd803206ac81b8c191226298401f81a9096a0c7c343863d0c9a3094110c5bd064e482a0d5c0190a3a484c857418d97ae2f3a038c05300e2243415c407188aa01c402984550442131c25083dd0032086c519887f14c208f40a8818d06ca06ac699831b1449128648c84a08443017402984550962088460d8b2714be08f409b8327063a06741da876b08d61ca404c81cd03f615fc9bd422188aa0884038cc31165e0b9c11e807084430174029822106be086c2228a3c8a030ddc88042218032484c71e822125c9128600c836706be0d944ee8b6f158e118e18d8d3288ab086c5e28a51088b131c9a9442d86ee3caa1eec21b07ba096a215c36706be26da213d2ff18450f862e594e687bb159475941ab934e25ec1f0813700e311c40ce405380a6302c5e18c13181e3054a098601043638f42b28b25047a2974372825b0fc61a642ee405380a6183c0388c21179e30c426383af16ea2cbc11e8a6905ce0f740d4819d06ee1d8c90a86d480e3183c03881ab0c020be41d7c3891c7a4bdc1b7c51114a506ae10d8c1b098e0d7c5b78e3d0aca096c5314071979218045e6405380e206ac0298c21098e2cbc11e83af06de1b521d7c4c7075e2dd411e837707bb29a417381a9033a3d6472d43af847a38f41b7c56514d20b9c0d4836e80a7017403881ab00a6307c263835f16e638f42b28b2d14ce08f40d4813706df1534987819c80a7086c0298b27047a297c16bc6e5026e06667c1819c80a7086c263880f0dd60b5c1c48e3d25ca159431e81991b2a19e420e849705fe0e64029846285af086c360876d101e1f941af82b5960e08f489c94a309c606720d5c21b178a2f345e784c703561aac5a9838922022f5c215917c8357006447b821b017240745e3851d215d01c660d8bc9186230bc2638917122a086c407882b0dd61efc1b78c2d00e21a343558b6f1c7a4b942bf85650c7a308ca3f81991b2a19e48ae8521085a1284213842505ae0ad49c98043035501c6038863d08a90dbe1af8e3516dd056e5b9860116e903d62e4819880e3086c05c901d1b2a308c28e8497075d017602e807117fa301c5e08bfb1802131c3298eb309ba4b942b28c0316ce16f43558ecb14b501c602e83d306de056c3298eb31f3e4b941bb8515088a03d460e8b6b065201c207acf9f06ee194c97280f518222da419485aa81eb3acc2b284c701ea30dc211854b0f9a1fe428040f5898e0efc7cf838b071a3acc2b2865325ca086c1ee80870c120b0c07a84230b7a152c77487cb05662c1c19486ab100103d600c856504362b2418d868501ea453c61243dd8ca64b941ee8b710d560a0ca378c248b573674592415b8a32194c7cf92e506ee2dbc194815a8a33193428ac5cb1a0a3d142fb4501a40e2cba22ac21b0172425c611436f80ba2f245e78bc517860efc1b78bcb08464e4c28091a686df2f145e1864d0a2906b611d934e832350cc606405d843601745fe8bc117f620943bd81910352296a0c8c21b28fe159471e86d503222d9a02ec4dd00ba302c5e18c11181e108c93082b3164906ae0d581ad1f95017626e821b0b5616bc02e8c1f186a30e41ee85bd0846131c1df836f23e10f7621183bf07b90dbe79192610d5e0dba02ec4dd0b5616bc1df851909ba16ac2d783bf0436174402e8423101e469c3d584548ba3131c1df93bd077e086c61b91f1264e37dc4fc43dd9a4e50a41ee44558cde11522e4c5650da116be60d8c2d098e4d2479145ab97962f245e28bcd179e108c1df84c70c020f7490685018c7a14022cfc63d212d14666108957183914569c98501a12e) (q (ReplayFast.packedGroup 6 0x574a0483530bee0c8c1f5862f003e00d40d1819b0a0a04a40fc81a70caa2094372882b0ef63e0c3948365067628dc59f81cb038e08042b4867122a60b2c448873d06f60dca338c7111569195638586e521023e0c39c410d8e0e053c124873b045a09c424384ad090a030438583d30bee1a84a498ec9021a37021f3c4bb20e6042c1cc422d829e08b41c38736845b053c33882710c121c1c5fa822d042a16d438f80c0845b18240a786710e7609c45fa8689063e0c5c38380870caa0304070820d02ba1a04a04835329b20d5c31e85f5045a1d041f384f30346524c38fc5650e3d1d060ae86a9033e524c2b290948e7f150481046558caa053a39dc609010e10ba39ccb3f06751cde32a808708aa1a2232ac6550d011cd62678e7c8e63021c22a8eb501c11cb668b8f2f11051c7e3fe883726e649ba38ec0cb019e1652304c7070c1119c632586808c13047430386090ce1047685b8369023a266a38dc4cf0d4d1c66213862c8e2f0d9457e471582ba0d5a2e7c5cf09ee13d41e282e88b9f134421382e9079a13f22e6c5cf0d42173417484f68e271c3497847118c0e2aea060c0c10c26181c57e4705858e1c12386cd1d09ed1c2e3858ee10c122262385c6130c0e149456f41d9810e0762383c14f010e1ac613394ff06360a8c672804b0ba20d5435890b483b312c49bb81d923011c161eb91088d631a8428785fa8bb30164a1041bb899e1ac20a7c60f029e180430380531ca2099c04380eb1f3218c4a4c86a309164b8403c83870bb20fb4a7480e0822f045c0dd46f99c7a125497240098afe0022379c31907310bbe1c2826b05de0e62334c36713ed0bbe17782f10179056619881588ccf19a433380e08d634e5c85a465f86ca2be2328c6b90d76325a0a7c14f0c1d191635d8be881af0ddc06b414f84ce191430686b10cbe30b410d814f0ffa20dc8d6837729321942322c60f17d6197c379864506ce284a322c60f04ce021c32246f384ce1afc6498ce5054e0bfc11a94c3168d1b6e11a81290339197e30786db0c1a099c2e5808706ce197c4ee46db8c1e099c2e5808706ce284c32fc5d90c8b01e431845d9810e099c67285f906260c6432f85d9070e03822ecc08705520d5c18c815d01c116661c3815d14a5135e1af8ed0873f135c31d419183222fea194c63f016d097624e8d8082b7014c10d8125187a2dd45e78a6904ba30a40ad86f302430de4a758567035204820adc12516ea2f3c194815b186109765348bcf00a630f4618825d073e1664610439f835220443c182e78e5209b690e853b221204a437c425d8652056e10d82e70c8a4412092c35f02b6014c10d8b7716de2d4c51e812516da09b41b28aa106360e7c28e86b504ba2dac3fb8b07076a4f0a12ec21b08020ddc1cc81fb04ba46321cfc36515420c6c193821b073e2dac2678b07273e16f49168b70873f086c200856706ee0e640fd809a84db28f45a98b7704362da47688137260e1b948bd8f830bb20672092c053147a2d4c5b7815b0e0a1c1c1cf856516de2d4c51e805316ee1c1436d8365042a09b45508b6b06364fd4092470796de2d4c51e87050db628f45a982150a8253bc13691810b7206dc5b58b0716ce4b5c0d4809f1b2d1c165b4821b064e04dc583823d2209074626681d08e070ed4380c53b2211074690e853b03a11be60e3800103951bde2ba84be873f1474a7785b30b6208446f491a521620e7a0e6c51d2185056e029821b02b6073461e8b75179e29a437d86f39842166e14688248b3309b4373428d86f23c843bd88050aca0a3472d42dd8ace1b2a146c1a7258909b6267826c839b07341af86f284db53bc10a8541036e16e42b093a108764d2a0e6c15b06be09b4146805304362ddc5b98a3d039a0ddc36d82dd16da4c1c08386e5104a147441b87e3099a16645b591a10fee39f41da93a1087639145b845998f8e06a42b386c722a6153c9f3863d055a10749288b7085bb2dcc10d82150a8216e41cc849705fe46a20e6cb7706ca0c9c5b986a9147a235410d86f70a3a1b6c37c81290e022db408386cb0d82202441b85690ad6166c2cc872b0eda19f436481cd06760b748184701a9de15947c68b0702e220da37dc1a907051be65bb8a3d23422dac0928567243a2db215ad5570bf1056e02986f9282609b4146835f04362dcc0ad86c1101e1db43f282b48df330f461c8b75179e1be43c28d19055a3a2c31e863f1d1230da37cc21b0d811bde9838b768de7056c5b7414f80a630cc0a78c3a8cc3197c33080e08de308cc162464d8c9a00fc377c31f1f151bb62de877f0f021f8c3a987f90bbe4b9c22886288dcf0d744f140538dce09c402946e780a6005c15c46e38cde0e6236ec12923251b6615994468d8b10742b04673847a0672227c1a916a50a0e18c831301c1044e1c492e502260e62029c05318720be40298a670ce6086c360876d0eaa20943bd92e5179a2cb401e865d1869014e02986c50ce6086c360876d05062f3c322844f03390a0e1af80530ce61b1414186010436203c37586d9071238f4972863d092a4c7417f82890732084c10a86dd0dc6541407046e38052006c44088bd121a48041278d8f12111b7647b8b1901c24e343328bca8db3180410d880f0fca1b043b68b53160e08f489c819d29460ed409493da850718041af8a3d25ca28cc9c682828d8b) (ReplayFast.packedGroup 6 0x1ea65858897161906f6266853b0379164e24f8c48821f164c08747a7846a19223d2c4c509f50176290805c84fb181c13e475d87fa1d723d0c053186512b62e384ac8f3f1344a2e425b8d7e096a3cec6bb22b909ee290827a81871afc061479b876e1ef230ec6bb23f105260a4949e8a1b47bc30e4443809e4d020a4d4a10a1a14ac59b40bd8e6a110c06e814901791e661de83b913cd1e5e292853113fd1e561de8b788f27534c15147918a4a14c44fd478f8a5614c443144418d7e1aec2208cab14aa027c5e945918da6164430b478d8d7640641b0478b86ce26e23c3c6bf0d762d7a30dc61b0a4214bc4dd477f86be40620d2c21503491d6630093b28e8b07fc2d3471586be292a382c1a5022a068a364c32516c1122e352924d0915186e4df85291715184e108857a8b931a642ef43618d721aec5dc42c38aea07420ecc63d163904961af81d90586007c092815b044a086c5b88b0716e628f45b3927d105620dc39487ad06c22db42e4921716ed17269f3856529de10aa1b0c09f043612748b48d81083a108c1da8b6b233a133c2b08129034e072a092c1250eb2007c16181250d9210aa16fd21d00c21c12161c6b50b9218343a2877f06c2184c0ec801f0ec2007c39f854129de121c96b84bd019a042c08282c305be04ec1af808716262abc6d687150486186a3bfc1d9044a1d123bcc49904551d861af836713890d862e4860d06c21d140ec85c329aa1d84204840f0a562d046258d8114f51d862e4874503b2170ca6a860d003e0d843fe88250fae1dec1af8ba7176a2c4c5258b8316c23a349d781a7035215949628b9c8e8b17243a2475d8b02074231dc96b24f634dc2028d428b9f14f42e7460985d21dba2e4c1d90b9218ec30447598c7607623abc2b3013e36da31dd3a3296a49e404385c3003248722e4c60903b24e8c1e89279010e0ae400f84cd0b920c6ca6291410c751d1e18d8689293650fc8ca8489019a1d1a2e4c5c329aa1a24a1f93a307a21724a6b86570e8f0e3c1f3473d899a156c2b0871b0b16456a2e4d2790b8646542e485f88d93076400f92792746170c266853d0d92468435394c5044e0ccc08f8a79232a4b4c39e46c9a96a021c00c41bda43a1c141f581bc8c130d7c303801f175a1d1c35d831b0c0e007c3fe8367106e270439e8377003e021c15c8683176618f435486c8859f0d7c55041d9859e076400f941283b30b3c0ec860d003e4caa1b0c6bf0d762fc2167c6b506c2049400f821b0c1208d416785e9876a17a21b0c60d03b2049400f83608e9b050c001469da20215fc779861686c3170c0a0835f26460d8435d8bb48c13086c360876d06be28f409b938726a50d861b0835f0d3a4d4c52544db86be2e0a1b0c35f063a292a175c13700050b3e19c917a84471a5427241d9803e0b3ca0986b503b209bc3ac41d9859e049493c85c3003e3e9c30482230a3a14840ec82ea844704942e192792746016412382230bf218f411a83b5010e0ae43a6801f06c21d5a167c125003e021c15c92790c261d74167831b274a04949d186891a5e49e402c85c3003e136c1af875f97122d5c5858a41171e06a483842cf846a2b9c5528ae115262adc3548379001e0acc3c087850ea620ec16786c905fe52f23aec6130a4a1d660929279046a4e8c1da80870572007c3a691950c7a0d7c3abcbf50eae2d7c3ae8a488eaf1d5c3ac8a310ebb0c9c18e4759856647c434c915c8eaf0f0c8bd44db810e135426d8333024615823a6c12527460ed404382b9003e0d7c5fa8a21026e45ea3a2c60d0c0e007c99d4125824a007c1a741258e86007c9d98743024a1cf41bb801f06be1d123a4c08705711d1e00f8aab0c262dba3a2cb11175a52a45ae4743803e1d06303815a8e7b021c18d86890d060e6414486188e77190c2fc4125803e0494309860706be2aaa220c6bf0d762c7a1a8d51f21a2198c2204015802a0d4239cc4cd010e170c39c419983321b9239cc29b0bca1a8e1e486a28e6f14fc0044715810e17b438a84f48e3f069c746471589a2134e26987108e0f0acc746920f0c4d18be3178710803f007c38385c304ce53fca48808724f21c469d2824500651a062138680895712ac2da470b81b6032c19047078e0e007c2e1870b24d209a4a21470b8e0e3e9c8a0801f0b86021c3858059298a18b400a850f25b51c2e9d1801e8e0f49e400f46a38b860f4438c45b78a5616da350d4e927b11a0617494f48af715ec2da43fd899a14ec1fe46718b8a524232ac1f70b2919161c387148c5f0e8c2f246098bca438c2f345f3810e17b42f383d10c55118e35184628b93011c12344ad878e1792251c5ed078e1722231d4c50bcd0bee135868885df14f401d42cb808e3e62135c4b5095a0382116d4c528390806266862c839f4dd40e784a283f326144f5809f135d073e31e8eea838f181c029415d851e46820a7c2fb28e5030635f8644817b4b142468734806b0d94576401f829e021c304822d003e12dc257821505de0eac070401f845a053c13886090e0e021c3968bf5003e18f433f86572a6e17cc06083990d520ddc8f4401f829e1824116801f070a0e1c01a85f70d4202f48cb410d833e068c0248f40817b021c2318682806b021c4118682803f053c39d82710e5a2fd411684970c121c1c04380bd04d6043406083e7089612d407081cf041a)))) (q (q (ReplayFast.packedGroup 6 0x3d722d6d37902b507365c88b8314962c4c093c3bf026e08f49ae913880f7049c472838d0cde073403d82aa80131474004459fa4f20d7c1b389b90a6216163f7815a8a630d7c4dd431786be2312108c07b06320aaa0e6c3190626005c0704103820606f609285cb0c96465415a4103839a195c3298103039a49e410886530cae18f42d693e30d5206f429842118636005c1cc8689042218620e6d195039a049c7598f9f0b0a19bc00b84b70be107360e683170207264410a801706ca2acc983851d2042040c2d941cd932208541cc837706ca2acc41481cd260d134618d80170b3e13441cc45b1a7c64c1c28e82de8b5b0eac1c74531a7c64ecc35c93070a3a0fbc2b285310b61151e1b288b4895f12bc36b83990b5a1a1a298c15b092e149429887ff10361e646c089e689a3196436780170cde18548b0425589ee1c3412a84f4895f151c34384af0cdd10fe267843e832b13440ca43b1891a0ec247ec6bf0df523de35e844491eb1af4a3546ed847a1bb2326ce670c99087e09b821e91e3084c1cc47d58faa4d5a476d19315c5239632e86d291c32d1459a805d1675237629593ae87674a5c1d947ef8a4a0edc111468b8fde16e2338c63d24d502ae8f7818f0ce202aa2b8c4cd0a7a15c2111c223102e1adc345941e84471ee411148dba93253642fa851687a314ac2988a1081570f441e480aa817b39fc8d087f7074a02f2378c3c909e915be10895348a1f08542dc85b3090e12f408280ed1c5e0a8227fc11b0add103ea77873f0216103a272c5410e7e05840864359a60e20ac80e87bf0d1e139499b42c58b6a13fc2dc4251873e00cc35283eb0a3508c61288f7d058a3cc4378823113b6143c1ac48d7899a14f40b08efe81ef03dc15048d5842a14fc0b0819e81ef03dc1cc48cf8a52149486048cd86ca2672462d3071779223e35e86bf16b109fe093865d03c209fc92745ef86ca501a28ac09f1b5504f61b2835f027907d69c8852b271d04f6554852b1541040e08681f50a2902060818085111e02042a0813d09f9167e10885ee8a7314e4a8f444f8d7e2afa1b8c51d06e2113c1af8b790a4a2d9a227c59f06be40645b58b69147a131c2278f228b3f149424d8c5b0b3e3652461cba70a562dca460c35f174a14ac5b8436186be0d823d8c3930dad14e6119853929960e62331c20d0426198a05fc4b90d7a1afc65a80bf17b9088e11187fc8f231ec43c88529182522fe16a8fc08f2f1e5c60b852913c922f68aa81249177310c04f8b3891731974a8f4663a3de198a45bca05084627ba455c53d2325229e24484870dad1abe3579210889b3a1c29c844c8cc7199433180e08f3b0acc6ce92270f3922963eb8809041d227e5d78ba3041e2dfa44ec38b2a09226e5168a2b14520174513489995b602e45744895aaae3a22448c2ad110f10748684051a3360142441c09f188d21fe35e86bf163521ee87a8124856f0adc7ba48618c0618aa166c861059921e635e86bf139d20c62e984668c6b147c8bd45938936164a1f9c83107e510e621c8c948c6718e431986651ee911f635f86bb17e506e60dc81ef03e21b521edc01b00560f64a72403187b600c401942fd88fa038217ac2fd05ea18d2438c6610c6921b62dd883a90c33cbc743485f8566286242ad3a11cfd212e35c86bd1909210e4f889ff00ba2842420c5cb1d8618d241ac26105491fae50a83bd13f90f764ec83dd13b906ce0d9855c89c352fc28392c484c71a2c131443997da0acc5a443f998de1fac5ec43f7901e45ec8f887e509c100c6018843887e33b8462f8ff487df1ae484a4197832e4eac1f88f0507ee3bf20cbc3ef032e3c0c1fc8efa87e3100c1f88f10906320c441a8c6a907f14fc1a1483b8c720bdc3194835876e0ef4628483187720ef462148139e3a204a417c0630fa5201e403860d0c0e284a21fc02f087d20b63319450904f1af435f8be28c831af435f8bde85cb0b943208032887f10fc9224823801e2f6221cc4390c71208635f8bee903b108c5024447893e2e0a20ac2b314ad096612c86430bfd103e24384bc88174ce401784468813037c0678320880b102c20284150812103c69d481b9cda149c2988a7090332b94293899e873f452c1cf80328823172c723440b880a104420584031aa9104669f84111e091ffea408b390a4e26c2206c40d133e14ac4cc440d8a6214b457940699aae39847568dd700d23a5a202c7ff081a10142038d56881b354c2068f18902730e4603849d18510ad632582b51a2d196e32d818702f633ca402c805141a126c4f448079436180c50a48058932127c4f647958f2a2dfa17bc2f7057d1ffe7848f03082634f22f7c2170bdd1fc648d890911ee22f443f88411219036e0738fc88073033406d8218806f00e401b80028c77354c0bd8cec82ab18ec0aa47ef890e16ca105c8550002082a3f6c3cb09711fae1598b388fb3126462b46f789360edc667462b901e1f941de85db0d3247c2100cc27040116de29f81610ded08062db8c12815718ac1004051a4fe0f2c771934100a202ac06780ff08923dea3eac02f03691ece26787b3074a15823e9c07d20391f362dd93208f93149498347c5846a0b423e1cfb1015612cc2dc47c1876a1ed23dec5db0d3213a23dac53d22111a7e35d85bd0bb64f5c34f47b3899e52c496247b18f2227823d7c5c31c8d) (ReplayFast.packedGroup 6 0x20ac3d687fd10121b943f18f8300ba08f49c69139269a0ed42dd869b067604a447680b70c7a13f444d8ae1278a482400943e5803e2cfc569934f06ce2bbc4cc83e51c6a2bd21f2c6b90dca4d347ae8f830d360ed41df833b053a2b7213ec0bf04e201ec033801f24f209f41f281030a562b021f2d27900ce01ec05f801f04e209f41f281030a562b3a1f2c0bf003e49e4033807b04e209f435c93070d8214ac3aa8a8f144a027c9c692e707ca2b2213ecb3f152a2b4c57a8a2b0d72004c9a782ad1a2e2bba05fc07b00ce02fc0fa836504fa1afc1af8a9e84fb4d1c13e80f70bde18043fe813d114909f630081f2817f01ec0fa80670bde49e405f8eb30aca09f402940bf80f602fc09282b58b960ad205fc07b00ce02fa108c6b90dc907d61b2835f154507ce09e930681ef0d9455940bf827a040a03dc07b113a49e405f815903ea07cc00f826707124b9437c864501ee18f432e82ff06320304405895b01c107ce220807b03ea49e405f806702b2005c0f9840f260613ca0f9c89d024a08440f984dc89e720243eb840f0d56227a220c0bf00f6019c93c8053082314ac984440fa03a1afc1eec35f16b907d60339279017e4cfc03d840f1c7a15940339279017e1044a3283dd06ce284c0fa89d0882301ec71e85650712019c93c80bf063603e41cc80c103f6026ca32440f817e49e49d943dd86ce27aa05fc07b00ce49e405f83dd04ce0e24a4c83d087bb02fc93c807b07ba014c295806700a60ec628e83750762238c46093a71eb651e21d8c65d04e60ec489643dda4f2019c03d80bf07a31e3c029439b86be26d214ec12911550a0609481a90395071e1af878a817f01ec93c81c700f602fc8f6823d053a0d7c1408b08853b49e414e434f8712294a14ec26300a50a0613383892931056618d8158817f01ec033927905020a740c88267071238f41ab85650a0e0df405f805306ce2014840429d8636194c3968eb30d0a159424b92d708824202140c07b00ce0d9c43141f58d7e04d20c8d1ed047a4fea0acc6530d0501ee03d801f24f20d3c03d801f00ce49e40ac829d276501ee033927902b201ec0c88c8b03ea14ac3d041f5a4f2314c6458367142e07d464d849d06be2ecc5f786bf10d642020fac35f024e2eca0c8c6a90d72019c93c81590322407499f851d00ce49e403d83d10a3a019c93c815900f6321c611835f0b262e8c8d482671a5a0b2417f80f710aa124432a419180ce0c6c3968127260e0aac15180ad1efa00140fa415985021ad4140806702b21044033828102b2064428e807b24f20e6c1e8c52b07b90e6e5a2839b185608f43498ff8873729fc5a2823d013e4d3465386bd0c6e1fdc63b419187a20e6c29789e482b30a040ac852b24f2147403d806703220f760ad82670c8a215446b4191a4f20a0403d851d099a09520acc2810a3a01ec1af806702b206445be892701d634b41648161092203b42cc80e082b31ae441586e50f5a1f8c033840f04de2214279835f24f20a0428e807b07ba2d045878b2904ce15643228159083a133492288d687bb1ae411e913903da0ed41dc82ff0fee0f740ad44f386ce26b465b91388823313c2958c08881f103c0338281082214ac1af812716ed104609393ce881f0a042078067024e07d2207c6b9101e1f94360876d0502147403d823d22724d341da869b0dba0cea1eed53711ad0b7e295815a85030a04303801f24f2056a140d30705022cd414cc23d23d90a0698391ed047a2cc4131c2810772098a0c8c36713d101ee93c83dd00f6064400f8298832301ec033927907e201ec93c9307150a31b409b882e80f749e43a1806705be01ec35c932880f70f741af82df00ce01ec0c8840f187e14ac5fd440f8a4a14845ff419180ce203c3f2840f0a3a12e40a48ed102c208f489c80ed077202bc52e81910a29103e1df913902910b7e03382de87bb019c14e807a85bf4c1c8f6823d11c10a7618d8211293501ee03d801f00ce49e44a1829d06ce4c1c50b429d80f6007c0338367260e210a03dd27905be01ec14e42df853a48b4092429d80ce4f8c1af861b260d040e983938523d9019e14e810300ce043610a81610a7e0434810429d82060b7c14e806685bf049c03341f9847a027c6d3410380ce48e493c8067003e040c0a182df14da0d9c0fc8a1700064c1c07d92d729f90b7e03392790206007c1b382df07ba0fec3cb89ff00c645ea1eec6b9260e4f0ca4042df8f320f7214ec2150a7e2354aa3850f00920a742078159028d076e279804d2339049e18d8978820714ec16f406780ce040c93c834e80f71d643b04067820649e4033807b024e4d1c39f84972762485c38083b508220d941af8ab303b62ab2208c541231a04ec38084111c9e0cca0a9c52502b5049e033927906ca0d7c5518585154901ee4c88067820649e403d81270e7e53bc24b8565242e1c0416183b500ce4cec1b8939480cf054c1af8371162e293c5c3806717410dc6354837082a70d7c5898b9d047a054a1b8c6b90d9646a4189c37705fe214a093d279024e01ea0e6c3190626038425e8612824f485c2d8407ba4f20d7c03d8b8d0b0a2dfa03dc35f020649e42cf81cd024e01ec80c815b06e21e344ab82810f29049e1af9279024e2de45ca8b0b0d7208f42d6cf5d0772056a093c35f24f216b45c38a4f024e2c5a2f8d3550d2e)) (q (ReplayFast.packedGroup 6 0x17400f84bf0aca165435c83ef1052203c31e83770fca50248ee83650a5e044c5498137143d044e1b2852f22724e342718ae0820703b42ea824900ba007c08192e507121be41be94991c56199c32e8213022622fc1cc4599847a081a2c9c055049d161e075859281db161428e85590b321b0c076858702521ae400f8207047a05222c3c161033e08347928efe81db14740b080eb097e03b42c3858b01c1166628e816101d603b4633810f1c7916561be8c668b0b007c9838559003e03ac2c28593871238f408782130de516168f682990b0a0ce403e8b3a8b0b0a640318b3a8ab3175403b4553847a3d74298d459040d14be2ea8365040e2cfc11e852115251456163921d027e0cc4a6e41718fc205c489c8129076a4a4c8c6425f865e097a03bc0770b9e0cbc1348f9880ef133429e816100ba01dc85a4465899a5244232862c8a1f05844639546892334b416484910a7a235c32a81eb293240a4aa344dd86ce2332126c02900360932232c13f0f3d10a61b38876875b03b41d68516883303ac0b0853d059234b407683ed08310eb61f680e086f7172c38c8e470d4a1c321b9c01f260d0dc6350931b08c901e603c85d080c740748f6833900c50bd6a71857701c10b7e35c86bf075a32b2103c6e527724d320c8c5952022433a05bc1f705ea0e3a004c0090c0e17540ad402395ce148457a400986be00242ea8191016e081c16f80230a3a0dcc44785d50f6a056c1da852b06e10dce21d8e7e85bf0b7c21442078012135c05bc19106e602dc447901d06f6203a05bc009016e17540ad8207085213743c3880f0dca1b043a98f830f0a09dc5b08a4b176a00f458944298baa2e945ad8a45085205b458744dd835602de1b98191016e2d9435f92e9203a0dee3f2868d0f82176a1b9c373111e47b437287bb047a0ce43d4437380460dcc0bc87870baa479c891863d083a056c8d3862b171d0dce05b8317949e2d945ca86bf03c704dc3e9419180124f2c0f18190840f05e40114009816e0c5c004821521e60c5c28e80b7001208542d98565040e1372004c367109e002218bc0b706e60dec10a90f3004602dc1b9837b042a15048c0831686e702dc103888f0a1e08541b9450fa03a1a3c1b3853126a625da26ec88f149e2d9458b8ba104b608f434c934c801300249f14317816e0c5c9a18b1686f7485c9f14373a1e6293c5ca88f71741081e05b8023107e4f8c2bc8de71de601c20a5c5410b7102de05b820702961aa435c86e5104a40743f1851d11824d3c19a869e840f0d7c0a580b7260e081c39688c30d7217540ad87b5278e0ed41b8c4291eb9081e05b93cb260e078e295852f136d02de1af930700460dc428e82152302081c0a5873f092e02dc0f18b9b161a2e7411e8a7686e3052c05b8372840f0d7c011814b002e02dc1b982070e7d078e39f849729de159435c83710d82292c5b0872b03c5081e3ae85cf040e174a1b9d3d10d721b04395836712ee26d40f1c1a904d9054e35c882b0f9e1b043c2872b0ffa20dc0d4825b01860dcc2a981cb03c60dec06d414ba60e135c1af85d500464c1c0a583670a3a12c481081530a61136e0d491fe8297052c1b3851d0d721754360876d09b64084129815b092e15949bc83711721136e4dd89b5134625dc268c327047a04dc19d414b9b8a205c20780b789a20d7c05b85d50296136c983851d1cfe1fdc0ad88c3083a0ed429588df1749052e0a5802289b73b4498344d1a60e07ce28e8342816f008c268899103e612c405b8215204218f42da851d102913461af84d109b617540ad85d50d521ae4407901d0fca14ac5d284292421136e18d837f00451346011843b1a09052e35486b9101e40743f2814b1da112be11e8f288883127c3a24433905a1a720a5c4cf0876052c92283b5005a21b42ed440f8ffa47ac11e887e816f12c430992130dde1a1c23f843308a9019e58e867111a5008e2ea80b700461804207402380ce02dc220835f00ba08d45be8b8300462d9a033c0670c0202dc207c4db06271cb40924067816e017411a840f088202dc02e835f1706019c5c381c7913a3dd47434067838e017411a86b90d521ff440488370626019c34d934c86271cfca7784970aca19f41898f8c80cf0d7c02e823500ce4412220c0b700ba08d4396840f86be28fc5c08b0916aa05b60b6921087630ed445540b78e82110402e824909a212bc207805d046a47b40ad80b70761103e20793e4895f37dc02e8235095e0d9c1af87612946147426e89b4895f0c6c25744d180ba08d426844dd8d7e0c9c3728f5d1f060ed41df83b909b913461af8b650d7e16b2257c4d1095d141e19386c889e7393ca9f44dd867604a427e8b6888831ae402e82350b59103e05b805287cb1074469427d8d72208212fc25f1f31098e1df84e8841f18f474440bf8b9618b203dc09f25cd019e51f813716f101761b2805d24f201ec05f806715da2b541318af9093a083c35f8aba841f007c6ca820f0c7a4b9457e426380f649e402e80bf00ce083c1388afc841f2bb400f93070a562b1a05fc07b24f24ec402ec36500b902de295826280bb09f403d8067017e49e41f2805d15222b5c11e80231581017693c806700f602fc13e83e5003e017435f80b70a56086a05bd1ed047a2a3202ec01f0ffa017440487d723da040c11e820f1531017628e852b151e) (q (ReplayFast.packedGroup 6 0x1d201cc00d000e1452010cbd90ce62ce2006c00d0042001c002854308fa0e740a18943012e0fe41188e0e801b00840038005001a17540a1839d0072250c2a1804880730e744a180f90a6e0c6c3728f8304b21a248ca8497096a470405381fb2a6900360108007000a00e41ce84d50286013c21d809d248a0af4006409da30a45dc2aa81f122b60d4a01cce350042001c0028038809f250c2a180670972388201cc84b073a050c01c89430a8637f402780978dca45ec7c183bd00c500e6425839d0286250c2a185cb2922444c6f7808b04ce38347b2931f1c4200e40fd826f0dca3e0c12c809b03ba11cc04b8a531ea61d2c1544097867a0e1c1ca82191c26038c94c404f93fa31940ff8a7080930fcc11f402180421754018c31b024e3394266804b216900860188007012e01241c4837d0041012604b84cd04ce02fc0108385070e05741aa9513065e0cc412883cd013a013c024837119ca17fc1f6828282bb099c0b2834b02ba4a4409f8f6d00aa0a9a0aec3cd08a5008626682671ce6119401083cd0886027205fc2670baa44940dd80bf070a0e1c32340bf84ce294ca45830f02b9025e13381db0baa133412a80bf09f6025c09f8049072233920edc5d509e6192205fca530a124bda018c007017e076c0184259968608f42ab403184b20e4413385cb0582391c352832f0062027402480550555096613385cb04b211941cc83cd00723d9410c85ab021211aa05fc0bf03b70e1c0b38a52817f02fc0ed84cd0b964354143815725a63d1428d41db800e099c12c83990432040415440bf899e099c2e5829b087e0b0405f837b248a4e5c21e81db05420a0c1c3830f14a50a1e2e581571e8a0f8212cc5cb06320a0c3309456831b0c3c13383550622294a0b6c6bf0d76274a089c1a91f3604bc8d593be812f0cc40894007800e021c04b8091004e006c0148093000a17540b68215120a223429a824f01d20c9c09481470e6a087419d94ef12921a643b18565035250da0b6c00701a200141338959124252641c48419127a0ef428f818c800f001c076c2670c8a058429f80eb01d901e611e816c80eb3d7437283390fc61eec3de40078baa01cc0034063979e2cbc2688a68800f161c002853701d605840b5826f067a0dac3bb86f50ee23f443878fcf0eea018c1338a5306aa3c943228377075a14740038287104a1dec4308bcf031a3cac86492d90782492483180751c82338c1f5807884a300c4019825107d60962088c3d309720fcc0338e5522f604442d34287800a018c0b5826f067a0dac3ba85870a6e03ac0b08f2504ce19141d6851d000e0a1c0c6400798e631c460a8c65126e24ec301849f262e42046ca91a903ae15a4003428f8d7e09da0c6c53703190a1e89f8c7084d710ec0ab424b87ee1a4c34a87e70bbd040e0d4821f1e55018e03180f18a8203c2031c0630205051613580e1261a11fa081c58705b2099c32288d680cf204c64787d91871018e12f82c907d60ba2011c6b9196608f45a840058baa008c01480950036009c04880c701a60014031824b050e040c90c814500ce017442d92130006380c1908832850f224c1b488468207019c011801b000a009c09f921c80cf008c2ea8063000a007c2079219286a47b2031c0632472008c002909d003e10a40338063012e175400d8029049e017488c9307244221741b3828680cf018c002851480c7008c00285d5003600a412780d1018e007c02e8219286a4c1c214838907320c6c90040058046034c063809100360254014801f0baa018c12580670206017490983210009019e2ea802300c6007c0819219051e019c1f7851d23d9019e00d8027028e1754014824b00ba040c90c854705be0b940339306851f008c0688881022b14f41f788d682070d94449406380c6008c2ea801b0052093c02e83db0baa006c014824f00ba484c06a80d3012e02540b0921704ce43a4a8985f880fb1ae42cc406380c6008c2ea801b0052093c1ed805c80c7008c068888102c20d3c46b402386ce01f403181030046045491c86b3003e0a3c35c882b0dca1efc14389ab11f226a4263820709d20cd42eb8800850f20943bd801f067a08f49c693c3040e4d3402184e314de1a642df85c113e6216442b897f0e5a04ac4e6879113b21b8412d81a91e56100c3c482871b290a3e4d983fb140e08f435e8206822b018c0f9807c80c7018c081c07d0046175414c851d0206092402e8195051e1334163921d07fa1f0c09f80bf022a505c1d08830853301f4011801f02064c1c91c94ae820701f4011851480fb008c08189410206018e011801f06ce0a644d488f900fa018a081c0230baa040c1e88103051e38f42b28023003e0d9c43c8299203a25d44d589a50d1e096a081c103051e008c1b382e306ce147400f823d0a5e1ae425f452f847a147450386bd097f14c49e142e3935a14ac4d3428f86fa133c01181030a3a46843868061051e17442ee811505c65382207c36506ce263a089c1150ad9040e00f93070046007c14c89b28047008c08680230b0a1474078c2150b6640840b080eb2a8e41ac07840ed9e4a0eb2011c0ed0ab2007c081851d02260fbc5f2802300cf20943e3840f106e1acc1b2852f11320ce49a78f5d269a138c2dd869915c2019c56e402386ca008a1f7c16125ca0e2446d411382c21acc28e85d50492) (ReplayFast.packedGroup 6 0x127c0b387fd1012003497283891c7a18f42b2867b27e61692006ca9b093e059c3608785160a0034572851f210215942b38aeb09aa2af40558ad91cee1e6a055c4d522ee46bc38f8afe801b000457d8b050b86059c3728f830cda2af407480ab00ea0b2446b873d001a4d42055c00115f61b947c18abd01d22b643fe8809081a267c98b817d033a08d4055873906522bfa074d1990db6095a060c235033a2f8a048c0910043170c9ef82670bf6124c06080210505030613385c3058217ec31789788177065423b84d31c6502460488e3d0aca0e2424f8001113a38d408780c109d61bca048c49f0002099c13e8021012205ac12f80eb02c23e64a4c8419057e3c94a89832306ee02ec64e8b4b17de007c6ce8d95296e325a05dc001067a0fc424f866d278e20ac8408b4917da0dac63587db0aca159c6ce877118fa325438791770221024613e849f00864f1c415880f0d82257450a8bed0fb61bac3b687850a5a16842d385650ace15ac2b4817d040631f40ce91af034e454c79581af2791010e50b8367193900a68f9943a80471ae435e8c7e8037159c840400d899e171438d843f08ea1742003c00d005100161e383cf0ba1000600380050baa0004049801b004e0244457824d06c608ec43a8023042a223407484e5028d008e0028007000222bc1b18875120a22bc11d85d5049a021c09988cb008603e401189688087175412688af047604cc48286bf115e08ec0438043017504ce4908959010e0354063896f0982127c76740758e1654da000c00102661d2400380748267001400380010baa183c29b872d0d821d543b687850266182c0ae4133826628ba0aec7850eda1d545348b2f186e00f45e7413395362af401e8afe80eb175430740239d0a0acc3ef86af0ef618f491290c88003008c0008007000a09c403a80bba8ea14dc9a785d5040e3d7409580bb07e504ae543813718dd02ee6828d170c9610d479786ef0c8a16bca4c407584e251d429b80428073069c2164023800a001ca3a8039000205ac19e807525ca18f401191eb101204aca1d8bf7261602ea095cb2100ca02ee35f820680eb0014003816b067a01d2040c13715c901d6a3a8537040e008c9a7880f269a1d4c2dd80652616502c03a92f907f101d640786eb0ea6502c182807480cb2ce409b8a388073001400385d50492000401c806480f32fdc544825b190500e6a3a8cb30b3200e49e14065a8ea2c8435f8043840e3d7401cc1290761008ea3a836b115222b454d8abd145e1dcc35f93c3040e4d34021812b0b7e170436f40018002001c0028023007202044cf872d15fe2af454d82b30b7a08f4517812f033a1da43a987f900f6073c56c40398046001401c8363047601941ce89d513fa17540ce821d0ed61a643df807909d10196011803906c60014032808382524872032c9b1047627540ce87690fca1c0c41e4039800a001c01c899f15ca04cc54d823d0baa09240a18cad0b3100e60038005145e267c0978a9b047a2af40ce87690fca1c0c89c40238002001c0028065004600e41b18293136209c450e86b9095e0ab468b885f13a900e62ea8249153608f4579899f15ca04cc0a18cad02a1008e0328007000200140118363007226c203cc7eb13c500e61ce807d007101960038001000a019403c808186c6182c4f14079933e2a6c517823d025e01e458292e501f218f457f8abd0b7a0acc77a819c80f31ae4360876d033a2af2032c001000e00140118363047602744d880650073287407c803913a9019635c807d10564e349e1934d02521f3c50c83b50d32467450283e51a09008e4cf8a9b145e04bc03e8b0501f22bfc03c8abc8003008c0028007017e181411d85d5049200040a1839d195a081a000c005004602fc0008363000a26c43028065143a4b9431e815c80cb181435c85528047001c002899f000217541248a9b047a008c57281330286382440c8acc8047001c002899f00021754011921d058e020c09f860f02ca196a011c007000a2a6c11e85d50492000400380050baa183c566840d1da500060008171000a14741b1823b13fa275419380a7077a0c744c54001800a05c401180a7017e181400385d506c608ec12489b1060a3b1c040870b0812346c05d82d520b201946d782171d9e3a6420380011d9905c600385d50c1e001c00285d504922a6c11e8cb3133e28bc09785988047008c2a141678d721af4582837d15d505761b189b113aa0c1404ac10725c5008e0028095013a029c00385d50c1e008c1be8827012d02fe1b18a1a814f0d8c4f14023800a001c2ea82490c1e008c04a8097013b0d8c507409786c6286ca0789b0812b001c0028b0115e62b3424f899f0baa183c1248a9b047a3b3caad81711a361f5c43e4075855a52dc33c4063a3e21a6473240498d72113a014ce050522335a010c38702ce0d5a006c28505163362003c0050baa001c006801b004e21d4482888d027e04bc048801b012a00a404985351196093c0748e031bca12a41b683951c0d0036003800d000a008428a839c8073286403c898a80430124002800d247214dc41586e50f7e3e0c01c802100c601d41de8e0080eb08d4093404f83523caa024c005000e00340248129243a0e72024c0050baa00340039239007214dc3728f830042012404b80630a4e201a024c0050dca3e0c0108063077a))))) (q (q (q (ReplayFast.packedGroup 6 0xf1c002862d0b3a0e441349494800f0034055801b00c2050c1ce80350d7201242e1856f000e0e641c29491036a3c1c00a80f1000603ac0378363131500562e194910ba60b142da941d053643542be80050692038423580a904a1001e00680ab003601840a1839d0092085c042800701f601dc00180eb017e029c182806d19b1001e00d85c3001a02ac0308143073a085c04294910ade00d435c8393036a3c1c003904d0192001400a40078bda001c1da8ae5159a20648bd40618b86487416384cd00c218b2078d36f0c6e17b2075ca2f013e2b6200dc0ab001a0004086801a81d314ec01d40ab804202aa037c8bb00de131c4418b3c80df03a404f8c0700de27ba074c9b1165e01be293806e815700340009239193a30c435c8a83015631ac09b882b0f7e03b450a8527112e31f4059c343031a3c1a055c0f10a290276374812d00f34dbc1554077936227bc0a1839d015e12044c54075833a2752024c0f9153500d658283631439006e0748afa801b006c006800100ea007c01a8367218202cc024842f01564c1a03ac00d0036086c5668b2f014e08dc5e78327085e01ce60a8a69026e4412024c365159d00d61b28ac68037008400d800d0002308a00dc0210002003400d836713ba1e84354821b003e02e403b8c0e80370034010800118610036000800d003601240398075006a01e4138836501d501e61b28367133101d61b28af080e700840248075003600041b38073141101d6024800d00020084643404980920ae40248389013a01e400d800d00ea137204ec0790092006c006800104e2197a03cc3af0093006c295801f0002012403c94af0e2e10bc04e8bf510a20d6204ec72d0036007c295800d00924c1c1b28b0280930084358804880f3006c29583728093006c00f800d0002326c35c86a906ce284c03b80b918d1006e00d800119124e8c93c805900922bcc2a4824705960272024c26729fe1744a6e8710803701241be80790092006c13784d5018308b493c4079803600045a4823701d2327435c8bed085e31ac16b8a828093003400d8049057201e413780bf01670e2403ac46322fd012603a801b04de030402480ab8a3a02ac4a14049809203044258111016652e4089856714ea311c1c08c5c8227212ca5c90810932311c6218a6b00622f52088c01b00ea03041b1826f02264e8c0889278822728144fe8a1d131600c44ea4111879e001416582468183006c03a80c1044a0d8c42580f9140a28744c5886f10e627544f782370ace06a424c801303da209412d85a51b020ac415783030f8e1b1c26484cb03fa0eec2a7847b1f9501d6000801b04de31f40748c9d06c601d463583f117da2a0c018c137006101d6000939d1a5a235c38e81eb0a1d0126006801b04de328c05f8c8300ea31c428f8bf718e22a249858031a2d6136a00dc01b06fa006c000803115f62c1435c8a2f00922b9428f84d507022b6454d8abd02222bfc159882526a6454c3f98699034e1b1431441118b8a09aa024c00115f6006c024927881c74e94a0d82e4809717144c140318042000464e8031000231ac35c800d19320c6c0938ce504ce08d4025863102a22852018c00d000200c464c401b801a006c07182b91601038e1d7801a80f300041388c988037006c0008afb145e2c14575856700f2038c28f80c115c9038e575884b0182111457240c1892249e203cc40d133e3e6c0ff812f0fae1c8c7cb8abc8037003400d80211096000464e8c99063654dc03c88d707e101e60008c7d19320c6c2b387fd0136420441b81fb092e01e200dc84b001a0cf400d80c10a3a14b44a1836b143626c405d8775063649e4a4d89ef0eb6262c11a80e303da2c8c00940c18182321450e8a8b24f207fc0978bf9046a3e5c392819c8183212c3728f830222281453a9279025e0302088c7fd106e1f5c2b391a3210207ec24b80790636286c7cd8a8880f30e641bb86cb0d9a1a3c31e937d00f1006e0008c7d142a3274296856717da044c541400d801a0d9400d407580ea235a04bc36313dd006e00686110002025c00d8c89168608dc08a837d19221ae40884115846e319463a94030d7a044471e8a7d0aca2f9c09b81a9289e155a088c30519223ca43fe82ad101250ec31e863f2a3e323200dc097001a006c1be80010c22127c0888611022a127c3088b5102921ae48e08d9503f618f431f84d50a722d3208ac537281d006e24f800d0c22006c972863d104e365200dc00d012e212c24f8611281e212c5a8814900362cf207cc3631361025e0068097085e0272024c4cf0091025e00680f9085e025a088c26f04922d2411b8305196646a204bc6110cda0df429b809681f30034137866d01f201d408a40f9801a09bc00084cd01d2170c14d84750d46091c2f640e986c62852048cdc5102e1fd43be93ef0c7e1594383400d801a00040488af315da007c1b3899915721afc0758e3d06fa0fbc2b28ae901d228aa075c01f15ea4c1c28e80ab830649e2048c00d0122008405540e98a3a10da055c01f00020d9c504858700ee322c1f89306812300340008021191101269cb93cc801b127c006852b009238f42b285a11ef24c0c3eb40498122003400f93c7295e0124217852b093e4f1c8d487fd1b2a4c5c840901d295e22cc4588a9d15ce0c0418387d72a9a075c347816b0fba4d4c870400d8122) (ReplayFast.packedGroup 6 0x1ae403f89bd1e0e0b0c0d3916d137501fe35c882b0e521b947c1835f000226d40ce81a9026e09b44dd401d80f200041af8977109a212400480e50306165c8c589b5064e007495e86a900fe26f407489bb098e04dc0a9407f936a268c4e28115138604940f98090803b000403c835f109e060c00480e5022200749d2807f137a10842bc8577021a3bcc33782f50506053c36b407f80f200041af89a3136a25dc42781a922a60acc21989c280f30d9c00084a7002e028c0c2812f06ba2d8c03c86e9015e027c5c2818717620444074801d01e205ec064857506863bcc03f40c981922e7c1da9075035211ba0bdc527017102be0008b63030a000c0d98f6d03a20b0c29d846d173e06a46cb817b1af101e600084a7014606140cc81cd015e027c10b8319073201e47d79217036506660c2835d0002129c0978b63030e2ec407480f10d7e170c2f280b9076a149c8bd41878d7e08f40cc40af8002129c0c280af039a027c0d981bb243a1d740bd8187216232f20e6c001275106ee00081b3243a14ec3ae90b1199a05dc6c341b3873a1d32051c363000226440514079815a01e20d7c2350bd1065630180b8831b00040ce8b62830b0d7400083671499060e0008991053e271a0a8c65d113a05441394171876a21ea0b3c001268d0596000876082bb09fc87a415191720f84285832c82671024099414780022e2c1af8c6482670c8430b9482825b4e6c572404980922bca093c5910da104762a28448823303cc1024047808e163208ad15508760182089c00100124ec2088c4ad0e22128a086c58f036503ee356837905b902ae35680aa81f30ab4443855081e300041ae8b9281db293409b8b9281d704dc2f840e580024eca071c4ed07b10386000830c81ab000400b40d1977600245d740bf85060bf2039d47500e502cea2a8a1c80e72bec11b8b4880d702cc00080b9015202fc035815b06be49e45838b670486091411a8a3d11b2086c04f801303da203c3d586eb00e6125c24e867516da00348108b690a3a078a039c2ad08ae1074868812516e2188433b406b965e01cc05f8c0700022dd4059821b00d60d0406884b91852019c415872901aa0e640fd80fb289229a428e809f1b021c9c6c283b5182a062427e40d5843602cc05f806b01a2203c375806700e60bfc33d863d01aa1b4c61e40d58c7a035400080b30c7e170c61b827522a90346039892100022dd405f80a9017208544298319179e0de461e80d1097a53ec14140d1914e160c072406b80e6035405980bf180e00045ba8325124202a405c821b179e29a404f880f104a36743d5877b186e432472d806b055a06a420e951f184245a42478c29039a214a039c0d5016602fc603800116ea0c9410d837700e630a45978a691056209404f87ad0ef645a420e8bcf00d73674864806b186d01ce05c837700e637dc61e407381720354059800116ea0c9410d86ad01c201cc8f482350c7e0342070d44d29dd01ce10d807281ab00040ad40bf8002056c05f800101aa0d7c5b48a3d026e086c3728f8316a605040ce40d5817e3054534813700022dd4192821b01a71b947c18141067503468aa8c36817f0bbc05cc001085600043738b74816730e400082f88157003c1bc92f4815302a4053c001014d02a61b28001059d029e5ba835b1599028ea3d8ab0806b00d430d8b930a462ea204bca45013e2c3a042c185162901de11381de80df0004004406d8876135487382ad230a069c8a98b6280d70ab48684061a1a20f8c7ba4043a31a04a401d8c8900861fa43b68258808706544ac84cd0e1a0184019804309ea0ed401d8c89168608f489c946123920984646864b0e7501868c6813b141e00049f4404380862bca024c35b1751010e1ad8001175100d630d89c6804f531c3c9401f9db626c2002c02d003a093a000c01f0002009c18480048003009c002800111420d944b04027800a021c06a80d304ce009c10a803523de4f7c93483df247214fc2db88d51f3219acaa3918102520c8c93c831b27461a2403587f1046a0ed424b841b0f461d9419d4035800a009c133800112c248e4a4c825312c60ddc919402784ce001404380d501a2009c01a91ef27be49a431e83df02c23e64a4c8f2506460ddc1c480a3083249e418d93a30d1208e411a83b5092e038c77f851d00862034491894b082e24fa01ac267000a021c068800111f625844a786bf29320e244b184190d5200d2021c93d063a223201ac0b91265007e0028035000a007c8f780d501a6031c13393df24d251cc18d866b07120dbc71e4035806a0d941b18874806b21141b388ae803f0004002886906ce258200dd1071435005608c8e6b023247dc6f6400d8a821a0421386f0800f150405d4005800a0034086800501da0032002c00d2472001c00294af0d521ae400f901d00020014003811d001a233c0308996800f001c059800c800f00840038005001a000402186a909be007c2cb8a6d260e14a44328867130a280c26389d1064e054a003c021000a003400085150cd100160069239001a02ac086801b01560034030800724f24e8c7d3805907aa00141bf4007801a02ac00d806102860e7401a86b90092001c17f8015025a000c07580bf014e18448d4849b012d0056204870b0b8600142f68fa722823ffc8e681b508d611a478384b310e21122002c5c3079e)) (q (ReplayFast.packedGroup 6 0x23e3b681690d7e1b02046c22f003628541e5808b046a21d403a81290066134c27d408b8036455450a401b82d200044e3898b011628743968a1b0d7e09cc2b2808d13de26c402b808f035228140388a0f003604d4473851d037e250a047c65d0da60ddc72d87810ea601ec1568e86811b022c50e865d0da60ddc139856513163a1c0bc912d055a281420e90c903524562045c72d0d72175400f86c10eda175403a8129073a05fc7ae83b5252102260008089011602341af915311a10226445818712ce023c49d86bb011602248b6408f911623240c38967030a257c045808f011202344818e8d0f021d4c3d587f903060b443e68628830b061c4b381851191061e44588c901160224046890325de1e043c187530f561ca4973915f12be24ec0c187c5031d0616044808d229a461c9734183876a023c044808d25ce257c9b383cb125906061ae8180804f3df4013418182d60052098c131248105fe40380b8821f20b431281270cca043a0bec6bf17b105ee296844082ef047c8a54173826e291a0b7cb1100122c520b6c001176105860b0807726661a9a0b4c9d500020e6a0afc379282904660ea811881c70e9c07140078326001a07bc00101ed055600093e28177064c05d40db8112036a0a9c0012675053e0b38b0082870ad4307412f825e09bc1b280a6825f01ac000812f15424654329812f000201ac46c8aa116a60c9c00a8041147a2dd49d28b6d16ee49e411a814316d252d430441438a4204dc18e833b076a1db443d881f1b8904be035835f064a2cbc5e7892105721cb461e88eb186d048e1068618821b00042f7410187320a24109866681e31b6491394c881df37dc1c740dd80020d6c5dd40a380022d6c1af8be680c3364403040719bce03740388217048101c6a7680dd0af201c40658ef304e6028c110407180e203743714071a9da15e46f3810b00e103762bc80dd01de53b4241820881df03742bc8209091e1ec201ac035162903562de90ac81931bfc92040af897232a2051c7d5221d02461ad8b9e80ff22dc50c4041803a094c02086830d1212dc06a84a100fe0e62020c31b06124e8c2e192790082024490e94b50031024602c8fa707a9010693c807f26f612c490980410122119c218848d0af611541bf409189623ffc344407f842a007203cc5c70bd5016e0008bb6806700cc0c1405793de39744c54041a99a48aa01ac23d176100ce0b580a2802b00740008033002a0d9c5d44015802a00dc00a8001176200d40198041177600040c2812f094e065403e4041800200cc00a8bb1006a1ae439684a7176e4bac36087530eda1e140008185007a2d8a01ac015000200d401b88f3057200540008037176200d40198bbb017214b43018001051e2d8a01bc00100124eca01ac00127c62efa012cb87093a2ef200ac0350066007400080a3002a465418d86892936122406383e705723eba00ac033006a01fc00e8001097201ac2968037004a010400a805b1c4201e402b90b10302032c7e98d5280b705fc0be8d530e123aa200ac01d0a8606c431b805b000252fc0c2801503ce086202dc001019605a408f87ae8083007400090f50082016c84784050a12055202dc05b1e06374c2288f1480b70074000850902aa4a4c2d4901680834d440cb85430a0613842054025803a12e40198025274601347e98101008206c402d8e3702de37ea02dc17302fa377a020ce5f02e63aa2012c01d097200cc03f805b025200940d8804100f10096035801d097200cc87a815526a23934012407f80020d9c5c2407980023aa471081891ec6397c0bb863a806f12642234035803a00d4019806b0a5a06140ff822524f2050c09785431c4a37f47b2909f263e33742098e20806b00cc00e8001030a028c8ca831b28361a2425a90531fa651cc2fa82252746050c01a812f0a86117470d8cdd1c4a384c70f803701dd00ce00089c7136e00744df803300f2041c4da40798a5600244e08225137201e4092860d0e5a271203cc84f260e272415c88a5138900ce00e8001006627042a189c7137626fc4db851f00f20c4c4e38cb910a209ea03cc9bb137e26dc28f89c50c1a32e49838277139100ce0008009138d00760008079003a271c00e8079131601e400e807f006627bc0c1918b064a007c04892171362287435c8a15064a1b947c187e3067604a44f1880722720ed48ce8a050df62752048c01d00f20e7419d876d01224e0450e4091859a05b4360407f800201e400e803313de060c8c5832500fe4af44d880af1432140404840af90ea10ca048c01d00f236744ea407f93aa1afc50d89b10d5a0de437d8a05022a2864a649027235900ce00e80791362112c00e8079013e01fc04e81b30122286c0198a150636112c4f183b9015e1a2425b907520ca07e2057c2ab09e61c02019c31b013e0074225809d036601e443a8689232a529c9d294b5096e0bdc213803313aa51cc84d872d27460aec0918a190f6620743ab409180fe027c00e844b013a06cc03c8091046a007c8aa89e309361c0c50c86bb1b010246336809f003a01e44f1849b01222854403815e8123027c03c801d13c6126c2e18079003a17944ea83b50d7e239a03fc01d00f20d6c4cf401d800201e41af801d00ba26e49b78ee700fe4af490b897702860bac4dd407f86be01e4000801d13720174773823512ee) (q (ReplayFast.packedGroup 6 0x170c93c85f90bee13fc81485050a2206840654057824a135c31e85c30bca0ed480e822300d61aac02b406980a201b400b800500ee049c23f848f01b901460368017007e01449ec812680a309bc00b8077000a03e403681b9024a03fc08481050166014427f80ef048a090c1cf8111023e527403440efa4f203e2059c5c301f100fe8c484b5007d014693c80510176090c08d84ef291d01de0a880f880db01dc1c6838b00da0004077801c80ef4404036c00101f2040403692790166090c00b807724f2171c2f18571019501de07c92790166090c122810100da005c21386a70666046c4b8800511c601ac8d287fd0fae49e403b8125203a1aac081810711ba09dc2b281650a7a29e2083c6ab0d1a028c58780951749040e5c1827716f9040600280f924f20adc2e2863306a200041d9406d800a03e493c8235024a238c4b8800100d61ff43eb81010c7a1b442b2806d028e14ac46e8277188101b609285250fde407434886ab16f601b451f410191c60494080901d0d1a1a3c355805722fa50c41e18b09012a2e0202bc05717210406100852500ad02ce07c80c5000a03e493c82b71f4e0d444718125000204340fa816701661ff445240699282150c03440fd8daa125436940fb80124c2207cc001000a002407d865d18f203e407e877f07ba203c3fc86c10f0a0acc2bf81e881fb0d7c0b740fba12e03e600280010012190402982cd01f2056408940f9824a104480e86ab02a609dc5d140dd87661122002c5890da2037426a855d0daa0e3407c8005036903e61c680dd0aba456c1c8909b0546044a06ec5c30629032e0c080148113075416d81190e660222062c3090571030e2958146817f08a4aaf859309f100ee01d8df7018500ee0be88250ef61fcc05f803b18de2f6419380f124f231aa05fc0bf00022e4a05fc03b127a043c06580cd105a0d6c572835d00363a1c79780be80af0cac0a3403b97b2041c0008181106e2e4c00d80c518e600ec02b82ed069a3172062c23517b20c9c9748753172603140e38c6e818b24f44758d9d1f0a31cc1bb82ff02021b4a010c93d0572090c8c49195009631cc35c8b39127a31bc36087850042208c5c940c3830227f2044c089018902e61cb819b0035029e3bd87c7035203e48a84075800204bc0ad406d826e11c419d40578d720e0a024cc9d150632240908bec807731cc0a380fb17b1002e1b2800106b62c54000803b06b60d8c00589c6807709bc000835b046e01d401d80ed00ad00ee1ad8001149a09bc053835b00ea000401d8bb10476182c0d68bb700da3fe45c2403b84de00041618049014e0d6c03a84cf017213ec1da803a817309bc05c80758d7e01d205cc35b00022c5411b812900af1b947c1818c80770f2c5c284991b022c52005c35b020602e435e826f000204b4061813306ca029c0058ed1099a00ec5c28a4d09322c548b98d8080170d940818001017209bc09680c30266015c58a80a701ba0bbc07e800b0c9a0ddc5b194a9176d037600080b90d7a2e1424c90810ace25c45df405786ca01ac05c826f025a030c35e800101ba015a099c26f0226029c0008bb10c1604cc094918d01d904ce35e8001176208ec103412d84de040c0228113000202e45d8823b014e182c35e8133243a03b40964133808a04a4096c1130002081c5d84045842a010403593690b0215f409681a503461c142888045026612f417788a3254a17b2099c2150002033408580ef073101160a588a3008904b681081051f4a437c2f64103817209bc1ad853f018600041b2835b04de147429e8b93025a002c1bb8b6302062932096c35b06ca09bc07ec001177e2e4c526803100e90376308849f281a2c52061c001021a2ea205cc35b00020d945cf409b864a518a04ac3270f39024600093dc811f00041b2835f154d022e642800127a5005600a835f0035002e1a3800a8053022c575400b8daa024403a8e83104e00048808049005207ec0478aeb145e06a412d80c30016026c262812c811f209c000808b06b6293412d80c301361314094939901d900a6741803308da024403a88270002005c047805707320bfc38584090da618f417881331de203f404a800106b62c5452682370dca00a47c182971982063204ac82715d628bc54d83270352002c04a825b15ca131434c853d09ea13dc9cf92830dfe2bec14a85f28123440474183650da61b542b280b30122197409240b3800204f2048c00106be2a9c5108a9f111e10da047c0330002005c03f803e81170004048407f863e23c203ac00116c60d6c55e405781ba053a00fc181003705fc4f7801d141e006c50c80b9142a16f402b8a1d003e281403f80b30d7620948c78f370f8e1a3c2a782dd06da05a200fc01b143202e450a85bd011e1aec26789b1003e1b949cf8f83066e01d202bc08b2246107402b408b803605fc03f80578036286405c8a150b7a05fc4f7801f011605fc02b40b9931626c40bf89ef003a283c00d8a190d7602e43bc93a282ff023c0bf8225142905fe00d8a1902d21aec4c5880f0d821d4c3b68785007a26c2047c01b14320e7435d86c10eda01d411a9279003d023691187ad22d1022e22c83b913c5006e0b4808b046a006c1ce808f0339006e0458235131605a435f801b142a1cb450d808d13de26c402b801d141e488c00987ad055a221c8b4408d811a) (ReplayFast.packedGroup 6 0x1c3fc877b02f2162464a843903d100ae96880068047176415280e3216900360388006801300dc00f4005801201d4011800d0082001428e8069017600aa002c02300120034065800505de00ae4b8802580821d1a002c03306be4c1c0028316801b00cc0048025000a00ac018800d06be4074983868f172a21448f8400d801a0894004403180120034012802300ea147429585250176051c1af83430ebd00ae0028360801b00ac011800924f2090c1228017001a0094015800517ea00cc03a84b9006214ac1af88c3174a2df45d5849b07d100c60028bf527ee4074983947702aa2e1c29e849b1e3100ae0128005006601d4015806917ea407498386ab008900ae00485c300ea00cc004802324f200140358215048609142f283d5075200ac29f8161033d0096004802323de0094018927900ba1714030406b830205541af87c913750176121806b001b003400e4031804a00240748033000a00c402e835f062d017603a852526e100c60048005004a1714019818100ea4c1c28e852506be26ec81082530756143405b8852804b0d7c01880330046002403a80250a3a14ac03480bb16fa12e404b849b01623752022cb950fde2e1a012c025001200142e28033260e2e549918222804b00241128009006612e49838005162e2eac5c38155004a02c4527809f0a7a374a018c0090b8a00cc03a835f1186179400294770d6e205c3dc835f076a00c45c88951149500c61af8ba7000a2ef41e580308067008c0048075010e183435a8125117a21ec0658235048a090c1da81bd06be01140198ba6808b0d7c00687151722141c18e4033800a2ef401982251722011408a8006808b4c44956841d0f6e45e479081d8806700145de803196262e0c0628a4a804700c49a28023000a03dc35481250d6e49f440b4031804601d4018860d056a059a011c009004604f2018c005260e03da011c0450065002600480e5000a002403b80230062133c02e876f0f6a0f141af813117660494328930480ef008c018800900ea14ac18593088063008c03a8031107e01a2018c35f0046002402e800500ea2ecc5c6807706ca2aac048831b0062159403f8125105d01fe21d82650abe07bc144403180120d94555805d0062462c5d14031863600140048bb30d5223a4018837700fe0e6414481fb028a130c06f873080631aa49b28838804700240028075000e008c04e806901f64e541af8a47171a00c45ae409d8012008c02e8075042a14fc8c080b30a4a4db2011c00500120274011835f000e291c5ae882b03520b9a059c00500120d7c0488bb2813b01740048005000e01d43b7853d013a4c241af8bb32046034204ec0090822045c00b8009000a001c1af8b11148e2ecc5ae8ba3080206a42b3837720e2044c74a8bad063614cc144819081234c1c1af860d01a10176004807500ba13cc048809d0a4a0d7c3808b8c813b0d7c004800517661ae4354901d0c1a0272048c009000a01d4048835f17462ecc35c86a9203a4f1c04ec1250e5a0382048c009082201d2023c609019500fe023889480530ee403a40278c0601d2008c49b00e9001e0008075000e004463e803f0c06060400d80270f82001c0088c7d167a08f44138f5c804f001c0088c7d14ea317401f80750c060ef4075823d167900460038029000e007c0038011188e2e7c53a82ef18ba04dc413832501a500460038b3d14ea00fc336844b013e004463a849d104e12e46c083b517c62cf487a809d004e32041598db88023001c53a803f167a0044425882b0f5a4cd400d808b18ba023e37b807481171cfc38084970455004600393351bee006a003c03f000e001404586a90d721ff440b8075264a14949ea4007800a022c01f800700ea1aa435c860d06be0372003c07501660244002808b007e0d7c586801106ce0d944de8007154d004630686b900ba2dec11a87fd0936004c40494230cee0ab40088b9a807f00fc0478c83001231ea047c03f011e030c63e8a7518ba2e7c19280ef167a08f403980ea81df29d462e813700ea182c1de8aeb063648ac64094631679033e1df85c904c5023e04780c3807e02460048b98811f00fc63e8b3d047a2e7c192808f0116212c35692eb0dca1f947c1833b025202443968c80812316f48e48f33076a1e92047c949057100fe0478c8301222cf45cf803f011600a48ca80cf0c7a32040558be2807f252401f80288123010463a8b9f14ea311c0488c5d104e0e0403a4091808231d459e8c4706ba006c4a48971109601d41ad849915d6360493c8243076a52d42b8408f800a022c047809106be01045218b97161a030c5bd408f8122001404586a90d72010403a808f06be049406ecb970a564072047c08f019f1714a6a804a8187030c03a80c58d7212646c08171260d030e295807481670d7c521400389fe000a022c53f008902a61ff807480ef05cc5c6406f80de51b2039c3bd00e901b60898072809717142f38243232a012c8c4405380da175402983bd000a323409592fd17e60cfc11e8b4c80db0014637406b848a49e2034c5250185015e11e8bec80a3032c1098001002e043a002c00100da005c02b8051027a03e4036801700ae014403b8125000a238c005810d015209dc062814e80af1a742bf9101072612aa028c05101f201b4002807700d2033c06e8f7b002e00fc47180570da2)))) (q (q (ReplayFast.packedGroup 6 0x27c0614023810604846fb8023005a04dc04b86b9010601943608785007e006c0078036807f020c03286b90d821e143fe8837101e1f9400080ed06f2346435682ad2a7a18f4a8f803100e608f40b185de805b04dc04840238106019401680c50d72014c011880f0ea60bfc059803f03860b4c023c235047a49e4018403f81061ae43608785102200de00080ec805b020c6fb81208047020c0908df70106048405983270d7e214c1bb8065018a3674360801b0f0a000486480ed055a083c745401d8102042200cc023058e00dc01683c90046021c00c810b020a007412188348033006401b83cb005a0f240118087097a121424485fd04c20076340801c805b00dc1e5801900461ce401694ef090e12f4066803f205a170c2bf8e4729d2122a01fcfa50796008c00c8497076a120c69780b508be40e40ae8739021600fc105817a806f00dc1d2845d07ad00de01880270032183c01b90a3010e2a04321935b1c9e0ccc7234037803200c401180f300de00741e28087076a15042e6918d025213c4316809d064a518c19d801b0ec618e40f0877b055a038468c80ba805b0074011c0230032129425c84c1020a13343f6860f079a42d415540238196121424380368033018400c8059009a1cba00cc001004600642e1864e80330004011864f29ae008c030808700820f2493c907309761c44082801902ee02e2011c3c500c2021c0118261008d008e043806107960f144b8845d1a0a2fd4018801b0b7a00b439d867f099a008c29e80bf0545008e1e59075027e008c27b402d8062021c0168609076a1e9c856406d810a03aa030c97100c200c403a80f90d720ed4036817d08ba341406ac0d5003505f6030803100ea125c1da897102f703e435c808d811a022c6c0810882cf059c41d816d00d200b47254179805236020bac16702dd05ce03b856525da14740db84f5285605b203ac60b00e905c628f8074800f1574003416f8abe001a0b6c561000d05a62b1800682cf10ec00341658b16001a0b0c575000d056e26a800682b3127c03a415782f2001a0aac61d1e5205040184153831e0ed431a8074829f13342e58156829b02dc19d414b818a03ec1bc80b2828b4ef400d40f1864e03c205bc327064a02da06bc6d10daa18f406b413d8b12001a099c23d022500ce225841d0846001c39a8032806f133429e8512800b001401b4131800a4092018c00500610086002802080af001402b403b800a00ea05cc005017102060028080806b001401a40ed800a03b2042c005010904be00294ac808700140214065800a0192096c0052615019e0028066825700141fc4127800a14da092c00502990486002839c80bf001402f411f800a24ba08dc00511110466002888c822f00144aa4115800a25ba089c005166504460028c56821b00146264109800a28ba083c00514d5040e0028a7c8203001454440ff800a28e207dc005172503e60028b0481ef001459c40f3800a2d3a077c005168503ae0028b5081d3001446540e5800a323a071c005175103860028ca281bf001462c40dd800a2fe2069c005192103460028bbe818b001463940c3800a2f5205ec005164102ee0028bf6816f00145b140b3800a2f6204ec0051775025e0028a5681230014545408d800a2b62045c005153501fe0028ab080bb00145264053800a29c2022c00518e1006e0028001176e014c0048bf3169a00c411e8045150e006c65088fd00b720fc0034045800a2a1c193801b194250b464686c1104a1db4000833b176e04ac090804480a7001402d812b0002014a02dc0050196016c0208c8d00ea0bbc0028a87169a2fcc00d942d18aa027c24c86c11b021cac29e83b5017a22ac140800680b700140658a8717e62d3400d942d193e0bbc62a809f01163234046841d0ede1cd402d4053800a2edc192801b19422d341088f83067608d411e92790061006e0028bf3000a2a1c35f81810036014c5a692230dca1ca47c1805c80a700140958c6f003e1afc646805325fa01fa00fc0051bee007a029c053011337dc0044053800a2fcc00286bf169a2a1c018805324461b943948f8300ba002202dc005191a001c6508a870242016a03fc6e50f763e0c8bd81af09cd01e61e3807880ef133c003407181e60222035c175000d0016000800480d3156c00340618b86179c2a487ae80930edc03a403780ca0fe409b8415025500ce3d9919c806300cc0038a8317da00c464e88fd02d900ce01b8032808b0a340034033806200045d88049000e13540198bed006232741bc80450ab60d142b04033806200045d88049000e00cc6358a83193a01d464486b907023142022cbed0062327421d8c9511de2d22019cbed0062327435c859a80632a0c4b0803119121cdc004403180662fb435f8b49008a326401887fd10561b943eb87291f0601d40bd8a1500bb1dbc29e83750252001c0ce81a9247a454a019cc5116922a0c04f800917da011464c8df7191200cc0468c6b083a04dc8918461000d011602282f30c9a1462022cc9517da2a0c0d58007035241c45a44037907e0022019cc9918a21afc0198037083a459473f85650a3a04d201bc6bf10561eb49e28b488067326435f8c510d821cac24e8007035200cc6c08b4880670ed4019809f169100ce0e481cb03fe04a49ce919280632a0c635813717da1afc23092e9104a) (q (ReplayFast.packedGroup 6 0xa403294a9010900a619d8e71280100760078011046a25c4093876700390046005800f0302005493c803112e2049c0148073002214740158023042a16cc98c8160805705c40188073001e25c40a49329110a08f49c480928053003c4b88127006203dc02980b30dca1b047c187550f0a00f40494011801e49e4018807312e2049c8bd8065047a092a007c00f01760114080801101ca1afc41287c709b61ff441b86c10f0a000404e815b05da00b4408400f81760c9c07081010022039402280f3001e006c15980290352087c7464029827a00ac0ad80d70daa0c442dd86a6801f0384096810101760044072800f008a11840ab4011801e004405d80f3004601140808181002a085402d81a900261c843b187b722be067444b9401013208d428e83b508d201e40c7868b0239004e3bd84c70352029c05c4011808a02ec1938031020200440b08073005201bc28e831c8023011405d84c7002615940084013820206a4011854d0f9600047c180cc801f0114088800301c21ae4360876d009202ec007803100de092c0ce80230025003e001800f0176000404e80e10d5a1ae4360878506f2346413c8060801f006c00180e10d721b043c280f300060384000809d001e02ea00fc03102e201cc00f4037810e006a01ac23524f200d2019c6ad0d7e2094a9e877b0c7a18fc68c83f5003500b60d38565000d00a60ad9229000d0076000800b003a03e2013c02d0005004e07281710089003609e802b00721b52001c00d0d7e00a497488250ff21dec019801b00060acc0e9813d03d1000e019801b0026000c00680090b2e25c4361811301ee017c0134033801a004c0048029006603dc032846102b604f42264033801a1afc00980090dca3e0c193803b026e067411e802f0061000e014800d064e00244b88111025a03cc022809f0066006c0018041006100ce4b880f3001204b4006832700660674000823524f20332019c00d0ec63e0c3bd81c1299204f49f64029820e003400486bf002620943bd805301fe046400581090052006c028810f0de60ddc79581a7007e00aa014c00d25d21fe430f94a906ee00a409e86d4804f1afc412877b0dca1eec40787ab007e05c40249449026a45ec4a8880308b647c40eb80e70aca04e420e841f0ae613143e881690dfa069c74680a0803f009c0314013830200546fb800d0002007c009801b021a03bca4482b3008600dc081809f02820b443a8874f1f061dec3f9819d22a2189c09881a70065010e0868013003600341bb94c90f021d4c0a082b305a2027c08140378c7a1b4a014c01b084600341598e7b1e5a1a6431e80f4803f004c00d8031001a022408680ef05661bb407887fb02061d5403d4013803e003408180ef0d7e25c40098031021a019c0bc4013801203bc0868103013e04c4001c5c50162000a006c181002a00346fb80a2801b00dc0618971017620ac3d6800d017a025c9e2841d0846078400d400d806e25c400680bb017a028c061882b0f5a025c9e2841d04ba1f6c01480310026023c059807702e601a201bc9710176030c35e800d0146127405e86bb003600dc96b80b126de015c6584037812e00dc4b880bb01861af400680a3093a02ba020c23d077e0cec9ae876b0f7e033a017c6e51f060cec11a8152805b1af435d813d00d6006a00cc02d0189004612980ca8013010426691730032000400880310012009c04e897101a21ae401a872d01a9006600880090062009c0008019003646340948841059a1cb431e80e1019a0494356876306f248d200cc043002200c4004802701e600bc26684f500324622021c01100624634094809a805f002400080110286006c018807500fe022c266918d09ea04a41da809a8013004401784cd017e14f4004402f802200bc24b80a90086485c03380830011010e054802f092e0044018807d0102032c3da83b52786010c5fa407d8e7e032a021c011015214f40178497000213340338083231a010c8fa8533011900be03e802f01961ed422e87b5076a0044018814f028901f601780ad097200444b88031014a0ed401480df0226002414e807c815b0004008870101924872054c01100121ed41da8011014b00c49de80938e5a006a017c02f002200243b787b5076a00c49de801b23ea14cc041853d099a0004046873f0085023601893bd0036049c0b386c10ffa3d743c28837006a0154a758091009e0372041c0110f6a0ed42668031277a006c8fa85cf04663a1a02ac031047a01b2017c4cd005e032c29e876f0f6a020c09d83a500d205b40b281b4805f3b3c00880310266032c046802f1d9e004401880291e0a0e8c29e8f191e2202a46aa80ad1baa004401884cd047a03fc02a8e230316145a046c041010700440414055838a070c7558e9303ca0292008c011008314f40654011a31a032c93c87b5099a0154177813b0792010406082430e22178406c936f01d2024c06391ef023e046408a84bd02da006c04f801108463732020c2ef000225c401282ef008225c43da83b5024e002c097808c81f30cec005832500fd0336018806f26c6027205cce8d003502d668c815f010f0ab41074013901e45543d58235278a22440094085812e04dc059403f809200fa041c4cd0e250206077815901e50186a9e80e080b305c401d8148809b131c01d80f6807f05c49c94037817a) (ReplayFast.packedGroup 4 0xe06586bf0d821db41938003000e006407580470675001e00186bf104a1dec3fe8837064e001c07b800102963674008801a800f00040078007001701741bc8032800f1afc00786c10eda0c9c09b833b0002001c00d863f1d1600d2003c00f064e1afc09b802f003d00161bc815f1a3246b401b40038d7e20943bd800d000a1594001816b0d7e003c412877b0f8e1ff43eb85970cda01342a6854b04b6107408d80ff00160424003837706da03f4369863d002a00c400b801b084a055403880590b45005e33183990de6129423f40158c7a187432e801a800f0c9c8648d9d055a136400d400580061afc412877b064e1b541bb8f2b002a00c400281a901fe36740a8801a800b1afc412877b1e56069c864859702ea001c00d800502561314a54814922f9005635f88250ef61b541bb90c9055a0054743801a802b1afc412877b0daa0ddc79581a721921b4431e880f0ff2187c2de80950c46001409580ff083a11840b74011818a02d407d400f8002003c4b88127002208d405b801501da441200ac00f0e5a006c05b8011001e0054124823512e2465431e80170676019400c80ab0109005e0938766802b0004007801d2312060400a804b274634bc1da91950cae004400d8021063608d44b88017016e009409182fb073207bc0fb837702de))) (q (ReplayFast.packedGroup 2 0x209419d80550026016a008c0050d7e20943bd80cb009e016a002c6bf000600340008007104a1dec3fe8837001e034c07186ad000900360118130800f032c0038df70d7e20ac39488250ef61f1c065816b0006051c08b8103098e3e5c0e981a9009e23d42a881d505c245b423c80da800f1afc412877b0019) (q (ReplayFast.packedGroup 1 0x844000cf8300020532002c0030282015a001c00f000600340038001000a002c04840058196001435f86c10eda0c9c001800d0002001c008814b00da) (ReplayFast.packedGroup 0 0x240008003017900060028007004e000c04280010dc9001e001808501ba)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36292 : (runProg 6 (evenMask 217) (s36292,get4 s36292 0) p36292).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1.H2 := by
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
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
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
  have Z2242 := (m.sepC 43 (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2687 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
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
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3914 := (m.poolC true [26] [2, 4] 0 1 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3989 := (m.poolC true [11, 26] [2] 0 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4009 := (m.poolC true [11, 41] [2] 0 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4021 := (m.poolC true [11, 47] [2] 0 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4025 := (m.poolC true [11, 49] [2] 0 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4181 := (m.poolC true [19, 59] [2] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4185 := (m.poolC true [19, 62] [2] 0 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4321 := (m.poolC true [26, 35] [2] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4489 := (m.poolC true [35, 49] [2] 0 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4541 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4581 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [60] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 39] [60] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 51] [60] 0 0 (by decide))
  have Z6115 := (m.poolC false [9, 17] [60] 0 0 (by decide))
  have Z6171 := (m.poolC false [10, 12] [60] 0 0 (by decide))
  have Z6383 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6395 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6683 := (m.poolC false [39, 51] [60] 0 0 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h26 h28 h46 h54 h64 h94 h96 h100 h107 h115 h116
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u90 := (R u26 Z1288 26)
  have u92 := (R u28 Z1394 28)
  have u30 := (R u94 Z1500 94)
  have u32 := (R u96 Z1606 96)
  have u43 := (R u107 Z2189 107)
  have u51 := (R u115 Z2613 115)
  have u57 := Z2931
  have u121 := Z2932
  have u123 := (R u121 (R u115 (R u107 Z3058 107) 115) 121)
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u94 Z3199 94) 126)
  have u128 := (R u126 (R u94 Z3203 94) 126)
  have u122 := (R u126 (R u94 Z3206 94) 126)
  have u118 := (R u126 (R u94 Z3208 94) 126)
  have u110 := (R u126 (R u94 Z3209 94) 126)
  have u93 := (R u126 (R u96 (R u94 Z1530 94) 96) 126)
  have u86 := (R u126 (R u96 (R u94 Z1541 94) 96) 126)
  have u78 := (R u126 (R u96 (R u94 Z1542 94) 96) 126)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have u124 := (R (R (R (R (R Z3119 u92 92) u116 116) u122 122) u123 123) u128 128)
  have good : Claims4 f s36292 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3823,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z773,Z4876,Z773,Z773⟩,⟨Z1828,(R Z5657 u100 100),Z1828,Z1828⟩,⟨Z2677,Z7081,Z2677,Z2677⟩⟩,⟨⟨(R Z190 u100 100),(R Z4084 u78 78),(R Z190 u100 100),(R Z190 u100 100)⟩,⟨(R u28 Z979 28),(R Z5044 u78 78),(R u28 Z979 28),(R u28 Z979 28)⟩,⟨(R u7 Z1997 7),(R Z5833 u124 124),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R (R Z2925 u116 116) u118 118) u128 128),Z7342,(R (R (R Z2925 u116 116) u118 118) u128 128),(R (R (R Z2925 u116 116) u118 118) u128 128)⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z4414 u93 93) u124 124),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1186,(R Z5190 u124 124),Z1186,Z1186⟩,⟨(R u107 Z2217 107),Z6772,(R u107 Z2217 107),(R u107 Z2217 107)⟩,⟨Z3378,(R Z7806 u116 116),Z3378,Z3378⟩⟩,⟨⟨(R u28 Z563 28),(R Z4743 u78 78),(R u28 Z563 28),(R u28 Z563 28)⟩,⟨(R Z1578 u32 32),Z5460,(R Z1578 u32 32),(R Z1578 u32 32)⟩,⟨(R u107 Z2434 107),Z6909,(R u107 Z2434 107),(R u107 Z2434 107)⟩,Z3594⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3866,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u1 Z823 1),(R Z4906 u78 78),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1876,(R (R Z5685 u100 100) u124 124),Z1876,Z1876⟩,⟨Z2735,Z7163,Z2735,Z2735⟩⟩,⟨⟨Z268,Z4168,Z268,Z268⟩,⟨(R Z1017 u92 92),(R Z5090 u100 100),(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨Z2050,(R Z5871 u124 124),Z2050,Z2050⟩,⟨(R u121 Z2961 121),(R Z7442 u116 116),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4508 u100 100) u124 124),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1231 u86 86),(R (R (R Z5233 u86 86) u93 93) u124 124),(R Z1231 u86 86),(R Z1231 u86 86)⟩,⟨Z2254,Z6812,Z2254,Z2254⟩,Z3451⟩,⟨⟨(R Z596 u92 92),Z4767,(R Z596 u92 92),(R Z596 u92 92)⟩,⟨(R u1 Z1672 1),Z5487,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R Z2475 u46 46) u64 64),Z6941,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,Z3651⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z3976 u78 78),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z887,(R Z4956 u78 78),Z887,Z887⟩,⟨Z1919,Z5714,Z1919,Z1919⟩,⟨Z2829,Z7220,Z2829,Z2829⟩⟩,⟨⟨(R u7 Z315 7),(R Z4224 u86 86),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R Z1072 u86 86),(R Z5127 u100 100),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R Z2081 u100 100),Z6716,(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) 62) u64 64),Z7515,(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) 62) u64 64),(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) 62) u64 64)⟩⟩,⟨⟨(R Z488 u78 78),Z4624,(R Z488 u78 78),(R Z488 u78 78)⟩,⟨(R u28 Z1347 28),(R Z5295 u86 86),(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨Z2281,Z6863,Z2281,Z2281⟩,Z3501⟩,⟨⟨Z654,Z4807,Z654,Z654⟩,⟨Z1732,(R (R Z5521 u93 93) u100 100),Z1732,Z1732⟩,⟨(R u57 Z2516 57),Z6988,(R u57 Z2516 57),(R u57 Z2516 57)⟩,Z3715⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4023,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u115 Z947 115),(R (R Z4995 u78 78) u100 100),(R u115 Z947 115),(R u115 Z947 115)⟩,⟨Z1963,Z5770,Z1963,Z1963⟩,⟨(R u115 Z2864 115),(R Z7288 u116 116),(R u115 Z2864 115),(R u115 Z2864 115)⟩⟩,⟨⟨(R u71 Z333 71),Z4338,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u7 Z1143 7),Z5153,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2145,Z6749,Z2145,Z2145⟩,⟨Z3321,Z7636,Z3321,Z3321⟩⟩,⟨⟨(R u107 Z529 107),(R Z4688 u124 124),(R u107 Z529 107),(R u107 Z529 107)⟩,⟨(R u28 Z1403 28),(R Z5428 u93 93),(R u28 Z1403 28),(R u28 Z1403 28)⟩,⟨(R (R Z2346 u110 110) u125 125),Z6888,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3551⟩,⟨⟨(R u7 Z723 7),(R Z4846 u100 100),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1787 u43 43),(R Z5562 u93 93),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R (R Z2586 u54 54) u58 58),(R Z7051 u116 116),(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,Z3776⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3827,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z783 u32 32),Z4883,(R Z783 u32 32),(R Z783 u32 32)⟩,⟨Z1832,(R Z5662 u100 100),Z1832,Z1832⟩,⟨Z2681,Z7091,Z2681,Z2681⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4113 u78 78) u124 124),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z983,(R (R Z5054 u78 78) u124 124),Z983,Z983⟩,⟨(R u71 Z2013 71),(R Z5841 u124 124),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R (R (R Z2930 u116 116) u118 118) u128 128),(R Z7368 u116 116),(R (R (R Z2930 u116 116) u118 118) u128 128),(R (R (R Z2930 u116 116) u118 118) u128 128)⟩⟩,⟨⟨(R u71 Z369 71),(R Z4472 u100 100),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R Z1203 u32 32),(R Z5211 u86 86),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u107 Z2224 107),Z6780,(R u107 Z2224 107),(R u107 Z2224 107)⟩,⟨Z3386,(R Z7813 u116 116),Z3386,Z3386⟩⟩,⟨⟨Z573,(R Z4748 u78 78),Z573,Z573⟩,⟨(R u96 Z1586 96),Z5465,(R u96 Z1586 96),(R u96 Z1586 96)⟩,⟨(R u107 Z2439 107),(R Z6915 u116 116),(R u107 Z2439 107),(R u107 Z2439 107)⟩,Z3609⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3875,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u65 Z847 65),(R Z4911 u78 78),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1893,(R (R Z5691 u100 100) u124 124),Z1893,Z1893⟩,⟨(R Z2744 u54 54),Z7173,(R Z2744 u54 54),(R Z2744 u54 54)⟩⟩,⟨⟨Z286,(R Z4181 u124 124),Z286,Z286⟩,⟨(R (R Z1021 u92 92) u116 116),Z5095,(R (R Z1021 u92 92) u116 116),(R (R Z1021 u92 92) u116 116)⟩,⟨Z2055,Z6083,Z2055,Z2055⟩,⟨(R u57 Z3019 57),Z7479,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z440,Z4541,Z440,Z440⟩,⟨(R u57 Z1248 57),(R (R Z5251 u86 86) u100 100),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2258,Z6822,Z2258,Z2258⟩,Z3456⟩,⟨⟨Z609,(R Z4774 u86 86),Z609,Z609⟩,⟨(R u65 Z1695 65),(R Z5492 u124 124),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2485,Z6953,Z2485,Z2485⟩,Z3670⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3989,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R Z912 u86 86) u90 90),(R Z4962 u78 78),(R (R Z912 u86 86) u90 90),(R (R Z912 u86 86) u90 90)⟩,⟨Z1923,Z5732,Z1923,Z1923⟩,⟨(R Z2851 u51 51),Z7234,(R Z2851 u51 51),(R Z2851 u51 51)⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4247 u86 86) u124 124),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1079,(R Z5134 u100 100),Z1079,Z1079⟩,⟨(R u57 Z2100 57),Z6725,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R Z3233 u64 64),Z7535,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R (R Z492 u78 78) u90 90),(R Z4644 u124 124),(R (R Z492 u78 78) u90 90),(R (R Z492 u78 78) u90 90)⟩,⟨Z1378,(R (R Z5301 u86 86) u124 124),Z1378,Z1378⟩,⟨Z2313,(R Z6867 u116 116),Z2313,Z2313⟩,Z3517⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z4812,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1746,(R (R Z5526 u93 93) u100 100),Z1746,Z1746⟩,⟨(R u121 Z2542 121),Z7012,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3735⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4028,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u115 Z958 115),(R (R (R Z5000 u78 78) u100 100) u124 124),(R u115 Z958 115),(R u115 Z958 115)⟩,⟨(R (R Z1975 u110 110) u118 118),Z5776,(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨(R u115 Z2869 115),Z7301,(R u115 Z2869 115),(R u115 Z2869 115)⟩⟩,⟨⟨(R u7 Z337 7),Z4348,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u7 Z1149 7),Z5165,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R (R Z2161 u46 46) u58 58),Z6756,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3328,Z7661,Z3328,Z3328⟩⟩,⟨⟨Z540,(R Z4716 u124 124),Z540,Z540⟩,⟨(R u28 Z1414 28),(R Z5444 u100 100),(R u28 Z1414 28),(R u28 Z1414 28)⟩,⟨Z2409,Z6893,Z2409,Z2409⟩,Z3568⟩,⟨⟨(R u71 Z739 71),Z4852,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R (R Z1791 u43 43) u51 51),(R Z5573 u93 93),(R (R Z1791 u43 43) u51 51),(R (R Z1791 u43 43) u51 51)⟩,⟨(R (R Z2610 u116 116) u122 122),Z7059,(R (R Z2610 u116 116) u122 122),(R (R Z2610 u116 116) u122 122)⟩,Z3783⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3837,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u96 Z794 96),Z4888,(R u96 Z794 96),(R u96 Z794 96)⟩,⟨Z1836,(R Z5668 u100 100),Z1836,Z1836⟩,⟨Z2685,Z7117,Z2685,Z2685⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4121 u86 86),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u28 Z987 28),(R Z5062 u86 86),(R u28 Z987 28),(R u28 Z987 28)⟩,⟨(R u71 Z2021 71),(R Z5852 u124 124),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u57 Z2941 57),Z7388,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4487 u100 100),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1208 u32 32),(R Z5216 u86 86),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R u107 Z2233 107),Z6794,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3424,(R Z7825 u116 116),Z3424,Z3424⟩⟩,⟨⟨Z581,Z4753,Z581,Z581⟩,⟨(R u96 (R u94 Z1634 94) 96),Z5470,(R u96 (R u94 Z1634 94) 96),(R u96 (R u94 Z1634 94) 96)⟩,⟨(R u107 Z2444 107),Z6923,(R u107 Z2444 107),(R u107 Z2444 107)⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3879,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u65 Z854 65),(R (R Z4922 u78 78) u86 86),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1898,(R (R Z5696 u100 100) u124 124),Z1898,Z1898⟩,⟨Z2764,Z7181,Z2764,Z2764⟩⟩,⟨⟨(R (R Z298 u78 78) u86 86),Z4185,(R (R Z298 u78 78) u86 86),(R (R Z298 u78 78) u86 86)⟩,⟨Z1028,(R Z5100 u124 124),Z1028,Z1028⟩,⟨Z2070,Z6383,Z2070,Z2070⟩,⟨(R u28 Z3080 28),Z7490,(R u28 Z3080 28),(R u28 Z3080 28)⟩⟩,⟨⟨Z453,Z4560,Z453,Z453⟩,⟨(R u121 Z1277 121),(R (R Z5257 u86 86) u100 100),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2262,(R Z6827 u116 116),Z2262,Z2262⟩,Z3471⟩,⟨⟨Z625,(R (R Z4782 u86 86) u124 124),Z625,Z625⟩,⟨(R u65 Z1703 65),(R Z5497 u124 124),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R Z2501 u110 110) u128 128),Z6960,(R (R Z2501 u110 110) u128 128),(R (R Z2501 u110 110) u128 128)⟩,Z3691⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z3996 u93 93),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z916 u86 86) u90 90),(R (R (R Z4967 u78 78) u93 93) u100 100),(R (R Z916 u86 86) u90 90),(R (R Z916 u86 86) u90 90)⟩,⟨Z1931,(R Z5741 u124 124),Z1931,Z1931⟩,⟨Z2855,(R Z7246 u116 116),Z2855,Z2855⟩⟩,⟨⟨(R u71 Z324 71),(R Z4315 u93 93),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R (R Z1101 u30 30) u54 54),Z5138,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u121 Z2117 121),(R Z6729 u116 116),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R (R (R Z3258 u123 123) u125 125) u128 128),Z7561,(R (R (R Z3258 u123 123) u125 125) u128 128),(R (R (R Z3258 u123 123) u125 125) u128 128)⟩⟩,⟨⟨(R Z515 u43 43),Z4658,(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R (R Z1389 u92 92) u123 123),(R (R Z5312 u86 86) u124 124),(R (R Z1389 u92 92) u123 123),(R (R Z1389 u92 92) u123 123)⟩,⟨(R Z2320 u46 46),Z6871,(R Z2320 u46 46),(R Z2320 u46 46)⟩,Z3530⟩,⟨⟨(R u7 Z707 7),(R Z4820 u93 93),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1758,(R (R Z5531 u93 93) u100 100),Z1758,Z1758⟩,⟨(R u121 Z2550 121),(R Z7025 u116 116),(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3752⟩⟩,⟨⟨⟨Z163,(R Z4042 u124 124),Z163,Z163⟩,⟨Z971,(R (R Z5019 u78 78) u124 124),Z971,Z971⟩,⟨(R u7 Z1984 7),(R Z5786 u124 124),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2885,Z7309,Z2885,Z2885⟩⟩,⟨⟨(R u7 Z341 7),(R Z4362 u124 124),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u71 Z1165 71),Z5175,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2171,Z6761,Z2171,Z2171⟩,⟨Z3352,Z7678,Z3352,Z3352⟩⟩,⟨⟨Z551,(R Z4732 u124 124),Z551,Z551⟩,⟨(R Z1469 u30 30),(R Z5450 u100 100),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R Z2426 u43 43),Z6897,(R Z2426 u43 43),(R Z2426 u43 43)⟩,Z3581⟩,⟨⟨(R u71 Z746 71),Z4858,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1820,(R Z5581 u93 93),Z1820,Z1820⟩,⟨(R u115 Z2652 115),Z7067,(R u115 Z2652 115),(R u115 Z2652 115)⟩,Z3800⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3860,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z806 u78 78),(R Z4899 u124 124),(R Z806 u78 78),(R Z806 u78 78)⟩,⟨Z1840,(R Z5680 u100 100),Z1840,Z1840⟩,⟨(R Z2690 u51 51),(R Z7150 u116 116),(R Z2690 u51 51),(R Z2690 u51 51)⟩⟩,⟨⟨Z247,(R Z4136 u93 93),Z247,Z247⟩,⟨Z997,(R Z5070 u86 86),Z997,Z997⟩,⟨Z2041,(R Z5860 u124 124),Z2041,Z2041⟩,⟨(R u57 Z2945 57),(R Z7409 u116 116),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4492 u100 100),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u96 Z1225 96),(R (R (R Z5223 u86 86) u93 93) u100 100),(R u96 Z1225 96),(R u96 Z1225 96)⟩,⟨(R (R u107 Z2240 107) u123 123),Z6800,(R (R u107 Z2240 107) u123 123),(R (R u107 Z2240 107) u123 123)⟩,⟨Z3430,(R Z7844 u116 116),Z3430,Z3430⟩⟩,⟨⟨Z590,Z4761,Z590,Z590⟩,⟨(R (R u96 (R Z1657 u92 92) 96) u128 128),Z5482,(R (R u96 (R Z1657 u92 92) 96) u128 128),(R (R u96 (R Z1657 u92 92) 96) u128 128)⟩,⟨Z2459,Z6932,Z2459,Z2459⟩,Z3644⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3885,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z877,(R (R (R Z4935 u78 78) u86 86) u124 124),Z877,Z877⟩,⟨Z1903,(R (R Z5705 u100 100) u124 124),Z1903,Z1903⟩,⟨(R (R Z2770 u118 118) u125 125),Z7203,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4200 u86 86) u93 93),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1046,(R Z5108 u93 93),Z1046,Z1046⟩,⟨(R Z2077 u100 100),(R Z6695 u116 116),(R Z2077 u100 100),(R Z2077 u100 100)⟩,⟨(R u62 (R u57 Z3125 57) 62),Z7505,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R u26 Z460 26),(R Z4582 u124 124),(R u26 Z460 26),(R u26 Z460 26)⟩,⟨(R u28 (R u26 Z1302 26) 28),(R (R Z5275 u86 86) u124 124),(R u28 (R u26 Z1302 26) 28),(R u28 (R u26 Z1302 26) 28)⟩,⟨Z2268,Z6857,Z2268,Z2268⟩,Z3489⟩,⟨⟨(R (R Z649 u78 78) u93 93),Z4802,(R (R Z649 u78 78) u93 93),(R (R Z649 u78 78) u93 93)⟩,⟨Z1724,Z5505,Z1724,Z1724⟩,⟨(R (R Z2506 u110 110) u128 128),Z6977,(R (R Z2506 u110 110) u128 128),(R (R Z2506 u110 110) u128 128)⟩,Z3708⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4011,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z941 u51 51),(R (R Z4978 u78 78) u93 93),(R Z941 u51 51),(R Z941 u51 51)⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z5752 u124 124),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨Z2859,Z7278,Z2859,Z2859⟩⟩,⟨⟨(R u71 Z329 71),(R Z4324 u100 100),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u7 Z1135 7),(R Z5146 u124 124),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u121 (R u107 Z2125 107) 121),Z6737,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R (R Z3263 u123 123) u125 125),Z7581,(R (R Z3263 u123 123) u125 125),(R (R Z3263 u123 123) u125 125)⟩⟩,⟨⟨Z522,(R Z4668 u124 124),Z522,Z522⟩,⟨(R Z1393 u123 123),(R Z5423 u93 93),(R Z1393 u123 123),(R Z1393 u123 123)⟩,⟨Z2339,Z6884,Z2339,Z2339⟩,Z3546⟩,⟨⟨(R u7 Z716 7),(R Z4839 u100 100),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1762 u100 100),(R (R Z5549 u93 93) u124 124),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2576,(R Z7034 u116 116),Z2576,Z2576⟩,Z3760⟩⟩,⟨⟨⟨Z181,(R (R Z4056 u78 78) u86 86),Z181,Z181⟩,⟨(R u28 Z975 28),(R Z5038 u78 78),(R u28 Z975 28),(R u28 Z975 28)⟩,⟨(R u7 Z1992 7),Z5824,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R Z2900 u54 54) u64 64),Z7331,(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4392 u93 93),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u71 Z1172 71),Z5180,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z2186 u122 122),Z6766,(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨Z3359,Z7798,Z3359,Z3359⟩⟩,⟨⟨Z555,(R (R Z4737 u78 78) u93 93),Z555,Z555⟩,⟨Z1566,Z5454,Z1566,Z1566⟩,⟨Z2430,Z6901,Z2430,Z2430⟩,Z3586⟩,⟨⟨Z754,Z4864,Z754,Z754⟩,⟨Z1824,(R (R Z5586 u93 93) u124 124),Z1824,Z1824⟩,⟨(R (R (R u115 Z2661 115) u116 116) u123 123),Z7076,(R (R (R u115 Z2661 115) u116 116) u123 123),(R (R (R u115 Z2661 115) u116 116) u123 123)⟩,Z3806⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3824,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z776,Z4877,Z776,Z776⟩,⟨Z1829,(R Z5659 u100 100),Z1829,Z1829⟩,⟨Z2678,Z7083,Z2678,Z2678⟩⟩,⟨⟨(R Z191 u100 100),(R Z4092 u78 78),(R Z191 u100 100),(R Z191 u100 100)⟩,⟨Z980,(R (R Z5045 u78 78) u124 124),Z980,Z980⟩,⟨(R u71 Z2007 71),(R Z5835 u124 124),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R (R (R Z2926 u116 116) u118 118) u128 128),Z7346,(R (R (R Z2926 u116 116) u118 118) u128 128),(R (R (R Z2926 u116 116) u118 118) u128 128)⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4415 u93 93) u124 124),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1194,Z5191,Z1194,Z1194⟩,⟨(R u107 Z2219 107),Z6773,(R u107 Z2219 107),(R u107 Z2219 107)⟩,⟨Z3382,Z7808,Z3382,Z3382⟩⟩,⟨⟨Z564,(R Z4744 u78 78),Z564,Z564⟩,⟨Z1579,Z5461,Z1579,Z1579⟩,⟨Z2435,Z6911,Z2435,Z2435⟩,Z3595⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3868,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u65 Z840 65),(R (R Z4907 u78 78) u93 93),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1879,(R Z5687 u100 100),Z1879,Z1879⟩,⟨(R Z2740 u54 54),(R Z7165 u116 116),(R Z2740 u54 54),(R Z2740 u54 54)⟩⟩,⟨⟨Z269,Z4176,Z269,Z269⟩,⟨(R (R Z1018 u92 92) u116 116),Z5091,(R (R Z1018 u92 92) u116 116),(R (R Z1018 u92 92) u116 116)⟩,⟨Z2052,(R Z5872 u124 124),Z2052,Z2052⟩,⟨(R u121 Z2962 121),(R Z7466 u116 116),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4512 u100 100),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1235,(R (R Z5234 u86 86) u93 93),Z1235,Z1235⟩,⟨Z2255,Z6815,Z2255,Z2255⟩,Z3452⟩,⟨⟨(R Z597 u92 92),(R Z4769 u86 86),(R Z597 u92 92),(R Z597 u92 92)⟩,⟨(R u65 Z1689 65),Z5488,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R Z2477 u46 46) u64 64),Z6942,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,Z3653⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3978,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z894,(R Z4958 u78 78),Z894,Z894⟩,⟨Z1920,(R Z5715 u124 124),Z1920,Z1920⟩,⟨Z2839,Z7227,Z2839,Z2839⟩⟩,⟨⟨(R u7 Z316 7),(R Z4232 u86 86),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R (R Z1073 u86 86) u93 93),(R Z5128 u100 100),(R (R Z1073 u86 86) u93 93),(R (R Z1073 u86 86) u93 93)⟩,⟨(R Z2082 u100 100),Z6718,(R Z2082 u100 100),(R Z2082 u100 100)⟩,⟨Z3211,Z7516,Z3211,Z3211⟩⟩,⟨⟨(R (R Z489 u78 78) u90 90),Z4628,(R (R Z489 u78 78) u90 90),(R (R Z489 u78 78) u90 90)⟩,⟨(R u28 Z1349 28),(R (R Z5296 u86 86) u124 124),(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨(R (R Z2294 u100 100) u124 124),Z6864,(R (R Z2294 u100 100) u124 124),(R (R Z2294 u100 100) u124 124)⟩,Z3503⟩,⟨⟨Z657,Z4809,Z657,Z657⟩,⟨Z1735,(R (R Z5522 u93 93) u100 100),Z1735,Z1735⟩,⟨(R u121 (R u115 Z2535 115) 121),(R Z6990 u116 116),(R u121 (R u115 Z2535 115) 121),(R u121 (R u115 Z2535 115) 121)⟩,Z3727⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4024,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z948,(R (R Z4996 u78 78) u100 100),Z948,Z948⟩,⟨(R (R Z1971 u110 110) u118 118),Z5771,(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,⟨Z2865,Z7293,Z2865,Z2865⟩⟩,⟨⟨Z334,Z4340,Z334,Z334⟩,⟨(R u7 Z1145 7),Z5154,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2151,Z6751,Z2151,Z2151⟩,⟨Z3322,Z7639,Z3322,Z3322⟩⟩,⟨⟨Z531,Z4692,Z531,Z531⟩,⟨(R u28 (R u26 Z1408 26) 28),(R (R Z5429 u93 93) u124 124),(R u28 (R u26 Z1408 26) 28),(R u28 (R u26 Z1408 26) 28)⟩,⟨(R Z2347 u125 125),Z6889,(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3563⟩,⟨⟨(R u7 Z725 7),(R (R Z4847 u100 100) u124 124),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1788 u51 51),(R (R Z5564 u93 93) u124 124),(R Z1788 u51 51),(R Z1788 u51 51)⟩,⟨Z2596,Z7053,Z2596,Z2596⟩,Z3778⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3829,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z784 u32 32),Z4885,(R Z784 u32 32),(R Z784 u32 32)⟩,⟨Z1833,(R Z5664 u100 100),Z1833,Z1833⟩,⟨Z2682,(R Z7093 u116 116),Z2682,Z2682⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4115 u78 78) u124 124),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u28 Z984 28),(R (R Z5056 u78 78) u124 124),(R u28 Z984 28),(R u28 Z984 28)⟩,⟨(R u71 Z2016 71),Z5842,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z2938 57),Z7379,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4476 u100 100),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R Z1204 u32 32),(R Z5212 u86 86),(R Z1204 u32 32),(R Z1204 u32 32)⟩,⟨(R u107 Z2226 107),Z6782,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3388,Z7814,Z3388,Z3388⟩⟩,⟨⟨Z574,(R (R Z4749 u78 78) u124 124),Z574,Z574⟩,⟨(R u96 Z1588 96),Z5466,(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨(R u107 Z2440 107),Z6918,(R u107 Z2440 107),(R u107 Z2440 107)⟩,Z3610⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3876,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u65 Z849 65),(R Z4914 u78 78),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1894,(R Z5692 u100 100),Z1894,Z1894⟩,⟨Z2757,Z7174,Z2757,Z2757⟩⟩,⟨⟨(R (R Z294 u78 78) u86 86),(R Z4182 u124 124),(R (R Z294 u78 78) u86 86),(R (R Z294 u78 78) u86 86)⟩,⟨(R (R Z1022 u92 92) u116 116),Z5096,(R (R Z1022 u92 92) u116 116),(R (R Z1022 u92 92) u116 116)⟩,⟨Z2058,(R Z6095 u116 116),Z2058,Z2058⟩,⟨(R u57 Z3022 57),(R Z7481 u116 116),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u26 Z446 26),Z4544,(R u26 Z446 26),(R u26 Z446 26)⟩,⟨(R u57 Z1253 57),(R (R Z5252 u86 86) u100 100),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2259,Z6823,Z2259,Z2259⟩,Z3458⟩,⟨⟨Z615,(R Z4776 u86 86),Z615,Z615⟩,⟨(R u65 Z1698 65),Z5493,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2487,Z6954,Z2487,Z2487⟩,Z3675⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3990,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z913 u86 86),(R Z4963 u78 78),(R Z913 u86 86),(R Z913 u86 86)⟩,⟨Z1924,Z5735,Z1924,Z1924⟩,⟨(R u115 Z2852 115),(R Z7236 u116 116),(R u115 Z2852 115),(R u115 Z2852 115)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4248 u86 86) u124 124),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1082,(R Z5135 u100 100),Z1082,Z1082⟩,⟨(R u57 Z2102 57),Z6726,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R Z3234 u64 64),Z7541,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z493,Z4648,Z493,Z493⟩,⟨Z1379,(R Z5302 u86 86),Z1379,Z1379⟩,⟨(R Z2316 u46 46),Z6868,(R Z2316 u46 46),(R Z2316 u46 46)⟩,Z3519⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R Z4814 u93 93) u100 100),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1755,(R (R Z5528 u93 93) u100 100),Z1755,Z1755⟩,⟨(R u121 (R u115 Z2544 115) 121),(R Z7014 u116 116),(R u121 (R u115 Z2544 115) 121),(R u121 (R u115 Z2544 115) 121)⟩,Z3737⟩⟩,⟨⟨⟨Z141,Z4036,Z141,Z141⟩,⟨(R u115 Z961 115),(R (R Z5010 u78 78) u124 124),(R u115 Z961 115),(R u115 Z961 115)⟩,⟨(R (R Z1976 u110 110) u118 118),(R Z5777 u124 124),(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,⟨Z2875,Z7302,Z2875,Z2875⟩⟩,⟨⟨(R u7 Z338 7),Z4356,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u71 Z1158 71),(R Z5170 u124 124),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R (R Z2162 u46 46) u58 58),Z6758,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z3335,Z7662,Z3335,Z3335⟩⟩,⟨⟨Z546,Z4720,Z546,Z546⟩,⟨(R (R u28 Z1419 28) u32 32),(R Z5446 u100 100),(R (R u28 Z1419 28) u32 32),(R (R u28 Z1419 28) u32 32)⟩,⟨Z2411,Z6894,Z2411,Z2411⟩,Z3569⟩,⟨⟨(R u71 Z740 71),Z4853,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u115 (R u107 Z1805 107) 115),(R Z5574 u93 93),(R u115 (R u107 Z1805 107) 115),(R u115 (R u107 Z1805 107) 115)⟩,⟨(R (R Z2611 u118 118) u122 122),Z7062,(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩,Z3793⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3854,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u96 Z801 96),Z4891,(R u96 Z801 96),(R u96 Z801 96)⟩,⟨Z1837,(R Z5669 u100 100),Z1837,Z1837⟩,⟨Z2686,Z7124,Z2686,Z2686⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4124 u86 86),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u28 Z988 28),(R Z5063 u86 86),(R u28 Z988 28),(R u28 Z988 28)⟩,⟨(R u71 Z2022 71),Z5857,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u57 Z2942 57),(R Z7390 u116 116),(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4488 u100 100),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u96 Z1213 96),(R Z5219 u86 86),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨(R (R u107 Z2236 107) u123 123),Z6795,(R (R u107 Z2236 107) u123 123),(R (R u107 Z2236 107) u123 123)⟩,⟨Z3425,(R Z7828 u116 116),Z3425,Z3425⟩⟩,⟨⟨Z583,(R Z4754 u93 93),Z583,Z583⟩,⟨(R u96 (R u94 Z1635 94) 96),(R Z5471 u124 124),(R u96 (R u94 Z1635 94) 96),(R u96 (R u94 Z1635 94) 96)⟩,⟨(R u107 Z2446 107),Z6926,(R u107 Z2446 107),(R u107 Z2446 107)⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3880,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u65 Z856 65),(R (R (R Z4925 u78 78) u86 86) u100 100),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1899,(R Z5697 u100 100),Z1899,Z1899⟩,⟨(R (R Z2766 u118 118) u125 125),Z7184,(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩⟩,⟨⟨(R u7 Z302 7),Z4187,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1032,Z5101,Z1032,Z1032⟩,⟨Z2071,(R Z6395 u116 116),Z2071,Z2071⟩,⟨(R u28 Z3081 28),Z7493,(R u28 Z3081 28),(R u28 Z3081 28)⟩⟩,⟨⟨(R u26 Z456 26),Z4568,(R u26 Z456 26),(R u26 Z456 26)⟩,⟨(R (R Z1282 u90 90) u93 93),(R (R Z5266 u86 86) u124 124),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨(R Z2264 u43 43),Z6832,(R Z2264 u43 43),(R Z2264 u43 43)⟩,Z3472⟩,⟨⟨Z638,(R Z4783 u86 86),Z638,Z638⟩,⟨(R u65 Z1704 65),Z5498,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R Z2503 u110 110) u128 128),(R Z6969 u116 116),(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩,Z3694⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4004 u100 100),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z917,(R (R Z4972 u78 78) u93 93),Z917,Z917⟩,⟨Z1937,Z5742,Z1937,Z1937⟩,⟨(R u115 Z2856 115),Z7266,(R u115 Z2856 115),(R u115 Z2856 115)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4316 u93 93),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R (R Z1102 u30 30) u54 54),Z5141,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u121 Z2119 121),Z6731,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R (R (R Z3259 u123 123) u125 125) u128 128),(R Z7562 u116 116),(R (R (R Z3259 u123 123) u125 125) u128 128),(R (R (R Z3259 u123 123) u125 125) u128 128)⟩⟩,⟨⟨(R Z517 u43 43),Z4662,(R Z517 u43 43),(R Z517 u43 43)⟩,⟨(R (R Z1390 u92 92) u123 123),(R (R Z5419 u93 93) u100 100),(R (R Z1390 u92 92) u123 123),(R (R Z1390 u92 92) u123 123)⟩,⟨Z2321,Z6874,Z2321,Z2321⟩,Z3531⟩,⟨⟨(R u7 Z710 7),(R Z4822 u93 93),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1759 u100 100),(R Z5538 u93 93),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R u121 Z2551 121),Z7027,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3754⟩⟩,⟨⟨⟨Z164,(R Z4043 u124 124),Z164,Z164⟩,⟨(R u28 Z972 28),(R Z5020 u78 78),(R u28 Z972 28),(R u28 Z972 28)⟩,⟨(R u7 Z1986 7),(R Z5788 u124 124),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2888,Z7313,Z2888,Z2888⟩⟩,⟨⟨(R u7 Z342 7),(R Z4364 u124 124),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u71 Z1167 71),(R Z5176 u124 124),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2177,(R Z6762 u116 116),Z2177,Z2177⟩,⟨Z3353,Z7707,Z3353,Z3353⟩⟩,⟨⟨(R u28 Z552 28),(R Z4733 u78 78),(R u28 Z552 28),(R u28 Z552 28)⟩,⟨(R Z1470 u30 30),(R Z5451 u100 100),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R Z2427 u43 43),Z6898,(R Z2427 u43 43),(R Z2427 u43 43)⟩,Z3582⟩,⟨⟨(R u71 Z748 71),Z4860,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1821,(R (R Z5582 u93 93) u124 124),Z1821,Z1821⟩,⟨(R u115 Z2655 115),Z7068,(R u115 Z2655 115),(R u115 Z2655 115)⟩,Z3801⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3861,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z811,(R Z4901 u124 124),Z811,Z811⟩,⟨Z1841,(R Z5681 u100 100),Z1841,Z1841⟩,⟨(R Z2691 u51 51),Z7154,(R Z2691 u51 51),(R Z2691 u51 51)⟩⟩,⟨⟨Z261,(R Z4144 u100 100),Z261,Z261⟩,⟨Z999,(R (R Z5071 u86 86) u124 124),Z999,Z999⟩,⟨Z2042,Z5861,Z2042,Z2042⟩,⟨(R u57 Z2946 57),Z7412,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4500 u100 100),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u96 Z1226 96),(R (R Z5227 u86 86) u93 93),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨(R (R u107 Z2241 107) u123 123),(R Z6804 u116 116),(R (R u107 Z2241 107) u123 123),(R (R u107 Z2241 107) u123 123)⟩,⟨Z3443,Z7845,Z3443,Z3443⟩⟩,⟨⟨(R Z593 u92 92),Z4762,(R Z593 u92 92),(R Z593 u92 92)⟩,⟨Z1659,Z5484,Z1659,Z1659⟩,⟨Z2461,Z6934,Z2461,Z2461⟩,Z3645⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3886,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u26 Z879 26),(R (R Z4952 u78 78) u93 93),(R u26 Z879 26),(R u26 Z879 26)⟩,⟨Z1905,(R Z5706 u100 100),Z1905,Z1905⟩,⟨(R Z2771 u125 125),Z7204,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u7 Z309 7),(R (R Z4206 u86 86) u100 100),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1049,(R Z5109 u93 93),Z1049,Z1049⟩,⟨(R Z2078 u100 100),Z6713,(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨(R u62 (R u57 Z3129 57) 62),Z7506,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨Z470,(R Z4583 u124 124),Z470,Z470⟩,⟨(R (R (R u26 Z1313 26) u30 30) u58 58),(R Z5276 u86 86),(R (R (R u26 Z1313 26) u30 30) u58 58),(R (R (R u26 Z1313 26) u30 30) u58 58)⟩,⟨(R u107 Z2269 107),Z6858,(R u107 Z2269 107),(R u107 Z2269 107)⟩,Z3491⟩,⟨⟨(R (R Z650 u78 78) u93 93),Z4803,(R (R Z650 u78 78) u93 93),(R (R Z650 u78 78) u93 93)⟩,⟨Z1725,(R Z5506 u124 124),Z1725,Z1725⟩,⟨Z2507,Z6978,Z2507,Z2507⟩,Z3710⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4012,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z942 u51 51),(R (R Z4991 u78 78) u100 100),(R Z942 u51 51),(R Z942 u51 51)⟩,⟨(R (R Z1950 u46 46) u54 54),Z5764,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨Z2860,Z7279,Z2860,Z2860⟩⟩,⟨⟨(R u71 Z330 71),Z4328,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u7 Z1137 7),Z5149,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u121 Z2126 121),Z6743,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3317,Z7584,Z3317,Z3317⟩⟩,⟨⟨(R u107 Z523 107),Z4684,(R u107 Z523 107),(R u107 Z523 107)⟩,⟨(R u28 (R u26 Z1396 26) 28),(R Z5424 u93 93),(R u28 (R u26 Z1396 26) 28),(R u28 (R u26 Z1396 26) 28)⟩,⟨(R (R Z2342 u110 110) u125 125),Z6885,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,Z3547⟩,⟨⟨(R u7 Z719 7),(R Z4842 u100 100),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1763,(R Z5550 u93 93),Z1763,Z1763⟩,⟨(R (R Z2581 u54 54) u58 58),(R Z7036 u116 116),(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,Z3762⟩⟩,⟨⟨⟨Z184,(R Z4062 u78 78),Z184,Z184⟩,⟨Z976,(R Z5039 u78 78),Z976,Z976⟩,⟨(R u7 Z1993 7),Z5825,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R Z2902 u54 54) u64 64),Z7334,(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4400 u93 93),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u71 Z1174 71),(R Z5181 u124 124),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R (R Z2187 u110 110) u122 122),Z6767,(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,⟨Z3372,Z7799,Z3372,Z3372⟩⟩,⟨⟨(R u28 Z556 28),(R (R Z4739 u78 78) u100 100),(R u28 Z556 28),(R u28 Z556 28)⟩,⟨Z1568,Z5456,Z1568,Z1568⟩,⟨Z2431,Z6903,Z2431,Z2431⟩,Z3589⟩,⟨⟨Z758,Z4865,Z758,Z758⟩,⟨Z1825,(R Z5653 u100 100),Z1825,Z1825⟩,⟨(R (R (R u115 Z2663 115) u116 116) u123 123),Z7077,(R (R (R u115 Z2663 115) u116 116) u123 123),(R (R (R u115 Z2663 115) u116 116) u123 123)⟩,Z3809⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3825,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z779 u32 32),(R Z4881 u124 124),(R Z779 u32 32),(R Z779 u32 32)⟩,⟨Z1830,(R Z5660 u100 100),Z1830,Z1830⟩,⟨Z2679,Z7084,Z2679,Z2679⟩⟩,⟨⟨(R Z192 u100 100),(R Z4096 u78 78),(R Z192 u100 100),(R Z192 u100 100)⟩,⟨(R u28 Z981 28),(R Z5046 u78 78),(R u28 Z981 28),(R u28 Z981 28)⟩,⟨(R u71 Z2010 71),(R Z5837 u124 124),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R (R Z2927 u116 116) u118 118),Z7349,(R (R Z2927 u116 116) u118 118),(R (R Z2927 u116 116) u118 118)⟩⟩,⟨⟨(R u71 Z367 71),(R (R Z4416 u93 93) u124 124),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1195,(R Z5192 u124 124),Z1195,Z1195⟩,⟨(R u107 Z2220 107),Z6775,(R u107 Z2220 107),(R u107 Z2220 107)⟩,⟨Z3384,(R Z7810 u116 116),Z3384,Z3384⟩⟩,⟨⟨(R u28 Z565 28),(R Z4745 u78 78),(R u28 Z565 28),(R u28 Z565 28)⟩,⟨(R u96 Z1584 96),(R Z5462 u124 124),(R u96 Z1584 96),(R u96 Z1584 96)⟩,⟨Z2437,Z6912,Z2437,Z2437⟩,Z3596⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3873,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u65 Z843 65),(R (R Z4909 u78 78) u100 100),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1885,(R Z5689 u100 100),Z1885,Z1885⟩,⟨(R Z2741 u54 54),(R Z7168 u116 116),(R Z2741 u54 54),(R Z2741 u54 54)⟩⟩,⟨⟨Z270,Z4177,Z270,Z270⟩,⟨(R Z1019 u116 116),Z5092,(R Z1019 u116 116),(R Z1019 u116 116)⟩,⟨Z2053,Z6031,Z2053,Z2053⟩,⟨(R u121 Z2963 121),Z7474,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u65 Z431 65),Z4524,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u57 (R u26 Z1239 26) 57),(R (R Z5248 u86 86) u100 100),(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨Z2256,(R Z6816 u116 116),Z2256,Z2256⟩,Z3454⟩,⟨⟨(R Z598 u92 92),(R (R Z4770 u86 86) u93 93),(R Z598 u92 92),(R Z598 u92 92)⟩,⟨(R u65 Z1692 65),Z5490,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z2478 u46 46) u64 64),(R Z6944 u116 116),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,Z3663⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3980,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z906,(R Z4959 u78 78),Z906,Z906⟩,⟨Z1921,Z5729,Z1921,Z1921⟩,⟨(R Z2848 u51 51),Z7232,(R Z2848 u51 51),(R Z2848 u51 51)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4240 u86 86),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R (R Z1074 u86 86) u93 93),(R Z5131 u100 100),(R (R Z1074 u86 86) u93 93),(R (R Z1074 u86 86) u93 93)⟩,⟨Z2083,Z6720,Z2083,Z2083⟩,⟨Z3231,Z7518,Z3231,Z3231⟩⟩,⟨⟨(R Z490 u90 90),Z4636,(R Z490 u90 90),(R Z490 u90 90)⟩,⟨Z1358,(R Z5297 u86 86),Z1358,Z1358⟩,⟨Z2295,Z6865,Z2295,Z2295⟩,Z3505⟩,⟨⟨Z663,Z4810,Z663,Z663⟩,⟨Z1743,(R (R Z5524 u93 93) u100 100),Z1743,Z1743⟩,⟨(R u121 Z2538 121),Z7001,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3729⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4025,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u115 Z950 115),(R (R Z4998 u78 78) u100 100),(R u115 Z950 115),(R u115 Z950 115)⟩,⟨(R Z1973 u118 118),(R Z5772 u124 124),(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨Z2866,Z7295,Z2866,Z2866⟩⟩,⟨⟨(R u7 Z335 7),Z4342,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u7 Z1146 7),(R Z5155 u124 124),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R (R Z2157 u46 46) u58 58),Z6752,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨Z3323,(R Z7641 u116 116),Z3323,Z3323⟩⟩,⟨⟨(R u107 Z535 107),Z4712,(R u107 Z535 107),(R u107 Z535 107)⟩,⟨(R u28 (R u26 Z1409 26) 28),(R Z5430 u93 93),(R u28 (R u26 Z1409 26) 28),(R u28 (R u26 Z1409 26) 28)⟩,⟨Z2401,Z6890,Z2401,Z2401⟩,Z3564⟩,⟨⟨(R u71 Z733 71),(R Z4848 u100 100),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R (R Z1789 u43 43) u51 51),(R Z5565 u93 93),(R (R Z1789 u43 43) u51 51),(R (R Z1789 u43 43) u51 51)⟩,⟨(R (R (R Z2607 u116 116) u118 118) u122 122),Z7054,(R (R (R Z2607 u116 116) u118 118) u122 122),(R (R (R Z2607 u116 116) u118 118) u122 122)⟩,Z3780⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3830,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u96 Z790 96),Z4886,(R u96 Z790 96),(R u96 Z790 96)⟩,⟨Z1834,(R Z5665 u100 100),Z1834,Z1834⟩,⟨Z2683,Z7103,Z2683,Z2683⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4116 u78 78) u124 124),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u28 Z985 28),(R (R Z5059 u86 86) u93 93),(R u28 Z985 28),(R u28 Z985 28)⟩,⟨(R u71 Z2018 71),(R Z5848 u124 124),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z2939 57),(R Z7381 u116 116),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z386,(R Z4484 u100 100),Z386,Z386⟩,⟨Z1205,(R Z5214 u86 86),Z1205,Z1205⟩,⟨(R u107 Z2228 107),(R Z6791 u116 116),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3390,(R Z7817 u116 116),Z3390,Z3390⟩⟩,⟨⟨Z577,(R Z4750 u78 78),Z577,Z577⟩,⟨(R u96 Z1589 96),Z5467,(R u96 Z1589 96),(R u96 Z1589 96)⟩,⟨Z2441,Z6920,Z2441,Z2441⟩,Z3611⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3877,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u65 Z851 65),(R Z4915 u78 78),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1895,(R Z5694 u100 100),Z1895,Z1895⟩,⟨Z2758,Z7176,Z2758,Z2758⟩⟩,⟨⟨(R Z295 u78 78),(R Z4183 u124 124),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1023,Z5098,Z1023,Z1023⟩,⟨Z2059,Z6115,Z2059,Z2059⟩,⟨(R u57 Z3031 57),(R Z7484 u116 116),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z447,(R Z4547 u124 124),Z447,Z447⟩,⟨(R u57 Z1254 57),(R (R Z5255 u86 86) u100 100),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2260,Z6825,Z2260,Z2260⟩,Z3469⟩,⟨⟨Z618,(R Z4777 u86 86),Z618,Z618⟩,⟨(R u65 Z1700 65),Z5495,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2489,Z6955,Z2489,Z2489⟩,Z3677⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3991,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z914 u90 90),(R (R Z4964 u78 78) u124 124),(R Z914 u90 90),(R Z914 u90 90)⟩,⟨Z1925,(R Z5736 u124 124),Z1925,Z1925⟩,⟨Z2853,Z7241,Z2853,Z2853⟩⟩,⟨⟨(R u71 Z321 71),(R Z4252 u86 86),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1088,(R (R Z5136 u100 100) u124 124),Z1088,Z1088⟩,⟨(R u121 (R u107 Z2112 107) 121),Z6727,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R Z3235 u64 64),(R Z7544 u116 116),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z499,Z4650,Z499,Z499⟩,⟨Z1381,(R (R Z5308 u86 86) u124 124),Z1381,Z1381⟩,⟨(R Z2318 u46 46),Z6869,(R Z2318 u46 46),(R Z2318 u46 46)⟩,Z3522⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z4816 u93 93),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1756,(R (R Z5529 u93 93) u100 100),Z1756,Z1756⟩,⟨(R u121 (R u115 Z2547 115) 121),Z7022,(R u121 (R u115 Z2547 115) 121),(R u121 (R u115 Z2547 115) 121)⟩,Z3738⟩⟩,⟨⟨⟨Z161,Z4040,Z161,Z161⟩,⟨Z964,(R Z5015 u78 78),Z964,Z964⟩,⟨Z1977,Z5778,Z1977,Z1977⟩,⟨Z2878,Z7303,Z2878,Z2878⟩⟩,⟨⟨(R u7 Z339 7),Z4358,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u71 Z1161 71),Z5172,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2164,Z6759,Z2164,Z2164⟩,⟨Z3337,(R Z7665 u116 116),Z3337,Z3337⟩⟩,⟨⟨Z547,(R Z4722 u124 124),Z547,Z547⟩,⟨Z1461,(R Z5447 u100 100),Z1461,Z1461⟩,⟨Z2415,Z6895,Z2415,Z2415⟩,Z3570⟩,⟨⟨(R u71 Z742 71),Z4856,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u115 (R u107 Z1808 107) 115),(R (R Z5575 u93 93) u124 124),(R u115 (R u107 Z1808 107) 115),(R u115 (R u107 Z1808 107) 115)⟩,⟨(R (R (R Z2612 u116 116) u118 118) u122 122),Z7063,(R (R (R Z2612 u116 116) u118 118) u122 122),(R (R (R Z2612 u116 116) u118 118) u122 122)⟩,Z3795⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3858,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u96 Z803 96),(R Z4892 u124 124),(R u96 Z803 96),(R u96 Z803 96)⟩,⟨Z1838,(R (R Z5670 u100 100) u124 124),Z1838,Z1838⟩,⟨(R Z2687 u51 51),(R Z7126 u116 116),(R Z2687 u51 51),(R Z2687 u51 51)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4130,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z989,(R Z5066 u86 86),Z989,Z989⟩,⟨(R u71 Z2023 71),(R Z5858 u124 124),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z2943 57),Z7392,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4489 u100 100),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1215,(R (R Z5220 u86 86) u124 124),Z1215,Z1215⟩,⟨(R (R u107 Z2238 107) u123 123),Z6797,(R (R u107 Z2238 107) u123 123),(R (R u107 Z2238 107) u123 123)⟩,⟨Z3427,Z7833,Z3427,Z3427⟩⟩,⟨⟨Z585,(R Z4756 u100 100),Z585,Z585⟩,⟨(R u96 Z1640 96),Z5472,(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨Z2451,Z6927,Z2451,Z2451⟩,Z3633⟩⟩,⟨⟨⟨Z35,Z3881,Z35,Z35⟩,⟨Z864,(R (R Z4927 u78 78) u86 86),Z864,Z864⟩,⟨Z1900,(R Z5702 u100 100),Z1900,Z1900⟩,⟨(R (R Z2767 u118 118) u125 125),(R Z7186 u116 116),(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩⟩,⟨⟨(R u7 Z304 7),Z4188,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1041,(R (R Z5103 u93 93) u100 100),Z1041,Z1041⟩,⟨Z2072,Z6675,Z2072,Z2072⟩,⟨(R u28 Z3091 28),Z7494,(R u28 Z3091 28),(R u28 Z3091 28)⟩⟩,⟨⟨Z458,Z4580,Z458,Z458⟩,⟨(R u28 (R u26 Z1290 26) 28),(R Z5267 u86 86),(R u28 (R u26 Z1290 26) 28),(R u28 (R u26 Z1290 26) 28)⟩,⟨(R Z2265 u43 43),Z6833,(R Z2265 u43 43),(R Z2265 u43 43)⟩,Z3473⟩,⟨⟨(R (R Z646 u78 78) u93 93),(R Z4799 u93 93),(R (R Z646 u78 78) u93 93),(R (R Z646 u78 78) u93 93)⟩,⟨Z1712,Z5503,Z1712,Z1712⟩,⟨(R (R Z2504 u110 110) u128 128),Z6973,(R (R Z2504 u110 110) u128 128),(R (R Z2504 u110 110) u128 128)⟩,Z3696⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4008,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z938,(R (R Z4975 u78 78) u93 93),Z938,Z938⟩,⟨(R (R Z1945 u46 46) u54 54),(R Z5748 u124 124),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R u115 Z2857 115),Z7267,(R u115 Z2857 115),(R u115 Z2857 115)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4321 u100 100),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1129,Z5142,Z1129,Z1129⟩,⟨(R u121 (R u107 Z2121 107) 121),Z6733,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R (R (R Z3260 u123 123) u125 125) u128 128),Z7563,(R (R (R Z3260 u123 123) u125 125) u128 128),(R (R (R Z3260 u123 123) u125 125) u128 128)⟩⟩,⟨⟨(R Z518 u43 43),(R Z4665 u124 124),(R Z518 u43 43),(R Z518 u43 43)⟩,⟨(R (R Z1391 u92 92) u123 123),(R Z5420 u93 93),(R (R Z1391 u92 92) u123 123),(R (R Z1391 u92 92) u123 123)⟩,⟨Z2334,(R Z6876 u116 116),Z2334,Z2334⟩,Z3534⟩,⟨⟨(R u7 Z713 7),(R (R Z4824 u93 93) u124 124),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R Z1760 u100 100),(R (R Z5540 u93 93) u124 124),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2560,(R Z7029 u116 116),Z2560,Z2560⟩,Z3756⟩⟩,⟨⟨⟨Z165,(R Z4044 u124 124),Z165,Z165⟩,⟨Z973,(R (R Z5034 u78 78) u124 124),Z973,Z973⟩,⟨(R u7 Z1987 7),(R Z5821 u124 124),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2897,Z7316,Z2897,Z2897⟩⟩,⟨⟨(R u7 Z343 7),Z4366,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u71 Z1169 71),Z5177,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R (R Z2183 u110 110) u122 122),Z6764,(R (R Z2183 u110 110) u122 122),(R (R Z2183 u110 110) u122 122)⟩,⟨Z3355,Z7772,Z3355,Z3355⟩⟩,⟨⟨Z553,(R (R Z4734 u78 78) u86 86),Z553,Z553⟩,⟨(R Z1472 u30 30),(R (R Z5452 u100 100) u124 124),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u107 Z2428 107),(R Z6899 u116 116),(R u107 Z2428 107),(R u107 Z2428 107)⟩,Z3583⟩,⟨⟨(R u71 Z749 71),Z4861,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1822,(R Z5583 u93 93),Z1822,Z1822⟩,⟨(R u115 Z2658 115),Z7070,(R u115 Z2658 115),(R u115 Z2658 115)⟩,Z3803⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3863,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u1 Z814 1),(R Z4903 u124 124),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1871,(R Z5683 u100 100),Z1871,Z1871⟩,⟨Z2692,Z7158,Z2692,Z2692⟩⟩,⟨⟨Z264,Z4160,Z264,Z264⟩,⟨Z1002,(R Z5072 u86 86),Z1002,Z1002⟩,⟨Z2044,(R Z5862 u124 124),Z2044,Z2044⟩,⟨(R u57 Z2947 57),(R Z7421 u116 116),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4504 u100 100),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1227,(R (R Z5229 u86 86) u93 93),Z1227,Z1227⟩,⟨Z2242,Z6805,Z2242,Z2242⟩,Z3446⟩,⟨⟨Z594,Z4765,Z594,Z594⟩,⟨(R u1 Z1663 1),Z5485,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2463,Z6937,Z2463,Z2463⟩,Z3647⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3914,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u26 Z882 26),(R (R Z4954 u78 78) u100 100),(R u26 Z882 26),(R u26 Z882 26)⟩,⟨Z1911,(R (R Z5707 u100 100) u124 124),Z1911,Z1911⟩,⟨Z2825,Z7207,Z2825,Z2825⟩⟩,⟨⟨(R u7 Z310 7),(R (R Z4208 u86 86) u100 100),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1062,(R (R Z5113 u93 93) u124 124),Z1062,Z1062⟩,⟨(R Z2079 u100 100),Z6714,(R Z2079 u100 100),(R Z2079 u100 100)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z7508,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨Z481,(R Z4584 u124 124),Z481,Z481⟩,⟨Z1341,(R (R Z5290 u86 86) u124 124),Z1341,Z1341⟩,⟨(R u107 Z2272 107),Z6859,(R u107 Z2272 107),(R u107 Z2272 107)⟩,Z3498⟩,⟨⟨(R Z651 u93 93),Z4805,(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1726,Z5507,Z1726,Z1726⟩,⟨(R u57 Z2512 57),(R Z6980 u116 116),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3712⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4020,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z943 u51 51),(R (R Z4992 u78 78) u100 100),(R Z943 u51 51),(R Z943 u51 51)⟩,⟨Z1951,(R Z5766 u124 124),Z1951,Z1951⟩,⟨(R u115 Z2862 115),(R Z7281 u116 116),(R u115 Z2862 115),(R u115 Z2862 115)⟩⟩,⟨⟨(R u71 Z331 71),Z4330,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u7 Z1139 7),Z5150,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u121 Z2128 121),Z6744,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3318,Z7607,Z3318,Z3318⟩⟩,⟨⟨Z525,(R Z4685 u124 124),Z525,Z525⟩,⟨(R u28 (R u26 Z1397 26) 28),(R Z5425 u93 93),(R u28 (R u26 Z1397 26) 28),(R u28 (R u26 Z1397 26) 28)⟩,⟨(R (R Z2344 u110 110) u125 125),Z6886,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,Z3548⟩,⟨⟨(R u7 Z720 7),(R Z4843 u100 100),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1764 u100 100),(R Z5559 u93 93),(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨(R (R Z2582 u54 54) u58 58),Z7038,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,Z3763⟩⟩,⟨⟨⟨Z188,(R Z4064 u78 78),Z188,Z188⟩,⟨Z977,(R (R Z5040 u78 78) u124 124),Z977,Z977⟩,⟨(R u7 Z1995 7),(R Z5826 u124 124),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R Z2904 u54 54) u64 64),Z7336,(R (R Z2904 u54 54) u64 64),(R (R Z2904 u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4408 u93 93),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u71 Z1175 71),Z5182,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R (R Z2188 u110 110) u122 122),Z6768,(R (R Z2188 u110 110) u122 122),(R (R Z2188 u110 110) u122 122)⟩,⟨Z3373,(R Z7801 u116 116),Z3373,Z3373⟩⟩,⟨⟨(R u28 Z558 28),(R Z4740 u78 78),(R u28 Z558 28),(R u28 Z558 28)⟩,⟨(R Z1574 u32 32),Z5457,(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨(R u107 Z2432 107),Z6905,(R u107 Z2432 107),(R u107 Z2432 107)⟩,Z3591⟩,⟨⟨Z762,(R Z4866 u124 124),Z762,Z762⟩,⟨Z1826,(R Z5655 u100 100),Z1826,Z1826⟩,⟨(R (R (R u115 Z2664 115) u116 116) u123 123),Z7078,(R (R (R u115 Z2664 115) u116 116) u123 123),(R (R (R u115 Z2664 115) u116 116) u123 123)⟩,Z3818⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3826,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z782 u32 32),Z4882,(R Z782 u32 32),(R Z782 u32 32)⟩,⟨Z1831,(R (R Z5661 u100 100) u124 124),Z1831,Z1831⟩,⟨Z2680,Z7086,Z2680,Z2680⟩⟩,⟨⟨Z194,(R Z4112 u78 78),Z194,Z194⟩,⟨Z982,(R (R Z5052 u78 78) u124 124),Z982,Z982⟩,⟨(R u71 Z2012 71),Z5840,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R (R Z2928 u118 118) u128 128),Z7366,(R (R Z2928 u118 118) u128 128),(R (R Z2928 u118 118) u128 128)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4420 u93 93),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1198,(R (R Z5210 u86 86) u100 100),Z1198,Z1198⟩,⟨(R u107 Z2222 107),(R Z6777 u116 116),(R u107 Z2222 107),(R u107 Z2222 107)⟩,⟨Z3385,Z7812,Z3385,Z3385⟩⟩,⟨⟨(R u28 Z566 28),(R Z4747 u78 78),(R u28 Z566 28),(R u28 Z566 28)⟩,⟨(R u96 Z1585 96),Z5463,(R u96 Z1585 96),(R u96 Z1585 96)⟩,⟨(R u107 Z2438 107),Z6913,(R u107 Z2438 107),(R u107 Z2438 107)⟩,Z3606⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3874,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u65 Z845 65),(R Z4910 u78 78),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1888,(R Z5690 u100 100),Z1888,Z1888⟩,⟨(R Z2743 u54 54),(R Z7172 u116 116),(R Z2743 u54 54),(R Z2743 u54 54)⟩⟩,⟨⟨Z271,Z4179,Z271,Z271⟩,⟨(R (R Z1020 u92 92) u116 116),Z5094,(R (R Z1020 u92 92) u116 116),(R (R Z1020 u92 92) u116 116)⟩,⟨Z2054,Z6047,Z2054,Z2054⟩,⟨(R (R (R (R u121 Z2964 121) u122 122) u123 123) u125 125),(R Z7477 u116 116),(R (R (R (R u121 Z2964 121) u122 122) u123 123) u125 125),(R (R (R (R u121 Z2964 121) u122 122) u123 123) u125 125)⟩⟩,⟨⟨Z436,Z4528,Z436,Z436⟩,⟨(R u57 (R u26 Z1242 26) 57),(R (R Z5250 u86 86) u100 100),(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,⟨Z2257,Z6818,Z2257,Z2257⟩,Z3455⟩,⟨⟨Z599,(R (R Z4772 u86 86) u100 100),Z599,Z599⟩,⟨(R u65 Z1694 65),Z5491,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R Z2480 u46 46) u64 64),Z6951,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,Z3665⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z3984 u86 86),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z911 u86 86) u90 90),(R Z4960 u78 78),(R (R Z911 u86 86) u90 90),(R (R Z911 u86 86) u90 90)⟩,⟨Z1922,(R Z5730 u124 124),Z1922,Z1922⟩,⟨(R Z2850 u51 51),Z7233,(R Z2850 u51 51),(R Z2850 u51 51)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4244 u86 86),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1077,(R Z5132 u100 100),Z1077,Z1077⟩,⟨(R u57 Z2089 57),Z6723,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R Z3232 u64 64),(R Z7520 u116 116),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R (R Z491 u78 78) u90 90),Z4640,(R (R Z491 u78 78) u90 90),(R (R Z491 u78 78) u90 90)⟩,⟨Z1367,(R Z5300 u86 86),Z1367,Z1367⟩,⟨Z2310,Z6866,Z2310,Z2310⟩,Z3506⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z4811 u124 124),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1744,(R (R Z5525 u93 93) u100 100),Z1744,Z1744⟩,⟨(R u121 Z2541 121),Z7011,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3733⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4027,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u115 Z952 115),(R (R Z4999 u78 78) u100 100),(R u115 Z952 115),(R u115 Z952 115)⟩,⟨(R (R Z1974 u110 110) u118 118),Z5773,(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨(R u115 Z2868 115),Z7298,(R u115 Z2868 115),(R u115 Z2868 115)⟩⟩,⟨⟨(R u7 Z336 7),Z4344,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u7 Z1148 7),Z5156,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R (R Z2159 u46 46) u58 58),Z6753,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨Z3326,Z7659,Z3326,Z3326⟩⟩,⟨⟨(R u107 Z538 107),(R Z4715 u124 124),(R u107 Z538 107),(R u107 Z538 107)⟩,⟨(R u28 (R u26 Z1410 26) 28),(R Z5443 u100 100),(R u28 (R u26 Z1410 26) 28),(R u28 (R u26 Z1410 26) 28)⟩,⟨Z2404,Z6892,Z2404,Z2404⟩,Z3566⟩,⟨⟨(R u71 Z736 71),Z4849,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R (R Z1790 u43 43) u51 51),(R (R Z5570 u93 93) u124 124),(R (R Z1790 u43 43) u51 51),(R (R Z1790 u43 43) u51 51)⟩,⟨(R (R (R Z2608 u116 116) u118 118) u122 122),Z7056,(R (R (R Z2608 u116 116) u118 118) u122 122),(R (R (R Z2608 u116 116) u118 118) u122 122)⟩,Z3782⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3833,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z791,(R Z4887 u124 124),Z791,Z791⟩,⟨Z1835,(R Z5666 u100 100),Z1835,Z1835⟩,⟨Z2684,Z7114,Z2684,Z2684⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4120 u78 78),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z986,(R (R Z5061 u86 86) u100 100),Z986,Z986⟩,⟨(R u71 Z2019 71),(R Z5850 u124 124),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z2940 57),Z7383,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z387,(R Z4485 u100 100),Z387,Z387⟩,⟨(R Z1207 u32 32),(R Z5215 u86 86),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R u107 Z2230 107),Z6793,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3422,Z7823,Z3422,Z3422⟩⟩,⟨⟨Z579,(R Z4751 u86 86),Z579,Z579⟩,⟨(R Z1605 u93 93),Z5469,(R Z1605 u93 93),(R Z1605 u93 93)⟩,⟨Z2443,Z6921,Z2443,Z2443⟩,Z3612⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3878,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u65 Z853 65),(R (R Z4919 u78 78) u124 124),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1897,(R Z5695 u100 100),Z1897,Z1897⟩,⟨Z2761,Z7177,Z2761,Z2761⟩⟩,⟨⟨(R (R Z297 u78 78) u86 86),(R Z4184 u124 124),(R (R Z297 u78 78) u86 86),(R (R Z297 u78 78) u86 86)⟩,⟨Z1025,Z5099,Z1025,Z1025⟩,⟨Z2064,Z6171,Z2064,Z2064⟩,⟨Z3079,(R Z7488 u116 116),Z3079,Z3079⟩⟩,⟨⟨(R u26 Z452 26),(R Z4548 u124 124),(R u26 Z452 26),(R u26 Z452 26)⟩,⟨(R u121 Z1276 121),(R (R (R Z5256 u86 86) u100 100) u124 124),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2261,Z6826,Z2261,Z2261⟩,Z3470⟩,⟨⟨Z620,(R Z4778 u86 86),Z620,Z620⟩,⟨(R u65 Z1701 65),Z5496,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2498,(R Z6957 u116 116),Z2498,Z2498⟩,Z3689⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3992,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R Z915 u86 86) u90 90),(R Z4965 u78 78),(R (R Z915 u86 86) u90 90),(R (R Z915 u86 86) u90 90)⟩,⟨Z1928,Z5737,Z1928,Z1928⟩,⟨Z2854,Z7244,Z2854,Z2854⟩⟩,⟨⟨(R u71 Z322 71),(R Z4314 u93 93),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z5137 u100 100),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u121 Z2115 121),Z6728,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3257,(R Z7559 u116 116),Z3257,Z3257⟩⟩,⟨⟨Z514,Z4652,Z514,Z514⟩,⟨Z1384,(R (R Z5310 u86 86) u124 124),Z1384,Z1384⟩,⟨(R Z2319 u46 46),Z6870,(R Z2319 u46 46),(R Z2319 u46 46)⟩,Z3527⟩,⟨⟨Z705,(R Z4818 u93 93),Z705,Z705⟩,⟨Z1757,(R (R (R Z5530 u93 93) u100 100) u124 124),Z1757,Z1757⟩,⟨(R u121 (R u115 Z2548 115) 121),Z7023,(R u121 (R u115 Z2548 115) 121),(R u121 (R u115 Z2548 115) 121)⟩,Z3739⟩⟩,⟨⟨⟨Z162,(R Z4041 u124 124),Z162,Z162⟩,⟨Z970,(R Z5017 u78 78),Z970,Z970⟩,⟨(R u7 Z1981 7),(R Z5784 u124 124),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2884,Z7308,Z2884,Z2884⟩⟩,⟨⟨(R u7 Z340 7),Z4360,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u71 Z1163 71),Z5174,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2166,Z6760,Z2166,Z2166⟩,⟨Z3351,Z7677,Z3351,Z3351⟩⟩,⟨⟨(R u28 Z549 28),(R Z4724 u124 124),(R u28 Z549 28),(R u28 Z549 28)⟩,⟨Z1464,(R Z5448 u100 100),Z1464,Z1464⟩,⟨(R Z2423 u43 43),Z6896,(R Z2423 u43 43),(R Z2423 u43 43)⟩,Z3575⟩,⟨⟨(R u71 Z745 71),(R Z4857 u124 124),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1819,(R Z5576 u93 93),Z1819,Z1819⟩,⟨(R u115 Z2651 115),Z7064,(R u115 Z2651 115),(R u115 Z2651 115)⟩,Z3799⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3859,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u96 Z804 96),Z4893,(R u96 Z804 96),(R u96 Z804 96)⟩,⟨Z1839,(R Z5671 u100 100),Z1839,Z1839⟩,⟨(R Z2689 u51 51),Z7148,(R Z2689 u51 51),(R Z2689 u51 51)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4132,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u28 Z990 28),(R Z5067 u86 86),(R u28 Z990 28),(R u28 Z990 28)⟩,⟨Z2030,Z5859,Z2030,Z2030⟩,⟨(R u57 Z2944 57),(R Z7393 u116 116),(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4491 u100 100),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u96 Z1217 96),(R Z5221 u86 86),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨(R (R u107 Z2239 107) u123 123),Z6799,(R (R u107 Z2239 107) u123 123),(R (R u107 Z2239 107) u123 123)⟩,⟨Z3428,Z7834,Z3428,Z3428⟩⟩,⟨⟨Z587,Z4758,Z587,Z587⟩,⟨(R u96 (R u94 Z1646 94) 96),Z5481,(R u96 (R u94 Z1646 94) 96),(R u96 (R u94 Z1646 94) 96)⟩,⟨Z2454,Z6928,Z2454,Z2454⟩,Z3642⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3882,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u26 Z875 26),(R (R Z4931 u78 78) u86 86),(R u26 Z875 26),(R u26 Z875 26)⟩,⟨Z1902,(R (R Z5703 u100 100) u124 124),Z1902,Z1902⟩,⟨(R (R Z2769 u118 118) u125 125),Z7197,(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4196 u86 86),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1044,(R Z5105 u93 93),Z1044,Z1044⟩,⟨Z2076,(R Z6683 u116 116),Z2076,Z2076⟩,⟨(R (R Z3092 u58 58) u64 64),(R Z7499 u116 116),(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨(R u26 Z459 26),(R Z4581 u124 124),(R u26 Z459 26),(R u26 Z459 26)⟩,⟨(R u28 (R u26 Z1291 26) 28),(R Z5270 u86 86),(R u28 (R u26 Z1291 26) 28),(R u28 (R u26 Z1291 26) 28)⟩,⟨(R Z2267 u43 43),Z6856,(R Z2267 u43 43),(R Z2267 u43 43)⟩,Z3475⟩,⟨⟨(R Z647 u78 78),(R Z4801 u100 100),(R Z647 u78 78),(R Z647 u78 78)⟩,⟨Z1723,(R Z5504 u124 124),Z1723,Z1723⟩,⟨(R Z2505 u128 128),Z6976,(R Z2505 u128 128),(R Z2505 u128 128)⟩,Z3707⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4009,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z940 u51 51),(R (R (R Z4977 u78 78) u93 93) u124 124),(R Z940 u51 51),(R Z940 u51 51)⟩,⟨(R (R Z1948 u46 46) u54 54),(R Z5750 u124 124),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R u115 Z2858 115),(R Z7270 u116 116),(R u115 Z2858 115),(R u115 Z2858 115)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4322 u100 100),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u7 Z1132 7),Z5145,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u121 (R u107 Z2123 107) 121),Z6734,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R (R Z3261 u125 125) u128 128),(R Z7566 u116 116),(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨(R Z519 u43 43),(R Z4666 u124 124),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R (R Z1392 u92 92) u123 123),(R Z5421 u93 93),(R (R Z1392 u92 92) u123 123),(R (R Z1392 u92 92) u123 123)⟩,⟨Z2336,(R Z6879 u116 116),Z2336,Z2336⟩,Z3545⟩,⟨⟨(R u7 Z714 7),(R Z4838 u100 100),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R Z1761 u100 100),(R Z5544 u93 93),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z2570,(R Z7032 u116 116),Z2570,Z2570⟩,Z3759⟩⟩,⟨⟨⟨Z166,Z4048,Z166,Z166⟩,⟨Z974,(R Z5036 u78 78),Z974,Z974⟩,⟨(R u7 Z1990 7),Z5822,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R Z2899 u54 54) u64 64),Z7326,(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4376 u93 93) u100 100),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u71 Z1171 71),Z5179,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R (R Z2185 u110 110) u122 122),Z6765,(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,⟨Z3357,Z7787,Z3357,Z3357⟩⟩,⟨⟨(R u28 Z554 28),(R Z4736 u78 78),(R u28 Z554 28),(R u28 Z554 28)⟩,⟨Z1553,(R Z5453 u100 100),Z1553,Z1553⟩,⟨Z2429,Z6900,Z2429,Z2429⟩,Z3585⟩,⟨⟨(R u71 Z751 71),Z4862,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1823,(R (R Z5584 u93 93) u124 124),Z1823,Z1823⟩,⟨(R (R (R u115 Z2660 115) u116 116) u123 123),Z7073,(R (R (R u115 Z2660 115) u116 116) u123 123),(R (R (R u115 Z2660 115) u116 116) u123 123)⟩,Z3805⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3864,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u1 Z817 1),(R (R Z4904 u78 78) u86 86),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1874,(R Z5684 u100 100),Z1874,Z1874⟩,⟨Z2719,Z7159,Z2719,Z2719⟩⟩,⟨⟨Z267,Z4162,Z267,Z267⟩,⟨Z1008,(R Z5088 u93 93),Z1008,Z1008⟩,⟨Z2047,(R Z5869 u124 124),Z2047,Z2047⟩,⟨(R (R u57 Z2948 57) u58 58),Z7433,(R (R u57 Z2948 57) u58 58),(R (R u57 Z2948 57) u58 58)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4506 u100 100) u124 124),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u96 Z1228 96),(R (R Z5231 u86 86) u93 93),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2253,Z6807,Z2253,Z2253⟩,Z3447⟩,⟨⟨(R Z595 u92 92),(R Z4766 u124 124),(R Z595 u92 92),(R Z595 u92 92)⟩,⟨(R u1 Z1666 1),(R Z5486 u124 124),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2472,Z6940,Z2472,Z2472⟩,Z3649⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z3974 u78 78),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u26 Z884 26),(R Z4955 u78 78),(R u26 Z884 26),(R u26 Z884 26)⟩,⟨Z1914,Z5710,Z1914,Z1914⟩,⟨Z2827,(R Z7213 u116 116),Z2827,Z2827⟩⟩,⟨⟨(R u7 Z314 7),(R Z4216 u86 86),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R (R Z1070 u86 86) u93 93),(R Z5114 u93 93),(R (R Z1070 u86 86) u93 93),(R (R Z1070 u86 86) u93 93)⟩,⟨Z2080,Z6715,Z2080,Z2080⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z7510 u116 116),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R (R Z487 u78 78) u90 90),Z4588,(R (R Z487 u78 78) u90 90),(R (R Z487 u78 78) u90 90)⟩,⟨(R u28 Z1346 28),(R Z5292 u86 86),(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨(R u107 Z2275 107),(R Z6861 u116 116),(R u107 Z2275 107),(R u107 Z2275 107)⟩,Z3500⟩,⟨⟨Z653,Z4806,Z653,Z653⟩,⟨Z1729,(R Z5508 u124 124),Z1729,Z1729⟩,⟨(R u57 Z2515 57),Z6981,(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3713⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4021,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z945,(R (R Z4994 u78 78) u100 100),Z945,Z945⟩,⟨Z1954,Z5768,Z1954,Z1954⟩,⟨(R u115 Z2863 115),Z7283,(R u115 Z2863 115),(R u115 Z2863 115)⟩⟩,⟨⟨(R u71 Z332 71),Z4332,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u7 Z1141 7),Z5151,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2136,Z6748,Z2136,Z2136⟩,⟨Z3319,Z7623,Z3319,Z3319⟩⟩,⟨⟨(R u107 Z526 107),(R Z4687 u124 124),(R u107 Z526 107),(R u107 Z526 107)⟩,⟨(R u28 (R u26 Z1398 26) 28),(R Z5427 u93 93),(R u28 (R u26 Z1398 26) 28),(R u28 (R u26 Z1398 26) 28)⟩,⟨(R (R Z2345 u110 110) u125 125),Z6887,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3550⟩,⟨⟨(R u7 Z722 7),(R Z4845 u100 100),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1765,(R Z5560 u93 93),Z1765,Z1765⟩,⟨(R (R Z2585 u54 54) u58 58),Z7048,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3775⟩⟩,⟨⟨⟨(R Z189 u100 100),(R (R Z4076 u78 78) u100 100),(R Z189 u100 100),(R Z189 u100 100)⟩,⟨(R u28 Z978 28),(R Z5041 u78 78),(R u28 Z978 28),(R u28 Z978 28)⟩,⟨(R u7 Z1996 7),Z5827,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2914,Z7339,Z2914,Z2914⟩⟩,⟨⟨(R u71 Z364 71),(R Z4412 u93 93),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1182,(R Z5188 u124 124),Z1182,Z1182⟩,⟨(R u107 Z2216 107),Z6770,(R u107 Z2216 107),(R u107 Z2216 107)⟩,⟨Z3375,Z7804,Z3375,Z3375⟩⟩,⟨⟨(R u28 Z560 28),(R Z4741 u78 78),(R u28 Z560 28),(R u28 Z560 28)⟩,⟨(R Z1577 u32 32),Z5458,(R Z1577 u32 32),(R Z1577 u32 32)⟩,⟨(R u107 Z2433 107),Z6906,(R u107 Z2433 107),(R u107 Z2433 107)⟩,Z3593⟩,⟨⟨Z771,Z4867,Z771,Z771⟩,⟨Z1827,(R Z5656 u100 100),Z1827,Z1827⟩,⟨(R (R u115 Z2665 115) u123 123),(R Z7080 u116 116),(R (R u115 Z2665 115) u123 123),(R (R u115 Z2665 115) u123 123)⟩,Z3822⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36292 ok36292)
