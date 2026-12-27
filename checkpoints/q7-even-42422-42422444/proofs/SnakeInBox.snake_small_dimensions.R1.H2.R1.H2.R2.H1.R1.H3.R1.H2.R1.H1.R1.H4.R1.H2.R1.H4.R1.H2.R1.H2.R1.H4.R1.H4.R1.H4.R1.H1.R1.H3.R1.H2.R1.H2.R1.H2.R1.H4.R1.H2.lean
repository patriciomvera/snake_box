import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1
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
private def s37120 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3522875) (lf 8781415875692177211418) (lf 90117)) (node (lf 87046201075363972919820304) (lf 116555749425163) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 35737953509409) (lf 8633977045384704884788) (lf 35737953509409) (lf 35737953509409)) (node (lf 14832853205) (lf 1103483074781839396) (lf 14832853205) (lf 14832853205))) (node (node (lf 900799099506311300) (lf 3285391) (lf 8781587024572645507120) (lf 900799099506311300)) (node (lf 31338833174537) (lf 7527046286976412385308) (lf 31338833174537) (lf 31338833174537)) (node (lf 127008023060679) (lf 7527172407557188288576) (lf 127008023060679) (lf 127008023060679)) (node (lf 15906676901) (lf 8781316786604770230280) (lf 15906676901) (lf 15906676901))) (node (node (lf 9731940489) (lf 125353654517800) (lf 9731940489) (lf 9731940489)) (node (lf 11879702699) (lf 918833285130780712) (lf 11879702699) (lf 11879702699)) (node (lf 130305886871749) (lf 8265123239698251857992) (lf 130305886871749) (lf 130305886871749)) (node (lf 16040943791) (lf 7231790286609372577804) (lf 16040943791) (lf 16040943791))) (node (node (lf 1261038684136964104) (lf 1116994971229945914) (lf 1261038684136964104) (lf 1261038684136964104)) (node (lf 12819161239) (lf 7896017206044386557996) (lf 12819161239) (lf 12819161239)) (node (lf 14430134467) (lf 1053962167089184858) (lf 14430134467) (lf 14430134467)) (node (lf 3293453) (lf 6493992585651732906004) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1335431) (lf 3195211) (lf 7305793446681575456800) (lf 1335431)) (node (lf 2885984291) (lf 1035947767908483083) (lf 2885984291) (lf 2885984291)) (node (lf 13624713411) (lf 981883682330198068) (lf 13624713411) (lf 13624713411)) (node (lf 14698602703) (lf 1103483075587145776) (lf 14698602703) (lf 14698602703))) (node (node (lf 81000833945388945089052676) (lf 3506553) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 102815948431523) (lf 8265006121918684200988) (lf 102815948431523) (lf 102815948431523)) (node (lf 13490512069) (lf 8043735284817523802176) (lf 13490512069) (lf 13490512069)) (node (lf 131407143526599) (lf 6493974564656153624584) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 5570224147) (lf 1026915279751708683) (lf 5570224147) (lf 5570224147)) (node (lf 62126769446953) (lf 954868679756480552) (lf 62126769446953) (lf 62126769446953)) (node (lf 1695823) (lf 9150639012831959007304) (lf 1695823) (lf 1695823)) (node (lf 2007267) (lf 7231817308207136849932) (lf 2007267) (lf 2007267))) (node (node (lf 8043618171440365453450) (lf 1035933474257109003) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 8120639529) (lf 7822320301741961707564) (lf 8120639529) (lf 8120639529)) (node (lf 14295802005) (lf 1117019159479058534) (lf 14295802005) (lf 14295802005)) (node (lf 3522841) (lf 7305604289999667413014) (lf 3522841) (lf 3522841)))) (node (node (node (lf 4630618117) (lf 3473749) (lf 7674638258362913259556) (lf 4630618117)) (node (lf 55528357437477) (lf 1035953265466703883) (lf 55528357437477) (lf 55528357437477)) (node (lf 55531042021381) (lf 7822284280641524072506) (lf 55531042021381) (lf 55531042021381)) (node (lf 15101304993) (lf 1103512763743715396) (lf 15101304993) (lf 15101304993))) (node (node (lf 7527046286980775231620) (lf 810733704162213916) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 11068262641749675245580) (lf 8043735265026314502172) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 50032947060803) (lf 8486484164185122619456) (lf 50032947060803) (lf 50032947060803)) (node (lf 1630363545429098570) (lf 7674593206973476683784) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 5704687637) (lf 954862086377865268) (lf 5704687637) (lf 5704687637)) (node (lf 12148170915) (lf 954875276826345512) (lf 12148170915) (lf 12148170915)) (node (lf 1958095) (lf 9150548947436481200212) (lf 1958095) (lf 1958095)) (node (lf 2039993) (lf 7674611223571009454092) (lf 2039993) (lf 2039993))) (node (node (lf 121506572230797) (lf 1026930675532202056) (lf 121506572230797) (lf 121506572230797)) (node (lf 104466155454634) (lf 8634085127377715462188) (lf 104466155454634) (lf 104466155454634)) (node (lf 14430036119) (lf 1103464381473275916) (lf 14430036119) (lf 14430036119)) (node (lf 3309863) (lf 7305676347593705472022) (lf 3309863) (lf 3309863)))) (node (node (node (lf 73735) (lf 3391845) (lf 7674737338654227218470) (lf 73735)) (node (lf 1026919682631049348) (lf 136347495825415) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 125908377182341) (lf 918836586081779770) (lf 125908377182341) (lf 125908377182341)) (node (lf 15504007331) (lf 7231754255613330292744) (lf 15504007331) (lf 15504007331))) (node (node (lf 1695879) (lf 1116978478823964700) (lf 1695879) (lf 1695879)) (node (lf 792728653582860428) (lf 9150611967044938924060) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 8634058124478226456714) (lf 8265060189303468556360) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 15906726093) (lf 7453367386077380771848) (lf 15906726093) (lf 15906726093))) (node (node (lf 5838659603) (lf 1116991671687872523) (lf 5838659603) (lf 5838659603)) (node (lf 99517816152213) (lf 1117012562409111592) (lf 99517816152213) (lf 99517816152213)) (node (lf 123709085556881) (lf 8412724221582542372950) (lf 123709085556881) (lf 123709085556881)) (node (lf 3227907) (lf 7231799298206673846292) (lf 3227907) (lf 3227907))) (node (node (lf 4228112407) (lf 1035940071326973963) (lf 4228112407) (lf 4228112407)) (node (lf 12953575583) (lf 7527136372163099492404) (lf 12953575583) (lf 12953575583)) (node (lf 136354475966664) (lf 1103489670777962516) (lf 136354475966664) (lf 136354475966664)) (node (lf 3178801) (lf 7231844337501482516506) (lf 3178801) (lf 3178801))))) (node (node (node (node (lf 286731) (lf 3408193) (lf 7674674281662374150170) (lf 286731)) (node (lf 106113677893777) (lf 981902372551442443) (lf 106113677893777) (lf 106113677893777)) (node (lf 106115691323553) (lf 918833287546896436) (lf 106115691323553) (lf 106115691323553)) (node (lf 15101305037) (lf 1103492970386636836) (lf 15101305037) (lf 15101305037))) (node (node (lf 1138699) (lf 3457393) (lf 7674728341350577111096) (lf 1138699)) (node (lf 31339370061833) (lf 9150359765465805717532) (lf 31339370061833) (lf 31339370061833)) (node (lf 8486430125394151096454) (lf 8265042170506912530496) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1892455) (lf 6493929528659879837704) (lf 1892455) (lf 1892455))) (node (node (lf 10805715081) (lf 9060614184) (lf 10805715081) (lf 10805715081)) (node (lf 11745452199) (lf 1008905279020367912) (lf 11745452199) (lf 11745452199)) (node (lf 121510062301381) (lf 981894677446475848) (lf 121510062301381) (lf 121510062301381)) (node (lf 7584211025) (lf 8781316788803793485836) (lf 7584211025) (lf 7584211025))) (node (node (lf 85231410240267290920763402) (lf 900825483422728203) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 104465954029718) (lf 810742498443296812) (lf 104465954029718) (lf 104465954029718)) (node (lf 8043744303020015894674) (lf 1026943867859796064) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 3244303) (lf 7674593213570546450452) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1597579) (lf 3375437) (lf 6494001601647080685604) (lf 1597579)) (node (lf 11208532131) (lf 1117012563415990362) (lf 11208532131) (lf 11208532131)) (node (lf 14161600707) (lf 1008905280094470196) (lf 14161600707) (lf 14161600707)) (node (lf 1761487) (lf 1103492971191943216) (lf 1761487) (lf 1761487))) (node (node (lf 112709673787525) (lf 3416479) (lf 112709673787525) (lf 112709673787525)) (node (lf 129205167055019) (lf 7527172387765978988572) (lf 129205167055019) (lf 129205167055019)) (node (lf 1646791) (lf 8634031095177303195712) (lf 1646791) (lf 1646791)) (node (lf 16711999717) (lf 7674566185375712411656) (lf 16711999717) (lf 16711999717))) (node (node (lf 14161191059) (lf 1116987274648551468) (lf 14161191059) (lf 14161191059)) (node (lf 91882494649641645491159056) (lf 1026926274868150312) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 5302214727) (lf 9150539935839179931724) (lf 5302214727) (lf 5302214727)) (node (lf 1859763) (lf 8781343810401557757964) (lf 1859763) (lf 1859763))) (node (node (lf 18143888236557) (lf 1116998269764829248) (lf 18143888236557) (lf 18143888236557)) (node (lf 136902151184565) (lf 9150485875051465343020) (lf 136902151184565) (lf 136902151184565)) (node (lf 65426780905495) (lf 1103464381204840456) (lf 65426780905495) (lf 65426780905495)) (node (lf 3293467) (lf 7231844335302459260950) (lf 3293467) (lf 3293467)))) (node (node (node (lf 9463472261) (lf 3424599) (lf 7674728330355460833316) (lf 9463472261)) (node (lf 99517413499043) (lf 1117018059967332363) (lf 99517413499043) (lf 99517413499043)) (node (lf 125907571876035) (lf 8486367067296275890234) (lf 125907571876035) (lf 125907571876035)) (node (lf 7181475939) (lf 1103512764146368586) (lf 7181475939) (lf 7181475939))) (node (node (lf 647199) (lf 954848891969896476) (lf 647199) (lf 647199)) (node (lf 1351104630041640972) (lf 9150539909450900865052) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 99740291233317385855918090) (lf 8634085138372831739968) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 131407546245291) (lf 6789194527430081380360) (lf 131407546245291) (lf 131407546245291))) (node (node (lf 117110136283283) (lf 981883680853491723) (lf 117110136283283) (lf 117110136283283)) (node (lf 1466515) (lf 1117004865827602472) (lf 1466515) (lf 1466515)) (node (lf 62128917192783) (lf 981901274516242516) (lf 62128917192783) (lf 62128917192783)) (node (lf 16376496348) (lf 7305739392490930634764) (lf 16376496348) (lf 16376496348))) (node (node (lf 121506572181645) (lf 109960223391816) (lf 121506572181645) (lf 121506572181645)) (node (lf 855786745484361882) (lf 9150611975841031946284) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 15101255881) (lf 1103483073171226636) (lf 15101255881) (lf 15101255881)) (node (lf 3457321) (lf 7674674279463350894614) (lf 3457321) (lf 3457321)))) (node (node (node (lf 1122439) (lf 3539301) (lf 7453277332776530870314) (lf 1122439)) (node (lf 88859811084653856798556166) (lf 774704900767809564) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8412670170696942895236) (lf 963872582355566650) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1876069) (lf 5534689829625983565832) (lf 1876069) (lf 1876069))) (node (node (lf 7600842271574581133446) (lf 98965375057960) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 1062946280693858444) (lf 810742494416699432) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 44535388921925) (lf 7896161336625625464904) (lf 44535388921925) (lf 44535388921925)) (node (lf 15906480301) (lf 8781541966586139164680) (lf 15906480301) (lf 15906480301))) (node (node (lf 14429642899) (lf 900822184887795723) (lf 14429642899) (lf 14429642899)) (node (lf 9002839869819446395028) (lf 123152819290152) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1008921229322158224) (lf 1026938370301657174) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 3482023) (lf 6051225691885624573972) (lf 3482023) (lf 3482023))) (node (node (lf 1319071) (lf 112159515082828) (lf 1319071) (lf 1319071)) (node (lf 12819325087) (lf 8265006135112823734324) (lf 12819325087) (lf 12819325087)) (node (lf 190221619118106) (lf 1103469879702585366) (lf 190221619118106) (lf 190221619118106)) (node (lf 3326257) (lf 6272631660065350516762) (lf 3326257) (lf 3326257))))) (node (node (node (node (lf 548899) (lf 3162439) (lf 6493992592248802672672) (lf 548899)) (node (lf 864779649745649808) (lf 117657073221718) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 106115624206496) (lf 8634031088580233429044) (lf 106115624206496) (lf 106115624206496)) (node (lf 14832738461) (lf 1103478676869480486) (lf 14832738461) (lf 14832738461))) (node (node (lf 614411) (lf 3424627) (lf 614411) (lf 614411)) (node (lf 32438747504683) (lf 8412526031313100505116) (lf 32438747504683) (lf 32438747504683)) (node (lf 1646665) (lf 900825486107148352) (lf 1646665) (lf 1646665)) (node (lf 13208400242012121219142) (lf 7674521149379438624776) (lf 13208400242012121219142) (lf 13208400242012121219142))) (node (node (lf 14027071633) (lf 136347495235595) (lf 14027071633) (lf 14027071633)) (node (lf 16040452263) (lf 1116991671687872552) (lf 16040452263) (lf 16040452263)) (node (lf 121509793800333) (lf 8634085142770878251080) (lf 121509793800333) (lf 121509793800333)) (node (lf 1657386792661942320) (lf 7231799293808627335180) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 102815008792731) (lf 963875879145439243) (lf 102815008792731) (lf 102815008792731)) (node (lf 4362543157) (lf 9150422824656682041388) (lf 4362543157) (lf 4362543157)) (node (lf 1531270608053633044) (lf 1053965465624068192) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3162391) (lf 7305739396888977145876) (lf 3162391) (lf 3162391)))) (node (node (node (lf 7158066364012550996100) (lf 3539277) (lf 6789167521225479897124) (lf 7158066364012550996100)) (node (lf 11476983971) (lf 1035951066443415563) (lf 11476983971) (lf 11476983971)) (node (lf 8338874188302428700867) (lf 8634112153373526245428) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 6510223393) (lf 1103490772705525816) (lf 6510223393) (lf 6510223393))) (node (node (lf 95118293049477) (lf 112159246352395) (lf 95118293049477) (lf 95118293049477)) (node (lf 8633913991695816810634) (lf 8412616103305648078876) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 1646789) (lf 8265105220901695832128) (lf 1646789) (lf 1646789)) (node (lf 136354878750920) (lf 6789140484234552836104) (lf 136354878750920) (lf 136354878750920))) (node (node (lf 12013756563) (lf 864790088797028363) (lf 12013756563) (lf 12013756563)) (node (lf 105564995961004) (lf 1116998268757737512) (lf 105564995961004) (lf 105564995961004)) (node (lf 14027448519) (lf 9150566957436944203852) (lf 14027448519) (lf 14027448519)) (node (lf 2007269) (lf 7305631306099873546252) (lf 2007269) (lf 2007269))) (node (node (lf 1279039888305635340) (lf 918844284475113544) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 1414164371814629418) (lf 9150539918246993887276) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 14430134471) (lf 1103478674856214536) (lf 14430134471) (lf 14430134471)) (node (lf 3490077) (lf 6493992586751244533782) (lf 3490077) (lf 3490077)))) (node (node (node (lf 10000375941) (lf 3473755) (lf 7305703377987562766374) (lf 10000375941)) (node (lf 125906229502117) (lf 1117019160485757030) (lf 125906229502117) (lf 125906229502117)) (node (lf 117111747322053) (lf 7822320309438543102010) (lf 117111747322053) (lf 117111747322053)) (node (lf 7181459523) (lf 5682227753418909384712) (lf 7181459523) (lf 7181459523))) (node (node (lf 1302673) (lf 963856091493089308) (lf 1302673) (lf 1302673)) (node (lf 130304007577771) (lf 8265123215508996046876) (lf 130304007577771) (lf 130304007577771)) (node (lf 129206509478091) (lf 9150611986836148224064) (lf 129206509478091) (lf 129206509478091)) (node (lf 131407411765419) (lf 7231952413996934955016) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 117110136283269) (lf 1026919677798285323) (lf 117110136283269) (lf 117110136283269)) (node (lf 31339638579237) (lf 1053958868151468072) (lf 31339638579237) (lf 31339638579237)) (node (lf 62128917192777) (lf 1026937270790029396) (lf 62128917192777) (lf 62128917192777)) (node (lf 991329) (lf 7453340366678639755276) (lf 991329) (lf 991329))) (node (node (lf 990878240020267148) (lf 1117002666804314123) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 11732417495893935505438) (lf 7084387492795500675124) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 16711950549) (lf 1103512759985618956) (lf 16711950549) (lf 16711950549)) (node (lf 3260715) (lf 7453367393773962166294) (lf 3260715) (lf 3260715)))) (node (node (node (lf 1122313) (lf 3359083) (lf 8781587021274110623786) (lf 1122313)) (node (lf 15503515811) (lf 981870486713860124) (lf 15503515811) (lf 15503515811)) (node (lf 56630151028807) (lf 1008908578629353530) (lf 56630151028807) (lf 56630151028807)) (node (lf 1603336999258325028) (lf 6124985639985762959368) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 3288473613) (lf 109960223064104) (lf 3288473613) (lf 3288473613)) (node (lf 4228259887) (lf 963864884028997672) (lf 4228259887) (lf 4228259887)) (node (lf 1495239061920104516) (lf 8486457146985404858440) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 110620845065368920025317422) (lf 5682263784414951669772) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 3825393685) (lf 954865381221548043) (lf 3825393685) (lf 3825393685)) (node (lf 12416606375) (lf 1117019159478976552) (lf 12416606375) (lf 12416606375)) (node (lf 6107603027) (lf 1053959968065929302) (lf 6107603027) (lf 6107603027)) (node (lf 3211529) (lf 7453178241490100633620) (lf 3211529) (lf 3211529))) (node (node (lf 12819095703) (lf 963886874261880843) (lf 12819095703) (lf 12819095703)) (node (lf 1564847) (lf 864790092018352180) (lf 1564847) (lf 1564847)) (node (lf 14832853147) (lf 1103483073842315286) (lf 14832853147) (lf 14832853147)) (node (lf 3473717) (lf 6789149501329412243482) (lf 3473717) (lf 3473717))))) (node (node (node (node (lf 1204357) (lf 3342663) (lf 7231952427191074488352) (lf 1204357)) (node (lf 1008911880453079184) (lf 1008926172627337306) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 4765294659) (lf 8634040095779488186420) (lf 4765294659) (lf 4765294659)) (node (lf 15101255887) (lf 1103492970520854566) (lf 15101255887) (lf 15101255887))) (node (node (lf 1663115) (lf 3408249) (lf 1663115) (lf 1663115)) (node (lf 90068884478223274941366282) (lf 837755300114546716) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 44535120437257) (lf 8265060184905422045248) (lf 44535120437257) (lf 44535120437257)) (node (lf 15504007335) (lf 7453178234893030866952) (lf 15504007335) (lf 15504007335))) (node (node (lf 1543675923) (lf 900814488306286603) (lf 1543675923) (lf 1543675923)) (node (lf 35737416605737) (lf 102262098051112) (lf 35737416605737) (lf 35737416605737)) (node (lf 8707800064226900869260) (lf 1026930673720262728) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 811091) (lf 6051225687487578062860) (lf 811091) (lf 811091))) (node (node (lf 120409073868947) (lf 1008911878976176192) (lf 120409073868947) (lf 120409073868947)) (node (lf 8120639541) (lf 8265006130714777223212) (lf 8120639541) (lf 8120639541)) (node (lf 121510330785989) (lf 1053967664647323748) (lf 121510330785989) (lf 121510330785989)) (node (lf 3293463) (lf 7453367392674450538516) (lf 3293463) (lf 3293463)))) (node (node (node (lf 2483101701) (lf 3342673) (lf 6789194542823244169252) (lf 2483101701)) (node (lf 15235113123) (lf 123154631360608) (lf 15235113123) (lf 15235113123)) (node (lf 55530505183301) (lf 9150639001836842729524) (lf 55530505183301) (lf 55530505183301)) (node (lf 1843409) (lf 1103496270666399806) (lf 1843409) (lf 1843409))) (node (node (lf 6346382602072256233604) (lf 85771235426332) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 26941055131685) (lf 7822338307344378200092) (lf 26941055131685) (lf 26941055131685)) (node (lf 14027399305) (lf 963875880890449984) (lf 14027399305) (lf 14027399305)) (node (lf 16644882632) (lf 6494001586253917896712) (lf 16644882632) (lf 16644882632))) (node (node (lf 3556941843) (lf 918833285130780683) (lf 3556941843) (lf 3556941843)) (node (lf 1466419) (lf 1026930672914726952) (lf 1466419) (lf 1466419)) (node (lf 1695947) (lf 1026932872743518284) (lf 1695947) (lf 1695947)) (node (lf 8121147479) (lf 6789149493632830849036) (lf 8121147479) (lf 8121147479))) (node (node (lf 88521223397517) (lf 1008916276754251848) (lf 88521223397517) (lf 88521223397517)) (node (lf 11584834533905444192282) (lf 981879284283686956) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 14430036119) (lf 1103492968507588616) (lf 14430036119) (lf 14430036119)) (node (lf 3162407) (lf 6789149499130388987926) (lf 3162407) (lf 3162407)))) (node (node (node (lf 13221666949) (lf 3440993) (lf 7453313359374526644262) (lf 13221666949)) (node (lf 1026919682631049378) (lf 128652189499498) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 125907571875973) (lf 8486403096093294919738) (lf 125907571875973) (lf 125907571875973)) (node (lf 15369789635) (lf 6272523563778688778248) (lf 15369789635) (lf 15369789635))) (node (node (lf 1433739) (lf 85770967580700) (lf 1433739) (lf 1433739)) (node (lf 97318390243469) (lf 8634085118581622439964) (lf 97318390243469) (lf 97318390243469)) (node (lf 120410416439491) (lf 9150639008433912496192) (lf 120410416439491) (lf 120410416439491)) (node (lf 1071986469458493610) (lf 8781478916191355863048) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 954862087049461892) (lf 1053941278180196404) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1387137825643986964) (lf 1008923970718318632) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 114912858317001) (lf 9150639019429028773972) (lf 114912858317001) (lf 114912858317001)) (node (lf 794689) (lf 8781559983183671934988) (lf 794689) (lf 794689))) (node (node (lf 2214846487) (lf 963882479503720524) (lf 2214846487) (lf 2214846487)) (node (lf 106115691405487) (lf 8486340042399976734772) (lf 106115691405487) (lf 106115691405487)) (node (lf 123159665344712) (lf 1103473178103300116) (lf 123159665344712) (lf 123159665344712)) (node (lf 3440941) (lf 7674755344256643710998) (lf 3440941) (lf 3440941)))) (node (node (node (lf 4899086345) (lf 3506539) (lf 7305793455477668479024) (lf 4899086345)) (node (lf 31338833174565) (lf 85769423487004) (lf 31338833174565) (lf 31338833174565)) (node (lf 98531217785703672605851654) (lf 1035930176393625658) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15369789605) (lf 7231790284410349322248) (lf 15369789605) (lf 15369789605))) (node (node (lf 5435957257) (lf 119856096297000) (lf 5435957257) (lf 5435957257)) (node (lf 7449468971) (lf 1116987273641295912) (lf 7449468971) (lf 7449468971)) (node (lf 1495239061920055308) (lf 8265105225299742343240) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 16040943847) (lf 6272559594774731063308) (lf 16040943847) (lf 16040943847))) (node (node (lf 2214764553) (lf 1008908580441292858) (lf 2214764553) (lf 2214764553)) (node (lf 12416508055) (lf 6862999537914772619308) (lf 12416508055) (lf 12416508055)) (node (lf 14698586323) (lf 9150593986731289870426) (lf 14698586323) (lf 14698586323)) (node (lf 3178765) (lf 7231844334202947633172) (lf 3178765) (lf 3178765))) (node (node (lf 4362346525) (lf 1026937269984591883) (lf 4362346525) (lf 4362346525)) (node (lf 35738356228129) (lf 8043681235024925491252) (lf 35738356228129) (lf 35738356228129)) (node (lf 14698504347) (lf 1103472079396962336) (lf 14698504347) (lf 14698504347)) (node (lf 3391803) (lf 7010528444612839030810) (lf 3391803) (lf 3391803)))))) (node (node (node (node (node (lf 286725) (lf 3277119) (lf 7453277323980437848090) (lf 286725)) (node (lf 106113677910173) (lf 116557561593940) (lf 106113677910173) (lf 106113677910173)) (node (lf 11806208975238511067168) (lf 900818889037381684) (lf 11806208975238511067168) (lf 11806208975238511067168)) (node (lf 14832853197) (lf 1103486373316771876) (lf 14832853197) (lf 14832853197))) (node (node (lf 900799099506311300) (lf 3309935) (lf 7674701319752812838968) (lf 900799099506311300)) (node (lf 31339370061861) (lf 7822194192156302082076) (lf 31339370061861) (lf 31339370061861)) (node (lf 127007486173379) (lf 7822320312737077985344) (lf 127007486173379) (lf 127007486173379)) (node (lf 15369543845) (lf 5903633718300100444168) (lf 15369543845) (lf 15369543845))) (node (node (lf 10805715085) (lf 126450682626059) (lf 10805715085) (lf 10805715085)) (node (lf 11879702695) (lf 954862082686615592) (lf 11879702695) (lf 11879702695)) (node (lf 112713566560397) (lf 8412697192288196706376) (lf 112713566560397) (lf 112713566560397)) (node (lf 16040911055) (lf 7305577262904345001996) (lf 16040911055) (lf 16040911055))) (node (node (lf 1269787) (lf 1116994970222805003) (lf 1269787) (lf 1269787)) (node (lf 104465954128038) (lf 8043591158634331406380) (lf 104465954128038) (lf 104465954128038)) (node (lf 14430134419) (lf 9150639022727563657306) (lf 14430134419) (lf 14430134419)) (node (lf 3326221) (lf 6789140490831622602772) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1597575) (lf 3244363) (lf 7674728328156437577760) (lf 1597575)) (node (lf 2886000675) (lf 1053962166686400523) (lf 2886000675) (lf 2886000675)) (node (lf 14161584323) (lf 9150566944242804670516) (lf 14161584323) (lf 14161584323)) (node (lf 1794263) (lf 1103486374122078256) (lf 1794263) (lf 1794263))) (node (node (lf 81000834017446539126980612) (lf 3539321) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 129204227498147) (lf 8412580074508629049372) (lf 129204227498147) (lf 129204227498147)) (node (lf 13490512069) (lf 8265096213702441074752) (lf 13490512069) (lf 13490512069)) (node (lf 131407143526567) (lf 6789122469836043321352) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 10134659219) (lf 1035922479140667403) (lf 10134659219) (lf 10134659219)) (node (lf 91880723694654925561987088) (lf 963875879145439272) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 5436465227) (lf 1117002666804641864) (lf 5436465227) (lf 5436465227)) (node (lf 2007251) (lf 7305604284502109274124) (lf 2007251) (lf 2007251))) (node (node (lf 8043618172539877081226) (lf 105562176880704) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 12953526453) (lf 8043681230626878980140) (lf 12953526453) (lf 12953526453)) (node (lf 9003002017000365523092) (lf 1117021358502314090) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3195163) (lf 7453178242589612261398) (lf 3195163) (lf 3195163)))) (node (node (node (lf 2483200005) (lf 3490133) (lf 7231952429390097743908) (lf 2483200005)) (node (lf 55528894308389) (lf 1053967664244621323) (lf 55528894308389) (lf 55528894308389)) (node (lf 97926090784102505085681668) (lf 7896071256936496496698) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15101206689) (lf 1103496271203270726) (lf 15101206689) (lf 15101206689))) (node (node (lf 253969) (lf 837755296490422283) (lf 253969) (lf 253969)) (node (lf 1351106279510458404) (lf 8412670146501176623132) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 58829979623499) (lf 981890279399964736) (lf 58829979623499) (lf 58829979623499)) (node (lf 1630363545429098538) (lf 6494019600652427411464) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 46732801187861) (lf 963869285364187188) (lf 46732801187861) (lf 46732801187861)) (node (lf 12148170899) (lf 1008918473160097832) (lf 12148170899) (lf 12148170899)) (node (lf 1712209) (lf 8412697198885266473044) (lf 1712209) (lf 1712209)) (node (lf 2007277) (lf 6789194529629104635916) (lf 2007277) (lf 2007277))) (node (node (lf 88521223348365) (lf 1035937872303685643) (lf 88521223348365) (lf 88521223348365)) (node (lf 104466155454618) (lf 1008900882047959084) (lf 104466155454618) (lf 104466155454618)) (node (lf 15101255893) (lf 1103473177566429196) (lf 15101255893) (lf 15101255893)) (node (lf 3326247) (lf 7305703369191469744150) (lf 3326247) (lf 3326247)))) (node (node (node (lf 188423) (lf 3424613) (lf 8781587019075087368230) (lf 188423)) (node (lf 1368103) (lf 136348502524016) (lf 1368103) (lf 1368103)) (node (lf 8412670172896167502018) (lf 9150503897146556252218) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15772442819) (lf 7305541231908302716936) (lf 15772442819) (lf 15772442819))) (node (node (lf 1433759) (lf 94560953106443) (lf 1433759) (lf 1433759)) (node (lf 1062946280693907620) (lf 9150620974244193681436) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 8634058123378647646346) (lf 8633995070778330677320) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 15906726061) (lf 7674728314962298044424) (lf 15906726061) (lf 15906726061))) (node (node (lf 5838725143) (lf 1116991672963498036) (lf 5838725143) (lf 5838725143)) (node (lf 101716973625493) (lf 1026943867054456872) (lf 101716973625493) (lf 101716973625493)) (node (lf 1008921229322191048) (lf 8634085150467459645526) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 3293443) (lf 7305586274501646270484) (lf 3293443) (lf 3293443))) (node (node (lf 10805829787) (lf 1053954470104891403) (lf 10805829787) (lf 10805829787)) (node (lf 1581247) (lf 7822284277342989189172) (lf 1581247) (lf 1581247)) (node (lf 1794139) (lf 1103490770289606676) (lf 1794139) (lf 1794139)) (node (lf 3211569) (lf 7305631313796454940698) (lf 3211569) (lf 3211569))))) (node (node (node (node (lf 548875) (lf 3547567) (lf 7453340374375221149722) (lf 548875)) (node (lf 123705863938193) (lf 1008923970718318603) (lf 123705863938193) (lf 123705863938193)) (node (lf 106115288670369) (lf 9150503893848021368884) (lf 106115288670369) (lf 106115288670369)) (node (lf 15101304989) (lf 1103496268921569316) (lf 15101304989) (lf 15101304989))) (node (node (lf 106507) (lf 3482023) (lf 7674737348549831868472) (lf 106507)) (node (lf 10920724719606218145828) (lf 7084360458003596869660) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 8486466154191170060422) (lf 8412616123096857378880) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 56631493189671) (lf 6789077433839769534472) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 11879456905) (lf 7516520459) (lf 11879456905) (lf 11879456905)) (node (lf 12819226795) (lf 1026919677798285352) (lf 12819226795) (lf 12819226795)) (node (lf 130306155323589) (lf 9150566955237920948296) (lf 130306155323589) (lf 130306155323589)) (node (lf 7584210993) (lf 6051207673089068548108) (lf 7584210993) (lf 7584210993))) (node (node (lf 85232590831888008332066826) (lf 918839882200645639) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 104465551376534) (lf 9150395803058917769260) (lf 104465551376534) (lf 104465551376534)) (node (lf 1744981) (lf 9150612004428334268512) (lf 1744981) (lf 1744981)) (node (lf 3260687) (lf 6789167512429386874900) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1335443) (lf 3440973) (lf 6789149506826970382372) (lf 1335443)) (node (lf 11476967587) (lf 1117012562409111563) (lf 11476967587) (lf 11476967587)) (node (lf 15235342531) (lf 9150593965840568942644) (lf 15235342531) (lf 15235342531)) (node (lf 1761439) (lf 1103496269726875696) (lf 1761439) (lf 1761439))) (node (node (lf 95118293082253) (lf 3383707) (lf 95118293082253) (lf 95118293082253)) (node (lf 129205167022243) (lf 7822320292945868685340) (lf 129205167022243) (lf 129205167022243)) (node (lf 13490512009) (lf 954868681635692608) (lf 13490512009) (lf 13490512009)) (node (lf 15504023753) (lf 6125057697579801018376) (lf 15504023753) (lf 15504023753))) (node (node (lf 10403111059) (lf 1116987273641295883) (lf 10403111059) (lf 10403111059)) (node (lf 106114751783085) (lf 1035933474257109032) (lf 106114751783085) (lf 106114751783085)) (node (lf 7449731147) (lf 963882477960216652) (lf 7449731147) (lf 7449731147)) (node (lf 1728691) (lf 6051252709085342334988) (lf 1728691) (lf 1728691))) (node (node (lf 15944730714125) (lf 1116998268757737483) (lf 15944730714125) (lf 15944730714125)) (node (lf 136352328261812) (lf 9150503889449974857772) (lf 136352328261812) (lf 136352328261812)) (node (lf 1540295949585891398) (lf 1103472077786349576) (lf 1540295949585891398) (lf 1540295949585891398)) (node (lf 3375389) (lf 7305631311597431685142) (lf 3375389) (lf 3375389)))) (node (node (node (lf 10000343173) (lf 3359067) (lf 7674737337554715590692) (lf 10000343173)) (node (lf 125905692565667) (lf 1117018061242564708) (lf 125905692565667) (lf 125905692565667)) (node (lf 117111747289283) (lf 864793390553235514) (lf 117111747289283) (lf 117111747289283)) (node (lf 7181492323) (lf 1103512764549021776) (lf 7181492323) (lf 7181492323))) (node (node (lf 81605370723245044590002182) (lf 954848888546885643) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1351106279510409228) (lf 8265105201110486532124) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 99740291233317385788735498) (lf 1008911877164236864) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 130307900137643) (lf 7231916385199915925512) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 99516339626117) (lf 981883684142137396) (lf 99516339626117) (lf 99516339626117)) (node (lf 12550824099) (lf 963886874261880872) (lf 12550824099) (lf 12550824099)) (node (lf 53331750395977) (lf 9150566961834990714964) (lf 53331750395977) (lf 53331750395977)) (node (lf 1958079) (lf 7453313345080875483148) (lf 1958079) (lf 1958079))) (node (node (lf 720662262378037388) (lf 109958679560203) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 1564735) (lf 9150620983040286703660) (lf 1564735) (lf 1564735)) (node (lf 16711950551) (lf 1103486371706159116) (lf 16711950551) (lf 16711950551)) (node (lf 3162411) (lf 8781478923887937257494) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1237127) (lf 3359079) (lf 7674638261661448142890) (lf 1237127)) (node (lf 10847144904496058220550) (lf 810733698323644444) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 8412670172895966150788) (lf 9150548933142830039098) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 195719848542276) (lf 5682263782215928414216) (lf 195719848542276) (lf 195719848542276))) (node (node (lf 1187857) (lf 105562176487464) (lf 1187857) (lf 1187857)) (node (lf 1433647) (lf 864785690750451752) (lf 1433647) (lf 1433647)) (node (lf 44535388921869) (lf 8043735289215570313288) (lf 44535388921869) (lf 44535388921869)) (node (lf 1067481769849749676) (lf 7674755336560062316552) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 963857191810515078) (lf 918836587625283642) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 1098977826827436180) (lf 1117015860944044072) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1008921229187940496) (lf 9150611998930776129622) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 3514795) (lf 6789095454835348815892) (lf 3514795) (lf 3514795))) (node (node (lf 10671579287) (lf 1117004866834595916) (lf 10671579287) (lf 10671579287)) (node (lf 1564859) (lf 8412580087702768582708) (lf 1564859) (lf 1564859)) (node (lf 1558295504352788506) (lf 1103472078725873686) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3375413) (lf 6789140494130157486106) (lf 3375413) (lf 3375413))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3211591) (lf 6789140497428692369440) (lf 77978150488493595035746308)) (node (lf 1008894837821505680) (lf 1117010364392734806) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 869299194036617376) (lf 954862084565925940) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 8265136760400524181660) (lf 1103483074916057126) (lf 8265136760400524181660) (lf 8265136760400524181660))) (node (node (lf 1155211) (lf 3539315) (lf 1155211) (lf 1155211)) (node (lf 32438613270563) (lf 8633886960198017777692) (lf 32438613270563) (lf 32438613270563)) (node (lf 44535120453701) (lf 9150485886046581620800) (lf 44535120453701) (lf 44535120453701)) (node (lf 13208400242012121219110) (lf 5903651732698609958920) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 14027202705) (lf 136348770959400) (lf 14027202705) (lf 14027202705)) (node (lf 16040583343) (lf 864793387331960872) (lf 16040583343) (lf 16040583343)) (node (lf 130305886822541) (lf 1008916275210747976) (lf 130305886822541) (lf 130305886822541)) (node (lf 974947) (lf 7305586270103599759372) (lf 974947) (lf 974947))) (node (node (lf 102814874558611) (lf 981890277923356683) (lf 102814874558611) (lf 102814874558611)) (node (lf 66524816023605) (lf 7379562415175108132908) (lf 66524816023605) (lf 66524816023605)) (node (lf 186922681532436) (lf 9150639026026098540640) (lf 186922681532436) (lf 186922681532436)) (node (lf 3211543) (lf 7674674278363839266836) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1089541) (lf 3178833) (lf 7231889378995314442276) (lf 1089541)) (node (lf 12013854883) (lf 1053965465221333003) (lf 12013854883) (lf 12013854883)) (node (lf 1613893) (lf 1035926877858742324) (lf 1613893) (lf 1613893)) (node (lf 193520556703776) (lf 1103496270263746616) (lf 193520556703776) (lf 193520556703776))) (node (node (lf 112710479093893) (lf 117656804573195) (lf 112710479093893) (lf 112710479093893)) (node (lf 8633913990596238000266) (lf 8633977032190565351452) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 13490495625) (lf 8412679173491640680512) (lf 13490495625) (lf 13490495625)) (node (lf 16644882660) (lf 7231862342004387381256) (lf 16644882660) (lf 16644882660))) (node (node (lf 14161240211) (lf 864790093830291508) (lf 14161240211) (lf 14161240211)) (node (lf 97318457409680) (lf 918844280247222312) (lf 97318457409680) (lf 97318457409680)) (node (lf 1712335) (lf 8412724216084984234060) (lf 1712335) (lf 1712335)) (node (lf 2007253) (lf 7453205258689818394636) (lf 2007253) (lf 2007253))) (node (node (lf 1279038238836817932) (lf 954873077803057163) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 1414164371814629402) (lf 8265105209906579554348) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 14430134423) (lf 1103483072902791176) (lf 14430134423) (lf 14430134423)) (node (lf 3522845) (lf 6789140491931134230550) (lf 3522845) (lf 3522845)))) (node (node (node (lf 11074117765) (lf 3490139) (lf 7010591501604692099110) (lf 11074117765)) (node (lf 125905692565637) (lf 1117019159478976523) (lf 125905692565637) (lf 125905692565637)) (node (lf 125907840344261) (lf 8043681238323460374586) (lf 125907840344261) (lf 125907840344261)) (node (lf 7181459491) (lf 5903588682303826657288) (lf 7181459491) (lf 7181459491))) (node (node (lf 1433745) (lf 981870486713761803) (lf 1433745) (lf 1433745)) (node (lf 95119232770189) (lf 981870488190664732) (lf 95119232770189) (lf 95119232770189)) (node (lf 120410282221763) (lf 1035933474928508992) (lf 120410282221763) (lf 120410282221763)) (node (lf 129207851638955) (lf 7305739390291907379208) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 810733704834072708) (lf 1026919680415924276) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 1387139475112869924) (lf 116555749425192) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 101553310987325458780586000) (lf 9150611997831264501844) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 991297) (lf 7674728317161321299980) (lf 991297) (lf 991297))) (node (node (lf 990879889489035404) (lf 1117002668079775816) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 1432179870104141854) (lf 7379535397975390371892) (lf 1432179870104141854) (lf 1432179870104141854)) (node (lf 16711852233) (lf 1103464382010146836) (lf 16711852233) (lf 16711852233)) (node (lf 3309867) (lf 7674728322658879438870) (lf 3309867) (lf 3309867)))) (node (node (node (lf 2751537157) (lf 3391851) (lf 7231952435987167510576) (lf 2751537157)) (node (lf 15503581351) (lf 1008892084880736284) (lf 15503581351) (lf 15503581351)) (node (lf 56630687899719) (lf 9150593969139103825978) (lf 56630687899719) (lf 56630687899719)) (node (lf 195719848296484) (lf 6493920521460625080328) (lf 195719848296484) (lf 195719848296484))) (node (node (lf 5435957261) (lf 109955994943499) (lf 5435957261) (lf 5435957261)) (node (lf 7449485359) (lf 1008900880973791272) (lf 7449485359) (lf 7449485359)) (node (lf 12248998395249496195084) (lf 8634031099575349706824) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 13503521126143666798638) (lf 5903624713299868942348) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 2214780937) (lf 963872583899070522) (lf 2214780937) (lf 2214780937)) (node (lf 12416606359) (lf 128650377510952) (lf 12416606359) (lf 12416606359)) (node (lf 6107619411) (lf 9150639020528540401750) (lf 6107619411) (lf 6107619411)) (node (lf 3227913) (lf 7674539170375017906196) (lf 3227913) (lf 3227913))) (node (node (lf 1302679) (lf 981901273039798283) (lf 1302679) (lf 1302679)) (node (lf 1564831) (lf 9150449850652492824628) (lf 1564831) (lf 1564831)) (node (lf 121510733373595) (lf 1103489670912180246) (lf 121510733373595) (lf 121510733373595)) (node (lf 3506485) (lf 7453232287984164061210) (lf 3506485) (lf 3506485))))) (node (node (node (node (lf 1335429) (lf 3408201) (lf 7305739403486046912544) (lf 1335429)) (node (lf 1008911880453062800) (lf 1026940570868416602) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 5033730115) (lf 963869283820683316) (lf 5033730115) (lf 5033730115)) (node (lf 1843415) (lf 1103496269055787046) (lf 1843415) (lf 1843415))) (node (node (lf 1155085) (lf 3424633) (lf 1155085) (lf 1155085)) (node (lf 90068884532267569981440010) (lf 7379562406379015110684) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1477224663142154308) (lf 918839884616663104) (lf 1477224663142154308) (lf 1477224663142154308)) (node (lf 16040911047) (lf 7674539163777948139528) (lf 16040911047) (lf 16040911047))) (node (node (lf 1812111379) (lf 918828887084204043) (lf 1812111379) (lf 1812111379)) (node (lf 26941055115281) (lf 1116994970222805032) (lf 26941055115281) (lf 26941055115281)) (node (lf 8707854109071898132620) (lf 9150611991234194735176) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 811059) (lf 6125012663782550487052) (lf 811059) (lf 811059))) (node (node (lf 6862900449933387776138) (lf 1026926277217255488) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 4362543145) (lf 8412580083304722071596) (lf 4362543145) (lf 4362543145)) (node (lf 117112149942421) (lf 9150639028225121796196) (lf 117112149942421) (lf 117112149942421)) (node (lf 3408153) (lf 7674728321559367811092) (lf 3408153) (lf 3408153)))) (node (node (node (lf 4630585349) (lf 3375445) (lf 7231916400593078714404) (lf 4630585349)) (node (lf 8338730055520019054755) (lf 1117015861950873696) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 42336097181701) (lf 1116991671688364084) (lf 42336097181701) (lf 42336097181701)) (node (lf 1843361) (lf 1103490773510832196) (lf 1843361) (lf 1843361))) (node (node (lf 7526974222789667537028) (lf 774704907143184412) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 26941055131661) (lf 8265060165114212745244) (lf 26941055131661) (lf 26941055131661)) (node (lf 1646729) (lf 9150548936441364922432) (lf 1646729) (lf 1646729)) (node (lf 16644866248) (lf 6789149491433807593480) (lf 16644866248) (lf 16644866248))) (node (node (lf 3557007381) (lf 918833289358835764) (lf 3557007381) (lf 3557007381)) (node (lf 3959857203) (lf 1053952271081603112) (lf 3959857203) (lf 3959857203)) (node (lf 16040714443) (lf 9150611993433217990732) (lf 16040714443) (lf 16040714443)) (node (lf 7986798679) (lf 7453232280287582666764) (lf 7986798679) (lf 7986798679))) (node (node (lf 121506840682651) (lf 1008916274136809483) (lf 121506840682651) (lf 121506840682651)) (node (lf 105015911276715) (lf 9150566939844758159404) (lf 105015911276715) (lf 105015911276715)) (node (lf 14430134471) (lf 1103496267042521096) (lf 14430134471) (lf 14430134471)) (node (lf 3211559) (lf 7305658333195195957270) (lf 3211559) (lf 3211559)))) (node (node (node (lf 13221798021) (lf 3490145) (lf 7674674288259443916838) (lf 13221798021)) (node (lf 1026915284114751620) (lf 1117021359509012586) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 125908377247941) (lf 8633977048683239768122) (lf 125908377247941) (lf 125908377247941)) (node (lf 15369789603) (lf 6493884492663606050824) (lf 15369789603) (lf 15369789603))) (node (node (lf 1695883) (lf 85769423388683) (lf 1695883) (lf 1695883)) (node (lf 130304007577765) (lf 1008892085954936860) (lf 130304007577765) (lf 130304007577765)) (node (lf 129207314768067) (lf 1116998268758130752) (lf 129207314768067) (lf 129207314768067)) (node (lf 1062978719843958954) (lf 7305766411889671651336) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 7822230220957683957892) (lf 98963563118603) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1387139475112755220) (lf 117655261069352) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 123709085573325) (lf 1117009263874408532) (lf 123709085573325) (lf 123709085573325)) (node (lf 3162371) (lf 8781587004781436207116) (lf 3162371) (lf 3162371))) (node (node (lf 4228128799) (lf 1008918473160097803) (lf 4228128799) (lf 4228128799)) (node (lf 106115691405471) (lf 837768494254080052) (lf 106115691405471) (lf 106115691405471)) (node (lf 136354475983060) (lf 1103475377126588436) (lf 136354475983060) (lf 136354475983060)) (node (lf 3457325) (lf 6051252716781923729434) (lf 3457325) (lf 3457325)))) (node (node (node (lf 4899282953) (lf 3539307) (lf 7453367408067613327408) (lf 4899282953)) (node (lf 22542605918217) (lf 1116978477548240924) (lf 22542605918217) (lf 22542605918217)) (node (lf 98531217821735768226848774) (lf 9150620990736868098106) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 130307497681061) (lf 7305577260705321746440) (lf 130307497681061) (lf 130307497681061))) (node (node (lf 3288604689) (lf 123154362794024) (lf 3288604689) (lf 3288604689)) (node (lf 4228243495) (lf 837768490630152232) (lf 4228243495) (lf 4228243495)) (node (lf 114912724082885) (lf 8412679177889687191624) (lf 114912724082885) (lf 114912724082885)) (node (lf 131407411994831) (lf 6493920523659648335884) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 3825475605) (lf 1053944576715079738) (lf 3825475605) (lf 3825475605)) (node (lf 12819259559) (lf 7084360466799689891884) (lf 12819259559) (lf 12819259559)) (node (lf 14295916739) (lf 1026940569324912730) (lf 14295916739) (lf 14295916739)) (node (lf 3195149) (lf 7305631310497920057364) (lf 3195149) (lf 3195149))) (node (node (lf 6509830173) (lf 1035944469373550603) (lf 6509830173) (lf 6509830173)) (node (lf 35738356162593) (lf 8265042163909842763828) (lf 35738356162593) (lf 35738356162593)) (node (lf 120410684874907) (lf 1103483074513403936) (lf 120410684874907) (lf 120410684874907)) (node (lf 3440955) (lf 7305676349792728727578) (lf 3440955) (lf 3440955)))))) (node (node (node (node (node (lf 548869) (lf 3309887) (lf 7305739400187512029210) (lf 548869)) (node (lf 123705863954589) (lf 1117009264881107028) (lf 123705863954589) (lf 123705863954589)) (node (lf 106115691389105) (lf 9150485879449511854132) (lf 106115691389105) (lf 106115691389105)) (node (lf 14832853149) (lf 1103489671851704356) (lf 14832853149) (lf 14832853149))) (node (node (lf 109960357789828) (lf 3342703) (lf 7305793459875714990136) (lf 109960357789828)) (node (lf 26940786647049) (lf 8264916049926136627228) (lf 26940786647049) (lf 26940786647049)) (node (lf 127008023044291) (lf 7896107289032050409536) (lf 127008023044291) (lf 127008023044291)) (node (lf 130307497435301) (lf 6051207670890045292552) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 11879456909) (lf 126453166161960) (lf 11879456909) (lf 11879456909)) (node (lf 12819243183) (lf 963869282075574312) (lf 12819243183) (lf 12819243183)) (node (lf 121509793849485) (lf 8486484168583169130568) (lf 121509793849485) (lf 121509793849485)) (node (lf 16040911023) (lf 7453151215494289850380) (lf 16040911023) (lf 16040911023))) (node (node (lf 50031738724379) (lf 1116994971498381370) (lf 50031738724379) (lf 50031738724379)) (node (lf 104465954128022) (lf 8264952087519248678956) (lf 104465954128022) (lf 104465954128022)) (node (lf 14698569923) (lf 1117012562409291866) (lf 14698569923) (lf 14698569923)) (node (lf 3162383) (lf 7674584206371291693076) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1204363) (lf 3293515) (lf 7674737335355692335136) (lf 1204363)) (node (lf 3422871587) (lf 119854284357643) (lf 3422871587) (lf 3422871587)) (node (lf 15235326147) (lf 8412724202890844700724) (lf 15235326147) (lf 15235326147)) (node (lf 1794255) (lf 1103489672657010736) (lf 1794255) (lf 1794255))) (node (node (lf 86321394720901) (lf 3187075) (lf 86321394720901) (lf 86321394720901)) (node (lf 129205167038635) (lf 864776897878818844) (lf 129205167038635) (lf 129205167038635)) (node (lf 14027399367) (lf 8412670166292385923136) (lf 14027399367) (lf 14027399367)) (node (lf 127008828350631) (lf 7231844327605877866504) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 10403094675) (lf 1053936877918584843) (lf 10403094675) (lf 10403094675)) (node (lf 91882494582086001678942224) (lf 981890277923356712) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 5436465223) (lf 8043735291414593568844) (lf 5436465223) (lf 5436465223)) (node (lf 2007219) (lf 7453178237092054122508) (lf 2007219) (lf 2007219))) (node (node (lf 1286173) (lf 105560632983563) (lf 1286173) (lf 1286173)) (node (lf 16711622837) (lf 8265042159511796252716) (lf 16711622837) (lf 16711622837)) (node (lf 1761367) (lf 1103458883646619656) (lf 1761367) (lf 1761367)) (node (lf 3244315) (lf 6051252714582900473878) (lf 3244315) (lf 3244315)))) (node (node (node (lf 4630683653) (lf 3539285) (lf 7305739405685070168100) (lf 4630683653)) (node (lf 55528894341157) (lf 125351842578443) (lf 55528894341157) (lf 55528894341157)) (node (lf 97926681079912863791333380) (lf 8265006138411358617658) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1859683) (lf 1103512763877933126) (lf 1859683) (lf 1859683))) (node (node (lf 647179) (lf 864776894657298443) (lf 647179) (lf 647179)) (node (lf 11068262641749675245580) (lf 8634031075386093895708) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 99739700883462732043010058) (lf 9150566950839874437184) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1630363545428901930) (lf 7231889363602151653384) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 99516339626131) (lf 963869282075574283) (lf 99516339626131) (lf 99516339626131)) (node (lf 1532083) (lf 1026932871938015272) (lf 1532083) (lf 1532083)) (node (lf 53331750412361) (lf 8486484175180238897236) (lf 53331750412361) (lf 53331750412361)) (node (lf 2007261) (lf 7453277316283856453644) (lf 2007261) (lf 2007261))) (node (node (lf 121506840682645) (lf 1053952271081603083) (lf 121506840682645) (lf 121506840682645)) (node (lf 104466155389082) (lf 9150593961442522431532) (lf 104466155389082) (lf 104466155389082)) (node (lf 14430150857) (lf 1103475376589717516) (lf 14430150857) (lf 14430150857)) (node (lf 3375401) (lf 7674638250666331865110) (lf 3375401) (lf 3375401)))) (node (node (node (lf 319495) (lf 3457381) (lf 6789194546121779052586) (lf 319495)) (node (lf 56627600613411) (lf 136347495825419) (lf 56627600613411) (lf 56627600613411)) (node (lf 7822338331541218279556) (lf 8043735281518988918842) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15772442787) (lf 7453115184498247565320) (lf 15772442787) (lf 15772442787))) (node (node (lf 1695903) (lf 98965106622504) (lf 1695903) (lf 1695903)) (node (lf 1062946280693907596) (lf 9150638988642703196188) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 8634058124478159274122) (lf 918844282663174216) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 15906676941) (lf 7453376393276635529224) (lf 15906676941) (lf 15906676941))) (node (node (lf 10256777031044682629126) (lf 864793392096739386) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 1098979476296319140) (lf 1035951066443415592) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 8265082710607389065360) (lf 1008923971792142422) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 3318163) (lf 7674521155976508391444) (lf 3318163) (lf 3318163))) (node (node (lf 10805829783) (lf 1053954472319729740) (lf 10805829783) (lf 10805829783)) (node (lf 12953575599) (lf 7896071253637961613364) (lf 12953575599) (lf 12953575599)) (node (lf 190221619183690) (lf 1103496267847827476) (lf 190221619183690) (lf 190221619183690)) (node (lf 3244337) (lf 7453205266386399789082) (lf 3244337) (lf 3244337))))) (node (node (node (node (lf 286739) (lf 3178821) (lf 8781587012478017601562) (lf 286739)) (node (lf 123708011454621) (lf 1035945568885194763) (lf 123708011454621) (lf 123708011454621)) (node (lf 106115624272048) (lf 8043735278220454035508) (lf 106115624272048) (lf 106115624272048)) (node (lf 14832804045) (lf 1103512761596231716) (lf 14832804045) (lf 14832804045))) (node (node (lf 221195) (lf 3359091) (lf 7674755362948341383224) (lf 221195)) (node (lf 10920724719606218129416) (lf 8043591149838238384156) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 8486466157489772093574) (lf 8486403099391829803072) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 61029808136231) (lf 7231799291609604079624) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 14026940553) (lf 9329049640) (lf 14026940553) (lf 14026940553)) (node (lf 16040452267) (lf 1035926877187244072) (lf 16040452267) (lf 16040452267)) (node (lf 114912724033677) (lf 8412724213885960978504) (lf 114912724033677) (lf 114912724033677)) (node (lf 62129856716849) (lf 6272568601973985820684) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 85232590957989897410068490) (lf 918839882200645643) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1515577) (lf 7379535393577343860780) (lf 1515577) (lf 1515577)) (node (lf 186922681647172) (lf 1035951067114553440) (lf 186922681647172) (lf 186922681647172)) (node (lf 3293455) (lf 6789194534027151147028) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1597587) (lf 3457357) (lf 7305658340891777351716) (lf 1597587)) (node (lf 12013838499) (lf 1117012563684425818) (lf 12013838499) (lf 12013838499)) (node (lf 14161633475) (lf 1026919678603984948) (lf 14161633475) (lf 14161633475)) (node (lf 1008926177661403294) (lf 1103512762401538096) (lf 1008926177661403294) (lf 1008926177661403294))) (node (node (lf 112710479126669) (lf 85770966892555) (lf 112710479126669) (lf 112710479126669)) (node (lf 6862972516324592599178) (lf 8043681221830785957916) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 13490512009) (lf 9150539929242110165056) (lf 13490512009) (lf 13490512009)) (node (lf 16711999689) (lf 6272631650169745866760) (lf 16711999689) (lf 16711999689))) (node (node (lf 12013723795) (lf 1116987274916986924) (lf 12013723795) (lf 12013723795)) (node (lf 106114751766673) (lf 1053947873035026472) (lf 106114751766673) (lf 106114751766673)) (node (lf 7449731143) (lf 9150548943038434689100) (lf 7449731143) (lf 7449731143)) (node (lf 134155586912434) (lf 6789122472035066576908) (lf 134155586912434) (lf 134155586912434))) (node (node (lf 18143888187405) (lf 1116998270033264704) (lf 18143888187405) (lf 18143888187405)) (node (lf 1531963) (lf 8412670155297269645356) (lf 1531963) (lf 1531963)) (node (lf 1540295949585891350) (lf 1103473177297993736) (lf 1540295949585891350) (lf 1540295949585891350)) (node (lf 3440925) (lf 7674566193072293806102) (lf 3440925) (lf 3440925)))) (node (node (node (lf 11074084997) (lf 3391835) (lf 6789167522324991524902) (lf 11074084997)) (node (lf 125906229436579) (lf 1053968763756265483) (lf 125906229436579) (lf 125906229436579)) (node (lf 125907840311491) (lf 9150449853951027707962) (lf 125907840311491) (lf 125907840311491)) (node (lf 6913024067) (lf 5460866824533992112136) (lf 6913024067) (lf 6913024067))) (node (node (lf 1187979) (lf 963856091224653852) (lf 1187979) (lf 1187979)) (node (lf 97318390292645) (lf 963856089681149980) (lf 97318390292645) (lf 97318390292645)) (node (lf 113813212455107) (lf 9150593972437638709312) (lf 113813212455107) (lf 113813212455107)) (node (lf 131407411962059) (lf 7305703361494888349704) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 117108525670533) (lf 1008905279020367883) (lf 117108525670533) (lf 117108525670533)) (node (lf 12550824083) (lf 981901273039798312) (lf 12550824083) (lf 12550824083)) (node (lf 62127843418185) (lf 1008922872280514644) (lf 62127843418185) (lf 62127843418185)) (node (lf 1949886) (lf 7674674273965792755724) (lf 1949886) (lf 1949886))) (node (node (lf 990879889489084564) (lf 109960491827272) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 35738356244511) (lf 9150638997438796218412) (lf 35738356244511) (lf 35738356244511)) (node (lf 16711868617) (lf 1103490769752735756) (lf 16711868617) (lf 16711868617)) (node (lf 3195179) (lf 7305766419586253045782) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1368199) (lf 3408231) (lf 7453313361573549899818) (lf 1368199)) (node (lf 10847144907794660253702) (lf 864776894657396764) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 8412670172896167501956) (lf 981886980865081402) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 195719848542244) (lf 5903624711100845686792) (lf 195719848542244) (lf 195719848542244))) (node (node (lf 1140957193) (lf 105557411561483) (lf 1140957193) (lf 1140957193)) (node (lf 3288719403) (lf 900814488306286632) (lf 3288719403) (lf 3288719403)) (node (lf 42336231399437) (lf 8265096218100487585864) (lf 42336231399437) (lf 42336231399437)) (node (lf 1957999) (lf 8781587002582412951560) (lf 1957999) (lf 1957999))) (node (node (lf 2214780949) (lf 918836583665713163) (lf 2214780949) (lf 2214780949)) (node (lf 1098979476296204436) (lf 125351842578472) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 1728595) (lf 1035945569556414550) (lf 1728595) (lf 1728595)) (node (lf 3383707) (lf 7231817312605183361044) (lf 3383707) (lf 3383707))) (node (node (lf 12819095707) (lf 1117004865827602443) (lf 12819095707) (lf 12819095707)) (node (lf 12819325103) (lf 8486367063997741006900) (lf 12819325103) (lf 12819325103)) (node (lf 1558295504352788506) (lf 1103473178237517846) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3391797) (lf 7453223280784909303834) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 1106053) (lf 3227975) (lf 6494001599448057430048) (lf 1106053)) (node (lf 1008911880453079196) (lf 1117010363385823243) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 106115221553312) (lf 9150539922645040398388) (lf 106115221553312) (lf 106115221553312)) (node (lf 15101288663) (lf 1103489671985922086) (lf 15101288663) (lf 15101288663))) (node (node (lf 1269899) (lf 3252619) (lf 1269899) (lf 1269899)) (node (lf 58827831877675) (lf 810733702350274588) (lf 58827831877675) (lf 58827831877675)) (node (lf 40136939708425) (lf 7822338327135587500096) (lf 40136939708425) (lf 40136939708425)) (node (lf 16040911075) (lf 6789095448238279049224) (lf 16040911075) (lf 16040911075))) (node (node (lf 7674638256168252833928) (lf 810742494416699403) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 1450033) (lf 981886979388424232) (lf 1450033) (lf 1450033)) (node (lf 8707854109071898132676) (lf 9150593976835685220424) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 974931) (lf 7453160222693544607756) (lf 974931) (lf 974931))) (node (node (lf 120407060603027) (lf 1008911878707740736) (lf 120407060603027) (lf 120407060603027)) (node (lf 3825639465) (lf 7822284272944942678060) (lf 3825639465) (lf 3825639465)) (node (lf 14295916741) (lf 1117015860944175200) (lf 14295916741) (lf 14295916741)) (node (lf 3227927) (lf 8781478922788425629716) (lf 3227927) (lf 3227927)))) (node (node (node (lf 872488965) (lf 3211601) (lf 7453250307880231714852) (lf 872488965)) (node (lf 15235080355) (lf 123154362925152) (lf 15235080355) (lf 15235080355)) (node (lf 55531042021443) (lf 9150620987438333214772) (lf 55531042021443) (lf 55531042021443)) (node (lf 1843421) (lf 1103489673596534846) (lf 1843421) (lf 1843421))) (node (node (lf 112711552835717) (lf 123154362793995) (lf 112711552835717) (lf 112711552835717)) (node (lf 8633913991695749628042) (lf 900805694897848348) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 13490495625) (lf 8486466149786613104704) (lf 13490495625) (lf 13490495625)) (node (lf 15436906696) (lf 7305649318299359805448) (lf 15436906696) (lf 15436906696))) (node (node (lf 7748434236364146507923) (lf 900818886352863243) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 105564995960976) (lf 954873077803057192) (lf 105564995960976) (lf 105564995960976)) (node (lf 16040730831) (lf 1008918474234003532) (lf 16040730831) (lf 16040730831)) (node (lf 2007221) (lf 7674566187574735667212) (lf 2007221) (lf 2007221))) (node (node (lf 1279039888305586188) (lf 954873081494143048) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 1414164371814563866) (lf 963864885774172204) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 1761479) (lf 1103489669972656136) (lf 1761479) (lf 1761479)) (node (lf 3277089) (lf 7305649325995941199894) (lf 3277089) (lf 3277089)))) (node (node (node (lf 13221601413) (lf 3539291) (lf 7231952430489609371686) (lf 13221601413)) (node (lf 125906229436549) (lf 1117019160754192486) (lf 125906229436549) (lf 125906229436549)) (node (lf 125908377215173) (lf 8265042167208377647162) (lf 125908377215173) (lf 125908377215173)) (node (lf 15504023779) (lf 6051162634893771505672) (lf 15504023779) (lf 15504023779))) (node (node (lf 1695889) (lf 1008892087498440732) (lf 1695889) (lf 1695889)) (node (lf 130303739125925) (lf 9150566931048665137180) (lf 130303739125925) (lf 130303739125925)) (node (lf 129206375243971) (lf 9150620994035402981440) (lf 129206375243971) (lf 129206375243971)) (node (lf 1071986469458690250) (lf 7453313342881852227592) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 954848892909928580) (lf 1053941277911760948) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1387139475112869908) (lf 1117009263874179112) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 101553901283135817486237712) (lf 9150621005030519259220) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 925793) (lf 7453376395475658784780) (lf 925793) (lf 925793))) (node (node (lf 1302559) (lf 954875276826345483) (lf 1302559) (lf 1302559)) (node (lf 1432179320012783646) (lf 7527109350565335220276) (lf 1432179320012783646) (lf 1432179320012783646)) (node (lf 16711950537) (lf 1103469879568367636) (lf 16711950537) (lf 16711950537)) (node (lf 3375405) (lf 7453376400973216923670) (lf 3375405) (lf 3375405)))) (node (node (node (lf 4899020805) (lf 3441003) (lf 7305739412282139934768) (lf 4899020805)) (node (lf 1035923583015338118) (lf 1026906483658653724) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 56630687883331) (lf 1026922977138868282) (lf 56630687883331) (lf 56630687883331)) (node (lf 15906676963) (lf 6789068426640514777096) (lf 15906676963) (lf 15906676963))) (node (node (lf 2214731785) (lf 109960491499560) (lf 2214731785) (lf 2214731785)) (node (lf 3154468903) (lf 1026915279751708712) (lf 3154468903) (lf 3154468903)) (node (lf 1495239061920104460) (lf 954873079682203720) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 13503521126143398363182) (lf 6051198665889813790732) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 3825475607) (lf 981886982408585274) (lf 3825475607) (lf 3825475607)) (node (lf 12819308711) (lf 1117021358502264872) (lf 12819308711) (lf 12819308711)) (node (lf 5839151171) (lf 1117010363386036310) (lf 5839151171) (lf 5839151171)) (node (lf 3293449) (lf 6051252713483388846100) (lf 3293449) (lf 3293449))) (node (node (lf 1564831) (lf 1008922871206674443) (lf 1564831) (lf 1564831)) (node (lf 1581121) (lf 7527172400960118521908) (lf 1581121) (lf 1581121)) (node (lf 14698569931) (lf 1103490770423824406) (lf 14698569931) (lf 14698569931)) (node (lf 3522869) (lf 6494019610548032061466) (lf 3522869) (lf 3522869))))) (node (node (node (node (lf 1597573) (lf 3457353) (lf 7674674284960909033504) (lf 1597573)) (node (lf 1335331) (lf 1026940568519524363) (lf 1335331) (lf 1335331)) (node (lf 5033746499) (lf 9150548929844295155764) (lf 5033746499) (lf 5033746499)) (node (lf 1843407) (lf 1103512761730449446) (lf 1843407) (lf 1843407))) (node (node (lf 42334217805837) (lf 3449251) (lf 42334217805837) (lf 42334217805837)) (node (lf 102816082665643) (lf 7822284264148849655836) (lf 102816082665643) (lf 102816082665643)) (node (lf 1477224663142137864) (lf 9150503900445091135552) (lf 1477224663142137864) (lf 1477224663142137864)) (node (lf 16040911015) (lf 6051252706886319079432) (lf 16040911015) (lf 16040911015))) (node (node (lf 1812127763) (lf 981879282806915083) (lf 1812127763) (lf 1812127763)) (node (lf 62125695672361) (lf 900825483422728232) (lf 62125695672361) (lf 62125695672361)) (node (lf 8707854107422429315212) (lf 1035937872975020104) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 679987) (lf 6272586616372495335436) (lf 679987) (lf 679987))) (node (node (lf 8043492070650799079562) (lf 1026926277485690944) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 66524816023593) (lf 864785693971841068) (lf 66524816023593) (lf 66524816023593)) (node (lf 14832804037) (lf 1117018059967430756) (lf 14832804037) (lf 14832804037)) (node (lf 3424537) (lf 7674737328758622568468) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1409392645) (lf 3391829) (lf 7305703376888051138596) (lf 1409392645)) (node (lf 1351717) (lf 1117015860944044043) (lf 1351717) (lf 1351717)) (node (lf 55531042054213) (lf 7379562422871689527354) (lf 55531042054213) (lf 55531042054213)) (node (lf 15101206689) (lf 1103492972534120516) (lf 15101206689) (lf 15101206689))) (node (node (lf 7527046280383705464964) (lf 810733703893778460) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 24741897609229) (lf 918820093407363100) (lf 24741897609229) (lf 24741897609229)) (node (lf 1663051) (lf 8265123235300205346880) (lf 1663051) (lf 1663051)) (node (lf 1925227) (lf 7231871349203642138632) (lf 1925227) (lf 1925227))) (node (node (lf 5704491029) (lf 954862086109429812) (lf 5704491029) (lf 5704491029)) (node (lf 1482931) (lf 109958679560232) (lf 1482931) (lf 1482931)) (node (lf 1695943) (lf 9150621000632472748108) (lf 1695943) (lf 1695943)) (node (lf 2039929) (lf 6789167508031340363788) (lf 2039929) (lf 2039929))) (node (node (lf 86322065875085) (lf 1008916277022687304) (lf 86322065875085) (lf 86322065875085)) (node (lf 105015911211163) (lf 8412724198492798189612) (lf 105015911211163) (lf 105015911211163)) (node (lf 14430134423) (lf 1103512759717183496) (lf 14430134423) (lf 14430134423)) (node (lf 3227943) (lf 7674593214670058078230) (lf 3227943) (lf 3227943)))) (node (node (node (lf 7231862348606289805445) (lf 3514795) (lf 8781478932684030279718) (lf 7231862348606289805445)) (node (lf 1026919682161262724) (lf 1117021358502264843) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 117111747289221) (lf 900822187572265018) (lf 117111747289221) (lf 117111747289221)) (node (lf 15772475619) (lf 6789032397843495747592) (lf 15772475619) (lf 15772475619))) (node (node (lf 1302663) (lf 1116978478555529244) (lf 1302663) (lf 1302663)) (node (lf 130304007577741) (lf 9150593952646429409308) (lf 130304007577741) (lf 130304007577741)) (node (lf 8043708269824413548682) (lf 7822338331533634011208) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1071985919098699946) (lf 7674701293364533772296) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 954862087519248516) (lf 98965375549492) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 101716973740197) (lf 1008926169741606952) (lf 101716973740197) (lf 101716973740197)) (node (lf 123709085556937) (lf 981902374027870294) (lf 123709085556937) (lf 123709085556937)) (node (lf 3187075) (lf 5903633724897170210836) (lf 3187075) (lf 3187075))) (node (node (lf 2080595991) (lf 1026932871938015243) (lf 2080595991) (lf 2080595991)) (node (lf 12953575611) (lf 9150422829054728552500) (lf 12953575611) (lf 12953575611)) (node (lf 136353804878024) (lf 1103478675661520916) (lf 136353804878024) (lf 136353804878024)) (node (lf 3506477) (lf 6272613645666841002010) (lf 3506477) (lf 3506477)))) (node (node (node (lf 79791760605864921497911300) (lf 3162479) (lf 7674728336952530599984) (lf 79791760605864921497911300)) (node (lf 31339370061863) (lf 6641602571436743295004) (lf 31339370061863) (lf 31339370061863)) (node (lf 98531217821735768159698950) (lf 9150639005135377612858) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 125909316706469) (lf 7453151213295266594824) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 5436088337) (lf 123154631229480) (lf 5436088337) (lf 5436088337)) (node (lf 7449468967) (lf 864790088797028392) (lf 7449468967) (lf 7449468967)) (node (lf 130306155323595) (lf 963880278936961096) (lf 130306155323595) (lf 130306155323595)) (node (lf 131407411994799) (lf 6789068428839538032652) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 3825377289) (lf 102262098051083) (lf 3825377289) (lf 3825377289)) (node (lf 12819259543) (lf 7527082324569524437036) (lf 12819259543) (lf 12819259543)) (node (lf 14295916691) (lf 9150612001129799385178) (lf 14295916691) (lf 14295916691)) (node (lf 3244301) (lf 7453205263087864905748) (lf 3244301) (lf 3244301))) (node (node (lf 53330676293661) (lf 1053958868151468043) (lf 53330676293661) (lf 53330676293661)) (node (lf 4362592305) (lf 8412616116499787612212) (lf 4362592305) (lf 4362592305)) (node (lf 990912328639266970) (lf 1103473179177041956) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3473723) (lf 7453250302382673575962) (lf 3473723) (lf 3473723)))))) (node (node (node (node (node (lf 155659) (lf 3350935) (lf 7453313352777456877594) (lf 155659)) (node (lf 123708011454623) (lf 1117009263874179083) (lf 123708011454623) (lf 123708011454623)) (node (lf 106115691389089) (lf 7822338320538517733428) (lf 106115691389089) (lf 106115691389089)) (node (lf 15101305045) (lf 1103490771363348516) (lf 15101305045) (lf 15101305045))) (node (node (lf 109960827576454) (lf 3408241) (lf 7453367412465659838520) (lf 109960827576454)) (node (lf 31338833158153) (lf 8412490002516081475612) (lf 31338833158153) (lf 31338833158153)) (node (lf 7896134315035445444742) (lf 8043681241621995257920) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 9003074083391570215076) (lf 6124994647185017716744) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 14026940557) (lf 128652189450280) (lf 14026940557) (lf 14026940557)) (node (lf 16040468655) (lf 981883680853491752) (lf 16040468655) (lf 16040468655)) (node (lf 130305886871693) (lf 8634058121173113978952) (lf 130305886871693) (lf 130305886871693)) (node (lf 1076488969238724782) (lf 7674512144379207122956) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 50031738740763) (lf 900825487650652224) (lf 50031738740763) (lf 50031738740763)) (node (lf 101167016493206) (lf 8486313016404165951532) (lf 101167016493206) (lf 101167016493206)) (node (lf 14698569875) (lf 8634103170363527299168) (lf 14698569875) (lf 14698569875)) (node (lf 3211535) (lf 6789149498030877360148) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1335435) (lf 3342667) (lf 8781587015776552484896) (lf 1335435)) (node (lf 6644097059) (lf 119856096477274) (lf 6644097059) (lf 6644097059)) (node (lf 13624729795) (lf 8634085131775761973300) (lf 13624729795) (lf 13624729795)) (node (lf 1794207) (lf 1103490772168654896) (lf 1794207) (lf 1794207))) (node (node (lf 95117487743109) (lf 3219847) (lf 95117487743109) (lf 95117487743109)) (node (lf 102816082649251) (lf 9150449837458353291292) (lf 102816082649251) (lf 102816082649251)) (node (lf 14027399367) (lf 8486457142587358347328) (lf 14027399367) (lf 14027399367)) (node (lf 1071983720075411622) (lf 7305631303900850290696) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 12013707411) (lf 94565516541963) (lf 12013707411) (lf 12013707411)) (node (lf 91882494649641645491191824) (lf 1008911876090232872) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 7449747535) (lf 954875278705459276) (lf 7449747535) (lf 7449747535)) (node (lf 1859795) (lf 7674539165976971395084) (lf 1859795) (lf 1859795))) (node (node (lf 18143888236565) (lf 105562445316160) (lf 18143888236565) (lf 18143888236565)) (node (lf 16711688377) (lf 900814490990870572) (lf 16711688377) (lf 16711688377)) (node (lf 47834326425623) (lf 1103463281693196296) (lf 47834326425623) (lf 47834326425623)) (node (lf 3277083) (lf 6789122477532624715798) (lf 3277083) (lf 3277083)))) (node (node (node (lf 4630814725) (lf 3359063) (lf 7674674287159932289060) (lf 4630814725)) (node (lf 88255274378863047984037892) (lf 1117018060974129252) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 117111478853827) (lf 8412580091001303466042) (lf 117111478853827) (lf 117111478853827)) (node (lf 6913040483) (lf 1103496271471706186) (lf 6913040483) (lf 6913040483))) (node (node (lf 385055) (lf 918820094950866972) (lf 385055) (lf 385055)) (node (lf 1351106279510458380) (lf 954848890426392604) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 99740291179273090748661770) (lf 8412724209487914467392) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1630361895557480490) (lf 7305676339897124077576) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 117108525670547) (lf 981883683873701940) (lf 117108525670547) (lf 117108525670547)) (node (lf 1466531) (lf 112157702848552) (lf 1466531) (lf 1466531)) (node (lf 62127843434569) (lf 8634058127770183745620) (lf 62127843434569) (lf 62127843434569)) (node (lf 1941725) (lf 7231952416195958210572) (lf 1941725) (lf 1941725))) (node (node (lf 121506840682637) (lf 1053952273296474184) (lf 121506840682637) (lf 121506840682637)) (node (lf 102816283967642) (lf 1026915280557473836) (lf 102816283967642) (lf 102816283967642)) (node (lf 16711868629) (lf 1103478675124649996) (lf 16711868629) (lf 16711868629)) (node (lf 3408169) (lf 7305739397988488773654) (lf 3408169) (lf 3408169)))) (node (node (node (lf 581639) (lf 3506533) (lf 7231916403891613597738) (lf 581639)) (node (lf 10846892702916925472774) (lf 136348770959472) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 8412634141899923931268) (lf 954865383100809274) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 8634112179769926238370) (lf 7674476113383164837896) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 1695919) (lf 98959536488459) (lf 1695919) (lf 1695919)) (node (lf 1062944631225090188) (lf 1116978477548830748) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1679437) (lf 9150503904843137646664) (lf 1679437) (lf 1679437)) (node (lf 15906676909) (lf 7674737322161552801800) (lf 15906676909) (lf 15906676909))) (node (node (lf 10671546515) (lf 864793387331960843) (lf 10671546515) (lf 10671546515)) (node (lf 1098979476296319124) (lf 1053965465221333032) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 941365585509941392) (lf 9150593984532266614870) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 3350935) (lf 5903651739295679725588) (lf 3350935) (lf 3350935))) (node (node (lf 12819112095) (lf 112157702848523) (lf 12819112095) (lf 12819112095)) (node (lf 12953575583) (lf 8043645206227906461748) (lf 12953575583) (lf 12953575583)) (node (lf 190221619183642) (lf 1103512760522489876) (lf 190221619183642) (lf 190221619183642)) (node (lf 3309873) (lf 7674566195271317061658) (lf 3309873) (lf 3309873))))) (node (node (node (node (lf 548883) (lf 3227973) (lf 6125057710773940551712) (lf 548883)) (node (lf 123708011454609) (lf 117656804786262) (lf 123708011454609) (lf 123708011454609)) (node (lf 106115624272032) (lf 8412670159695316156468) (lf 106115624272032) (lf 106115624272032)) (node (lf 14832803997) (lf 1103475378334548006) (lf 14832803997) (lf 14832803997))) (node (node (lf 352267) (lf 3391859) (lf 8781587036667273412678) (lf 352267)) (node (lf 1400875) (lf 8264952078723155656732) (lf 1400875) (lf 1400875)) (node (lf 8486466157489704943750) (lf 8633977051981774651456) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 65427854647335) (lf 7305586267904576503816) (lf 65427854647335) (lf 65427854647335))) (node (node (lf 11879587985) (lf 136348502523944) (lf 11879587985) (lf 11879587985)) (node (lf 12819226791) (lf 98963563118632) (lf 12819226791) (lf 12819226791)) (node (lf 130306155323533) (lf 8486511190180933402696) (lf 130306155323533) (lf 130306155323533)) (node (lf 7583965233) (lf 6493929530858903093260) (lf 7583965233) (lf 7583965233))) (node (node (lf 87421711769747) (lf 954868679756480523) (lf 87421711769747) (lf 87421711769747)) (node (lf 35737953542185) (lf 837764096207568940) (lf 35737953542185) (lf 35737953542185)) (node (lf 186922681647124) (lf 9150621011627589025888) (lf 186922681647124) (lf 186922681647124)) (node (lf 3326223) (lf 7231952420594004721684) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1597603) (lf 3490125) (lf 6494019616045590200356) (lf 1597603)) (node (lf 15235063971) (lf 1026943867054456843) (lf 15235063971) (lf 15235063971)) (node (lf 15235375299) (lf 9150611980239078457396) (lf 15235375299) (lf 15235375299)) (node (lf 1843297) (lf 1103489673193881656) (lf 1843297) (lf 1843297))) (node (node (lf 112711552868493) (lf 9060024331) (lf 112711552868493) (lf 112711552868493)) (node (lf 8633859947400709554314) (lf 8265042150715703230492) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 14027399365) (lf 8043744292016778559552) (lf 14027399365) (lf 14027399365)) (node (lf 16711983305) (lf 6493992579054663139336) (lf 16711983305) (lf 16711983305))) (node (node (lf 14161207443) (lf 864790093561856052) (lf 14161207443) (lf 14161207443)) (node (lf 864788446912544912) (lf 105560632983592) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 14027448523) (lf 981896876469731404) (lf 14027448523) (lf 14027448523)) (node (lf 2040053) (lf 7231844329804901122060) (lf 2040053) (lf 2040053))) (node (node (lf 1279039888305635348) (lf 918844280247222283) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 34638576050203) (lf 954857686519414828) (lf 34638576050203) (lf 34638576050203)) (node (lf 1761491) (lf 1103475376321282056) (lf 1761491) (lf 1761491)) (node (lf 3473693) (lf 6272631657866327261206) (lf 3473693) (lf 3473693)))) (node (node (node (lf 13221568645) (lf 3440987) (lf 6789194543922755797030) (lf 13221568645)) (node (lf 99517413499013) (lf 126451354222603) (lf 99517413499013) (lf 99517413499013)) (node (lf 125908377182403) (lf 7527172404258653405242) (lf 125908377182403) (lf 125908377182403)) (node (lf 6913024035) (lf 5534653800828964536328) (lf 6913024035) (lf 6913024035))) (node (node (lf 1187975) (lf 963856087935844363) (lf 1187975) (lf 1187975)) (node (lf 97318390292621) (lf 9150548916650155622428) (lf 97318390292621) (lf 97318390292621)) (node (lf 120410416455883) (lf 1026926275673751616) (lf 120410416455883) (lf 120410416455883)) (node (lf 131407411962027) (lf 7674638242969750470664) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 117110136348821) (lf 1008905281906409524) (lf 117110136348821) (lf 117110136348821)) (node (lf 1482805) (lf 1026937269984591912) (lf 1482805) (lf 1482805)) (node (lf 62128917192781) (lf 9150593983432754987092) (lf 62128917192781) (lf 62128917192781)) (node (lf 991345) (lf 8781478918390379118604) (lf 991345) (lf 991345))) (node (node (lf 990879889489084556) (lf 1117002667811340360) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 11732417495893935505438) (lf 1116987273641852972) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 15101239497) (lf 1103496267310956556) (lf 15101239497) (lf 15101239497)) (node (lf 3244331) (lf 7305793441184017317910) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1630343) (lf 3457383) (lf 7674674290458467172394) (lf 1630343)) (node (lf 10847144907794593103878) (lf 954848888546983964) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1630279) (lf 9150566947541339553850) (lf 1630279) (lf 1630279)) (node (lf 1603336999258325028) (lf 6051198663690790535176) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 2214731789) (lf 105562444922920) (lf 2214731789) (lf 2214731789)) (node (lf 3288719399) (lf 954857684640038952) (lf 3288719399) (lf 3288719399)) (node (lf 44535388872717) (lf 8412670170690432434248) (lf 44535388872717) (lf 44535388872717)) (node (lf 62129856929895) (lf 5534689831825006821388) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 1543675913) (lf 918836587893719098) (lf 1543675913) (lf 1543675913)) (node (lf 12819308723) (lf 1117018059967332392) (lf 12819308723) (lf 12819308723)) (node (lf 5839167571) (lf 9150621006130030886998) (lf 5839167571) (lf 5839167571)) (node (lf 3178761) (lf 7305604288900155785236) (lf 3178761) (lf 3178761))) (node (node (lf 1302683) (lf 1117004867103031372) (lf 1302683) (lf 1302683)) (node (lf 12819325087) (lf 8633941016587685855284) (lf 12819325087) (lf 12819325087)) (node (lf 14832853203) (lf 1103478675795738646) (lf 14832853203) (lf 14832853203)) (node (lf 3424565) (lf 6272640667264605274138) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 1138821) (lf 3293511) (lf 6789149504627947126816) (lf 1138821)) (node (lf 8265006124671624773776) (lf 1008926169741606923) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 1597507) (lf 8043744285419708792884) (lf 1597507) (lf 1597507)) (node (lf 1843419) (lf 1103490771497566246) (lf 1843419) (lf 1843419))) (node (node (lf 1400971) (lf 3375481) (lf 1400971) (lf 1400971)) (node (lf 90067113590792198824411146) (lf 9150395794262824747036) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 44535120453641) (lf 7896125303430559924288) (lf 44535120453641) (lf 44535120453641)) (node (lf 15504007367) (lf 7305604282303086018568) (lf 15504007367) (lf 15504007367))) (node (node (lf 1204243) (lf 864785690750451723) (lf 1204243) (lf 1204243)) (node (lf 26941189365801) (lf 1053944574500093992) (lf 26941189365801) (lf 26941189365801)) (node (lf 8117504253868195217548) (lf 8634103157169387765832) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 974899) (lf 7674521151578461880332) (lf 974899) (lf 974899))) (node (node (lf 120409073885339) (lf 1008911876090232843) (lf 120409073885339) (lf 120409073885339)) (node (lf 66524279119913) (lf 7896071249239915102252) (lf 66524279119913) (lf 66524279119913)) (node (lf 14295916693) (lf 9150621013826612281444) (lf 14295916693) (lf 14295916693)) (node (lf 3277079) (lf 7305793440084505690132) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1409359877) (lf 3244369) (lf 7674611236765148987428) (lf 1409359877)) (node (lf 12013887651) (lf 123152819290123) (lf 12013887651) (lf 12013887651)) (node (lf 46734412161093) (lf 1053941276368257076) (lf 46734412161093) (lf 46734412161093)) (node (lf 15101304993) (lf 1103490773108179006) (lf 15101304993) (lf 15101304993))) (node (node (lf 112711552966797) (lf 136348502523915) (lf 112711552966797) (lf 112711552966797)) (node (lf 1417261) (lf 9150485866255372320796) (lf 1417261) (lf 1417261)) (node (lf 1712329) (lf 8634040102376557953088) (lf 1712329) (lf 1712329)) (node (lf 136354878750920) (lf 7674584199774221926408) (lf 136354878750920) (lf 136354878750920))) (node (node (lf 1220629) (lf 918833289090400308) (lf 1220629) (lf 1220629)) (node (lf 105564995944592) (lf 981894675969933352) (lf 105564995944592) (lf 105564995944592)) (node (lf 13893198023) (lf 9150593979034708475980) (lf 13893198023) (lf 13893198023)) (node (lf 8121147495) (lf 6789140486433576091660) (lf 8121147495) (lf 8121147495))) (node (node (lf 88521223397525) (lf 981894679258415176) (lf 88521223397525) (lf 88521223397525)) (node (lf 1414162721943142426) (lf 9150548925446248644652) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 1761431) (lf 1103490769484300296) (lf 1761431) (lf 1761431)) (node (lf 3178789) (lf 7674584207470803320854) (lf 3178789) (lf 3178789)))) (node (node (node (lf 11074183301) (lf 3318163) (lf 7305739406784581795878) (lf 11074183301)) (node (lf 810742502000967812) (lf 128650377510923) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 117111478853765) (lf 8412616119798322495546) (lf 117111478853765) (lf 117111478853765)) (node (lf 15772459235) (lf 6124949611188743929864) (lf 15772459235) (lf 15772459235))) (node (node (lf 1302667) (lf 1008892084880637963) (lf 1302667) (lf 1302667)) (node (lf 130303739125901) (lf 8412724189696705167388) (lf 130303739125901) (lf 130303739125901)) (node (lf 129207314784459) (lf 1053947873438023744) (lf 129207314784459) (lf 129207314784459)) (node (lf 1071986469458690218) (lf 7674674271766769500168) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 954862087519248530) (lf 1053941275965161483) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 11363446580124630417428) (lf 981902372551442472) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 101553901350691461298454544) (lf 1053958868554301524) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 925761) (lf 7674737324360576057356) (lf 925761) (lf 925761))) (node (node (lf 2214846491) (lf 954875280517398604) (lf 2214846491) (lf 2214846491)) (node (lf 12953575611) (lf 8043618184630142189620) (lf 12953575611) (lf 12953575611)) (node (lf 1117015867253227720) (lf 1103472078591655956) (lf 1117015867253227720) (lf 1117015867253227720)) (node (lf 3391789) (lf 7674737329858134196246) (lf 3391789) (lf 3391789)))) (node (node (node (lf 2751602697) (lf 3457387) (lf 7674674293757002055728) (lf 2751602697)) (node (lf 26940786663461) (lf 1053928081825529884) (lf 26940786663461) (lf 26940786663461)) (node (lf 98530627489893313900199942) (lf 9150611983537613340730) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 15369789637) (lf 7010429355525432049672) (lf 15369789637) (lf 15369789637))) (node (node (lf 3288473609) (lf 112155286634507) (lf 3288473609) (lf 3288473609)) (node (lf 4228243499) (lf 94565516541992) (lf 4228243499) (lf 4228243499)) (node (lf 1495237412451287052) (lf 9150539933640156676168) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 13503516619794991923246) (lf 6124985642184786214924) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 3825393673) (lf 981886979388424203) (lf 3825393673) (lf 3825393673)) (node (lf 12819308695) (lf 136347495825448) (lf 12819308695) (lf 12819308695)) (node (lf 14430150867) (lf 1008926170815397978) (lf 14430150867) (lf 14430150867)) (node (lf 3326217) (lf 6789122476433113088020) (lf 3326217) (lf 3326217))) (node (node (lf 1318945) (lf 1008922874092453972) (lf 1318945) (lf 1318945)) (node (lf 35738356228145) (lf 7822320306140008218676) (lf 35738356228145) (lf 35738356228145)) (node (lf 14698569883) (lf 1103496267982045206) (lf 14698569883) (lf 14698569883)) (node (lf 3359035) (lf 6789167515727921758234) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 1204359) (lf 3162443) (lf 8781478929385495396384) (lf 1204359)) (node (lf 2617548835) (lf 1026940571136852058) (lf 2617548835) (lf 2617548835)) (node (lf 13356277955) (lf 8265123228703135580212) (lf 13356277955) (lf 13356277955)) (node (lf 1843359) (lf 1103478677137915946) (lf 1843359) (lf 1843359))) (node (node (lf 80999653353768227677749252) (lf 3473785) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 129204361732267) (lf 7896071240443822080028) (lf 129204361732267) (lf 129204361732267)) (node (lf 114912455614661) (lf 7896161332227578953792) (lf 114912455614661) (lf 114912455614661)) (node (lf 15503777959) (lf 6125039683181291503624) (lf 15503777959) (lf 15503777959))) (node (node (lf 3422740499) (lf 1008900880973791243) (lf 3422740499) (lf 3422740499)) (node (lf 62126769446957) (lf 918839882200645672) (lf 62126769446957) (lf 62126769446957)) (node (lf 8707854109071898083468) (lf 1053952271484534856) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1666396739890462770) (lf 6789095450437302304780) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 8043618172539944263818) (lf 1035933476472012864) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 8120705081) (lf 9150449846254446313516) (lf 8120705081) (lf 8120705081)) (node (lf 14832803989) (lf 9150639029324633423974) (lf 14832803989) (lf 14832803989)) (node (lf 3490073) (lf 7674755343157132083220) (lf 3490073) (lf 3490073)))) (node (node (node (lf 2483134469) (lf 3424597) (lf 7453277329477995986980) (lf 2483134469)) (node (lf 29140078370853) (lf 1117015862219309152) (lf 29140078370853) (lf 29140078370853)) (node (lf 55531042086981) (lf 7527136375461634375738) (lf 55531042086981) (lf 55531042086981)) (node (lf 15101305041) (lf 1103496271069052996) (lf 15101305041) (lf 15101305041))) (node (node (lf 7527046286980976582794) (lf 810733698323546123) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 26941055082509) (lf 9150503880653881835548) (lf 26941055082509) (lf 26941055082509)) (node (lf 50033081294923) (lf 8412697187890150195264) (lf 50033081294923) (lf 50033081294923)) (node (lf 61030076604459) (lf 7305658325498614562824) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 3556941829) (lf 954862082686615563) (lf 3556941829) (lf 3556941829)) (node (lf 12550840499) (lf 1117002666804314152) (lf 12550840499) (lf 12550840499)) (node (lf 16040714439) (lf 1117004865827897420) (lf 16040714439) (lf 16040714439)) (node (lf 206716307161144) (lf 7453250294686092181516) (lf 206716307161144) (lf 206716307161144))) (node (node (lf 121506572230805) (lf 1026930672914726923) (lf 121506572230805) (lf 121506572230805)) (node (lf 102816351084699) (lf 8486511174787770613804) (lf 102816351084699) (lf 102816351084699)) (node (lf 118211661586583) (lf 1103463281961631756) (lf 118211661586583) (lf 118211661586583)) (node (lf 3260711) (lf 6494019608349008805910) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1105927) (lf 3375461) (lf 7674728331454972461094) (lf 1105927)) (node (lf 8412526040113556504708) (lf 1117021359777448042) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 125907840311429) (lf 9150485882748046737466) (lf 125907840311429) (lf 125907840311429)) (node (lf 15504007363) (lf 7010393326728413020168) (lf 15504007363) (lf 15504007363))) (node (node (lf 1433735) (lf 1116978477548142603) (lf 1433735) (lf 1433735)) (node (lf 130303739076749) (lf 1026906484464451612) (lf 130303739076749) (lf 130303739076749)) (node (lf 8634004080183119200394) (lf 8043699260418551283784) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 15906726117) (lf 7305793433487435923464) (lf 15906726117) (lf 15906726117))) (node (node (lf 1237015) (lf 1116991672695062580) (lf 1237015) (lf 1237015)) (node (lf 101716973740181) (lf 119854284357672) (lf 101716973740181) (lf 101716973740181)) (node (lf 114912724066449) (lf 9150566962934502342742) (lf 114912724066449) (lf 114912724066449)) (node (lf 3195139) (lf 6789077440436839301140) (lf 3195139) (lf 3195139))) (node (node (lf 4228112411) (lf 1026932874555457612) (lf 4228112411) (lf 4228112411)) (node (lf 12953575599) (lf 7379562419573154644020) (lf 12953575599) (lf 12953575599)) (node (lf 136354475983048) (lf 1103483073708097556) (lf 136354475983048) (lf 136354475983048)) (node (lf 3522861) (lf 6789122479731647971354) (lf 3522861) (lf 3522861)))) (node (node (node (lf 79174032212100) (lf 3244399) (lf 7674737344151785357360) (lf 79174032212100)) (node (lf 26940786663433) (lf 7084324429206577840156) (lf 26940786663433) (lf 26940786663433)) (node (lf 118210990497987) (lf 1116994970223247418) (lf 118210990497987) (lf 118210990497987)) (node (lf 15906676933) (lf 7674512142180183867400) (lf 15906676933) (lf 15906676933))) (node (node (lf 5436219409) (lf 125351036780555) (lf 5436219409) (lf 5436219409)) (node (lf 7449600047) (lf 900818886352863272) (lf 7449600047) (lf 7449600047)) (node (lf 114912724082829) (lf 9150548940839411433544) (lf 114912724082829) (lf 114912724082829)) (node (lf 16040943823) (lf 7010429357724455305228) (lf 16040943823) (lf 16040943823))) (node (node (lf 3825475593) (lf 102263910432826) (lf 3825475593) (lf 3825475593)) (node (lf 12013854871) (lf 7822230229749414133804) (lf 12013854871) (lf 12013854871)) (node (lf 14698602707) (lf 9150621008329054142554) (lf 14698602707) (lf 14698602707)) (node (lf 3260685) (lf 7674566191972782178324) (lf 3260685) (lf 3260685))) (node (node (lf 6510092321) (lf 116557293158484) (lf 6510092321) (lf 6510092321)) (node (lf 4362592289) (lf 8486403092794760036404) (lf 4362592289) (lf 4362592289)) (node (lf 15101305051) (lf 1103478676735262756) (lf 15101305051) (lf 15101305051)) (node (lf 3506491) (lf 7674611231267590848538) (lf 3506491) (lf 3506491)))))))
set_option maxRecDepth 524288 in
private def p37120 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x196421852078cc600c2902c6e10e91480e3f887db91161f6a900c25b23ff1b943a451fd8dd20b8a7becf7d0352069c7824f7d9e6606ac7be51fb8dd214528fcc3fb07a147de0f4863b042547d631d8214891f01bc24751f38e82177a402c8571009209e4038826a3e3022c07882bf007e027a8f7c09503de47828f6c22923d70c448eac06d23a947a608783030665479e0f280e8a14708a412d47cd8f9a0a6a3c5c0972145032e3c580ca80ff0124034807ea3cb013487351e3822614c407451e18226477e29980e8a34b004c8d2877ca3bb1ee405151db895a020a8ecc3070669475e3868554a3ab1a7413a51d387ea08628e8c08f0f29473e408876e8ecb01840488765235546be03091aea39b437c35351cb89ce159a8e4c691111e21b28cec41d2339471e2058218a29b4534065513385ea44ca8e2c8131043229c41051c3812e0c0407444e1813213823c2c06101961e14452876f00fa000c8cc51c1821e084a272c09909c946fe036830301d146f624c8552a36b077c04691b4a37703548dcc0e7066546de1fd8a9aa36b04743ca51b3806a028a8d8c0d5066946be13f832921b644ca8d5c52300c210748d551ad80c246ae24b84788f131e2406551a99066155289fd13f01951e263c4877300f9469e32185688f1f1e3c06551a5912a1d828d1c5a10bc14686068919f81c60cca8cec6bf0995466e3c280caa33344dc134488f9152223c38f51978ee61f928cac3fb065145368a6826c90072204401519381a2038c19a432f856e0cba8a2c013019645143af47d390ae1f4a8c8c4110755463e0738568a31b01ac0f985b702d5203e44a880e9033201c40c518b880a0cd28c4d12122d51ee63dc80caa30f014c16991858456095a3c3c7870195451e1d780cb228e06228c1c105065d46061ba8410a2ff1dcc3be4297875e0a5a8bec12503a51fe645487f8a2f7041416c8332a2f3043c19a51779072201c3c1517586060cd28aec093020a0b648ae4ac58276050456251738fe21f2644587c8909b22a4426489b913a226a3c6c78d019520f6454883ca2e30cec1aa516f86760eca8b6c20d082145ae19d8352a25b040c89651698a6a03a23b3c1010ecd458619d91608f9b032c8a287cc8f9722943e55167809a43928b2c069021a12e4043516384461a3413747bd912a1ef23b9c8950ee51e5603180cb0f2a05928b0c353222a0eca3fbc8ab0fed457e088864304311dee453877aa25f44bc19251418e3e450442f515d80a602e28adc8a70f9945368a687bca2a7083420a514b80ca454a3e0c1d70352032c05087b98f0a22943bc47678126012405c47659032032c3b3878e8ebb1ee43e0875d0eca1dbc40b914aa2b31e24065514ba29601f28abc0cb08f21e2440ac895102945563e08857102d454e1118268a177013485d47e3813e0c8c3bd88a70fc5454604c852f01d1453e07d840122611e563ca914d912a1e223f3c7650fcd452e0028478a25b024c0e1912c8f2322943c847a791021e9a8a1d1430f71452645287b88f47229c3d14811914a20428a3c7a3228b229c3c3513fa27e1e320cfc095033d01fe080807e8f2f1e5c44087bea28722943b7514191562232130c09704c1433604c90cca27f099c89ec7650f8121ce4548872a2770c1489cc105066544de3e080cb0eca1e32130c30b0561096612c801b04c144d62598084a267088c1335131864644be06587e1114a1e12896c051017102160348084911301b4187822904e91da63b48888a25700740178256a253042c19941a3812a068a88ad1150fed449e11982350e5943ee30890faa24b02b428f5123830a06ba890c8990fdb22a43f6511d8e6a447288fc73b08e616aa88ec33d06cd446e1178030a2330c845e3511780a6096a88ac8ab0fd5444e2b8858e9123224438f51118f5a20fe44e883e9097212c45587aaa21f0c1c208479f82621cb23b5c7f303021dac3cf476d8eda212c2f2510d90a621743ff510b90764426455884a908f22ac423510787860f141a582aea20b1eb43f7c89d0fdd440e2b985e6a20300ac0168666a1ff1844056820b039d43f611c830d055d43ee10480ad039d43e639090a6a1ef0c2c15650f586120aba879c60d0dca116c28a456b8dc2180c26b85148ac7158c06a856aa1e315bc2c650ef803200b423250ed845a08ac1e350eb87ba0f0a874c5c10b7604d2873c069021601fa872c06909760212871c609042a084c0f3840ca1c30d840938152a163109c85850df813214dc21384e4a1bb054c015825ca1b71ee445287e0a1b303540728212810301a40848080a1af122486ac6970e59434e19f8364a1a3036c0708030845f08b4117872ca19f01bc29b8486a19b14e427250cb8e821782864c54101d1431e0948588a18b182428d50c383d218b2860c06900fd42fe08484b4a17b048c0aa421b8c12147a10ac21b01a2085285dc0690972020a85cc6e90e9118f631e90b78a6615a285ac0690216020a25ac069096a020a859c10f08160cd2858c0990a6e1372857c1e9042642b631b8748a157026421090aa893f14c4037849f083e1222855c4fb0a5e1372854c255049a00c2853c6110e91429636490a3861a0ac2850c2310559427e26186c490c322a4430509d8dd2426e3048748a133130c2f550978266067284ac57b0afa00c2849c5730bc942462a685511a6d) (ReplayFast.packedGroup 6 0x4b9e3948686a5cb0cfc1e352d3907a218433587190b194b2e2bc85a294a709441b54a4f867e0daa526c45b0b45290622d8686946344548b84a0d854a0f1a4fdc6570da92786106840e938721c441449a1811a02449628571109e20fc2c749238cb6196401849039206293c3ab92c91341240e5278a0d10a221dc41692d31462024404586ed25c6293497289e109ea13dc2a689c31206181c4fd843f14821abc9654903941a214443b86ed25c629345278a5312061b8c49152e5949e4b4c51886090dc2294a481ca0d10a21f6c045808f058e0c7448152e38122023c3624205841608140744a21829e0daa506d2d31462283430b8a2094a71d3c90c8a52a5c3050c0d952df8fbe0b2296ec723240928369698a31011a024496285eb13f615cc2e18a0ca5b71fdc3d552d9854a1b5a96bc2a507814b5619d83b6a5a71d5452752d184560aba967c09101164b3a963c091011e4b1a967c54f09e94b36046808b03fa06c2965c74f14a54b261f1874ca58f192436352c58ae217aa961c065102e205489e9159001209a2960c0910a56217295fc093020603a295ec01904ad4aee30890fb01d2024c0e752b98c0617f295bc41f0942121a95ac05501750f561d783d4a5670d8c02b825ca5631dec40952af88f2473c03e51df83d204448ef52ad835a027a955c7350e620972954c65d0da94a9e17883fb0f1a20141e74f598c16074a7aacf590d1a3d52952c04901754a8e04a861d0c2e03a400f819ca54307ac095819aa53f1ba428e529d8bee425a94dc131067e066a94cc10b096b013c25a52978d0612c42335295824a078c0db819aa527096412d834106cd4a46079804109de028a91bc6df246d4a3e19980e70acd49e60859278a51b07942048218a51712dc8aa5289807201f2903c665240d1a86350872ca50f1834942c7330e914a0e04981d0a503183c3a44429885610a4396527f903211da8a3c08f05ee451a3e6c08f05ee0ebc3e6527da28609a293dc531091149e625c8086a4ef15c42f25275860e1d32939c33d06c949c60898334a4df14f4247526d89461222935c305066549a63aa8a66a4cf041419a52658056054a931c6e10db5498600c90c0a4bf0c1c19951e780d6479a92ec0e30421496e16d8748a4b31024087924ea4af0c148c55255875e077c0c45253868a0f1a928c4090669493e1828334a49b0f6c074524b860a07d48f0523983ea48e2924c15502ba049c1b252478cba1b6a922c41908ed490e2d2816aa483201c3e1523f82d600b4243523d884a11a291dc37d0e5948e618990c8a46f195c36d52358a7a121a919c33b076148c627780a0a45f0434860522d88d21b948625211a4221df2915c02f04b948a62988486a44f040c10852258d06488e3a086baa4431a2435c521d90ba1e3c3b788192439487e117825aa43b01f490dc00508ed48663978748a35321748d452178b4a18b290ac76f2427452413352118f7a099a907c41908f1478e20f84a308d147763418468a3b704a439651bd8dc60b928dac3250eae0c8a8d9c1c70e9146be8d78748884b1094211872ca35f014c16f8513017946b62898748a33b0b7c3a4519b85de09dc3f1519982b2183c0e747e381e200fc15f87e2a32b1a043a451638f7a44ca8aac7410d7145368aa84788fc7022c3f150e38116477286ec0652331435e032914c8f8303bc3e048ab80de435a3b2c5290ec922a617791ae8ebb019c3ae4297811e0a5a453c0f9237922961789194913b02448ce489585f646d2449c06722c5224630890e2911b015c86e488b80de476a442c06f23c5220e29291ac9103022c8d9407d80c201f20c4c08d0311099e03282668147022c0514299811e0a620c5c08d03150636046818c88f3019c23c409f8116027a263c091098d11de033847688fb019c23e447b80ce11ea135c06504d509be032826e84d30194134426d80ca09b20b2c06302c9131604884c48993024426440a18116028214dc08f0535132e04884ca90fb22744484849913a21223cec89d0f39218e44e88628faf22a43eb4761912a1d8242ec8a523351d6e452875a903f229443e480b914a207a400c80b10011fd640587f48fbf202c3ef47b390161eca3d0c80b0f41216e42e885a90a72174429484390ba210a417c85d105d1ec642e87b090ef222c43b486f911621ba416c88b10592076445881c90cb222c432476391561d8a438c8ab10e121ae455886a900f201c4424839900e20e242bc85711051ed644087b48ebf229c3af471f91261c7a3b1c88d0e3d004e3b180128ec31d84009475f8ebe004a3adc75b002548361d781df05ee0f3a899c0652265482e02b8152a1fb025c87e50f5812e43d287bc09721ed438602b90e08c7b044431e44dd81321372060c093018102f604980bc86d31cd41b4436b8e6a0daa26fc09909bd138e04c84e284eb01b413a42b5812e0ad2156c09705590abe04b82ae8563025c15850a1812e4282159c0970565429604b90a4891301bc244408780d2021a05dc093017502e604980b8817f024c05f416b80d605aa343c7310d0d168e39985a2810701a404143678e6a0d9a1b6c73506d90d9639a8364a12f025484b419d812a06720cdc0950335068604a81a0891701bc245448d80de1232243c06f090d434e39a90d2a19f109c86750b5809a42d285dc10d217542fe02790bea413)) (q (ReplayFast.packedGroup 6 0x4ba497c4f5f9eba3d7ca218e75288b05d4734544380d601a40bd8fa782da3a2a7afc06b1eba01a47418e6d02e23a8a7aecf5d02fe05cc0bc8f5e9ebb3e9c7bb81771eb93e9e0b7817d1f4d5106137879702c950fe748816d1cfd50f60be816f1f9150ee0b981791ec9505e3a09416a8730f7420854378c0a1d22a1ac141286745c4a18c7f310864bdaa17d37922e15086036806b07d60d141c55417a82e12dca10542d8dd2096aa15c06f00d601a47e38ed302e6406aa10d4192841505e07080cf00da01ac2b49417284150a675882771d91509e13f827b2071508606e80cf04325082973c6e704a24b9c1b25425a8322392a11c06d00d60cf41c348e5a84623ac1c888e4a8470e6c1ca892ea84301ac03494211f923b5c0b9901ca84301ac03494211d2205d4754542182fe05dc7d6541f80de01a4769827f20e950764dc8759130d506e07080cf0ad15066036806b282f0f8c1c4541582824bdaa09c4bb010d504617790dca81f1d741344c0f981e0ad2a06c5b902d5502e10f940985fa09a29f7c04927dd44d60279134a80f203c41150d1a1a21222a02c53f0911500e32e86dca8031a7c9a653ff81ca035410c53fd8a064fee21084dca7f317dc0d153f78172429c05e53f583ba04740b253f3885e1cb28fcc2f504dd3b763a591f91db94fc60f08164a7df040404153ed87360e4458853eb88c2015c34353e9839e3d649f3c125034535c629d86cd085e137a561d09f147321dc4284a1190e21faa39bc16b07151c5639b87390e2a1c4c3a8874f0ea62b0c43c88531472186c65c8a0f142235b41f186170c3e18743a68d5d0e0a1be42f385e501d235c40c184c31a5643fc5668185181e31a251cca39146a36346b28ccb07c6188c31586290e9a35dc38286f90bce17940748d910306130c69a90fb15b606146388c0f868a0f0a561cac3147228d46c68d6519960f8c311862b0c521d346bb86ed0e0a1be40748d910d821b0c261828f1a6a4c345e1829525fa31c2561c61b1972283c5088d6d07c6185c30f861d0e9a357437687050df203a46b886c10d86130c1478d2b261a2ed414a92fd18d124f63fa88a30e7d2326464813b02822b0a464ca91027a303a45ec93d117a0504464493d827a04ec49e53e580d605ac01280e8a7c701b413a802701d14f862f393df909606c29eec5770e594f6e0258084a7b310f42c98841108a21943fa86710e360d5a9ebc43d27ab1924335537d8e2a1c5c9be53d3887219aa9e8c747279f073c0e6805101794f3626b851ca79713c49e4c82f10cd4bb632492ed0d814f1e1a1814906d54f16324885f10e21b029e1c6ef0c961b029e0c6e9016e0b929dfc44908b200c29dec0550181491e04c8097248d4eee82690590d7e41729dcc6490cda4ba69748868a76f04dc1ab53b58126025c373825105cd4ece9ac8984a4fb49f403e53b19076211c2d6522d8132024c0148017245a145a9d7c13d25ed4eb632e86f90db94eae1208672a753173435a4f11a7523c5c2748f10a75313ac2768fd2a74f184404c8093274e12dc2588516a74f036c0668099012600a400b93a708d215a428b53a781b6033404c80930dca4d829d0c099012e48dc0498029002e1b849d053a5908616327b5cf771ed606a477e53a38fda45c29d0c51d0a361574234539f8dda1d329cec66d273721943f85391812602549c844c19eea06a477a44bf897e13048a2539981ae03341095397a72e08fc1228900a72f23a41208952a72b09049b55393866610429c8c60b041a073a450c84311421cfa9c7c6e704b94e3626186c0a717192414a86c2a713130c2f2538789860a543625377813202543009376a70b129c24453838c920a549c0c4c30d8d4dfe2b8814126fb163c9bdc35526f31fd442251998126009400b80952332072a9bbc5790bf94dd63a381cea6e71a5439653718126005c04b80270e924dbe95582e6a4d349a451f536d84824be29b5c6490cd94da606c80cd06654d9e013825aa6cb1d443a78a38a6c71cd43a453618ad2146a4ccc75113314d7e04c809526bb15fc2fe535b935a1d6451f4f27835a069c79353598e9e25fa9abc309046209d29aac30326992cd65a78b4108722cd29a9c7130e3216aa9a8c23704721cb29a7c08f05da1e329a6c22904e94d2e294841d08fa4714265526d883e49b29a4c52b083a1a3423e53478d1a11ea9a2c1ed077a066a9a1c10f03ce03a29a0c6090a021d2299fc10f267b07a4074533b8a7e123299cc30106654cde2988566a66b0c04166933384560ab2998c02d261e42540aa532f8c9219c2996c05b24794cae27584e91e014ca63a993278eae368a992c7571b094c8e66293218e9e330a98fc6dd0dc2137298ec11102063c1a98dc03509d6028298cc05702b14c5e8bf809ea62b025c18580e8a62704c40d1531180b600c2987c65f0e594c3619686e9015e0b92110c2ed04420ae414c530b81ce035413a801b01054c263868328a60f16d4982c53d09194bbe29b92eea6070ef487b530185ba0cde08280bc86630cdc0698330a5ff07143a452fd87ae0d141e052fb8c2202dc0e952f98c8e19b297bc56f0b1d21ae435885ea5eb218433652f38c0e1d220aec1250335055e0ae801902ad4bc61d28384a5df109c24452ed8cd6270e431887488db270c27b446388c6007423652eb820e02f2974c7f506a5) (q (ReplayFast.packedGroup 6 0x39dc2d380c500d201bc31d8ea701fa01ac74781d912e622cc76d4e7b8e5a19d435d48b380d201bc0358e8f01ba007c30d94530e9622cc77494210a4e068c3ca811d1d2d25ce034806f0c763a9c07e806d1d7e01ac74780df01ba007c01083cb0c361d34a10897303463a5c44a83af0a463b1c77286d1056939de30b80c48b4f03142d38495093218e4037806b1fae18ec0b990248b4f003c2d380c49ce3407424b901a9cd3408424b9022844f16841134de18ace28ee37286ba8b4f1244011801f002a169c2d0846908ca055445ac7310d1f1b9485345a780de01ac2d384971f9e18eca3445a78c723f4c31d81732045089e23484650dca4122062c0c50243242451d874f1469003e090800f00de01a473d80c50b4d0486007806f00d239ec0358f630c7605cc7bd400f801e031424881212836124424a8de1092e089c7cd45a780f623ea113c023002a00841138f8523ba1a0c12d859d2172119a113c06d1f1209ec47d4121801e125c03586390c7650ec7bf400f801e04842e589088243003c06285a500d2369c24881210b8618d431c8e7f1f2e51343a4412180d239d424888591cfe149411385a7244222d409045a781ba033c03480fd01fe39b48e38e72844f01ac0348e6901ba033c0f081d91cee50a4736412180d239d4113806b1cd2017c82f400f8922003c48485de801f01a40368e7100d639a473a80e100be18ec73681d90c7239fc7cb8525092603f43a0800f08e6169c2d48121044e08940458091011a393473e8e6b0bf24ff2113c06900da39c406f80cf05f60bbc73b918b1ce508960ec878d227a09ba090c0691cea1d040368e71043e089c08f8e6f10be225c341866f0e7e291a08fc227044a1d8a007c06900da39c40358e6900be22cc50990611d020bec8ac8795102a003c08f812108fa1a3c345904a9d0301a47a98e80a0c31a3417e905fa2b2205423e800f0f29412e39f8763112d3d4e3a58e76818b01a431794171ea6031473f88598922506a062c62f1ea6505c062806900de18bc248879da8363b9a062c0c51ea6505c3ce849101c2033c034801f002a00842b48dbb1d6e0d8c98c859f232a09723ced4171ea6124407080cf00d215a476b40c59ea6505c062863310b21e740c040c5892203840678f530ad20312824c01f002a05640aa88ad8e6a429a062c069282e36ec248890923463b8c2f08419008e167c45680c51d9e3b7676e87489f3b1aec35c86550d0d3b7606f80cf0d761b9c19940c580d601a474881d900da3b0410f827701f6031476e48ad80d2022c0468e671d3607ec0de88ac9dbb0bbc02f913e818b01b40348ec105de01ac74881d901ba017c00f80c50a5a11c42948eed04d23bac3dd87bf0ebe200c08e8e9b0bf2068c1d68edc9ea7505c248890900d651bc7ce91a32092412c24a8f53283605cc7e947c1811a1f027a9c9092346038406f80dd019e01b42b4902320be42cca398213038609ec83e83f5034a4acc7a9504b81c2037c06e80cf00de01b4825856920c2409413d90b328e6084c0e1907f07ea06947ab92b385de1f8a825c0e1019e01bc035856902e63f5a824cf9d09222424a3785e10b3e1ccca0b80212092125495980e1019e01bc2b4904aa0933e7424889092346505c8248f9d09222424a3785e10b3e1ccca35504981c2033c2b49048a8d70084959d1952565516e41087ba9fc71fb41ad4f9da82e124407080cf00de3f8c2b48f9c9fc7505c2488023002a008424a8de128363e6ca38859d1fc6119ca35945b1f0951ae0368f8904f651aaa39c0dd019e08627f1c06d1f1224243418fe2a8e3124424a941b1f3601b47c4890923ba3f8e7c2827b1fc5378601180150e661cc42348de0a8df505c24880e1019e51bc2b48f92a8df505c248890900de17842d0941b211651b624a9088a3bb008c00a91dca8d724247f1c751121d3cc6a358fe303563cc2a35c1ad034e3c8a38bc71d0e2e16aaa34c1732041519e33f87489f5701bc0358fab02de3dea526c5770c1a2932a31c4d70da9514e036806f00d23afc17e82fb1dd21d2c76d542b8dd202dc28f54178aa22424a0b5429880e08622ebc5950bad507e20e84c49ca339447368e4d035239aa728ce511ca606ac7494e51835a069c728541d848a19caa0bc75114c5265606e80cf04323d7a458c069011602444588e5d0a063b52484c0dd019e01a4a0b94570e825074a31899512120864a0f849709263b442d08f5ea83f1d04a1549098922037c067806f00da01a4011801528523b4c82b945d08d2242419a941ea853124406f80cf00da01a40118015092e124c75d8ed108d224243418335285126563a0806909221cbc06e80cf004600544ca82191ebe50ac24b84931d463b440fc85a108ca514c46a5465a8ba3b4aa31d457288e2392a0ec74128ae0374067801f002a08647af944702b2174ca0e52af8022000c95754618c8e19aaa2fc4991f9d517624b84992109516ea168748a8b3180c9b154578e825062a2ac06b00d23b440b88e8c9f2f01bca2a849709323e5aa2ac06f00d239e673d84931cf13d7e03580691ebd26e64dc87551391514ea2690a6a8a31dbc4088476a89f4ac4050544d8046005433f8468a8971b9c3a454498282164a484c6af11e215444845447874a508a828c92f0486266a816c06f00da01a475f902d050a4142a21c24325d3) (ReplayFast.packedGroup 6 0x10a113c21f044d010e08d8525092e1244062800f008a04dc03488cd1cc6101c729874103163b742ef85e11d42010c52689d90089010e034806d1d3e0bbc0678023002a119c05e86690d060adc74e8043043e09dc12392130f6d101e06280dd019e008c00a94730426101c280c46508ce1674a334407880e102c062806d00d2005401086110e92144c28086e50dd2395c72d8e5f1cca48043a086b101fe0bbc0f080911caa1a2413b90d69cc7124402285751cc53a6e33f86ba9d2f1eec13348cd808a23342ce84911cc703143a4867f2445250e0628748919b026c24880c50046005423288cd2682124486548cd89225134011801508ca150c86290ca916318e42d3c5e30c59151e2fc819c8a8b18fc3a44045801e04dc7af80690236124403580451d16125c4a3943c808b003c09b8f5f09220374067816f0a8a01142d2863b0432515c2ef454580d2003c09b8f5f02361244a2a8493128e3b5a022c069001e05bc6d98137092201144ca85750e92513433f81198ba21aea022c06d00d2003c0b78ebb092204dc7af89471dae151c758821f008a008c00a85a702321194233859d0cfe15122d3c069001e05bc24881371ebe36cc2a38575041a1d2409b944d06da170c466813b12850466007816f09ce22c408c81371ebe046c06e80cf00d2017c10981a50c22151428985011cba3b5407980a1083a46922a3c0150922008c341846723ba1674010942d0a8b01a4007816f1b661d22022c069001e05bc6d98491019e00f402280431cba3b4475891af0317008c00a85111cc5046e2a2800f00d601bc08d816f1f8d046e2488ebd018a003c2a28e971d6a00dc037806b244a169c0b780791f863ed47638fcd0a8e3c4c74d818b0372046c7d0454780d601bc036816f1f7600dc0678547034a47da2a3c21f05de484475f418b80d601bc0368fbb05de124406289471fae033c02f80151d3606e40c58fa10f521e9c04681df0fce032c2a38523064a3f5415b850301793a6e06e80cf002a084c05d86412359062e035806f00da3eec17780e101be017c01081a503723e8404681df24aa062c0c48fc10bc60eb49fe82ad1faa0adc16b852322620fd474d4ec780d601bc0368fbb244a3ed410f82ef018a03740678023002a101c10881a504ce1eec3bd8ebf1e263a6c33f8ec58a26119a75fc2bf013d3af62a2800f1d2e3af40b7806f00d6517c7eb4ebd8922251a75ac0df21653a6e85694729d2f003c74b81371f56151274bc00f02f2151273ec62f282d398e2ce846491ab505c46a45a78b4e01bc816827b207915160378069001e01ac7698e8f1cfa151474d479d835a1e7251ac08f04461d7a3cec0ef01411516037806900d63a3c08c84910c761e74a39806900de01ac74784071db607840368ebf08163b341778eb501fe15143ca889501163a5c0dc8e628a8b15142a38a349d6b033c8fb45758046005430385749cfb01a40378e7d001e01ac747816d0c763a9a74dc16d1d4d39f6034806f1cfa3b4a740c7270b4539f62d2849123e539ee30685770b4539de03780691ccf3a9475484931d4d378603580691d1a29462498e909477124403580691b523a342498e910c7e1d043a480e1019e3782051c2bf014528a60b98ef2943714448d649d98e8225d624886ba92e7087c133496b908a1fd41ad49478c86506a49bce751f22125c7c948dd8e2a1cfa463c22321b922ce122835b0ec34e6c33945ab85ea452a009c0e1019e004a2d3c31504fe40b22bac60908c9089e13b9410844b1be43a640c580460054399873108d1004e2858566801f031431c800f018a169c00984910c7618d4112849300d2008c00a85ab0aea089c76845ab80da01a40118015044e3af22bac7610aea033c03480150b561d0435d86e50dce1a0405e8eb3007e39823b0c06b00d215d42d58e8d1d4a076407e87410a4a01a402f87611d8a023c17a885d0ef222cc35d80e1019e01a401180150dca1b9c34080bd09be3acc7308ee1057a13ac051476181be00843b082af11671b7c35d47618dce1aea2d5c5a1289915d69b1801f002a1d243998158844b031431a85a700d236ec3a485a700d23b5c3a084911476031430b822488773bac2768e66844b169c034800f018a3b5c11285a11dc6170c3a0863b1d52038401184dd1dd615d40a785ab00d2038401184dd1dd602440358e9103b201b476080cf00be005421c843b09da399c0de9301017a3a6c76782df0dce047417780fb1d6e286c10f84be8b5727ac4ec89370e721cfca108899274625aa2bac0df01ba033c0348015254602ec74d8e67035213b4463422580d21d046dd86350922007c00a81590bba1d241af85af1cf5004e2d3806f00d23b9c4598e770b4e01a40378ed30e82031431d8ea701fa003c0368ebf00d63a3c24880dd00be007c2d285dd0b42514c76f80130aea22dc514895f0ae650840d189811d2e45c419d87f10fd621dc3fb884726a6447c52885ab0dda149c3a682250796088c1d845ab80de01a4774874b0df23b6c52d83af0d8515d639c873f1132225c3f688470b5615cc4a39171284225d2009c06900de0374a2980fd00d63a3c0ec806d1d7e3b4c06f80cf00be053c1b192a31d6a3a5c023821f011a047446e87390e7e227c44b886f108e16ac2ba87610026456489e852704de4d4c34848dd91ba07e41d189a89167)))) (q (q (ReplayFast.packedGroup 6 0x185c47b891f1239245623688870dbe022c04884f70e1e4b3c48d84f50a9a249449089150e9e281a492c8870e1e4b3c492891a929b185c48d482b8e1e221c492882b13f9248621f8920923f0914164482b905627142ea891e90570244045882a924302440458921137e20ae2a68437105613d2490c5d5124120ae415883f2891249638788870122022c2e785d1123e1b7c49086e3129a153421c84f51056218c492494d8e9e2742492c673048a276a490c74f1491247e3a78a5c9237221c3a380910116023c51986e30dbe247c517824505921f643ea87dd0fde442441784f7086610e421f89f51242168c48d8137147a0e641ad4921811a02442b685790bd6285a47bc925145d1c3e443870f011a0244045808f11ee4b1c36293c30d8e240c38c89210eaa1c2451784f50c2e20a450e91090bd5248637386a913b523de4438091011621e441784f50a9a13dc3a792cf0e1e23dc49089d1149228f421f85cf140d2486048808b10f220bc27a854d09ee4b3c48dc915145e26ec21f85d313e924562ea85d1137e10fc4d948f78dce2464357892a8e1f0244045808f11ee1b1443d88790fbe20bc38782c691ef022c04788f70e160b1a47bc09101161f74417870909e9221e04680910116023c48a86df0dce1b944f189e7123623dc36286c70dda1c6c3a6870b058e1f543fb83b70eae221c4c648f78116023c43d87df058e0c7447b4915922a022c04789dd0dd21b844908a4514862534163831d11fd25360468091011e1f5488488710d8e1d5438c8a2f0bd6249630b8a1c922b022c0478915124a279c3708a57124e4b1c12292df10f5249637489e6922b245449286e31299245648a808b011e091416487d510e24b1c75f864712061d3c74486ad135e1b844e24ebf811e022c12282c91d7a1f62744ca5d0dc227b2492c91b0dc224924edc74f125525b61a2838292af090c3364915922a255c37186e11235255e48a8925129b1ba44f192c70c9221d4431866d048623da492c925258e192443a88630cda090c47149158116023c12282c90fb21f5443188710ce64b1c21e874f0eaa24543708a5d13fa1744519491593aa276c2e889ec910f0f744b6446d910e256c48a894d126a024404586e70dc61ba44a88957127210e423692c6922b245418e88e6929b3a24743894c9d13256c2ea8e889d7b218c336470f8e1e13d275bc091011e1c2c3624e878eaa256a73ec38d0829221e4ad88e70e9e258444389570dc61b7c3708eb7122a254449c87d90482218c97c86731d7a240a443ce8710f61f7c4438e7d1205221e7438873110e1d3c4b0808b011e1bbc3888755058e253448a86e9127215342ea89349cfb3a1c43a88630e9e258473e89150dce1ba44a889390c9219ac75ec4390d5a24d273ec74f12c2239c045808f058a090473e4e878e9e3a1c4b04eb78116023c37186df122a254412082c49d6b0f743a64e898e9e2582743c09127864b1c4818e7d8d52254273bc02b00320972731c4dd246d397e98f86d69caf03dc6d44e538e560e1a727c33f0785378629d830d0da21c1a6d4d2af281d2cce11191f89523015c0ad4a81887e4cba53ac10b066929a621f843d166528ee09993f893b3087c17d8266928f0404952494395022a1c21f8a8291f708ac12d48d583de0572466c6610061131620d84e90989216634d9404903b08c487a47b78212504a2bac6e10cc6135436a45658aca15d453e8243150d15d611f8241152115965348a75048a29aa1bfc09900d60dfc893872d085e00c2280c2a505c5062e3908727224e046e1818274818b015405c40458832149427780412522438c3be8163102a11da021c10b2825008e043808501aa007424340138d1a5022007c06b00d2010c022811b09220374067806d00460054009800f018a36a47438e83128e51cc10987b707ea102c0d28e89219648942ce8e850e92466c33f8ec51c9d031624880e1019e008c00a8495018a062c2b285010f6d062e24880e1019e15a42488495092e20742ba818a903b0374067806b0c2220741098fac903b01ac4a385091f51062e24880e1019e15a42488495018a125c03580dd019e01b43db8fbd1f5a3c5c912947304261d0476e8fb707ea06948cd8fc4801f003c0bc818a8aeb03148d687b6831707dc00980430236003c09b849101c2033c0358069004600540c58e4f035a15d42b287b71d22119446a859d03a515d6007804300d601a40c58e4f035a07dc00981370922151446a941b1d21151630881d2831701a4021806b1b52004c022811b092221643db8e91031639f43a08edd1d1246b4034806b00da3a1c2488023002a119c3418e8504ee23ea009c0430236003c24885750a8a1254062863f0c8601ac3a4801302f23ea2062c06b018a37ca2a2c57500d601a40218045023636a42a28491002628ea2bac043008a046c24887b70e823a6c08d80430f6e12442ba89428f6f01ac6f08495092e3f4a123c60d0b45010e007816f001e0114021816d048e18e431d8e76848f1d0424885df026e124407080dd019e1d042f085770b46183c30682130aca39da021c04302da003a021c043001e091c007816f0922011491289470e82010c21980df00da01a424e8ec11d6e207444f90b311ba3b3c13b890e880f15c42c642478922031407080cf00d205bc75480130a8a15a2021c00f02da) (ReplayFast.packedGroup 6 0x52c618e82c2a95f35e42b88d4ea6c3024c04c80cd01b64d82a4ad495078152b60b5838897eb153c2a88bf4a95714e427054a98ea2529e3aa8c3aa94b1d3c61454a38c961bbc36154a1a9160f0c0f381cca2730f0420883012271527e1e183c5012e5252a4ec095012e0f12a4dc54121855266a33819328ce51fc0c8816aa92f0354316549586960d340185283812a4a0aa49c65b0475524610c81cea91f0f748a35107878a025c883548d87ba103aa45c1cd03a2040c10c51a5a34a1472a44c51d020e15a2a43c19728cd521618082aea20f0f7488383c529070c343a65481886200c2a3fc34507d650b41c5547d8c5a51ee2a0874ca8f3039c316547787821c3c39654758a9e152c68454738412104239bc3d7068a1cdaa38c23f06a551be1178256a8d70d141e083c3103a06440c98736a8d3026c1635467868a0fac1e1545f868a0fac1e052b3a5fa0f5c959545780a202e2a2ac1fb035d4a5e1229296a8a71c6c1ac544d805a00740a954498cc21cb2a1ec07b030150b640e83c0a84f1c9ca13542b84fe3b5aa14c34513e9509e13886a6a84b1ca41e052dba5b64cba9ced39d06b5506e3009284a82f18042bc940f80b6015c2d154098e5e0d143964b4f848a08fc5a753f9868a0f229ebc43d27ae4e969d28866a7e715bc6af4aeb848a090c57553ed9b161d6466851258c2244929f4c7510ea6331a9e6c43f1f85338e21f843d19c54e8e0a0858ea5a710fc96953a1887e4ab695688410b194dee09b835aa6df00ac1575347820602e29a1d37b0b25089e1138ef6a44348844335337887e4f5298fc3a707054c2621f866aa5bf4dac96dd39b06b54ace40e896ca51b4deca0a46718c924a3227bc4f7279219c2956c86527a94a9602980c0a54710b49f9529784862bca946c8650cd948c63fa8358a45b0d1487552258ada163a911c05301752a863a88753154148864218592a42310bc333520190c619aa8fcc24325f147ce29784dea3bb10fc87851c7868a4c3a8d7d2db1061212e42592c4a35b444497b504981a6035482451a589ca14bc28f51a383f62a8a8cdc02d09c9462e43a886327a9452e88683b69dd33ba43aa874f1a9d3ba66a687511ab53b967728ee8a28f451c3ab87530eb236528a3d1470ea21d3c665514799b61d54666510ba2161d443a98be8a21730ac3ac8bf2a1fb0c0415a50f5805a00740ac50ed803a097266bc75319ad432e2af80e8a15b160401850a1885e1392830d1152465417e4218866a09714ec1869049856a00bc272503583d604ac0ce502d9132408e3f6883d06aa1c742c75021822215a27f4c7411d453f5632489569f2b3e543868f929f9b21d43f7835a9f8f431c3964fc58b061cb27e1c571258a442c2c64fc184862dd27dec0ff23513eee3f7884e9097212c9704fb783c610427dac32d05d13eae07182189f434b5488a916a9f2f10f48784f898eae1d646144f858d4e1ab42434f539ea61d643ab8d909ea733243aa8cd69e47114c3434f1788be3c4e12986869dd72b9c0a18d5a9dd3353c3a98ca29dcf1d3c6c84ee58eb21d446564edf84620c2415a4edd8d4e1aca76dc12502b5085e0f182169dab08ac12e4d578eaa355a763c60b27d13b1602d92969d7f077c8a347cd83be1f32744c74326dd290e0848086947703fc98443d585ee0f523b2c0f90ec922a607b88a8946b1ca41e145018dc61402051c10f251900fe01f80a294670a04a134a2f80ca28d2511c38d28492876304922c93fb0e7c9f649fb8c064f324fac73327b9279e296934693c703cc91849dd82264cda4edc3052685274601e92ac852f0bdc14b48a581f6229244ec5291139224e17c8892898b148c26249cb83de151a3cec03d0f392716308942a937f0c1c85949bb8c124e824d7c1e502d522060768880931b0cfc1e0494d8dbe27ea490c1ef1475062e34c818a910f07bc94e470f8d9e43f2365c30921411b1e236808d0122022c047870f0d8e1b8c36f8927148a091416487d50fee20c44be86cb110e3cfc79286c91249221e36586c70e1e1b7c522846d110e022c048808f0dc6249c12282c90faa1fdc418897d2212139c04689211ffa40d402980c10bd2065c51249218d961b1c38786df148a11b40458091011e1b8c493824505921f543fb883112fa023436482ab12423fb4492c3bd0e991b2e363870f0dbe2914236808b0122023c3718927048a0b243ea9109011a1b2c4928f1d0bf217a451249258d8e1b2c38786df148a11b40458091011e1b8c493824505921f543fb883112fa442404685e9144a17e47f490ed1243014c12f491d89c2137c2bc84210b4524564148f2292171a346d44831811a023c96a46c78e1e295c236870f0d8d20be2a0830d01d120a634686a712051b1e443882f09ce023404889270dd620a442885e90d8e2892414c08b011e1f6c164823f12151b1e048808f122a2994418882910e21b1c32586a91205246e29e85b5256d20c648a8a650122022c27a88310a961abc4e549158ea220c630b8a36905f024404586e7148a4b1c43c882f09ee10fc21c8a011396173c2e98a370ea22992387c46d10621c3a415c3cb22d91c3e387808d012220ac2f48a230eaa2532415c70f110e214441692cf1056246a47bc3bd082120c60468091106217a4428882d122920c636f86e308da1c3c045808f122a20c43ef87551236)) (q (ReplayFast.packedGroup 6 0x4f42c79111224557b620695eb860e4cfaaf4c3e707ca03a2af3c3e50e9a0c1c8b655e585d20b9c19582b4abc74bf41eb82cd08213ed60558fb4abc31b5caefc6cb0d4d524604a80932921577604980990a39576e04a80990bf95766977927b0a29575e0b48386abab55ec7e255d3935a0e444b146218c0a1882ae8c20d1eb1573e2b885908c4317f431081ef01d155f6230957c9f57034c7d555cd83c6068aae5c1d3039e049498c559580b20562a4fc0310326527a89cc581086127f689c89fd2b29562e12a958aa317462c61155c997ce0e5c592530f867a4c3aae3c2950585571602b82569f4f3d747518fa71ce9570e14a95892b83284436155bf875640e2adec45b0a3d56ee0f781caab73113c2bd85a2a0cb025404b83c69e7b419481882bf1e79524606680d7292156de0d181ceab430264ad055b583ea0f0aad9d57b2b5d56c618082b0ab5f15fc39655ad86020c1c36b55ab809e0212ad4c1eb02d5278e02089e2ab4f08ac15955a5867e0d9aad1c1ed03454af601592bcab431084018559f86160ad2acec6bf0531566e21684dcab330e1c1c181f102d5539e398907f0e623f14a735597861e09d2acac39907422bf2ac9c33d070541fe19e872ca0fb134c28a4ecf9d9e41f424a907e9ce339c475155918c0a161c0ca958fa99e17f29f9d52927e6352aac5d0a90686562aac6d57b0e59562e0a28366aaef107c1a14a33aaee3ac4519902aab1308fc8b55587870e5616097872cab070514018434386820d0c018557d889e55f2abdc3472b0555deabd9576ab070d240185581862209d2abec14f2af955fe19e836aaafb4f1c1b58341006155ee14282771d7555e60a7836c8b07160c1a4872caaef413c5198ec8a27344e44fe8395166155d63059218a3b7049c8ed55738dc61d22ab8c349070555be0f781ceaadb184494f556b8432072aab4c7412111559e11187ccaacb02ac0e74ec7840a03a40558ec6aac72ddc1c78cdaaac330242a58c02aabf1544a3a8cdeaabb0a94a2f555b8e7a451aaacc1830bd1555e3989436a49b0f6492655558dc6554e3058748aa6302ac19682e49fa70094a9847618ec20d4a7e7cfd31d1a125c7e753d38c924f4aaa8c73d0d75335e3a78cd6aa9f1d3c61b54e38e9e538aaa6c1970bf9552e5e5824518695526122824315f1551e20f848aaa8b192436055438b9e1aea4e7c00f139d550600d81591eb154fe2b78b56aa7b226439f553b87d61d325cec7530e9e2e72a9cc5710ade32baa9bc74f0ea632aaa9ac75719b154c600b815925055266a989498aa672f3c1228c3aaa63186c4c65327a64e3362a97c9a90eae298a1f7c3ef03220f0aa96c75718754c969928cc4aa5315c42b98d40930f003c4c3552787da520c1e0455b8ac2156c0744a399472426288bc22b222d548e3aa8d9ca65f4cbc1a954eb8d8228e42f4498d868a2632a74c72d119b197c46654c9a89200c2a5fc197078551fe22585a2a8d700bc12d542d8e3a179a4c6c98d2932548c399857707ba51dc3a653ed87d650b28c5ccc5071e2d8289cc9fd17e52a0621f922115013b9e2c0930e931b53ac773898d28fe1d3c6c4498d9dce51aca758d53131a30bc89c91070306065c6be94c7297d263689c83dd131a53a411583a321a544e6a75946b27d93b9ea4c947f2992548c89c9107012a0f74a75833f29d22634010822b06d606fc9b186eb1dce0f743a6910703221bb4311946b29d61cd419f94e9131a540c11582a7051e0dac8c581bd08661aec8658516a9935264311947f28d6364c6bc95232a4e44e2a3fc7512a4654a4a4c94c90ae251aca3f91070306179c427883f0eaa531461d54c9a8d6188ca64547f8e6a0cfca9183dd0e9a16bca3b51398c520f743a691070322064c04a92fd28420d14a3f94830e1e16f415780e90e5a006c104874502b244e40e9518ba3165442a95c0ff0e1a0bcc8975529a8d63ba2a93c33f0e6a441c1ee81830e9a26343769477051e15b4a888a390bcd549614786ed0d85548ea359146aa434de42c8551fa9be1faaa8ed47301d14cbe9cd932e8edb1db442f546b8e5e51aaa89c3a52a25546e03d828ca7b305049ec542d868a50b44b65519907a4bdaa8bc183039954563388840aa27053c1b355118c921b0aa87c2450592480c1ad550d848a4ee2a85c10903a554263f6879aaa0f006c0158158aa0b14e431655038a764a8c27250cb8ab2432aa80ca390d8153fe0178588a9fb0fb43a6830d131953ee2c8905fa0be4f52278c4c309e153e621f840729ef417c33954f5826e163aa79cca30eae3532a78c31d0e2153be0e681cf29db01440ac54eb8e6251aa9d8c56f276153a61ee898d29060abaa73c581215153961908b92a9c7003c4e454e18b021cb2a6fd1090bcd53760a5825506d5536e693855119b953662a7854b19e9535e40e94d586ea0f02946c141251951ae1a283eb28fe517c3a6946b0e1e52daa69d4d117320c8457954d1863e0c74593510787ba441aa67c53909bd533621b90f0a94f529c61554a58ea25292a65cd7929931d546c254c7909e20fca62c1412225203611594848eb71d6c4068444a98708fc5ba54c18ae2130c21b854b0b1a13c44168840a97f15c42f354bd839a074408180bca97715c484c54b9803600bc23254b78b7a1cb2a5ac7310caa1cb2a59c6110dca0074059845f2349) (q (ReplayFast.packedGroup 6 0x3d5c3468419229a224ab77c5b9090d5bb634684190a5a11f2b75c6ab0dce3e72b74c4a310b15b9e05581d2adcb0d9488e8f6b80ae0552796cf2d1ed53c3e2d8872c9e173c2c15e82b91e1d3c2e78582bb1f612dfe6568aa702862fca541cb7f1506050453e4b7f827604f45bf56e38c2214527cdd32b1f353e7eb718f9f09da3c1ab71c4ef09d23c126dccdb508d636e2b70c7310e6a08a412e56df803a1222b6ec72f0e6a0eac4fe8dc8adb701440ad446b80aa1cc4399846aadb301640ad446b884211aab6bc0932d8e0b9a8bbc72f0e6a0eac4fe8dde8aab45dc2aa56d5a6ae4d5417356d38e5e1cd41d589fd1b655b461e381ed07813d767ae81ff03f629b27aecb2703f229ca741c131033539b657e8aeb165105ee7ae8fa702f639b40b88e82ad9f042c04356cd803600bc234538d8c964e32b64c14f0c1e4a0a7bec6e52d9126662b8813d0b1d24ee3a989989183252c460893b12b2130c7be56cb920e5b0c4804f7d8132024c04a8f7d2d963f940d68f24ad97026404980951efa3dc2b64c60d08b65772499c399073e24cab63c017004e09724d3c7530e9e269ab62c3a307c60e12a80c4c32a021792923c6e3248d500e37490a69fb744342f54f758132025ca0144f9813a13e27b4c093012e5b1417244c189823da2795cf2b1fb606ac7ba56c58126005c04b80270dce09741704f6f81b6035c9bb85d10b8e18b2798d5892406571a72dc6e526c2114caee4e599e623dba72ace592d8a395415c8e5aad8b0aec15e8eaea4a7025c04a9252a5cb16842344ec3902a11e24d6c9ad0eae299a756c097012a4b9272cce591d5a0afc7614e818c1a116c74089fa91ef23dc17256c3812e026491b4f138dce11847894501854a1404b60c2e7020a02eab5fc65b049627eab5ec73128955aee1df872cad73434cad280572d155aae39887352d555ac6b588c14ad6f1d3c5f856b58e621cbc35d56b38e9e0e8458756b1887e302ab57c5f92185309607c80f71c5509ae10f827b04d52e165848c2504822e12915c05b245611a294bd297177a08fc5b156ad89f24f2433956ab85b20962b54c71b06a55a9e96487050d655476b03951cad4b0a9497e5141a28219aab51ccad0e9e32aab50c21f2d3f0bbc134569d99ea1d3c67b4503815e0ba2235c50308d5143628692b4ad3703ccb0e84eb289d5a661159626ad2f2b740a18d4ead2b1d5468a56939592050454b5691828230d2a75c4c329d55a3e19d8295076d5a36371865d0dad5a2e15282ab04b55a26af592c8a91b0f74a3d948d0e9957b61df888728ed5236af6948cad0f1be436b52818e664a02b42c6a706f61cb2b41c5b5219d5a0621685f509c959fe3998383070e07c4ac389f502d54ae61ee840c91ab235495c567da6a20abab3dc051018159e637c92c8abab575401855eb8a8257aab3bc5410a724aa2adac1ef2b692f66abf83aa970f2e1c5ec829518611f8e1fd82f10fc5492e925874cace717fc305819ca80f1d1c17253898836131ca0384448edb15c4324843f0cd6130c3b64fdf8ae64e224e5c6e3054a0f141e087290262272c36d4f2dace63cb40d58fdea36b0afc07887bd0fca46d2b3ac60f0b4559ce0d68f2c921714b4485567181da01f2b37c1db01fa1e3ab36c5410e0d3f8618682b49e5f14c424643df87be1d32790cf210356069c7974f219e4206b47f04f6f9ede3c0ab35cf6d03523de27b7cf7b03523dba796cf2d034e3c7ab34cb6f1622091457c5667847e09046175665a57a054ab31d12704e959868ed8152a2434d4415643978e720e5c39f912128e1597e29c93faacbb08c48ea565b8bc60672b2cc2bb05da0c8ab2bd35121ed465e8cb8322acab1a6439652858c0e4a12b29c41d0a5211e2b28c0d101ca159a74dc6070e66173c2e88e9b0e91592e00c964aac9f470c97e544583de066a0bdc17b03ee3d74a228fa6ac9b023c0468f1c9eaf149c2968f56ac9700b4233552b8a4e0afca95564982da05d477e5131811e0bb415c9130ac8f0bb419456458dc655d2b21c10903ca0862ad4c12b2b5159060258158ac7f042410c563d8a6e109c247563b867a0e8c02b8366ac73002c00890dcac6f12c48aa56178dbe585ab1ac4d7257158ce0a7911cac631c9c2fe842f299d58be29c84dca61f1cd4987562d8dc24862a89c33d2a2558ae1d1911cac530e8c939562780b6568272bc2ef1cad0aa6154829d1319589684d8212a3af03fc8eb56238b764d423c4c0610f11588634f926cac3f025c18480e8ac3b14a420e8476ac370ac415682390da9586609589caac2f195c36b5615907a206ab06c0f700f9242648481212c1a584e3aa8a62ac23197496c560f803e00542e98158ac1b1d44090560b8e520e1a3b1c33b0ec558263738e810d0d55b696c82a528494b6637192d894770bcc51d43d583be0f52aa6c0b72ad9412e302954c9e2f1ba478b4a418da2412a4fdc6e5148100fe078803e93bb1b844fd49d1894e2772077c0ef13a14cc609189aea54f00bc998404580c6011225fc091097d0d2e1a583c08a33076c95345178a321d1c28b5607865a0cac07456058e721cfab01c93d22e158061ee8411065a441aaffc1f9222157f64308672abf71c143a655f98ae606142f355f7828645c2afac05908c957ce0889168abe3448c8829170abdf1d341869527078a04c40ce51118ae2) (ReplayFast.packedGroup 6 0x1a9413a57438d4a1cb2b98c02b04e95c1672687b72c923bca8ead70523aa3c2417f8eff2e270e041ba8eef1dfa5c4c0bb9730ae830d24095838107854756b8282eb00564752b90c6a30e595c5e6df9372ae0b3bdc17d8eff05fa5bfab37c5411e114cae1bb8efc846b05ac7774233a65636fc11982351e1d4cae017926ea3cf129c91450c9868e509ca244ec3860e4322517cef70d3a4d5a30ac52705fe45621bfceff03b63bcc0878eff03c23bbc0ef8ef10256076c779972f08160dcc0b58219078218540d142f784fe58320eacf011e061064292806701321244b9e972f0a720bdc7848a2f1de60754034810b2e2a46fc8e183051dee3be477f868d03b63b0cb8541d5813214e417b8f09145e3bcc7818f0109225cbc6df8e4d03aa1a243468ef726aa0c0c8df818b00ba4d5c13a802b005e5c7c72f837f1ddd075620c852500ce11e40bf817310323bf477785b703aa56a477b83771de20bf477f808d2cdd28be781852509225cf4b9787b7021e39348df863b1dee1a3417e8da9050208642058efc85ef14e47818f0109225cbc18397151c9a0bdc77990b323ce4caa17bd72f0a720c1cb8a8e4d1b7e0bdc0b98eef00d6463400c802d025e1a54ac642f78076106429280672e7a37843a58ef91dfe023c0ed82f70f121e1c0b98eef2e42463477b8117145d455634484bb22a945a61839168ab3b10242028ef302fe3bf23e7c30306660cd4292853905323c148d5881710ae1f3c77c82f90d7e1bda3e7c303056e14e478291ab1026456c3e788190eee125cb9e82cd04620b4477a96772bca00e41eb807d1dfe5c1417f8eef03c21d923e7d35704ea3be410e87cd85f2567214cd73d2e5e1a24b8b8e4d092e1f3477b830326aa4d5c9f18275066a0ccc77a8ef90a8214e410e82b700723c2478296d505f21afc37382990d661f3c1d387731dfa0a1c03e47cdae2e393434485252e7a019cb97868d1e12150418387070e961af477f89bf238603a477c809504461f3477849bf80d63bbc0bb8efd137e28a2b8bd72f0f6e3bccb8b92171e0a14e48df97151dee0c1c3468f08ae07043404342278f6e3bcc07d9703044e459c77a573fa27a2ccab9ec0f901fa5cc2b9dc4a91e0549162499244ae734d4415a573781f603dcb98cef30f6e3932b97d7312e5d5cd634f8274ae5f5cbc726573382e63bbab98c0d128255cbeb9781e91de55cbe0b981f31ddd5cb630385a2ae5714b4293852b1e063c1c7829729894a5a0a1eac3d51df1469e25b91a6ae4f0b341995681a63a28a272fc5f51cbe5a02b92d0c11c995c8e29f848e83ab062c292830301f2125c0ea9723006600e401d8ef51e0208a43418379223a09720eac0671b7e1dbc3b9881108f21a249ab82751df200ac11983810e5a3bfcb8581d503be3bc42fb834b03455c8e24b80f90a4a019c8a695a91de20234b9086890d3a11e4784881507023bfc17f81df22b15c869aa97051de9479e08791e6addf148c20d84c6a7eb3c24386852701fe1a2417580e70b4a12049fa8eef00c607840068ef706123be49a788570de900360f08063288245643ca87bd001a09baa20c0070012510286dc70d01fe0bac187830b1dee3be4b7b90bb1dea16ac86d887ea7eb1214b77479785d60c0c77b822304de1e5c9fa4fbd8e1a3ef2ac2c12d2b09450e8a1807cae3f042cb8ece4d2e37043c514532b9dde05dc77e5049894e3c1a3cfc06f077a248429e81f5262a36fc9958f050bf241240d186d30f3d4cae1de853d03ea4c54075830b00c60244291878f104e246c2da8f012656121c20d84c7005e1af415a5719895a1a7c9858488ae2f005c04c80cd1e0a020c25c8f07095a485c781571580d2042c074571386ea0e04b88d6491ddd5c3e24b86391e0d5c360ed82f110b95c2e04782f722b15c2629285230a4e3c0c7828f092e0f1a6cb1e5705850e09ec77e83791ded5bce144818b1df54c462129310a42f5bcc07e80670a4602440218efb2cba485c8ac970383b2075c7778ef12e0304ac8c656ff8e963c22b0ec1f302d5485e40a961d0b4a485c0ec81d71dde56a47785217acba019c048852301fa1e1c410885d102a148c04884bb22ce3bd41138f032dfe18bc89a80871e02034406a8493098a58742f19216844f4c1c344869f044d5bfe2918833226a3c0499584930aa5597617582ed05de0bcc77c8ef72cba3c22b79c4931e02013cb7956fd9df60a1407f82f30e1a4d5c19282b91df15bee084931d1c9a42fc1428039229949460879250ac8f09dcb76868d102e44f4a05514d81f201f285fc4970926393485f8f0090ff0ae413b83248fd35bdc77b80ff100e1fa443f881510ae14b403382690d124d5c9a68ef9061e4d3c77f81e11dde45341bc8efca29b0a241fb964684d3125c44191ab229a09a478256f98a725a02463c08f118d42ee13b827f1dea3934b7b90bb1e0d5bdeb7896f5a2ce3932b79c49101095bc607f82fd04fe49f624b890aa4831bc427391a98d7a137a40fc001001249f2134c525235221fc40f8815106611e48eb84170022106427382691e0146a6179870d0a4a1bd2134c2f30e1a1494b2f94cf0bf21af47788ec503be077477a8eff1dde0e0477b868d04ee1bc49208268a29b002c179870d01fe1494033878f2352201c37984e7083a3c1420b86bd299d3d5eb67849125323c0425684b91e06))))) (q (q (q (ReplayFast.packedGroup 6 0x14947848f07062257cc074810d01ed03d607a83751dfa019477781772e0903d603281d52e7a5cdc7838efb060649e49388349070a393420580f51de507563448eff0d321a742478f031e1214b40328eef03ba023403191d5022e00b400c801f004a00acb978dbf0f1a1e3c3ca8805103216941ea83cf1df647840218f07069256341c28e4d212a1d048d585dd1e0a12c40ea43cf80ca3bbc3448eff0d3a3c24031848f1e0614b40ee91d5011a1e3442b86a11df206241d690df1dbd06260328eef011a077408b91d500c61e3440287870f4614641e781891de60fd40d291f48d430194777808d03ba045c8ea80630f1a20143c387a324aa0ebc90681a50a320fd48fa8ef287ab0c241ea45c18a4e1a6c784448f8a7a00b425485b5090d0fe61ef807c87ef09fc17b83df8006099a14bc0e92e2a5c7207bca291c99032e3d488050fa61e943de8223052e099c18c920c80cb00b40658f0907ee01943df8f0280cb03dc0658f0906223bdc032830d1df2006406983071df60f46899827f2e49019607b80cb1e120c4477b806502563bc41898eff061a3be41d78223060e3becb9b83df01ce02348ea8117005a1eec3de915b0f46456414d818d0a521af41e843f781963c24097812d2e2d032e07b80cb1df60c041818ef91dee0fdc3dd83f90d122cca1fcc3f70f7603dc0658efb06063bdc032812b1de20c0477c822307be02348ea87d10f0e0fe478180131eae01dc72643f981ee032c77d83031dee01941ef812b1de202348ea83f70fa21e1cb9e8f0701ce00b49c243f782563bc407b80cb1df60c1477f83011df20ebc1818ef704460f7c07391d5022e00b48ad87a30536063435e86bf07a3178c2728f04819703dc073812f025a00b46df83f91dee032c781974302d2123a065c12b1de203dc1fc8ef7061e3bfc1848ef9075e0f7cb9b808d23aa170472680610a5a032c40183791dfa0fdc1e845c181ee034c93043f981ee034c00c83f904fe42ec726888b1e050fe601683f90a4e14b478386a11e050fe6032973707be03dc0958ef1011a04bc09691d5005a00643c687e7227a0fe477f85c11c9a1edc77988a50e1a48bc78345c187be04ac778808d23aa03dc073802d0b823c0c34690d68b83170424784870d1212443c243f981ce0c2c77c822300260fe478143df81ee039c069812b1de204bc096802d003e0094b9781d703be3bcc77f92390f6e276c1878f091c9a3bec77b83f91e065bc478383df22bd0fe66df86ce81ef04bc096802d1b7e03dc1fc8f030d9f170486e46a18b82479a1fcd0491e121a84012801f2e5e03dc07480eb07f23bdc0958ef123aa1a3429686cea1bf1af437b46cfa1be3bcc0eb86cea1bf03ac3db931d217e242c72650dda1aa123a367c08d21ad1a8607b812f025a00b46df86a11e0612a445546a1804a5cbc07b86a11dfe0fe477b90491e1242ec77d97150d9d412635087a78e963bfa367c7a71c9903de07b86ce962f14e478240f78d423bfcb97973d1e0e2c5c72680f701ea3bec779840922bd2c5eb9e8f070f6e3bcc07d92791df51b3e29086a11dfe0fe477b812b1de2475436781d71de6150429e85330f6e3c247818f071c9a1a3485f8da90f4f0a0499546cf8a4203543508eff07f23bdc032812b1de202348ea80190f1a456489e88150a823c243d385370a5e3c0c783868d0d9e004420c80131e0242ec77d9299066a567472646cf8a42035423c88830d9d1e9e0958ef1011a475429083f91dee01942a08f0922b2205406a80191e0a14f42998f031e0e1a3420e91ab08f21b3e726849101051a863d385410f4e04bc0968dbf26e600b43d38b1702563bc41fc8ef7025a04bc82486a110060f2c01586cf0d4a0f52367c0651b7e1af439686cf2ace3be2824cdbf0f7e3c0c86e85291e091efe2e097228d431e9c58b812b1de2077c1fc8ef700ca0234097812d23aa36fc06587bf0a4a148c7818f050b821a84b1e47bf805a04b409787a702563bc40ef808d23aa0fe477b8065162e032c012801f2e5e148407487bf079600ac6df8f0723c2043477d8e4d04fe412478185291e0a437434485ab1df21b4435250dd8e0e1b36366872ca09336fc350904928092c5e00f80252e5e03acb9e80e90a6a3c1a3d3c01f004a5cbc3d389e781d65cf407485331e0d1e9e784812b1de2077c1fc8ef700ca02348ea87a70fa2456440a8b170b4a16e4781868d2dda279c23e8f010922004486e95ab00f6393258bc7d1005a49bc78183f91dee1a34032812b1de202348ea81df0f1a44f41e5812f025a00640158dbf166609bc86b872d1df2087c85d8c0f1dea3bec32b968b26691f46096812b0a5a14ac7818f0521d258f23d3cf0902563bc40ef83cb07f23bdc032808d025e04b48ea8117005a00ac6df872d0cba1a9477c8223075e1f4414d86bf1e0a2c5c06587a7031a178c8664b17825a04ac016801f004a5cbc29085270a5a137c7838f03219643a491447d1811a475408b87d122b61e9c3c3818d0a5a14ac2f18f0321be3c12352c3c305690fe60958ef1011a04bc09691d51b7e0e041bc872d1dfe3bf40ef86a51e06019cb9897210cba3c24ba08edf0a5a3be41d78b170f1a201490683f507ee0fe477d91791de52c5e76f8ef90032007c012972f01d65cf407490c11e0e14bc7268f052de61afc58b46a5825a04bc6df872d0056) (ReplayFast.packedGroup 6 0x3bcc292973d07ee3bdcb7b868d1dea502c3e187bd100e1f943788a3b064a229443f86bd07ea100415b8eff1df2098477e83bb0e820dac1d543f789760fdc3f2881507f314940439135010a034c780801b0926106413a868908f10fde38687b71de628ec45284011dfe0dd477e43d59e06035477b85411e125bc4a098e4c846708ccb9a43d3821e0f46779817f1dfa0de4b99426f85de1dcc3de83f684db09fc177973700c21a2440f85c110b9088632b868683ab00e41799737121601f477b876f00da1f2cb9782f30442242c77c961f1ded06260488f04823f06240868e4d023e075477980112e5e36fc136869502e63bbc1b994b702d509b6945811e831314d425b818883ab044429a91a6823f12dc2a181d5263a043477e811f1c99099620f96e883ab14d40c4c6390ad10596188869d27c5047e0bf8ef28237159c304856881eb1b8c17440cb83463bc2032c11322d100466df802d091e3c0c0658ef1026204cc00885210a5a14a47848f050bf21b34272401180ca3bbc00f80252e5e059407a8f090a8203a40c6801103aa3bca008c48f1e0642fc07a8f09023e1edc72680651dde4754031801102ca046c0c4921d042f07843d3411f81ea3c2408f8ef7003e00940ea8ef30f6e57ac726827f1df507560328eef003205cc0ea40f580ca3bbc00c80f51df6085c779817321ce393210bc16501ea3bec00880651dde047c77b811b23aa123c781868d001a494477f40f5891e3c0c08f8ef70d1a059408d801100ca3bbc8ea801f004a42ec07a81d91de61edc8ef8e4d2de23c1a0b2c011023e3bdc2478f0300ca3bbc8ea821702ca0994784868d001a3bfc182830b1df63be485d90db0b563c1c3e1881926925bb478290ab1e010596008811f1dee123c78180651dde045c06197371df60c1c18081651e123be43cc868d2e7d099600880651dde475408b8313061a3bfc77c81e123a1085e00880cb1de2019477791d5022e17e47828091042e099478483131dfe07843ca4265842e032c77885f91e0a178c008811f1dee123c78180651dde4754346800d26963bfc35f830b1df1085e00880651dde045c06197371df60c1c18081651e123be43c988210995004608f8ef7091e3c0cb9785a500225cf4b9b811b1e0e3bec0738639060e0c043168f091df21a34599945b099500462478f0300ca3bbc2d2811f1dee032c778801f004a00440ec81e11de63bfc3db863b0e963934784821723be3c1cb788efb267e10249ff42178c76034c07390c307ca065410b401180223bfc1e896fe8023123c78180651dde047c77b806323aa09b41e88f09031245643c387730f7a0044239847504ca27641fc96f51de9099608f8ef700ca3bbc0318117003209943af807303a900460328eef23aa018c8ac87bd102a047c77b848f1e06435c1378011043e11e477a807b2de90f46136811f1dee032c778848f1e060194777806323aa007c34683d122b2435c40a87bd217609bc77d8011043e47bc23c8ef51e0e125c8f28e4c87a3123c781811f1dee1a3437680cb1de200b4047809112063be478285390bf2139436986a684db047c77b80cb1de2123c781802d01ce09b404780911df23c1418685f909ca3c24369882884db0f4c77d80d3023e3bdc0328eef00c6475400c91590f7a09b4784830d07a23be2136c48f1e06475434690bb04d90f4e08f8ef7091e3c0c0328eef00c6475418383011e123be4346808f061344dc599411f87aa0c2477c808f23aa0c0c77d973700ca3bbc031830f1dfe07843c68805023e3bcc1fd81e107a5132e0658ef1091e3c0c2f185f9113a3c1208fc3d506123be404791d506063becb9b80651dde018c1878eff03c21e3c41383111e12039c0658ef1091e3c0c08f85a50c760a5c8618f050bc6227208fc3d506063becb9b80651dde0c3c77f81e106123be404791d5023d0f560658ef1026600b400c801f004a00ac6df82750d32563214bc5392d5d06260658ef1005a00ac04780911df2062478241d5a1ca39320c4c53b0da20ad40cc84e4823f045c3ca40f5a58658e423e40cb8196047c78480651dde007c012972f060e0a5c08f966e81973bec0658eff023e5bfa065c0cb2e6e047c78480f51dee019477781dd011a123c781806323aa00acb9781d50f0e1e3444a86a10312208440285a51df20eb42a082b50d7a1b44782841d0996178c316863b07a60fec77941d5891e3c0c0328eef003e0094b9785210a4a03a40c6cf07021a03de98e80f681975cdc08f8f0901ea3bdc0328eef03ba123c78191d5022e00b40738313061a3bfc77c83af01961a840c685290bc63c1438084e4823f047c77d973703a9047e08f80e7091e3c0c07a8ef70d1a019477781dd022e5cbc18083051df23bfc3cb83af0b4a224c0ea87bb2e7a1e8c78388b1031907562478f030a5a019477781dd23aa0234031878f10321e3489e80f51dee1a3486b826f2176004410f8efb08f23bd4248807b216a393208fc48f1e0614b407a8ef70d1a01940c18eef03ba023403191d5022e0d241c38135071a15b408d878d0f1e1e5486b913d103216a485d826f0022087c08f84790f8a546a08dc01f004a5cbc4f340f5805603d40ea973702363bea0eac1d507aa0c2418783031df23bfc3508efa87ab03d4b9843cf8a6618e431641d5891e3c0c0328eef003e0094b9785210a5a)) (q (ReplayFast.packedGroup 6 0x1478382ef04fe5cdc48584910c7242da002c46f0026059477b82ef001a393413f97372e5e5bc41ea84970a4a3c240028ef9012e0c34074806b1dde085c457829980c245643c487bd07bd00160b28ef7001a393400996f11e121e9c0b28ef70446023c292800d1c9a004c177827f2e6e018489f8525001a393424b801302ca3bdc177827f00225cbc0f08eef04ce1f0c8a4876f05ee00140b585a524fd05960b28311061e1d32134c4a71e05075619e83a506cd059603680132e6e003472680612e5e36fc0b28f0722a23c1404882691e060754294841d050a0a2408f8ef51dfa3c249a6837506f20dc417986890d323bfc777872d03c2456440a847908fa124424a85a51e025c3c3a085d684d30594783806d2e5e14c407480290d3e129c93d41d582ca3c1c0368013001a3934b9785332c3e03a477c811f1e121afc134849103aa3bd49a68f75120d09a6299800d1c9a15a4b8788f484670bcc321915f07ea0ca4377856309ce131a0b2c013001a39341198f030a4a0594344869d1e120bcc386826905320a1477a87e90de90a66b9b800d1c9a127c0198005007600e44418f011dea205c34182290fce096c15b832484d30034726876f102209a20b2c2331e06004c18a800d1c9a5cbc9a68ef500720a1424f87750fce5bf4b3793e280273bec00981651dee0c0c119c69f046505960b28f071df6004c037972f07760a6429385231e123c14183809901d10a6617c82fb1df20bd4047800d1c9a0594783973d1df60a64030830885f30bec0068e4d05f20a0477e8efb24ae0dfa1ddcefb0a7a004a17dc00d1c9a0be413d82fb1de90be677d801300de5cbc17c853d23850be617c8efd02ca3c1c77d801300de0a64b978ef90b561ef41e883bb0a7a03a21ddcef9013224141dd8f0487a33be4047973d001a39340308307060a3c2477f837f0c290eee34b869b0dba3c2435f890685f70f4477d42f99df6004c0068e4d00225cbc0bb848c82cb3bec0098531094e047c784972f00de470c77c82f90236274427382990b8213f42858f051e0214ac35f841b098e209442b86f680270a646df8f030026059408f8f09096e159c08d832f05f60ccc273852d001a39341808ef90b8213f42858f051e021afc24a84c7238a11e217dc41d08323c1417d8f00865f159c08d90b885f712bc27d856682cb004c78182992e5e3c1c28c8f0502ca3be404b91c3237e3bdc2d4806b1dde0034726832f0eca0bec77f840508123d7a197c1d903c20eea0b2cf03053200347268f070a323c148d58817227a05945998ef682cb0cbc1478f03053200347268f070a323c148d588131042004cb97818b02ca46fc36e92fd1e12025417c86bf113a3bc43b2818712f50cbe28c8f051e063c1c19791751ded0cbe1478299001a39348d58817227a204c8ad822305ea16ac3b2828123b23bf4784837f0f9a0c1419745199e063c1c292800d1c9a125cb9e801305320184b978099237e3bdc35085a91df20bd46d48281066a476477e83051e123bfc1bf85188d43004cb978099237e3bdc781800d1c9a1a847848307137e03a2350c525001a3934b9e806105fa1a8413d82811dea3bf420584051de63bfc0ed83d11df21466b8587bd11250f46180972680273c0c0738013066a46e414c83d11dee1464783966f001a393417e86a104f60a0477a8efd059a10141bf8765162d1a860068e4d2e7a49f21e8d1b90e8e5b5434e8f09001a393428c87cf1e0d004e07380130666039c0068e4d0b820b6c77a827b050e3bdc77e90b307a117066df874880270a64781800d1c9a36fc28c8f070026497c29d8f05235620643bb849f0072496c77a40138a423c0c14c800d1c9a146478384972e7a4abc3ae8f0900261f3c77b451981ce038406d972f23c1127e24b914c87770eec77f448da81a3bba14cc48d1dee1a2414c91d91e121a3478184a925de146478389d1093e14c4198811b253d146614c85190b530c0419a451985324764784848d1dee1a34781868909524bbc782800d1c9a3be428c8f0124da039c19a45198d7e150c295803b09323e7c9c486690d690a6614c925f0666132e182874c8533132cb9d848d1dee0cac2d482991e0d132e2468ef7065616a478384cb0d125cbc29e806f0a3203a22d4c6892e5e047c784868d1e0614c444284a70a3300a4244448d8d120c0c9aa9357091a3c1c19982e70dce12dc35a448d8d121234265c2991e051236181823284d709ac1fbc03922850eee2048ef2844f020c98596de801b003478482271e0612b442c801d0109089e0068f0900863becb2e91651e0e5cf43db8ef308ea3bbc0ec80630a4a12ecb2495ab22ce3c0477a8493044e456440a915507f1089e04788f31df209dc517400d80863bec0068f0322ca3c1c1fb8ef721760eea006d1651e0e149c0218efb2cba5cf43db8ef308ea3bbc0ec84ad0996123477b8227011e02440468ef91e0a3bc486792ef0b4a1a24006879f1dfd089e25691651e0e149c02182271df512362568dbf0d3e5c6498583710856538424644cb8f6e3bcc23a9710891f3c0c008972f281911de40a924308ed11d6008918c809b013404243f98a4a124c90743f789761edc77992171e0a14940218087226a02141fc8efb01a60354780801b003a205c40a82f30e1a124c13a8857106e475c344924087773c0c38682f30f6e) (q (ReplayFast.packedGroup 6 0x6412d44a58dc60a9417343d382960f4a247d22d25fa0f5c09593570715123622e824688fb58ecb144475851e0ec2237d39b0cdd106e12193b887bf1ba417443d5867a0e8c206840f23d20e0a1e9c24f149d0f4640e838a87770eec09e814115290eee563813b18250dfe1948ac102763032194c13d02822a32192c0990a724cf2184c30905760af481d84ef20810c2618482bf20ce13bc8354309a06613bc81b42fb95ce04ec61d417d8aba086a0b8c1711eca3f240be8e9082e305c473f81771f2505c60b8816f1dad0be60f79504859f07bc0d1429b868a4c4a14cc72b07090a5e071827484df195c358418b8e5e4c7c1c2840d031652dcad440cb80da032a134c33b048a5a3c14a891f03560d6211ac143285e164a10bc6e70d0d06360c192d483131b8c15286da82cb135c93140f7849e05441b540c98172034c083856b055d004e0189095089659d2008c1070171003639483828013055c7d3400789fe4bac00e91f2800b04141679338800711d4777800d1c9a28a40018005021e597477d4003800606340038f030b6a5c22003c4751dde0014006852501ed000e0018ef72e26001a001c0031dea087c009921500063bd410f800d1c9a00e400984751dde001407580d500fa05cc779931d021e047c24f8efb1e023c0c06492b724da169434494412821000e00984751dde0014067800d1c9a00440b98ef3263a00243b7811f1e02000c3e187bd1032059404780911df25a647824165801a393400284751dde05cc779931d023e3c04075806122b2085c48d8f03092e486c24f40038026001423a8eef001a39340b98ef3263a00243b7811f1e02016c133800d1c9a047c7808005019e0334008821d000600c424f841f1e050026003800d1c9a11d477781731de6004c00280eb00c200446df9149001221740ee826722663bc410e8ef9268a4c0c0dd82d50e91002600482668193001423a8eef03b23bcc98e800d1c9a126448d8f00802711d47778005001a393413f8234800f11d47778eff000a003472680131dee03240c48f012d0200440478ef9046202447828005019e589c77a808d1de2001c23a8eef001a150c1348efb022a05943b7879127e2169431d829682cb001406a816484d311d4777971f0009062623a8eef000a00347268189046b5c6c77d41898192023477880911e0a023c77c84751dde00140068e4d2d0206244088231000a034c9ab9735046906260068e4d0932001406a8dbf0ede20cc08f828926ae3bf434e869906e23c2439691d70bf6139cacd40c988ea3bbc0f0800501d6034c0068e4d00c221748ac876f102a063406481891df63c0408f82851dea50049a682359e061a241fc418d88ea3bbc0c68004831311d477781e1001a3934030800501d621743b780d5019e03340088dbf0a86032477d811502ee3bf41b880cb1dea0596b7d96211e05032e11493108193001400683d31c99004e23a8eef1dfe078400280eb01aa003472681731de64c740878efb04fe004c1348f01256e3c0c24b82990002002490a82f680270034726800508ea3bbc0b98ef304c63bfc0f080eb00225cbc2d2889507163bc41a281a30b6a00347268005021e3bec13f931d01d63c0c24b82990bf20622002c0051e0614f406480cb1e0e0014781806f02ca3bdc009800d1c9a5cbc11a8eef03c207740ec8eff1de23bcc98a809524723be4784870d115218ec8e94233883e121a064c0cb1e0e032400981651dee0bbc0068e4d04fe5cdc1198f0104d300ec24c811f0f121dbc0049212846709a477c809701963c1c06480051e0601bc00981651dee0bbc0068e4d04fe5cdc030972f083e08cc8ac80911e0a14dc98a80e91dfe0c34137868927ea207c24890ce84df001478180911e0a14dc936423384d23be404b80cb1e0e0014781806f00265cbc119826f09124c5407484871dfe0c349fa426f8466001478185371e0a0244137848b0d120c22137c01302ca3bdc1779737001a393403080c9000a3c0c29b8f0501221e3c403827f01963c1c29f8f090e1a44bc15b80e704d23be46df86f30d7a16c4b3e426981963c1c06480051e06004c0b28ef705de0034726827f2e6e018404788c7269e456434488570ee6047c780841f04664bbca028f051e121afc38686f284670034726801302ca3bdc248826e823f00ec24c914c8197047c0028f030a6201bc0068e4d0026059477b827f2e5e09a411982fb262a3be406591631045032e13480051e0614c406586890912105c17c8f051e125cbc037823305f64c5477c86bf0192472c26340cb85f23c1478480051e0614c4b97806f04d208cc17d93151df21afc0b28ef70446032400982ef001a393413f80110b561eec8ad882105360eb42b384e70992178c0c380ca84670be478280910612004c0b28ef705de5cdc17c8f0501220034726806101921e3c4138f0925821f840028f030a6209fc134972f0d12122479784170b723bbc0b982331de50c26064801302ca3bdc177800d1c9a09fcb9b90d685f73bfc0ed863d1de509a6002826885f30014b948f0281935cac78480051e06246c2da8f0101923c1c252826d8d364cea064c00d1c9a00ec06480051e06004c0b28ef704fe148c24c914d1e0a1dbc136963c846b0014247421780225cbc2d28163046900160028f07042e047c7844217801a393400981651dee) (ReplayFast.packedGroup 6 0x3cde0e5898d03450ae615c8f369927475c648874f1925475e3a987571a4547562fc91d09e4b022c0488f24a3a717d429c959aa3a30a6c1e081a2935b269c4d651cb99a21d5c6ce4e918ea2362237ac52705e61c3437a46bf8d7e3a428e2c31906422f3a44fd36b10ca227c46e51c3a12a168a8dfc4190a5946f6a7095d4a2af1d3c597452d80ce14b48ab51b9ab2e46d6ac0874ca34f15cc65051898e9e31828bac72d1fb3161c2c280309e2310b498747899e221e2478a84ef1fb145ce374817ca2d3558c61d516383761d228adcb7715f20c7c59845578a4e1c342ab5159a4e2039c87451558b36431a8a2c64b0dde5402548ca912db21a1a8a1c3eb28be54943a645118a224ad289fc1890a764b622f9c72f03120a943718a0d2da21d242f990970e5944f603e8c37006e000a89bc2a52379089e25697190d3e00bc11380d304e944ce6df92b1252120be04b882e9caf125c72b512f81a203942b45123a3121cfa88dd61d0715445e3aa8af69f7b149c7de51059f9205b480e50eb8396074c30295a2a1d3044c2b450e7848a4ba2872c3e307461e9a86fd1730519437621f92212611436e2b98185100d126e87896150935435e1f895faa17f1e4c35350bb88a61ae21ffc18522e21fac3f987f70f6245bc1ff9122a0cf07ec1ca9066a16f4de488950b383f64442856cbe7151606145e850aba2e21fcc3d881fb2245429e3aa8efaa0ff1d5c638507d8eaa330a833c13b22e25424a1e504982823c12819c28f0df25a3280fc41f0c52122280ac6f92551403eabd80310cca27d27e8c655042d3c2e0798f0a9f97114c1104fbf954a04ec5f84faf8a7613727d3c09305c13dd613a935706060b820adc02d003a056a483c1852bee44144834f658dfa4aa27abc2430ec13cbe14c830f1ca53c3602d868323c53c2e275852321c53c260d787ad0f561fbc884942d06a93c1e3ab8c7e9e0b50bc8894bf3ad6e2fca781d693027a04ec60a4f018e5220a277fc33b08353bf619d93b896172c2c5f5839516513bee77d8b2f072a2fc277dc39b07222c3a77cc7290d4d3bde6338a9902862f6a251c4a30d0d3bd6b2585a29de74de41ac4b0b87360e445854ef18e4a1cacb9c4eef8ea21d3c6b24ee386f61d32770d4450bf93b6609881a09d831d5469f48a98cba22a2549c8031525123e1a4848e81e303c4b2c4ea18a4e475a74fc529283d3a4627496ee9c9b044c46a4dbf8a4a49126d4c2d3222d30e6306947e986f00d4b3845a9838616a22e0c1b70b8130c6045964c8a1b041c2864c2780524a9a1f6c3ed2bdd011624980448c4315fc3104c198692561a608c3e529053036301907c98031cd483f49339266574a5f7c34728910be62fc82f8968b015c88d478d80c607843c64b39861a1b449684b35a8ca422a58bc6090dca157422985149527500c4c6475b8e5617dc875464f8c8e193c3ad495592aa309c3aa8c3694d3068ca7748598952216251dc7db059528be3a0901c937f09c411d4955986e26fcaa78c3912aa0e9c2e5863b0ba228bc0ab895982f6010c20a4955986e26fcaa78c3912aa256451d83a7291928ee30f954f187228ec30d8a2f0c2e29a40d181252ba201fc546c74102f529a661b820d137d28ee305820d0d9e073caa78c390e5e255430f861d0e92579c95d930114730f8c2084a2f945e182c31d9701231a048c0e64a2f986e26fcaa78c39145e17446084a2f983215bc54981f32a9e30e4397816b0baa04f41a4812f0b1e300441d8847223e30c49b992c894531ba494049e78ae2444c2f389db826e545a4ecc65513f505860b18161228927460f6819e937f1d5c5f7497b8af2505c90f490b8286164a483c143035d2416336939b10fd23ce80f8fcb02e63b6246ac5350ad1231e13b91b49163189431380e8915f08fc1208c2c91531be495486dd0dc61b2a452c65d0cc20ad244ec4d711aa161c0aa805900a227723cfc5a10f3d225602c92e48f331e647858f0c91274af4548488b821e0862442c3dd0449220e02c85a121de056243fc33b06b120a61c28387061e598a413d0171f7205cc75d4825874a49ca40fc67f0d69201e2618a390d810f561f183d4900b0cf4a7348038dc2429a110c6df04411fa61448ec088eb1d3436b83cb08e91f86a29866c8fa7091443087ed2d5219b23e8c1650e4e58d23e7c60f03a51f3625b85628f9705342d094808f8b04ec0a08a9c8e3f191c39d871e8ec30cec3b047bf821e58923d4c7311e2e56ca064c65702ca1b9411089dd0456014c16980c88f4f103c20695eb0e991e9603795768f473b8c2758ee08f133c447e8475d8eba1e245a2479f80b243d4234479981363c2c7d782bf1f7d1e5e0798035289e46aa3cac09b05763cf23c9c429090d1e4600d802b02a91e3e069925c8f132cd43ae843716711e1e02c923c8f0b0d8c98c475d94d22cd205fc103017d1bde29784dc8de7127c29294508d9f073c02881cc8d9b015c02981d08d430a54a51466f887e53ea31ec1292159185619e930f299117ee4918251042d175e092819c8b8304940f1819c8b53040c05dc051017514fe121939c8a6f557ca3a8d2e8a571b6c173853b27f91466370946289ff00bc15682b3061a15d2237c24308de0d6a27ec66502c9132626484fd1d4209ec80a44fd850a09dc74f44c9a0223a7413f900e895f0ef449044a78056)))) (q (q (ReplayFast.packedGroup 6 0x2cdc7ea89572962341c322828f136f1b84b43499984461aec45687bf13d627fc5548ab3171a2f4c4db90b3133204f45fd8ba5108a0cec122923097a7003c9d38a04971b0f8c31d840e95671aec1d388ac9553003c4e08a13874e28161f187a693ff22b43df83d493d7315c6298b8d0ae20f545e9824502824e8c3f0c841108a21943fa87e08f7f22b435d82230e5e500c374909b074e17641f1840d081e18ac3df49b78eaa2aba483c75518a922b650786bb044627ac4568907136e324460187591a260cec1c8928d0c3633f24dbc9ff0eae10bc5c98bdf048a0cec0a083590fe6210ca0a861b1909241e509872f280622b45548c9118062ad41c881f9120d22b64568a12900f201c9b548ad940a26dc6488571115a57fc55a48ad874a0cf445683650dc2273c11e95151a3d26de2b88757156626dc54d4ab3874a0cf445683650dc2273c11e9515191d2ac66488aad8eb2344a554c6e90e5e426c217c755085d273ea7a81d491531ba405b82e6900f477c434470989864bb2111c2230e12201c66f89b1189e339466e8d1b19021d5467088a9155227262b889b7827a061462d9112900f088c3848ab1100e26dc6758d091a0e19243aa87571a02321c4548aad027a4372403cab104461c244e489cf0c921db44da8cf50eae320c3aa8ced11522aac0c288070ae6172c67448079cc2201a4e7cab104461c244e489c719e6347c67185710eae323c3aa8d11139e22a4559813d0b22316ea6f883a9153003c30e872f2aea1bacaf38e551151273e4e3872f030606144e78ab29563088c38489c91a0633bc68b8d1914c6322c3aa8d0d1562316c730c6ed2591316e00794bb10aa2004427883f0ae22704403871b07660f2c30d87a719f60ea4a0a8bfc956327043978183030a2ac44e7d57511521baa4e4cc5b18ae31443b68c528e131c244e749b9801e4392384d69d044626e43848d090eda347a384c9c9044626e421f8e6109864f549768709279539863a78d209cab07bc76348a9801e18743058749041a483436793752bd24c04208472387960eca217c7571911088e21787230e4e1cac35d91d30d6a1be480a88a9044a4eb411186e321ee10a4b11853d1f09346e3ab8ce494b700aca7f4a47830a02740d9442f885e1d1c52d86b50cba40548588a4694d31d546804a638eae346252dc42f0e8a1d1c358865d0df240543a689a3a1625a12217c9a321621aec29c84dd085e1ad4523c72f0e5a1be477186a694471d5467649a393464eb435a49a39346288c397874d0d921d22511c9a3044a1ac2509cd090eae321a507ccf50eae320a502cd1913ff1d5c64549eb98ba1d5c61e49a38616268c3a186e32241273e673874f19c927263a78d0a9373346c3a78d18934748643a487210daa1be43584981854a50940c4495f88c24fac2d140c181824ef40298220925356b48c1490991ca1cb2478c34d067e054a472c00f240d236637c9610917b180c90248b7887e320a450c7010e991e8eae681d28dbb1b9410d4443801e052cac14441824605aa21ad58502d5088e32e86e32bbe1b72090c7a31cc1038620c844281bf094417440dd8dc2033e304936280df268c1b5406b829e28843959674804309dc6d6401f892a409200ac09d0595003e007838d28322392007c00f002a00843a789c9002a008400f87510b9e048200fc01500421c543a7806b141e1d4409088e501ba007c037860b041a5064a1083a30c2e29a2037c9ff11b222849d7406b802a00843a881210b920054a718020802b01ac037944711ca033c00f801502b224247af8077841a47da037c3a711c901ae2e9800f0ba226e2010c9cf0042173c035402180d6273c2e48a13140a008431a86b300de257ca1a9421130101be47280e101be4d8c36f806d8e0e4b22035d613024101a6309874880bf1b7c3a44021939e12dc4e78a630eaa04842e78a050b92284c2b7920f14b622dc00780df019e01bc036806b00d2017c00a802111e21aac2588a470c924ab49d08435088227ac45e833312520abc12d8241063a4104757903d20523ec481780770a4a0bd41118160917b18244e785cf0dd227149b188bd0a7e257a4cdc14f2ce923ae30092ca8f331e640b98e5491cb23943ab88eb0e82266a4d4c5e309b9268e39585a2921f1b9c94048f1921e1ab4478499f90c21fb4b548956933723943a98a62932b02dc1ef49878dce55d2475c8e50ea623aca97492f829e59d4395836691d72394a2388eb125e511cb0785d5132924be3ab89c891d7288c00748e5925e23ac4728986925f24bca11496584fa3aba475c8eb12ca26a2475d44712ca26a449780df019e01b40348015004223ac19a86af04ba239451949658e9e268a497c9a3071a261c3a789a911d624bc357899a925f484c4cf86470cd20e343a789a9074a24bc828895710d21fd48b5942112c9484e1c689870e9e1ab44d4520f80de01b432e864f8df21a9a326c64d0c9d4836104956484d3217c43487f70fbe1fd41344737a54204ac0f58736a3eb1cb41df9120a3e70f74a4e948ca3df1d4468951e98e9e1d445b451e580b64a4a79ac6d50db60c348904f2b8eaa31fa78cc74120712e1609994bc81eb0b8407a8ede89834a5c5c241ab9e3213020d3c1a7035606a47bf41a78006069c79a4f199e5606b40d38f18a3c7033404151df8fbe571a8ebc09d0005) (q (ReplayFast.packedGroup 6 0x4a9e017801d04b54a7e00c80bc85330a64b3152998a7249f294bc203081d4a2eb0d86d8a4ff0cf41d18384a4fb15e430092799dc204942fe526f8ea213021e8c34507ae26341e8526d868a0f5c1e8d22d25fa40d41e8526b8e6615e439652618e661f84674525f87e203a25fbc01d17ed497619e838b1c9f56a4727523982a248e292dcfc902e63b5a509c34514260f0a92bc2e323de0b9292ac44303a528d6ad48a34a4a304940d0524d8a824b22925c75317e149161d19632a4871d4456d5241873e0e645f850e5a1ca45c291cc1490061303e1a283eb0716187cad4816b079200ac60752318e9e1d4c667522f868a519c1f59229ab520e2a910c54119d94876382870301d1486e11e916a9d231d3c7485217983256623fdc56f02861fea90ac63d0e59484e2c08d00a41f15c4a909170a41b09044035207816e18440e74a058c122812482c905255147ce14a914aa3df014c12e51e1a6a20aca8efc34503de0f0a8e1d03507151db61f5876d2e02393a455c429115546f61ee91bd259109a63248268a37b57b497e4ef5a12e06742eb8ef484d309a4336514b898615cc0c2914b0bd51ce639c813b2c053abe9ef85ea8447088c75786bb22eb0e9c1f18f6f0f4d45467b789b8a21f45c42b990e5830a547a865d66d0e99217e42f88712a2142fe3709286a1671d1c174406f8b4601bc2be857b049e092401850a98c1a1ccc39695030b2a145284ac69d0d2a59fa846d3570db5421e417874c837350e41ee949d0372073c828c19119b941061048203218620bc0cb83c4a07b18a407441b987ba0b7416b943903720f125fec23f04822ff2817c41524d6103a812c33b2a19403e3a08f4a9fc31d0420a4f4b87c61e9a732c789024205dc21dcfe1087613ac2748f468877421c2778f4a8243048421d84e909de39927f0cf4d211a13b48444fd987c651f27d8d10f0e993e1630f81a29ebf4e44056861d0c3e579c07447a38f460742779d49b0e992cfe59e874f167d3b1e1a283eb07de52fca3e4ec3866a0b8275ec6ed2a753abe64982230ba210be2178ab09cab10d41c54aed8e4e1cac85f45f3857e2bb2111c6bb0be6088c681c3dd293a0e9c6814d1f8c2e48b4247861f033934761ee947c9a37221c0ce834d28ed003e00791c2905f003c4174d17801e45d2689c00f1fb1344600791f29a1b003c8de4d07801e403a5a2c00f1689340e007948c9163003c45847a7801e1e9a3e5c00f0f9517ee00785fa864b003c192463d801e18f2466c00f1199340600794e88f53003c3d44615801e185267cc00f22a133ce007931080cb003c0324cef801e3b0a009c00f002533b6007951c99d3003cac64923801e248a672c00f2c9d338e007968899c3003c9254cdf801e525266ec00f2c0d323600795e89917003caf54c5b801e527a310c00f0c41315e00795a098ab003cac54805801e2012629c00f24990d0e007834298a3003cabe455b801e156a627c00f2af5309e0078ec697f7003c8654bf9801e4efa5fbc00f184d2f4e007933e974f003c98a4ba5801e4afa102c00f04092e8600792ba9537003c8f04a0f801e42a2074c00f01d100c600780308fc3003c84a45f38be6283a3b6c33f07d64bc22f9c76d192210bc3b68c8b1926088c5d285f317be2a6c0a18c8b0e5e2e8430485cb217232145c99415048a1f825d0c5f317be322c1118c81087e2f4c420886528c2323499b8c8f11b250745c945f399161cbc1118ba7153604f42f98b9317ee10fc640909b0b961b846428c8f25ee21044328ba126d52fde5e9884110ca4eac58e45f38e5e17cc84e8c808be7322c21f8bd3108221942f993d5191d2f4e54d813d0b252e9e1118c8b174b1cbc305861b13323214640856f087e47749d08841191e2194b22867317262e861208b1c8edb1db4555496ba82a0e444b5476d8eda1d5c1118ba119252e8e43b914297432ad45d085cb19f92e8609e81f925ee21143d981af155b060ca3345f3867e17cc32293088edb1db4555c7571559298e33194e08edb088c649957514c61d5c511872f0c1626646728d1f0eda185c6844a2387d6517c364c6c90e99284ead48384940b1ba49b14999a172200ca4c4905a19e1a9a111c223120a33d430b8a22920b003c11189991556241450989cd140a0e341d48c03286a188c67e4a139332088c5558617137b1d5400789bd14252cde14a82c695670e946014aab84462aac648861715592aae1118617085d2aa63aa8cf893ff348c30b9694933326644ff96951a4527fe4cc874f23dd27ae969953c9333185c11149058446241462e49078dd24862482c617120d22b639a833d0f2520ae2b881410ff73bcc9d147bf856a3f84185874c88eb0a3c7d043b38cba5782111c2230d7622b423a8c5119ea33bc4cc8bf719d61efc5d08a23048a0cec2e58ce90ae61fec555818502760d643f587f50fee1c7cb4783b319e233cc1e582248ff709144828cf30c920a5475e87d90ff6571c9198315105526664da89b88f7f1cbc374909b144511d645686bb04461efc23a8d18920b1844b1644759a1231744cc8ba713d6300c19d8141048a0d643f589050fee191432486471a3e347437086f908e927ae62e8d0907aa266639786e92806426c55a90b31a251efe3df82230d7622b44f589ff155226645fc8ba30676050412283590fe221943ed92f91a0a) (ReplayFast.packedGroup 6 0x58b44f0830506c205149c8820d0e6a073c0f6855b140a48f4a8a96f90a2d1e961d489e122a60c149c886112c5a4eac8698365005e567c45491e521fe0cca1a0d6c9068224ba19bc11926760ea439a87a50c160cdc9b1919507520cdc0a59300866f454c305820d06da0cdcae853638232052c0a2933b0f4a0ea48a9860b27221cd4980836105b21d2416d86eb11ca17448a9860b041a073c3a4872d05b64a9c2fb8588a6030ea44f09153041a434c1b2957526024dd48f2c1ed0c2e4c4a3d2c11926760ea42ec892f0b2a183c1d4814f06ce4d8c497945d2d921e943948c552af21cd48f286b505b6539c206533b82321cd41d185df041a4e4430591530bba053c49781d328ba554c1a09300801b1954006527d9a46339c2a78d149faf433c99d894c82330464b144fcfaa723aea528cfcf1fae29428a8c88926aa103208cd27d22a2181c39a9195023129465288e8ea2a3177c8a8927ca4ff241c35d4343868649faa9ec6f9076554e682b849720b554be867869b1299393e1bb8e4eaa4b0c3415655218df2585aa8fc3a90829547602c9336aa37016423455178c92436a8f3d045092e411a214c42923cd545602b822f0e5a2d1432c825aa8d71a0ca355511a0ea41cc24a8ec89b231d3c3a88d90a8d751ac234550b805a00740aa4bb5a1e22ed212ac735026e0d7c12a550981a6038c109480d859a20328cfd19f042551b65e78755178940a61448287050240a29e2d3c526d53b3690c86350bb13b2e76584931d993f5e24c84951fad517602c805b06d908ce29e8232a51f044c9474b35966a5174a368ed6868316842258340aa0b4f6c026836ca9ff116c2b154fb8dca4a1a93fd23906cd49f61d1927f0d7649f41ea520d863a4832a7ac54b1a7d53a68108414a8bb51742498ed0a9cf1d2cb4250bd86ca0d9c02b90bca9c709c4b3f54e1860e1c1a7cbc43d29ee3e5aa6fcda30eaa364a973d0d9204149f6973825124fa0db224dc54d086e126a3dbc7b7082949fe1d487352c560cf494c87910252048c93f83870e5a1a64acb50dd8c8e4372a64c923189e27d2a5fc461029a23aa969cf7d08b64b4a007ce811efa116c30686e52b724694029800f2d7e02e406a810709ca43caa51c57928c610842fe5421a84223aaa4fc64b0ec5526e04980cd01b20cd417254958e321642a46c09701260b9a281c50301d1520e04b96d6916f10e445b54818dce555aa3fc0d30d49469ea9c91a6a8f3116c47554758dce4d8aa32c6e51f390d061a08366a8c715e4ac74709887e1c22663c25108aa331aa30c73d0e9e507c65c4c0d8dca1134606545b83f62e62a29c65513e951460fc91a2a89f0c645da54478e621b9caa95441863a2e5a62ac92f2d92113c62a50fd85ce43f417449eb995627ac64d543d810e4fbc9ed950aa85f05340a38922a3cb55e40a791e5125d2bae5758e6d04822dea956d2ad02a91a865ca8cab194e1a8462053c7aaa6451a81ec62b20792a3e0fc8a8e8cb727ec7be865b1d01468e55281ff15b5331e9e385fb042e1ca407b4aa3954607e48d18cc686831cac1a051df87d2477a4ccc6111331155e07f8556a03f407caa34e5f8a72397a2cdc59b00d75b24035515588464552a16c33d2d89509601695909e4b02347924c398af630e20e2c1c50b3e055a0b0c06302c11f2e2cb87caa8470ef4af648c785de231a295c52b0dad062e1d3818a8c2b1cd430a5299867a5b927dec2f31f790fb607183ec808b03cc022497b8e6625ea379c4970de51e5618a87948f2f13ac3cb40fb81f65c3272fc42d1cbd09ae13d826a8a031b8c28045fba76a17ea66fd49d19bd315662a93aa95472a8c0ff8ad6951f07fc547524b8e9e492a93ec059249131463a88cc88b375b2462844dfa4fa4a6426f44258e5a10942cd95f4a84311442ef541f8b86451aa0cc61b228d50462b48516a81702b42a24341868248e42468342a34f469c64f54058e9a4e763148c8ca62b0f748655225841a182cae88125039d2e163a3872d23b62e1212ad2250e5901ae0a7806b2cea09549ce4337a62a0b6616c833695df2bbc18f8b20a803221c39653fd8eae2c82921c74f24854fd60a192f6a7e31d4461453eba39e594a9efc4510a3d4f2e0a98031088e003a9dfc7270e5207cc09a53bdab7618b2969c72725a6248a9d5c36506da052c1a153a788860d0c1b34f6b86ca0d9c2538f6aa687050c9a1450d8a1a0ba29cec24d0fc14e2637492869a370f7488386170e9a07bc68d53858e624de6372909aa69f1d4c597534b82ae000a9a4c20d13194d16091961ca57f038ca3c467d8e6219f495f429bab520a6c1c5533f8ea6312a99ec2e705c6041405d5339ac2e48dc37f84dca5d74d5c975525d87d6517c9ab925ca66f476c0aa532b99ba083c208531d825e0e1298ac05300ae074a988ca6d16260614592530f83e60e2a985c9b9228d4c26865874d06220e2a550cf2d15414b9622792e4a6070c3499952f1981225542618c2081bf1b9c06f465b8cb2196c91c400d8e521c9c3988829024605ac07181f100194bbe06992b4a5d709d418182e2a5cb19542309260a5b31cf44fe52d3828e59d2965c7310cae160a961d3572b021b5a960c1690715003632d827500194afe2ca872ca577118449152b1941e196440252afa8be207460752ada202476a954c5ff0e910e7e1d0839f1651))) (q (ReplayFast.packedGroup 6 0x2be439a833d0e5a1914b1586172afe08f488e838d1cd2271c83c92130cd9250e7cf8e69138e41e49f992ff14f6484c3359395128627245d85567a802559aa4bc0d1292d547e8c6838aa803393c2e78af90d753956a8f8a7a9c9f58ac8a34af98e6a0cf439686792afd22864509467110e0cf445083eb223a393c1c5925d0e6a2be2450c33d06d608ac3df833d1142294c1b5822b049e025c72a87e10bb6268c3594e5591420a7c19e8a530e6a1cb445286b291430cf439a88a124ba0faca3395a90716207432e940091434544365833d0e6a2284393957f04564ccc87b80e31ca9559e25885dc9143595c4509120924b24940e542d185a245b29c9c2250d65293e07180d1272512962528a4e920b197448255658c0647faab1d1c519b654e68e29538aabf197437c90d50d4d555e6ac8d5310bf217c9b5466f993a19bc65654c1993a33642618cc4a97b0944359543f889a51929c3c6cd297934d638086ff01d1315636f86f9287d2d466a58d5b1aaa34a48a28d58969722d435942d980a60b6233ec67d0ea2364469a93871aed2d065a58b5116823f7c5a6467d8ea22f0a2cdd4c11a4501ae2cd8c5500d60d7433e554f8dbe1acaa9fd3510f7d49a69b2926887cb0f94afd5539863a2e7aa97ccc70d71547e3a7934eaa2b0a3ca73c4bd246d51d62e286b88a231b9c12886ab28ea5baca5c87bf05ce399405385109347281439a865d0dc61be480a92a90e9a474c4d149c9827a163c420886526d609045dd89c91721533e3558118a8bb54bc35d4501a99e517428054cf979e31fc5738da319b6361414a818506323fd2a2ec31d0eae2a9c6268cd928ba3312a3cc6ab2a5d2be6b90874c94f70cc457c8b75163629ec8ad8b6128bb0a540c28ff4a87f25341d986ab219d50ee2b8953ea32b46546d054119b1e1d546d053fdaa46362a6a6c74f1a993cae7958c72a76b1d3c3a88c70a7571d3c63a434381ee0d941248342801f51e400750bba1761a1a9d3cbb7013a34b29d0d4fb0d654d9e340941aa6c708849b0c4550d714cfe99f8b76a6ab42ec110533f8eae2cc299dd4e126035424208527d95ce1d5456e4ec19d8234da767d3fd16a539e632b86b2803f39e400f840116693b2e3aa8cb89cf33b3c73c8eca8ccf542c3c886669e0f3c1c62649c799b62b9c0fc89c6a427219c421875724fa484a97fccd915ca31f46c195ff1ab149f6553813d19591a462398690899b133469f4abb8aa2153455d52798db61b543809332a4c758741c2523d976234a404e8ac89e433c84b358002a42732ec97b8caca3cb50eca1f51958eae33528bdd3b5124545463c582610e99353e6c58d931a9e52bc9d05111855a43dc4504fc78dae1b6433184dc9f3f07bc0cf45018eae2e7a252c50100a21292008d1a500a2004405c851501aa428224fc039093d239609485ff1f3d199e3338fc689ff239427f8030a123239401892a30daa1b6c38082ac925f07fc4974ca98c8e1a4a350c6a1195139a63a787530e2a27ac9184e678e9e4cfa600c6e1213524be0fc8a848f1330043c481ff15b91e266008aa6803f399c7348499003d0486497812102de1e227e2c5a11f8941e66a98d7d18ee2b84aff8cd09f8b542ca8d4f9fa99e49e27b2c65d1eca4ccc36d4f9b9f361e8a540cea3150240627cdc0bd01a2068a2c2c1970c0a161426d85fc8d23191c3488f9990d619b27bdc66309ff13fc4e04e65ad820b8a4c2c92d052a261248ed09124f9136661c860113ca3b8426c891c980307ec0fc8ccc9503125480d49e5805a180426d8ee093bf1a7436b49d7a5f2362a4e3cd5b15ce36148888c7e9383135493144cd887e356a218c4cd086126d63aa8d7882330e8c08c432f85c20ba437197388233541408c861b065d18662d98386865f58ac09b9629047a046430c83a32c660cf423e87351ef6094491e8f990132033406d954d065e1ad492389d7136227044da8a81138d275e39a833d0132024c7cd8699180252dc2b68e6513ca275c9eb89de9f370f8c1c14f99867a046430c83a30e6a58a47bd82511d9a3b9c35a4f7b8c3258ac0a28119074658ccb1487351ef64ac49b485e12a3e1a0497f4f7b88fa58a49b3847d067a046430c83a30e6a58ac0a296292a2a428c3938f63a96e0e1a766d3ab0492093c9d346199d9a0e8c30c863b0829186608c8ecd07463d8c10386189ec73b341d18119081e0f8430cc5c3067a11f4b1596290e6a4a6499b90bd004a0e1c9aa86551ec6186466e411b8126046c9b04f6d8126026406680db2821046e04c80cd01b6046c28b4f63867a3daa7b0d1bb21d13b361d181190e6a58a4b15847d067a3b342e39337217a0e1c34c91509d9b1ae408c85e1067a514c35d4b438e9e2bda1afc735028a052c1af89230e59266e2bb899a94a329e43a78a7a8ab729442ad8e6702da2d0a3d2ce591ca2125479080030f4a06a47b64e7f9f8a484c018455b82de156c3d24e798932125c83c4b439cf239fa497cf9f1f363e623d2cf79092a3dea2adc17902e63d8424a8f62875319744fa4341805a11a219bc3370a9615445a3433796d215345a1411982324cec1d483370c220d042ec820d13c2156cad2836723ca07322adc11926760ea419b83410ab61b94766455b82324cec19b83a9068217643d289e122a60c148bd811926760cdc1d483410bb2052c3d291530c22) (q (ReplayFast.packedGroup 6 0x64c147822b0c364ac4679898d13360f4c68692112a9a1d3437684c92aae19ec3ac8cd1198a53e464e467b9a9e34da264c75127d23b943a98c9929f232f206fc6b301be22d405d436381260334ab540df8d66057412883d5228e0574126825101760cf4a6e87350c16554c30f867b0e5a2e1406f83630992110479740df8a564a0c06f40cf82ba02ec0678ead28ce49740c992b10d651a86a2f83eb124a19bca3b40cf8176057406786b28a574e1c3d180531f35033e201833d0e6a5374128824d0dbe195cb6183d5019e345c961872d005a0514097838b026644441f9948b0c224ce2201c33d0e6a554c60086e30dbe129c201814b06c6428c90983870b665662201c60b270e0d7e30b8f8482bb0cf405d836b02ba519c0db81bf037a517c92e861b06be0aa41b2c3eb21950d7e75687350556298c92a415d8d6602ec0ae86e70e6a58a49e34309854614aa102d56322b50576102815c84ab35ac6be8d9b1fbe34ea102c6b3099202ec39a95530dbe4544b148331116a187c19e836b0296051409b8365071a28840b5930907960dd4a498617034609541af8031124608148aa92a301aa4f4405e86b9096e07dc350933f0806336c64e8b9f298254e41848f44880747143ab84031aea356ca8c880884ab1cd483c86750e59081605d87352aa61b7c19e861f06d605140b5930907e2052c1b28617034622d4305835f124608142b681cf0136228405d87352aa61b7c19e836b06ca185c45a8a212c521a845a882551e0e21043ed887711ca336c66a8cd929824f0a472c757238a2f3c59b8da28d430e3446e889910e620f412a87530d41228605d833d06ca0e341b58a212c52228444c88dd267d228641e884d04aa2d0244ecbfb0a3d17ee32e89b70bf5185668986148d4b560452d9126819f1b7c06745018eae2cf206fc9231a2d033eb619090817702ec75689b901bd02ee06780bb0a02037c2dec33d0e6a4b24a1685bd2e411406280833d0d4a22741b190bd070d2276067962b28311a960678501067a1a941b1838307c6507a352c0cf2c56507a333c5c50d75144649d935a817702ec2808229111246d2280d62901bf506406740bb8a0252f4359851111421e4444e85012c522724067833d0dce188c92880bb1c9e037c35282e7016a02bc49181690ccd037e3c8833d0e6a037c8bd80b52b3e4b0449140bb8dce1e4405d933d0d4b567c18086a481771e4439a80df22f602ecacf947e9143033cb14941e8a03033c1ea8500913b144435980cf0e6a51d4472466f8b7a0e2a288c0cf2c5614068a384c98b921ae2212c67913e9033e39a80cf067a49741f594672b520e2c4439654847708ec39640cf91420cf439a84250992033c02b8363266e42f434c8386819f58a4067914682bb58a48a340cf8c2e228439a833d084a1324067950b0cdd033e2889629099222842128791067a1cd444e8ec3019e1ba48fe82e7016a02bc0aa833502462be2067d629228e1cd419e88a1084a1324288889d2c52033c372861f08820e1c1c687911d86057430b8331272a140453d489daa162274863955e8a2358a426488a1084a542c19e87350a2249cc1ba91470c2e1d3486397208cdf431cb2a45fb8cba294c3964511ac52451c4508425128617ec939838d2c52132409b86170a2239a49f991cb138e4bfc3ab866e928717ecb1484c91346451a2fdd629099222842128791067a1cd42fd8cc7228e1e442fd950b0c3e185c22090c7070e52d44a14cc794a6557a2fdc2ad21ee17ea264c42511420cf439a84c900ae0d8c0aa90bd025220a2333d24f0715132626488a1084a331c2ed833d0e6a185c06786e50ccd331e26488a1084a542c19e8735113a431c73c872c8993228421287910992331c13a8f7501a602ea663c4c9114210943c8833d198e3b0c72a86b2a2f70b8c17086e700a24ab2761d59f056a17ee2fd838a9cab1b9c99e4cc791421cd435988e58cae547411044c9914210943c891b9114258a4212833d0e6a1324094812310520e2c1c69657198e0494198950b026e176c4728e550a0223743a78753113232aca8c8cb8998f1cd445084c91cf2476a264c4c90d651e6688882b28993228421287912a16055402c93ad05660cf4025967b2c520cc439a85db0c3e185c0b5819b218e395439686750e92190426485010f322e724e4c0970126033406c8ec2884b1094450815102920cf439a85971a02035c0b5942d135917ee0718440884b22844e486b302a2052419e87352a5e45ec1288cc70bf6276421253adad86283c11052138e6a487a4e4c3d5228e0cf445085970b9e5124a5a86ba91432284a2f89c8a177038c1f990caa0f3009401485889c9f1b9485d4943871a250a11dc23b0fc127264e48e4e94a7474c9d649c9aaee55fc11e962b067a272488e8a53134628141c686172a8639a44e3907925fe484c9b553958ea6237444c8861173a1d3c66b9231272a2cba4e4d57f2af2129c95389c92a86185c2c45543aa8655e6abb957f0e6a1a0435592f30bb955deb1591470d6655fc39a86810c6a1d22ab3d6c31a693cbe393833d0e6a485c7978274a893173c35c49438c2e250c73490790c924bfaa00c3f324bd42861f9816707152be61f8838a93932724ab394010bb6177457c8735067a1cb4502855d0d661974a24861d06d6096c02986172142145a4e4d4010bb6) (ReplayFast.packedGroup 6 0x3a441cb8d1719ca186c30b926d27560cec3a78bc71b3234e456f8d6923e635ea68bc3971a271cf4679c3e32725339639e806b0e9e30b20c4c189227e137266ad28105a30f5c16892fc99a71ccc6694981854a26041e2956d0a764142669c6e325e5331e1218b88993310e41114c1f887e19ca189c31308212fe61cb8b878e7a1aca59bc74f07750e5e14d8655072e085c03489c9166e3c4c22780cf189e1cf432a83ab29c64b921cbc29b166e195403480cf0e7a0eac5c3874f0ea62e74a308e67165e0e5c5f84b87a8522e161f58a12966f0a6c355873d0bba01a430d955a8b7f14ec353429b966e0a6c2df4b51889e11849bb8c4f284a248c9354b4186de1d3251ad497105d20a60b4882885370a6c2e7823b0536172430f8069019e1cc446e8897146a185c3a78cd70ea61c5473391a717e2527c6694b3d868a48a41e14b3780d2033c96c4a35868a0fac9848a3508691bf6b6182212596100a33ec56f0ec50ca62c98407065116fe034955a856b474c36a423b844212c414d4069856a1aac37e867d121e0f8c11d80690b7d08ee15a867d00d2115437e85c50c1e033c398916d131a4b2492690bb081a10448a890cb0dda18b41c680d9062215e4a5f88eb152208ec09b9295067223742fe8899097a1fb4439835512aa1b14360864b170d2a46393942f2ce919f61f1867d00d22a4457cc32b21952a4633e86e70dfa1cc417491b3082119f61f180690cfa4b2492694e08cfb1bf403480cf22da4934206841103d20e3433e862d284a587498483390ea21d3c6a68d65251a30a233ed2c90dda01a437e8623131a237444c88730ea21d3c33e8c7094f71c9c78046fd87c60ad435586fd00d2298e964924d2676432a529c74f0ea2490c774893b18511cde25882168dfb0f8c15a87370d561bf4195806921951cde37e82b500d21aac2dfd1bb29c24b22201c461089e532215ac0690e621cf420182b507c64b2418385bf121e59b419993692342288411b81050f4e1cdc30b86230bbd28ee926922d03223392510c98d138f186c95749b78c1e00640a687a28e6f183c202840b039e074c0a391d08cf74a7c05d4599841a182c9e742b5880601a414d86550cf61b9c196832b042e4ad417380970b3252e415a92c923be33ba2ccc6e705ce025c32a82170e623c4c22789b72bca4d442cc87488cf70a6c32a840300d2033c398873d0cf656c413083e3259249341f293690666338c06885bf25ca3e7434e8747081e0e3426f88dd11321fb442689c70c5a15dc39b93dc938f170c21a838b0e560ce4b96813706aa1d3c9788c1b212630824dfd1db152126e60f2838888070a6c20183e3249a0f948b6841128e6080c3c5d36501d1100e14d865500d2033c398878b0dce0b8c17482171ed24ad402a8403089e313c93593dd25e6525a4dbc2a124c1100ea5c84650806108c8e3478b87c6103437e829b0caa01a4398867b22a2098492683e30b7e033c39e838d11ba22643f6936525ca3e7426f87470822430c2bb89f50e6f168c19c813706aa529237ec3e30c76104226fc4df11d50e5e19d83968b7f1cf42f0861b0bb909861a389be846f098440e82b305621e2c8f0823701ce43241c585bf15d919ee1a283d725fa48b4936881d2b5e1cdc1c545ef87ae567a184d5712c3a0e2205dc20d0c164894adb406981761cf4398822100d2115432b844f2d86118462789f528ba498437c90c881771cf4110936100d3195c11096c30dbe19ec35584590892313c05d80691f6a52041848bf925864b248508d348177088433d84592d86112462786df0d5602ec32b87310dfa56b419985ef07c64ce4396949726ae19ba37ec2210cf601a422485ef07c64b2499c841128e607a4417406981761b7c39880690bdf088433d84592d86112462786df0cae1cc43a485ef0e5919ee05d873d0bc102ee33d96c301761bee1f192c9249a187c9958d3481771b7c398865704425b0c39e92a9136e02ec22c84490b92313c99c83e30c3e10d4365838a8177195c36f86b9297202ec37d86fd27f60ab436d49b78dbe1cc4aa989ada37a48b24d1c4590892316a2dec6570b79193e3078217285e58222dec5bd0c9d266e36f87312aa5250e6108755183d24ee0a18925a6fa40b439f490b82160ba2472ca3b0fe1228637382e889bf513426f480987ba104486c81e917491b36203890b160d19ee36f873125e516f634d90b1129913268e183c28807579497782b487a74d5ca6a429b8e7a1ae20aed485080a0f0206fc74b1299033e39e806a8177585c4a682ad01ce4fea035c29b01be01ac06780bb02ba0dac1d183e30b7a564a1b5c09729221d1ca4d429b80d602ec0ae96c90bb50576035930a81bf0f548a3806b819e02ec30f806b07d6519ca43861b0e9a1a7414d406b8c2e02ec03580cf0c3a187c86b8c27272226b2035c06b019e187486b861f0176037c0ae84a706d6185c0d1436b8c161b3487f825b004e03a20aec6170176187c19e836b028a1cd4aa980cf00d6037c30e90d71f0a43fc07480930c764dd206fc7352aa6037c20186ea81bf1cd4aa9833d14421bac86b865d0bf61cb430d861714b60ab2035c0bb0e6a554c34080cf0d5602ec19e836b0e6a554c36f86e722a2033c32a89bf07aa537403585dd135a4852067c0bb067a1cd40ae823d019e037c75683eb28ce521ca2f925d1372)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2c3a0bbc17f02ee174c356838d17d219a42e68791867a17ec3c88369094e219eacc8889269a0e14071816a8bf70cf4939911d02960514851959882ef05dc0bf85fb154a2e641cd8c89194610f433988671086101c65e86230bb12e663ac8669044617643aa8cab087a19cc4338843080e188c6614aa582fe40a22fdd011067a05dc0bf872f0cd20e34a8990290eda171c35a8aa507362e646658c4529a2201c66485fb0cba1b2cb3f4aa58eb21db43348223042a0cc41c6807b0eaa2a940fd8c4b12f60db49ed8e729897312c55282151f3e330ca4b8185010e3a4a814d02916d21d5c59350298eb21d545974b7b87360e545bd501182fe2fa68538b0996120e6c1ca8be896132c241c88b269f4b0e6c1ca8a8a9d3b0e545ef4177871a05fc11e92730cd205da3c8c791052f0a5cacb8e5e852f0e141c18297088105de5758759098105d60ba8e9d02ee3e9275cc6992c150a66397829907113ace0b4918c9cdf4b241f1869d1ee90a267c082891cdd3aae3aa83ba9d0b1a749644e739d3a0a2480849b9a0760a24759428385060a1c739496593723dd213cc27912c905fe1c68f4a82eb05d40bf8e8492cb40a44b28eaa84f30a0c13c82871d7141062d9923aa05b00ac1a392629f4f0d24aeb4f9b886a44040b54f85a89a30e22f7c2e505d208ac2f74909828e2422268c4d12dc53dd6ab894ac9e6f054c47543e187c24a5a348c2450d213cbe393872b242d3c063ab8be89dfb218497c4269848a09a277ac34525ad0d961a2955d2a4e0d9248ec91d1b2a53d46914ee5a2a627841f0913b01753b0e04d80ba9d5b0e845844e7980ae097a734c4d12515397e1c381232b312bae3348aea9caf1ba416d89ea9cab025c04982e49b33043428f434b85420d2a4dbc725280502c605889b6873b0e745834c998e7a01ac64c451d87420e6458742e7812a025c049937505cd135630689c108961354169851c92db0fac4b64d8d812e3e9a62dc0b70c224bec62d81ce9a9f466c0d14d4d8c3e02ea54dc6110dd24dc485c872507de43e405b92fb039e04946a68a9b08213536ad1874b0a310fbe1ee83ef2a4e48843a64c5b824a565254dc74d03de0c1c54d81a30bf2146a506c9dd168926064c0913693bb00bc87649dbaa62314a4ddd17113b645ba2b5c56b18b519ee2cc867b03451efe11587be916309642b2456b8556337a2afc56b13ba157ca2b429f8dd218244dd87490e4a1c8450640af8dd2180c26b88bd13ba4dc439080af0db60a7c4584d3991ba304c61088990ae220f41dd858e941b0a9496b913f261a314a19fc33f054a28340c496d119cb00b40ce49eb872e33944f592309a3f187c69a874d19df187492f49eb93d61cf467280cf13f9164621f859093d71cf40358ce50e7a33bc4f591470b9e185c30391df07d60d141cb8ef5078527ae672874f0ea61c544f54cef8ea633bc6728e670e9e2fc4121916b0fe2219433687132245345e2f190b099df455c672d6290aca32661cc96b292d705044b54c758cd23262607cd9129bd27962bc89e497f31804a514bd78c02518a34ac27f0d2919861a490a084c31984130476d8eda01aa5eac7271cbd270633189c0970749ac8544b818c36303a51dc54120811f2e0a387ca924b033499541b98e8e06e23c5c3e322351a562928e568acb0e5c2b2878b17f21a545c0860f25020b7449282032add24961cb856525921e2c1838bf90d2a1cf41968a3b00d624945a3936519dd2e063c583970aca2fe434a832d25920c1c39e8a3b00d624945a386f916fa40f42ed4b7d804e024c7e9874721f92d1e92693910c3e309a492c6050c4e29646774695a5921be418383330dd646845108209020a4a045a380bb292e1be434a892503a63cdc3a28582924b1cf40358137294a24947744b47a5921be434e8b468f170f8c2b2924d22da1044a39820317f20f943c54b4787c6188ca1294370e4a446a57dcafb039d2d0e05d82dd2aa52bee0e981252b4529669bb8fd28acb29648f4839714b24b24376924d07c6159430f861b0c2e2df45ea8b430e9e2c6453c8b4716e62d6ca8b8b5e94b34b242b28b8114b220245c182430e9e1d44638833b25d24ee457d4b839a9a29665c092c9249a0f8c2b2873d00d60e5c30f8b430e9e2e0c1218bd517ae25fc77e8a5897af187c92683e3265603a486b86b297ab1b8c37d8097002e39925c1c3e32592493430f8b430c2e1bb44ae8c09152a2f6c61086fb030a255432494ea970315941cb8b7d1d21202692692c92d4a494c97e8345245a477c66e829d110e2024b3682e90e864dca5becce5249a4b241f1861f0c36185c5a1874f15be31d46bd8d690ae62de609d90e49687494c97e932b105d29f630f932b01d1159639e806b1a2e4b242b28a7d294a47a4121874f0ea22f0c638833b2a1a4ba457dcd910df2363253ec3971a2e1594964873d00d64bf4916828f28463534937806b0e66055c376885f1bae1acc37c8ac48acb4b2437683e31a2e186c30b8a7d0aca2bec3e98b4295f7345c1f192c90dda186c30b8a7d1a72159639e806b072e4e4c2b24a7d8c2e4b2468f86f924d915964aa864914fa2de42b2824116022c1458390db15f52de642f93c5052a2f542618bd694fb2df453e8b811706436c5bc4d4d8e7a01aca524d399a2e090c3a787150fa6448c5c747d38fa6226446e4d17872e) (ReplayFast.packedGroup 6 0x6ae0a2812906c606ac4ce4363873624020d5c129028a009c1c68363120206ac1d08a4a86c704a40a28953072a24020a2c39f028a0d8c1c683670caa20149394367828a0d8c19e8735073e3b9c1c68b0d06ce015c1db8363073e051419e8367161a015c1c68735094e428c4668f62876f092473f80310d323e9a1cfc38d06c60e7c0a28b0d223a015c126882910090e7e1db814502524ea41cf43b7828a0d8c08c85cd0d6505160a28b0b06c61aa4035417f82fe0c6488c417f95ea0c7c5b6414582fe2c2c1b1833d02520e341cf8b2b2c6649cc88e81450bf6015c72f82490c2a09cc1db86ad049d2cae094836302fe0e7c585833d0e6a0e3435683671cbe2cac5fb86990bb21cb430b90c696572c2c1c68363067a397c138873517ee48e2586c363071a49ca585cb0b06c60e3414b436786c60cf41c68366852f0cf488e8297049a49ca585c363071a2c121cfc39f16de0e6c6684b05867a089488e814910ce49ca580c2a104c12bfe6c78d951af252bc8a28d92850f0a1c5bb4a6d94da2d221c9c39323152aee9209168955f3c8472c8493034f069c7f381a71e4e3dca552d3572b2e0f02414c7310e4e196441449e5955e2aec56d4829989e20a40184431890610c245cc7271e261f820bbcaa502ed078e0f1888a8c7b1cc433b88b889371cbca01439da63a1cb21c9d5c907260e721b1c49b0e7a0d8a24dd01115fe27944fe85cb0ba22c142ea86a90c7a3bec1948af708e62c2c24d8b00961740449c289e496032c041cd8b0a960b2c141ca8be896172c041ca8be095ef2bdc5864affa0220e345c646a58ba2172c30f861725920f8c3528f7493cb2c2c57f812913ca40441c68b2a9617404435a81290baa279257fc12916152bf636f955293cb27945b74aa587323ab2548c60309ae3b820bbc17716d529b61ca8c0a93bf15e44ef49e5872a30ba4efc733282e51ba31eca6d0c79273e95d8a90939319dc54849b984524b0a4b2cf63242d0ca61948afe928315e430086df0cae49ac4f2895f189d23f632e86cb13bd23be4b2840e851309d452d966285070a0c14448c1889a117c62748b988c216542278ce88f23315c28d436b8cd21aca094c36b025201aa1b5c12919320dac4898723872a258a366cae502863562335cd5502862b8a1c8c14316a90dae094836382fe27f2143c395187505de1ca8c2a825304a40498025002e0254334838d02ee3dbc88e8155050e182c31d81ce850f3dbc0128017004e49cc12d911d02aa0dac0d5cca32c5505de0948017005219a40bb81ab0baa1744234866b050e0ca421e96c7019a005c86080d913920cd45bd939713710a1e39181ab82ee19a409496c7019a005c86080d70126009404a839102b21b3410c83631f4a06ac1438e508d9b1b3409480cd01ae19a43c8935f0c0a1d1c109948326d239f23c8c129013219a41c8801700521b342e684690126033406d85690a2e1ad4681802502b205dcb6380d70f22491c5be8213072a23023c8c1290cd2005c36685cd019a1ad40bb96c721824da474282788d9b04a41c880d901ae009c1c685d90d5a09d41f18f748cd70e544a043918b8e04a49bb80db01ae18b20bbc129019a005c86080db012600a404a866911d20e4447781770b964e442ea85d11172055c47a848708d218ec3d24177825223f43aa890c825305dc30b812886530e6c74e4225867a1e4488e8297049249ca094c38d02ee17542e586690d6a08943668329067a447409481452b3209cc1dbc61f0eda0eda194c38d06523d2c77d432982ee0e342e582250d9a273c2ea86690d6a05fc194861f170a435c1dbc61d184d0ca65528669071a088c5c2843d27ae0ca4420883b0eae21943fb866b0ce61c6c12190ad12aa2f4481983b6954b15c42b78395182d273e0bb838d0ba23d2c53646cd871a19a42e885cb139e0cf436649cf871a17442ea85cb0cd2273c6448b7b163e0904536857104463e5c21e8be9274a5072536c3951895273e33482590ba2055c3918b7b1df60cc47d28241063a3e044e7813d1895273e1c787c48e470e345cc422582ee0e342ea86690d6a17442e5822502321c8c88e9273047a04a4b228ecf2876273c42088650ce64dac21e8b3a82530cf42e8872f253242f40949655070d1c8e19e86690ba2172c366c5fb1ed50d46aff8b18844b05dc1c685d10baa2a94112964506a22c7c31e8aff0ae24f5c4aa839116590d463978d0307c22d0c8a9422582ee0e342ea86690d6a17442e5817f1df629b458f863d15fe15c421e93d70d9a210441d88650fee1d5c3398afd165a0d445c2822516264c443914c899a063b92552c38d0ba217542e5866917323bec31e875704462bac5524b998baa19a435a8b2b8b96187c7374b1f96560e541cd8be696032c7c1c88b0096572c941c88b0694db3e94535839114d918f66448b0282ef0e3431e901102ee44749398249067a2caa31ec38d02ee40445cc8669049f49cc124824f223a0cf439785d90c7a343435a872f1a021a64aeb4ca3867a0464595c5cd0d5a0a5a586cb0d165532261c88b2098970e6c5f14bed8eaa2c225ccc5d320220e340bb872f067a03dc1a1857b223a05243348d010d692bde1cd8af6960b2e645824be987362f925ccc39116452bfe58e839115fd2c361c88b0c95ef0e545f64aa59f2e2c8a444c889198e2bda444c241048a)) (q (ReplayFast.packedGroup 6 0x3240358c3502ca2f2ca088ae31a7a02748b887f30f6206cc30b81851afd05962478c7b00d630d40648d3d15c601b452a813b22e21faca0891090df6185c30d8d9f1afe3f7c6b740c980d6123c63d8ae3076235fc0c28c350192365c03684751f420a3c0b243b187620324367848f09fa58d454892a1005600641a485870e4222f22c3c6e10a321d2c1c5825d25d513f630192dc8763123c63d8c35067603246cb86cf15c601b4aa5916b0fd61fdc0b2828f0d963e841d88183030a0f2c6bf860309ae58d49ae872b0b0e446a0b2c6cf0dc2123c63d806d0cd635fc27e87d102ca135c0c192a10e521b648b083cb2b020e2a335c48f18f601b48b587eb22121b3c3708ae3030a19ac36d84bd0bd119ae036848f18f645ac3f888650192365c322866c88eb090c5b840c98d9e2b8c2478c7b00da2954398865700d630d443888e51ade160c3358221019208f45758d7f1382061423a466b80da2954219845b089a355433587a9241e35fa472cae311ca10cc22d82351aa923965718221019208f46bf916b030a15cc3f58fa1221221fe14794e70bd521c63678ae316e201b42478c7b179630d4ac487eb221208fc7bd86570dc22954438828f246e059425e8d7f030a21fc2f58d550ada15cc306895f13f635bc95e8d0690e32dc4036848f18f608fc3988fa1030a22f46bf46cf96e2123c63d8d9f0d9e2f2c0358c3500da2cac6d046cf95c601ac61a8d9f0dd2123c63d806d16e204ec8b887f110ca3f546cb873121365042247ca551e96123c1a2922d07ae0f4c5a1838b03d61b3c311819c8d9f1b3c1a28a5507dd1b3e3508d9f1b424bf414783d700da2f2c95983a316e230d418e823f05861f643ea87ef10e251c438d939f0d8502f619d82952d1e0ec40c183cb22da2784106860b039a04dc0e7810501361b3c1c68315190a2f2c05e93851b2e0914472835a990b182cb5e86b2844b0e9408c8c850d5a174c1124c858b9a046227dc4fb0ac617442314c5d8d06118a09ac7270e5204d2625c5a12b29305e00d926497db1a844c64beb841203a2350d6791a061a845f4c7310d652a9655296688d431a843a496791a06553a5e8c14d0fc12e66aa48b98954b2e64b33954917151a8691696a50e8a1d1c97e82ab1a062f440e09553250206fc0dd8be90e8a0d145f58aa50d4248ba5f5c6ab0bc12fa6b3c8d030d652f46b52874513592e6e8d08fb697332dbcb338bc896531cf4a1f8396956b1d3c0344ab38eaa01a24e6c60b2b951a3e3ab8bde852f1d5c034c06d052e324c11182971a461cc45598ab50d1e01a411e806b180627345cc8c5d165245aa5ccd45f068a549c1f792d116ab59e435c4b3b88be0884a594ab3852e2acc0358c02956701b414b8d2315662ca63fa88a311b92ace14b806d1a46069455989eb047a04ec1ad4ab380da0a5c6918ab3127633d2559cab329f63462586d06122e12ace3348222955308547bb429784461aa45548c03052e3174a7e8ab321a64d344b64ab395522aca558c3dd2aba1b9c3a68aab29c2034c186841105ca2ab68d990ae955755748654aa9852e31746818c911556186c30b86a51a122aa42b993a31076442455685e6852f0a5c4e6900f15610a5e14b8aa98ba233d214bc2231552300c1d286a90b960a5a554c06d0676172c94686a599fa2d5464286a5074e2c32352ccfd16522d546428b3b19f61cc43a78cff0d4a2aa25c6c13b21552df614a95c122e12dee18c8b0a96ab1d5c67e4b43868a0f4c59e4b3b8cd22ca435a4b2b863a2c2a4abc24329621f643f7886328e21c6c4ab4b2999fa088c3548b0d8e9e33fa585c23f1e6105fe0bf8ccf16520c745cd4af797720c645af4af58c3a187c86b80e895e3005c8f14aeb84a6092c0184a5f8206488a52dc3110d3a598a463c4ef06d7124c3be880f102a10641fc84450d120daa133c21f04ee231c17782669467074c0e781252c81267626081ff15d639b45f5823f173526168d181fb28a2332a13cc2791465260602d805521f907c60f8844092a726341584933aa064732482c5bb0f2524064c695a691df0f744c089ca919b192484c9201109d21fe0a1818510fe3eec96248298dca3c8a2aec55d27bd2016399909a8173145c8fd81cd01711c8e52d822e8c2b1854190831d172918565d7831919550d465af8b2f06a22d4a1b1c53d0f250c7e1b18af116460c7c5ad436386c6510465c44718df224121dbc6a904450e8607391b0866b03640668334873f5b0c86541e383a6078c0e8439b9116038c8bc434180320d021cad2a309b90d9e9ff902086c70c84a2743299efe3aa40b78fac85eb3e547c6429b9c9a3382140c1132249075e1f188ee83573a0414d41459f263e3c2498f908253261452f406d80da01ac09486a9035504a619e814501b6036406b80cd004a0e349f195990b6e0e1a036c06d028a06ac49986a900da051449981ab2d86036c06c80d7019a024c0448029004a005c04b8027012a04a438393e321822bdc19a8efb06c6172c3578b09043215a419490d10aa2075c3778955072a5b2a0ebd08f20c641c4776900d21023d6c813806708e20bd414081d70576453a1b1c06d028a24cc77d80cd002e430406d80d701b200941c693e51ede05645f6863b02f501b60a281ab00da1aa4a67836307421c8a036c14501b603640d596c300d90d8e47483991225) (q (ReplayFast.packedGroup 6 0x4174826822b16720c3415790590d7a5bba096d04f1d76018427780410116020480b88150ee630dc13c8285024e3e1c02b812d01c2415c09785b9266104be0308e131f7212a40978fbd20ba216413684170b0210ac787844506c219a4506412f82c616d435240e19f0e020480b84190a4a11e40708dbf088a1cec2c585a50c8e055499892f5036e3ee44368ff103ba3ef4654412d9f0e01840168117024604947dc8ff103ba3ef482e885920ae106429284791b7e111439d864d1f3232a2093c081202e384c09b816f1f72049c82b84a9009616e44d7802d025e43542454127883236fc22285a50cd226bc88e8e768223149c07dcc8b20b902060408ebb013f12ec01e8086810301c4327404fa2fe4a42025c12d0b7226ba01ec2ad009e049c80b80fb01a2040479c803d035206b47f88f871d06012c478403d807a4154088905b02023ce4277810b209e02044f1878310723a8482e874b09d20c22027c03d20aa049c80b80810222416c0d2804f1fe20ab40858101209e3ce49ba804109de278c892878310723a8482e874b20a6104c1fd82f1131632043e085250956415a027c2ad034a00f482a80fb09d2049c80b81db0e520204088905b01d60344709810b0202413c79c804109de278c2eb877f0f021e0c3da87e710723a8482e874b20a60fec1788201064e152421a854721c500f607d8127202e076c040811120b603ac17c8ebb02160404027904f1e72022c48d84b320ae019c29284c506fa155c7c381cb007a175c04f87790f26217482982f30e9641722abc4b327b50df6093901705f23aec02781011e721314259810b01f602042c2837d0aad1616827901720a6104c8db44c581f603440d281a9035a3fc47c3929b0b423b6a0edc1db03b2414c1be8fb885f301c4156c12709d203ec39480d11c2610d4413412789d203ec39480d11c26042475d812720aa10d47dc816f0c763e1c2d084b10bb1049e17c8ff101a2034c06a8ba51e72044482d84ef0116042475d8061019a2f4c82784e901f61ca439580811c2610d47dc816f03ba18ec7c38fbd292e049c82e874b20a60bc426282b7057e0aec815904d045a2d1487082ad0b0a2402262c11120b613bc040808b00c23ef482e80fb01a21ca470984351f7200d40228f0b20ae5c1c82c42f981a2034c06a8ba51e72044482d84ef019a2f4c82781091d7613a42eb88810ef2202c31d949705f2178c26245d781f61ca439580d31c260adc15d866a898b131482c44e98db213a42da905689d3175c82a81011e720104088905b09de16946df881310421dec27446d98b6e16942eb90550222416c75d85b520ae36fc409877b0076106437980d501a2034c0668827174a2f4c79c827909de22aa335d1f52099175e2db85579f7244d407d8ebb02de3e1c09380590b420cf40ac44e982023ce408490170f3a3e1c07580d1014213a40d281a90bc6175c7f840fb8db2415c3e88f390aae1ea482a811120b613bc085904f010203ec82e8ea1106a1dec33540fb80ce044482d852509de21ac08490170216413c04580fb0ef219aa435c74b20a51ea689a85578fa23ce4088905b0db2415c04080d501a6033475d864f202e2f4c2ab887110d61ea482a486b847a033406a80d3202e2f4c827811120b600d4040841911561df43c18815101e20e46df83f9088a3a8439d8ca910d64be2455c0cd01aa034c5e9904f0c7600d4075888101420adc15d81a5209a085495c933290e3413c815849f22fe00fa3d4c4b10d06088a2abc0cd01aa034c36c90570fa2193c80b8bd31e72044482d84e709d613bc82c90550842155c3b98ec5093d155e3e88f390222416c2779055019a0354069864f202e2f4c8278081106e155c2a787a88aaf139c3e88f390222416c275905923a60204709855720ba35c4396464f83ee193a274c0eb01a21e740508e9f09d11f4608081030c9d1ea625880688f270f2c1fd80fb08262622327d0170c9e3aea36cc0d51c2616d425487928b6312a42d888aa8d9f178c9fd449f9d7609e424f902a8a8f018c7dc44e99f0e151c82c40818d9e124404085b504d9020682e811120b6149c367849101d60354068891b2d0616d482a9059090e126404884e9005a007475d808102160404a069017209e3ce47dc866b05e6018c0ec87b88d9f1244088905b1f9e415c24995ab20a919ae01f91672055151e0d281a91fe204942a34111821a3aec088901701a2209c0bc8f870b6e1102327c82702f216dc9a28f868abb281410680b70dd218242ae8c5b22e517be3978a928b0f17bc20645198dd22a6c85c93710412080c3908d350a3106360e8828f031913f6537813b1605123e3ab8d7488eb2e9c84343b19dd630ea0e6d5670e0d059630887312171053eafb87eb22121fdc962951525a901be307814f00dd02f605e91948193210ca4a40bd817a01ac61a40bd80da05942478c7b22e21fcc42180bd1aaa5314a0a8d7f0c4635ba05ed41102ca1acc39980c915fa03249228c351b3e02f44878bca817b03242478c7b00da45c488a80bc82cb504409b962b2d2235540b281cd0c2e35fa0e6c0c90c1e08340e681830b86440c6b74165826e58acb488d550192183c106848f18f630d419d806d14aa213c42a87ef10020d4c4dd823d0796103c5b8947104862f2c6cb96370c9d0326571806b186a04ec036848f18f6) (ReplayFast.packedGroup 6 0x2bd20eec1a9185a191c036818d18421d4461485c3183615cc38a81dc83b706a4616806d031a30843a88c290b86306c2b9871503b630cc32385cf03bb300c239873f1132225c44788470e2d076e4ae87511852170c370865d24c209c42e78470835306a49f841c795ea1ae20d6c561224906a63728804831b185ca524163907a213497b89e70775055632a86df2a420eccb3b86cb22424ccc25185bb15d903868dd80e0825f184405b818d115104b60138097002e026412f86e30db503ee3c79178818753cc77483a713ee3d2a05fc0bf246202fc5ce80bf249627f43e980bf8662081412c8aa513fa56fa057c611116a030c90c95dd0c4a189c05782092d4e03a2057c0c328b21844aee80af017e189451c86112bba0a04070c333191a49d2061c0e10186185c2bc857f0bb5038606186e907aa15e43088fd3201d030e06190fb015a038408985f90a2d03ce7d98eb102e6404a070c0c3018f082451c40c38c22576c80786110c4a189caed8c8d01d257ec5a540bf91522654374954d138a3ed4180862719f102be45a8259016e1ba4aa680af136e133c31383ef19ba1efc17240a385063e0c7c682851ce9027e2f184e481031494277849301c1019e0ab815500ae434a025c54101d100fe28b91fb0ecd00f601f905b096e020480b803d007e416c321804b225e084a025c081202e00fc82d864300ce3ce404f8ebb006a03b401e81a5009615a42b180e70a4214c4297853509ce184482b9059014210743bc880b098e1af49dd895302ca49fa033c03f20b6019c2878081202e03ec0e38e130e91019e079803f20b6158c025c03f096e416a01fc03f0146020480b803d02c61904109403f8146012c82b8525007e150c0409017007a384c096862f02c6084409780671d763f3c06180bf007a028c040901702c6084403380c3018e0fd4709803f025e012c82b82b70e92467416e904f04f2465c24f4163810207a480b41278b861a92033c12d0c5e028c02590570a4a00fc2a18081202e384c103812f1d763f3c07c8067017f44b405f93471f0e139c00c805502de154c82a8fb9106e106423b40679c2600fc051812f1d7603e41fa804b20ae1494033919d0e9240ac16b82dd024d04be4a390b90ecd04b601f807f0102405c01e80a3042607947dc803f1c263aec0b78f870b5242e489640a3807e020480b803d03863e1c0518ebb02de3ee40f280f3043216dc0eb4127a09e09e4898904c81e7020431d9016814701fc01f404b807e01fc01f85430102405c01e8e131d76028c0258f870b5244b437480f30a0a1d22079d12d00a2070c2d491fb0b3e22448ae924880973aec05190550102405c0b78fb90b72012c4d7802d0952384c7978499091652d411140a3807e020480b8e1301463e1c0b78fb90b72012c2508f2f21aa551a051ca1b0b5100fe040901703d2049c0409017007e18ec445403f9c26020480b803f20aa049c0518fb9226a3aec0b78f8724b2168402c80f30c8227843a4815524921a1416d84a681e7049c040901701463ee401e803f20aa44d475d816f1f0e496482981e100c63ce410981a5036e3fc408e80f3011600f448d90570a4a3afc8268301105e0c9482e905905fe1ee498d40a3824e00fc82a8081202e00f470981e50b6e4cc40b595a9025a028c2ee85df0c0e55c420481d10421028e0f2816b005a00647ba8c19014619dc2e88468825b00fc258905482575b1c5064127807a00fc82a84b50a86020480b8e13024e3ee409584911f9e107c02585b909163cbc86a412b81f6069479c803d007e415425a8ebb006a413c095902b04f247c48bf914c825704ac07d803f20aa04b482c80990842016c25886832526119c7668ed5278104b607d81a51e7200f401f9055096a3aec01a904f01e613ac291931b01c21df4386881520ba12c434182650d6a415c34491aa8257049c7dc80fb034a3ce401e803f20aa12d475d80350a86020480b8e132662048c02c81110b4a16e42d99273045e415c7e78c572d364162093c0fb034a00f401f9055096a3aec040901702de3e1c0db8ff103ba168479c81271d760184827808b04ca3c3482e902b04f254aa093c4b11d763ce42a190571f9e049c44a86b508421a243cb9058824f413c79c86830cfe40ac13c82e90be504460918c4a81f7020480b803d23ed03860798555014100fe01e803f092212640438eba807f3ce427784330a86020480b809f007e03ec92c80e081f7020480b81111d7601842779259024e0adc94887831072229c317839b01f607a48e040fb8656020480b82b725221de482981110406337409582ff01f504ae82980f30116020480b803d10ba07840ef8fb91fe214e409595a90c420e0c1a295cc824f020480b925920a6044475d806101e6022c01e8127034a278c3bc880b066646841758301060e2174826905d03c2077c35f8fb91fe2416409591d4824f020480b925920a6044475d806109de03cc045803d024e20d4419882106660bac180830710ba413482e81e103be1afc7dc8ff12c324162093c8a70c5e467a070d053012a025c04c949d1fe2413428b83af12dd00fe04f8ebb1e72413c01f880f013e3aec8278f39007e1dcc61b828504f2205403084ef008210cc0458543025a005c01280990a2e049c4d880e10952415a01fc4ef0efa208c41b8881007e3a8415b82bb2056)))) (q (q (ReplayFast.packedGroup 6 0x29e45ad871500da58ac39f8b0f113204ec3f6883d06b64ebc11e8b530aca4e249c284ed91122db2274c06d0ba2340cb158b530b962c6458784cfa86a2d6a264c23d2245131e59f8501163a23d480741d58e6a0cf41d281d5104a17ec0a590a30c32487a262c3e3263d12ce2598f01185112cea528c2b129e403a255d1e71d6102a637c8eb50151128637c857489170fac1a29477253a519a23cc4c3030a45c43f591090bd10f4632b86df003a1184789933904424ccc93c80e709b906be8a381af07830f743a686f91a220d141e894d70c462cf20d7c3c1228e0f941ee874d0e061be423c8add293a34441c6835d0916060c0f78cdd287207dc09d81af0f5a1fbc1ad823d1011122e916914688f3303c8a383dd0e9a1bb4a4e898d19da0fbc0c8862b0c4e26dc1e28d671af23b04147847795863f7a1e0d14707ba1d3437c8703293a0f943aa84771b3a1cc432a84a108f20ce41e083c32b6a122c676849e89431d541ae823d094251b411f8b7689431d548a383dd0e9a1be423b8d9d10121d5460788b5131a52044878ec11b0a3ba4355859a88f31d5423b8d9d0e62451c1ee874d0df2303c3768d11071a0d741a987f10fe621dc4218479051e122ca2584a128065204760909f1b0912868a383dd0e9a1be460786ed0d861c643aa806b09423b0484f8d850c4618046ba8ee907624bda250c7550c1a3ba41d8858e893f221cb5d448b931a508c8834479a5fa451a23bc755228e0f743a686f9181e1c0c376949d1a220e341f2835d0c9211dc5e7847909160d4c99787f10fe621dc3d895450d860a3c1e2818303de48746768cdd261a2b9ca1c8ec103ee13b40d8448b84862dda23cd14707ba1d3437c8c0f0dda5274688838d06ba01ac19c83c107de0a3c40486c3047a0bec7e64477a28e0f743a686f9181e19243768d11071a0d7415b824508ee0ce41e0881d07a2188c917447786a61fc443b86c3051e4bf2238c74f00bd11169f780872b563662215d0df22d5107618e8413847e437ca384357848619cc9cd8356801b17144fd83ab00190ece1d9907f188a25e480744098e823e4a1ead6cf0f6d0c861218321051a267c3e34369874a0cf439a8787265a0da21d9cc710e9e31ca1c1d07f18890df61218efc86c34e9c56740ed81da4c5c89e431b8ea654b218bc14115d10c3603580be836b578c404416186c2174c1be87551b0a174c2e783b328da1d541ae9147036a174c5bb823f00d60a1c53285c51aea4b24a4389df0dda31fc8b587f10fd621943ed8877108e0e0c6d195c32b8e0a5418687130e324d4c329865106360c5c362813f0b5a14a40b0438396ee59e49b180bd26da3672186cb7d2716192c1c18d9c836b174c2e7946d06ba1d545bb823f00d60a1c30091470e662b9c17d81fb06b61fc43f992c9135a21dc3d8885b0dda31fc0da8633013602742a18d3f27be0c343728da3271636721d9c6010ba61d542e7806b06ba1ccc85c944b2ae636746d18b77050e090c1d988eb026e4b7a1d9cda308662fe496d932f05f60cec0cb8c7e86fb174c2e7836106fa35e21c1c6ab01790df62bc85cf0ba6451c2e2873300da4b241f18b6b07061fc41be8c73170a0d14917972116850e0e2e785d316d618041ae873310ca0eccab9944b07050ece2e985cf228e2dac43283b315ba1f6c0368d9506ba1ccca3689ad047e0c746398b0b002a303c1868ec0876701b46ca835d228e4a04a438c73076651b411f8b2b181e59e436f89d71b1d0ece48786e30707362c7ea8d9286c3173c2e285d30bc6451c1b08d670ae601b49268fd907c62dac86181ef245a31cc1be87eb2212179c0c28add0c1e4a040e7841105ba46821bec35d067645ac8b89471048604eca368d8b121e2b721b0c7551aea15cc1ae806b228e178c036924d1fb20f8c86181ef245a31fc1be841106c2183c94082dd039d0df6527914686c32b9c17d90e486bb01aca53434d82762b72186c5cf0b8a174c228855f28410c064fd839685f301ac35083ab12d90bc60eb902d2b010bae1ae836f23210b6e395857d10cd0aee02b9664855b024c4e987a511c10a0e1a284c885030f041e2834d2ce5099632c868684bf4d5c9fc4213a2564614731414f830a053a108c3db0821080639283c683bf0eac1c141dd83661ec43ee41db841e081c1f2861d01d106a69d8941482c73c0c9a54155a7de28ca054c7310df20f940aa405f8152058c4aa86df0e62017caa994a480bf147402f418d9f960e5a02fc18d00be34e20b1d4a50d7a0634054873126f24bc402f8c13031a30842b881dd0bc902a6616806d0152306c02f8c132c0a226441e91dd1812529492592f70c12185c61083bb041a058a054c7510c3630a202fd4a500be185c610405fa49602a40d485c3183615cc303873303b630b402f81dd909e226c28e88dc80bf178c02f92f10bc9076e4f5823d00da237444f889912aa2184b3c92f9186506a6054895d249606a4036861f249a0f8caf3856519da09620d4c5c3183602a4604899b12aa147446e8899109a3f7a054c1a901521b8494041a9835230b405489550e66500c5c4899917b60a5492592c911121bb442f40a9835230b43068733015225543a98bf1217226b49648b8917b61bb414a888910bd02a60548f8503b502a63a88c2912ba11742e781dd1866077c0548af483bf1b844ae821b0ac2) (ReplayFast.packedGroup 6 0x107e2e38667083e4e241a483450e5204b4373890f08061a1c52f84d50816542422444d58e521b9c20f834908061a1c9c4890f14be04b43998587021e42ba20fc0d70b860ea4373890f238239521d4c5c70ccd0b4e3a3825d291904b609686e30e66167c3a4426f8dae3ebc36d412d825a09bc2e387291e26199a0d4c6e3250104b637192810259066e1a48345059d04b6137834706921b8c096948d0062066c20f85c70e52315c36a85c518721bf42e18345019601b44f581a905a60854288878907510b4e09685c50dfa171c16943a98dc613541d4806d1ce21d0480a86b089ab393428643a9a7de242c04142d3acf21ada0cdc26f068e0d24371812d291a00c42e28c390dfa15dc39988eb2cea171c1a28e6506920d1ca4680310e5216d489c8a410e9a5a1435b412d84de1ca4065812d0b8a066a096d6c30259066e1378729068e0d240cd82d3068a032c01884d50352171c1d486b90b7a1be477143a9868e0972169c6e30aee183cb3a81d118ae0b4c36d419b83de09bc1a483450dc64a040cd426f8b8e17141d4826f13e9160e2598a8f03f62a2a288cd0b180a317c68a8b8d156d122e245874c88a7188cad144499de20b920e6c1cd04521abc28841cd8452036c06c80d7019a4b2435581cc8453175c1f192c9089208a411086ab2196188c60892fd2176116437686af00da17142c188b5072e114c05e835d1e5651b460787550c96570c040458384420f8c53142298bba19e4114801b04a617142eb92c90c461abc11e873100da1aacac084cf0e5a0ce41a2858306ba0d4c3f591090be616b45d8882b177517ce6ad882b1b0916b63aa8f2b1dd235e45b58b2b24ee303c25e86df24f1160e19c80cb00da237444c87ed06a6529223fd4b7070908a622486af045200bc23f91390c561aac8a380cb2592378412b8459a49a1cc466e86e705ca10440818aac84531cc42c18c4f00621cb4114866e86970d2c4c644498892175a229caff1a6d112622c8449189e177431184530e621aac33b867f0b5a1cb22eec3e30baf1abc8a345ada5924934b2f84cf0622423438345a9a80a1c0481e459b91922a0c12084fc8b23080c2084585a30210522c0cddf0e91012e0f4804a8aff231c9484575845247ba256c4ad00451586069918e8abf1d545ae43cf8c125af21abc3cf0e3a0d5a290c6112431142e73b87848997142c2b144a7863a00521e7c43f29ee16421d2c8dd11321fb41ad874f09d90db6a3383eb28be07bc51a874c86d30d140ae8500849b45c41d940119f0a0042065c06b074a49cc065806b0baa541403685cb0ba2093411183690c3a22b431c8b3486870c1c265427d83d2457a127c4c700d20c74a724225a66a5ae44064067824a4a540db806683ab075413e942a83ab1fa401e40cb80d60e942b0806b074a0cf40368735044a148435682232a0a032c1b485d90c5216c459a87cd06ce45647b68a812a22093c0ea855f1eb9032e0358521067a0e9439a85c72a263dbc1b6806b067a0e9429090950e9a0fcc7b795130686171c3569505044601b439a92a7094e25ec91a959901960f3c59a4343867a1cd488e8bf706851586939824d80d60e94354833d0e6a093433c91b912c90db61b68bf71cbe09c491c4521a75214822afc985063a24bca2d8a7e8aaf3ea4752816f1ef115563aa84b28aa74dac4aa406fad9201ba2a4c027002e095a237c1430193090c1ad846f01921fca2a3c755018514be12195fc89fb13f409e814114d514a64648439087a2ae409d8c068a471d3c0404521874a2c1228ec51d16ed0206040852123d22dda290c08116d21d64597890d201d147604091e8871f0e3c5bd44318cbe10c214fccd3053d135637484d48a1f399c78341a98af206a2280c6a1256513b602f8c3a89d3185c5a344d9abba2272267c72b0cdd0f4e1068a3a87931c8453d43718d4228821a8c37107a506a601684d882bf016ca35412f81a22492040c617010213b45a9408181022c3c0a58a7916be01b40978b2f0286096c58c834507d6186c3a68b5b03f23c249be81a90306057c1e4425b828615c48724081829629e4097806b0eda17441a84041808202020a5c12f165e14040978b2f09d2133c097890d0e5e172c2e88b530a3a55d428780d301a2035430b911d24e61db40a587230d02309c12d451d96b62c3c77d9435170a2c62287c90d0a1e1d340fa8cee8a1f55d426780870ba2172c263863b025e2cbc8ec826d0c72007c33f83688a03175427444cf899e2c3c1d2806a899f133c5a9838d0a022ddc397860b0a1e172c5ad94351632288c3a4450f96e6172c5ad9415286a4a344208b190e362e8a280c12f269d13b62e884ec899f04bc59784cf074a13a2276c12f165e13a63a98b76899f04bc2e883aa825f13a42808b770a1e2c3c28e84cf16a61c5439f88990ff20a9c58c9603224604dc11e85651d0204bc27642a787ae4bf43508cd522da52141538a208a1f01ac280c5d10baa2d4c08c8b0f00da133a274c50109d22c3c2ea811889d31404274834f0ba2055a267c50f099e2dda287c50f127629e2287c7150e7e226441e884d0c16083430b89e716bd133e6818b190b96133a1e4c38b0d3a4d5c1e4450582765152280cb770ea21d4c5b48b2f0c362ddc38a8501026e01ac587806d0e7e580c44c8b190fda21cc350835516e61c6c8a1450196ee)) (q (ReplayFast.packedGroup 6 0x2dc39780910116023c1208f3f1e4a0efc1de82a5053a06441c6947d1dce432a1c6c241016e3c940df80910116023c79f82a10e5e022422182d78d8e1d22164cf5504ea3cea120c4270a72138426e959b0cc6502205bc72f0196109412080cb046202dc397808d0122023c162860f250255cc16b94ab1ff90b160468091058a285c1c180c309664b148868830858b0b24162833f8eb2264a162c08d01220b1496242c98eb2263a162c2c50eb224c2162c855100220c414fc75912cd0906a33823183821cbc14f87488403185ca55413d8196090206ec13d01ba175408c85d1040224fc0368231119604ec26a84f28463175408c82408403175408c85cb0e5e0804118846d2aa622fa118c5cb0baa0464100806d0282135411882418d8e55d2118cd031185080610087ad0fde20fc11881430b1e1c74036835484634ebc4a24201811a022c26540dd81ba237c1008a5d14ca08c44958241140e0f4c046808b011e4b843d787db10ee3adc1634241827a0b145248731053e4bca118c2c514921cc414f813d011a02449548a2b0482214c11885eb140e15cc2e18a1484830a7c1008a5d0ffe21e412092e313061bb475a42c5853e080452e813d258e21e41189285140d0a7e06586c684030f4c1a786c7040224ac14f80dd11be04f4046809101161d2495486071456212c503429f8116023c39a87430e661cc44b08a07149208c43ee891e8403037446f813d0116023c66986e3140e08c43ff824113060a7c15282c525521cd41008dc512c20664b6d81431bb50b164f688df011a02440458a2b258a21543d992e112c20cfc25286450cae08f4524843f09ed090606e813d011a022c04783ad10620ed44b083cb0e6a4aa41d192732c564944206915d059a3c72118c0dd11be04f4046809101161ec442992e1258a258451587352551037609e8089011a024411880dd019625841208a5d19a655545038721058a260c41887ff10a64b1430b8a2a858b44fc37182a513b50906065896104620b1452492c710f620044188240858b0374a23813c81bb08c449580dd14ba24441e9808b011e08fc16287d505910b1604687f72d1e09061ee898281bb2444495813d13362924045808f04820ee48a9838d14ca0c744ab82c512c21f6492280dd10c6281c60f89ec877304f44cd8a49011e022c4958241062a0b143ea87f722121f644318231060a0f2c09e860b041a02340488333020a19b40e787190e360ee42f68983032e28aa118c23107a7032c4b04231827a023404886170c3628ac50a85730462260c7ed8830846304f430d89e122da0224a2f8345245e1a8411883ef02b904f622483d3027a28ac06589610d8e134c503845703f6137a22bc3d3089204f451580cb12c2134c50386c7011a022c22b8a150ae64f8426fd28111bd115e065806d08920f4c09e8a2b0d8e2584399928100b2237c5c689ad130504f60658457027a3a1c3638091011a17a4397808d0122022c427885110aa212441687b31002141441884df1206144428c850d0b8e232c4b889b3152627542a584f48a3315cc88f8d0312d114462e984f39a0625c226fc4f30d5a26cc26f85c70d4913ce39780910116124426f850d0b8e232c4b88a9313aa152c27984390d5227e2286c9f12502233a26fc5a50bb2340c94088c2827b1b1c4d084d3027a22fc26f85211271137e048808d1f8610dc9e689350d5e2542269c091011a531c9624457929201b42698a090b8e27cc0a0845709ab28c441844d380da252404684d313e6340c4bb88310ffe1ec428288d30d8e4a02269d43508af340c4bb43d3811a022c065844908ae25841e9898310621ffc3d884d311be4b84363941b140d134e065896107a6260c41887fd10ee20b43ed808b011e18142698a49123e4b1c4958a5d0a3227b49678a6489a7032c398842487a7032c1ee875b0c46285426988df032e412c31383c50e9a20bc1e986d12c01134e4b0808d01161b1ca0d8a07028646b497044cb827a06ca246d1af0a09115e044900e889302248078a3c884f1cbc06584258d8e50da20fc9930c2e265a201c7270afa15e42bd812d031202c401843d98ea2032c03687d309650ca66f28ddd0e1a379a03ac3d9260101ce03a8073098d093612684b285d7479419442a3802e0a8a156ccdf19ca0f12096c02f02590a8e01396c305a504b637186650259054e04b826e825b0a8c13740598b8a016205ad53b2a7d016622480590b3a5af202cc0b500b21b9c2e38f9c80b3016421240b58b9e073202cc5c7283e0ea437392810752016439486e70d0e171435c8f13010a02d42e1841f06920d1419e812d09be054c0d082eb06560cb4964903d0d364d9415642eb85d610520cdc35309d902d602c8349068e0d1419e812d016a066a0d3c33d067201b4a528d9127723a4205ac60d0dd2577405a8e7b0062054c213954c8337016420f8349068e0d1419e8729025a183437495dd016a39ec01881532272481c269819a80b30d241a38059034e024c0188403088e11262e386ba834f170c399859d00b217142e3841f0b42074c1a38349068a04b4a2281a70e920d1c19e938e834f43f437484cb13d6069a02cc41f06920d1c1a2812d0b8602d402c805b08ae01544c087470b8e132c0e989eb288a069e48e81a724f902d62bb86e9016a123402b90fc883f170c20f85c7283d) (q (ReplayFast.packedGroup 6 0x20bc09789c6816b185c6c540b3833e067400c82ac81230f7447782a52ada02ac1e281ef1a69023e8b58a112705023611f94b08117302c54b809d1715001e289937503a60494625400180021d4c003401f854222e2005d4b50caa1cc4073870504e61a9c3558904800f022c00f80010e7a2914065895b000e090c28e4007803e002c0458a450196256c036808d011e001c7d08a570d4225f2045c731003e022c51280cb12b600043a886c7146e4a14aa98a01016a236a045c0010c2e007c3a88a3681134bf4916847d074658ac47d82251b520b542e088f68093055c3999660803f1d3c000400b80021d3c4d24007a6d6270c963400181ba002c00080070276032c498400780160374000808d011626940ee80dd001623b400389170116023c18e82c68017002c0038757124d002e3ab800b0196256c11f808080170004046808b011e002c16087dd0f6204f2005c3190101000606e8001016e2312003c00101ba001c04480070016037408080dd000e007c02c808d011601244cb89910ae607ec9f04049800e007c02c808d0122022c3ac80b31415007e00380cb0016000406e808d0122022c0248949126222fc259801f0ae207f47574049800e032c005800101ba02340488049042a055c0c889f30186263c96681fd02761eac7b391092ab1064605a8101867e285a05ac08d0122022c4254049800e0004024408981122312003c0cb0d8e02d4003872f25e502d6003808d012204043d591090fee02d496285eb0ae6172c4f840b5800e032c005872f00022524418897707da519ca2f955d1702221c52d80b48203032c0058001011a022c0c8810111a6252497089f28323000406e808d0116231449892e1131d0406000808d0116040409ec1f90361040606588bf09a6232a05bc75711b502ce2b981f91d5d002e00580dd0196185c7c489308017002c003872f0002185c05983b328ce517c1f583452aba06642fb849f053a02d4311911b0d46432a059c00b01ba0a7c1a786c7000e1cbc3a485f128cd012646b800101ba1d64462400b8002002c024861701131d6446b40498092032c30b84b3011201b426a40898c2e032c09d84b280931d64005401f819624fa005c5e300020374046841f118a032c246893080030004003c0dd13561d5c532400181ba04f400380b7131a08e400083bd00161b443a6400b8472001c00083bd01961b1c16280b70e5e0244045800b1ea2007c8b18f32803f024404583fb06623d12005c23100030644003834500da023404883c300023dc4792900706ee01fc7d1816f1d3100060c88007068a109c397800103a2072c30893ff07290006080872f000e0d1495181bd084e02dc4c682390da650242c482ab011200c41e183e901961b1c03682c5009202cc02a80a500a642c437b8221043224a43a085a5001600040468e951fd6401400f90090b9a1bcc5fe89188203032c3638191000e08e41548345084e02dc4c6872f01120064016856b07d2064c044808d0122528430881bf072a03a47b88f250202040c74c81791fc906fe0c9801901aa4ffc9fb81ca837b001c2e38ec6832302dc003898d04720aac1a2872f011206445e8814d1211064605b8007131a08e415580cb00da0904ae282a90e5e1b1c0c88f25037e48620c8c137011a02440de94ed230601fc8018e991fda476c14286570321090605b8007131a08e4155834500da109c3978089011a022c95186d32812476c5e880310b1201443a08f1f077a11fa11cd45f000d07060a080c28323022c04788e311ce543c47f40078382064405b808d011e08e4618800704823f740818fab06490906047808d1ff2023404783311fea0fec48b89a5063a23b2003c1c1016e064411c8c310a7202240fa8241000e188ca5580ad24bd001e046808f038202dc0c88239186209040038fff0e9640040fa85390e5e02243168605059258c4056850701d246cc1828fdd1fea1c343188a3685932f54397808d011e1cb4036836f1fed09060c880b7038208e43a5808f011a4004065824105921b1c36b42c9811a023c32e8665120658f47fd868d2b2e3fba120c2390a72032c39786230d8e200c7e342398a721cbc046808b0d96454436986d10e9a07d4b2b8ba723a617d4056862d1e363ca42dd89148383064429c872f0bf207bc9898d4f10060e520c8c0cb016e1cbc0c881c1048202dc065808d0122023c7fe9151061608e4363928a84730244046808f1ffa02dc12090f7047245440c8872f214a46cc4948fe520060b142008741200d0b164d28755132d090605b81910e5e0234048808f0e9a09047fe900b0d964544a9290a50e1e3fcc11591b312523fb47f2900304ee0fec4764241816e08c40c841c183820b5a0c8c72f0122022c0478f3f1e4a45440c8874d124242943878f348323022c048808f1e7e3c9439784af2cad02de0c88427016e0234045808f048207bc0fa8f251e3a29043a64241884e064405b872f011a022c047849b048258bc01692a3059e01b478e8f1f14822d02120c72f1e4a068c989892100561cb4120862d00b2032c1624241811602440478f3f01ce150429e88a50592240a0c8c5ef084e0644aae94aa8377030c0a084b2832302dc04582410006109c048808f1e7e3c941de81911e4a1cbc048808b019651f4363874903763ccc048808b02da16dc78a4241884e) (ReplayFast.packedGroup 6 0x1a243aa80c30c2e175464185cb193e469c23982a50e7647245ca833b06ca3102011c0cb17c6310419d8c8300f601b4011828d172a1074655428d9906032c5f1849b130e32546558ca50a9a0e52011c61719423104641807b019601b45f18a9d02ae1f147cf95f1030a07dc73593ef2b565c0c2e58023155d02366558365172a18540658be3047e01b403d828d0f8e1f5c046828f28bd0e5645b839488e33bcc9de445787e64c3a1efc57b24110e36065946e856b529489193b480170d1415a800b25a2517a138c4570a01092e1258b0081bb03741ef922f01bb11c43728655071a01b421f88990fda11d48b5823d0d0e10cc138816501ba20f423e874f176a2eba23ec73d047e1d3c28e447584e211c437287312aa64ed2238c38d087e22643f6806d08e20e5c11e916b231111c61c6806d087e22643f68397047a45ac06e86ab107a1d3c6338c69299a01a2138c0dd071a0d3c21f88990fda01b42388397047a09c2238c38d01ba11b423884750e9e2d4c11f83cf175d11d639e847101ba3ba2238c6e50caa11b411e868708be10cc3558b29071a10fc44c883d00da24ec32a87310b1a43c42b688d119d111b606e838d069e01b421f88990fda09c68b5835b0e9e3bda06ec38d0caa0c0406e843f11321fb411e806d06b645ac3a7813b1531037630780dd0caa0c04125838d00da10fc44c87ed047a45ac9ac88b90caa1cc403692e508da1cb206ec27108e23df406e42718d56195418086df1eca433ca9e40dd8d560e341a7860f00da10fc44c87ed0caa0c0411e847108b644ac4ef92bd08da52cc018937b04e2183c22d86e513be44ac8d280ad0caa1cc4123893321e60374a1385352aa615a2238c38d087e22643f68655060208f4238860f00da49ac5a8846c88e310fc44c87ed071a1954180806d047a0d3c9bd860f257a14aa236c72b06724edc2d14457868a1a841eb844288930134ad58686856b1be436f8655068a0ad4a5a4443a9ae2cf21c6c0cb08e1094e1298f17072d02269168089071910fe03688dc88571b94ade4429a20e0f74311898d07da18ac0ce936f01650d1e39889be842f0d1c10b86b8868f1b9ca46900e842f1b9ca468729042e1c9439596790d520f8c1a2834725ca54fc22c861f0bc110062008e96800300048df4427800214b2212c0010f19107e0008fbc880300043af43fb800221721f4d0890d06411a1efc69d2a750f4e2d8848687732fd4ab0435987661d4479543578c3a11d2190c43f048601b41ab42e78fee44240c2887f25a90af60a190b706b10ab6b6382e6855308fc25342a58e761a4214fc741166909063ab81f884630904118813d055207e2032c06519c10906354874103f208c40658b1f0e5e0b042e883f1051200f40808491260a032c58f829f0482124403d82ad08e60a92156ced3009a5b3c822827720e908c62e582ad020212441dc41f9944e403c5af80cb1842330c0fc8bb9047e08c46ae896b1a921d642e88d768463172c15e41f981963084080813d1af62d7c03d806d064201646a4814104621d643cd8d770302511c0fc8ad28643040409e8d7b16be01ec065806d184235741908c6d077f1aa41b24321867650d46a4890f15a607e409d876b06a904f609e80cb184201b408083211a924f641218080827b1d5c09e439180da3d5a09ec13d144e403c661413d827a2c9447c900e827b0c84065813d1296403c5f3413d8cd2040409e824300da4f62190c39106421744065855486430c841c885d10abd0ef634e922e864317442e38101072201b403d866909220c841dcc3a707c64b2435a83098d3a0c22190c32104e50ed6b3c86b4872304040658c21144e17442e38d7700da2d7c121807b076a0ee41c88c6d20ce10ac569900f14522bdc66143918d420e421dcc0cb184236049b588690fea45ac1b68c6c872b01ec1ca43b580f61244697853708720e5624e852f10350af63ac8d7682030af40808d8500d217541648d7707231d646614101836201a41c880cb184201b405b86a1068a36040808b5f039a35ec121889e87230e540658c2100da0e4463687150c36357439c8b5f22462b4c11f855d17710e563a88d76872331b438a80cb184213242b241b18ea6330a006c00d1d0106360c681b1072e19648668b16857b1d3c15e438d9cee0672185c3df13d50af615e832505ae0c2c637436f868a0fba185c0b713690b5e15e82d71a160dbc19d85c902c2352c036830a86df0af44da409187ba02444e5433faaa626d2192c2bd06331d5c662430ba51a357a178c0b717da26b216bc2bd01961d3c61142bd8eae0af42ea8755197a0b262e682c587c60e9c35682c0857b1d5c15e42c1a05a46e418442bd8446321c53485cb055b1aa4155c3e325920e9c17842a98eae32fa152c757195d0a7e3ab8b2484e71d5465e42418eae330207bc0f70fc108e61cb8b3b25a60c02118c1412045089679e8795057a40e20ffd4ef02ad07f64aa82431b3507766c18ae518fa57e46b941d19c9e1aca0dfc391162106f6a18835a836320a41cb419987ca1894074419183fe030a09ecd43027a3194036833b04861d842a393b91a8e1d3c6a5872f033233ac21c8190827b04f43a78d4a83331ab49748d44827b340c09e41919802349209ec75719410406ada8d1c81bb14c42d88428816f187c96483e3249a4bf435083452a4e))))) (q (q (q (ReplayFast.packedGroup 6 0x6f606589550362092c3668491045206f45ba80cb00da255433481fd06b61fcc42191130c4604020dec0cb036201b44aa86cd1ae63f040de424b85923d4a114cd57018506c60d88225801e556a109c8d90d65074637086ff1cd106c6065843f113206c40079537107a444c0a0924a8363185c3a7800f0361070621f88990fda01b41cb823d22d6399a0d5c0cb2495066ea1c804b87ba52740cd8617041a083c3a683ed0095066e0b180110336188c0d5800f035e0c4a0d5c19b00220f74a4e836f0851066e1ee92c914262cf434e835082c71d040b18011249a4b247a580d90e0d063619b84c682c73a141d383e3071255c48c64011acf2004208dc34d0965040e0b085da81533cf411282b91e85004605480110d6502a600883b527520b12044c157010213f403682f480234b24008808903d2559c10486df0e621d2415585c70c46184a044c6b90112082406880110152557435796c3039a3f644a085da81531abc03680890206082406880112d86003c06581cd04e23f644a08163247a022c1b094351e550226b6192c90e02012a008d6c3041e347a007c0110152003c04483e3259203740e090ca8023186c008400f801e022400886372d7902a6007808900225b0c37d4011801e02241f18011068a549c1258aaa80230044036830a80230f8c044800f0e6202bc39e94fb002203747ec8ef3257e035c85d841105124d54166866113822baa008c0890e7a07345aa83e30c5602240e6800f0dce1cc40088459291a1a0c08d4011aa7e3b7c267400f811202bc0658213116a02a40c6861b00da066c00782bb0021066e39e8a52831b0224109819b03a2022432a80cb015e084c45a80a90336004439e8473031a1ae2008c6e513b20c0430681ab08b600420cdc0a90112084c45a80cb257a066c905800e8337032c895823d0152022410986e50e6202bc391825708be014c8d2860905a602a40448213116a02bc23690bb1fb102a604482130e7a032c054806d087e4b2444c870126aa1fb411e92bd269a08a40cd878a84530224054873d2d86186c11486b88427022415a8397047a1cf4065806d249a0f8c964861b01ba084c15094e122da0b3a150c2d3056a186c05780890e620e5c10987230f32032c150421381120ad430d80dd07c649341698397015e032c18890cb07a2084a188c6070c364b241f180cb01b20c4489592bd22361caca078c4e856b02241cb82d3047a01b415a430b81120e5c11e82b485a7022439882f0859f2cdc1d242a1a2564ce20d3c1cf27ce074a070c3e723421642044c089015e032c036924d07c64b240d39391041a45b405b861f0382337407088b0834f022406582a1034e0b3c013801705a63f4a167c089059e080c96482090e7a487435942cf834e0a8404492c907c6493403680af0196466420881c119da18ac0f792070aca39dc98c82d908e1069e21f88990fda022403680cb034d038630891a101c22e84056917d059d0a8621f88990fda01b404480cb0542069e5f681a68543183c39983e300da02bc02c8a291fb23bcc2b281ef233a073a044cd130111069e3a884c1096645ac1d94089970e0f8c044861f034e1d443a78e9107b22f0a0d3c0890c56187c065806d11ba226441e81a713d64e241cc41a7811201b43a6823d11ba22643f6873d019647b422b819b86721d3c0cd40898e9a1c0c06580890542487466e812f0822040c185823d1cee47b40d3951e85433da4b638e5729190226065874d015e5544036836d243a0224a4b85cf11ba22643a7805f05420eec4448fe2811301b404495510c3617143a780cb00be10fc44c83bb0fda45c49da436d819a4da48fb8410816710349b487a6811302241ee80af0d42441c1b680b3033a00ac60882ae86db0224350910707ba2e6a044c36d0c520f74a4e862b19ba104405783ed207a040c044830a86db02bc5c3819906d90c4e1f6931485432b7c02f893b1aa107061838312833318741f283dd293a29f20cac61f19b9031e1e091df01122022057c6230c2e1cf406380af2712176a057c0c7015e188c15081c10c2e1cf406589eb1cee2774a2285db0e661804ab98bd6818f02bc15080cb038201b445886230c2e1cf421f88990fda031c1de9420818f185c23940af8196110c313862503821cf40578cdd147208240ca40af815e031c06581c10886189c39e819583321aca057c0cb0886338c065844300da070445880af0c0a038408290fb03a6065462542ad855a33721dec1370779110e3028a5885430f74a4e86230f4e1d3435092fd068a48bc22182a123d50e661cc924288e7032c64c88dd1132490c41e83998e7a3bbc77493f529490ad606587150569070630b8473019607042398475047a185c0658751294a030c1cc835b26fa24f20e0c751038252920e8c73d01ba074223ac7312aca0e5a239d36729f60e5a1dec75104990e5639d867c870750d40614365896645ac1c142a58ae60b9a129c253196a1d5c6b642538556094c05e428d93920c02129c74f1ad9092e1258655068a494c39880dd04a63432011d6a3011a329c3568cab1642008c0468ca707d61d341de8cab0b96151a011c0230a8d02361468ca50d1232ac3a78755195a030c35782a51642023464142a596421abc011428dad46032c5f1806d051a1bb43a683eb18820ceca218b20851b032c5f18cab0c8e) (ReplayFast.packedGroup 6 0xa140104041804e36c46ff827b1c2100ee15c86890e621cbc35d84910076000401387350a3a01046ff874f15490106344870d02d236ac6fe8e0d0d2a1a6c703403b800203bc0138dbb1c3638ac7058c2504fe0fdcb5040018e621cbc35980f901de1cc439787350d3e000412c803b1b7636ac34e8dbd0e1a13b40408889047e2f1a01dc045008200ea022c7310e5e25d2020c4b100d100ee39787310e6a1a7c000825901f21a24077869d0d7600ec24881671c8500ee02386890e621cbc35d8491007639147208e0d07f2473c038403b8e1a02041428e0700763812000c0f90d1203bc398872f00021a7435d8dbd096236ec6db8db500770fe440b88570de9000607c80ef0e621cbc39a80610002390c34e86bb1c8a1244386808100da0a147188e0701f615d41ba83791c76373471b8df509de078420f40018d3a0adc07c868901de1cc439787350d76124409381670002390401d83f9102620643bd8777252201c46e885751c19000601380ef184a03e434487450e621cbc3a187350e1a13b4040806d050a00047008e2f0aea02346e480410b01000615b870d0e621cd41ba8379000237ac6f98575011a37046e9804182760102000c2f30e621cd40008e031c6a15d40228dca80031c34179852500c20784212841f084e00043b2885709ce105c71e853923521bc20b3c027184a392c71f82f3000201b4719837506f238e40f08df6824f009c3a180fb05d211ac0938e0b1c8e00e49f58070824f049c7068e49007201c48e791aa824f01b4179870d01020a147048e010eca0dd41bc8e0303c237aa07cc68901de009c7158db10d3e1a7407c8e271c5a125c0b38dc700da38841ba83791c4637bc17f81e100021d940938e2482d31cc439787330e6a05a20b3c0271c56059c6ff87310e5e1ccc3a1873501360ba40b44167804e1cc4397873501f65b842ba82591c4a00cc6e382b70afd049e2358e2881f7016cb7040ef896e5ad2038c2852c19011e0388db5008e36aa013c0272d6901c601d80391c09009e0388017012e009c0498e8926d1023602b96e080e31d1439787330e861cd40368071011a055c07d840b01661602046c071011a043c8c9863b04310236077872f0e660b32038c7450e661cd4038808d00fe28ca046c071024e03bc04681731b5637e40b382ba82e701c43978735011a0eac39881df154a1cbc39886b30e4a1cd492692c9055a1a7422b408d80da03bc04641278e8a1ccc39a96ab2b9502360f582ce80e301c4399873502ae1cbc04680b3966e3c0a046c0431b4d01c603887330e6a055c03687450e8602346ea858102e60de46e9408d80da05bc0bc808d1bf501c603887330e6a055c077872f0166049c2ed40b38e4a1cbc39a817b01660eaa093c7330e6a055c25484b100da03bc398872f0e8607ccb0e82cf005600649558bd903fe0c1c2a093e519ba04140be85651e06049a0ffc7310e421cbc76e41eb9b6637ec3a287330e861cd415a817903d6160409181fe859f37ec3a287431b660ad40bc84410b010b3610685da82cf37e439a87450e6605e41668dd703d6059c0ff42bb859a05e42208dd681df16dc15d80ef0e4a02cc1c342cd8e621ccc39a817902e6374c2858dea856b0ad46f842bb81de3a1415c41df8e6606c20b4c1b1154903be392872f0e6a03bc182830303bd03be8bc82b90e621cbc39a80bf24e2499c53a82b70d7601b434485a50e5e1ccc39a849109020eacb6996dd1bf638cc7188525226605cc23d8e2f1be2204c0b4877b2b2a03bc8bb42b98e5e2fa215acdb302e637ea093caa51bad02ce202838a811b0de46f440698196049c034806d057218bc04685cb01660ad40a08617052e34147828c588573049c04683b717fd01a6034808d01661d5468740b3876e049a046c127011a01a44de8127011a1a242e582aa811b049c0348757085e032c5ef806d0d1202cc2e586a5052e30f4a1a928501190a5e1f58b430581093eaba898c8447403c1f180d9073d02ce03480cb044602cc3474223824e0a5c05982230dbe323c3728c810e8e5af45c980690e7a0ae41008617064a130c2638331049e08fc340903e857302cc21742b5824e343c2e88cf0816702cc37382228167049c1d383e301650a861dc84b2851306c402c824b81ba1ae2093cab5024e324a114c3eb0c3e122a093c06d023230141148ab70496049c67b82230e6227fc685825b135a317a093c22313fe0a8432b828918be01a408c8c0504522adc0368d0b056a27ec11e916b0fd61d541738d150ae6049a15ac28918be092c5d48229156e0464602806d00d2339c263958924060aa2150c119180a0a2462f824b175201b40348d2116562cfa144c733049608a403487550446345494286df1a35092e11489d3156634541258c5f0c2e0244138c1990625092e5598d1504522adc08c8c0500da092c69082230c2e5af49c28d0b0c0e339c23c814319ed092e5598d1519a633dc1148ab70232301403682230c2e053c685422980d25a54114899b044508a6690822918be182c08c8c0500da01a411196bd098e2cac5d44229841a182c08c86a125fa0f5c916916d03260a9c00281d302b2006c1b494470d7506f60ab90430a523e0a064c06d045219a40de8223049610f4065895504e229dc56280c884e3032c4aa846f0101092e21e80cb12aa1d5456c846f16cd)) (q (ReplayFast.packedGroup 6 0x2a4a006c4b7271200342e980ff02021aac05f80af02c10406000860d23fe174c35940ff800203fc228800d0ba615e44759377067a196c0a881491a021aca07fc001001a11442e9857911d64ddca0b80ff067a052468086b3181a283a07fc00d282e1144475825904ae1b9403e8c16801b000430691ff001901ae000838c801b174c006806b259202fa006c5d30b8a00342e7800f0205003607f90bf08a21834006842b0a2e1acc05f853b1e221392006c0010b8a014406583ab017e003435582db071903fe85f84510c1a168c393872b17061b9418640fb80021d2207cc44102d615f42d140ef8002152412b86b9045a3402076d4791fad01f60009436809f180c01940398002500a019c03300fa013c0778d03074e0f8401c88b522a602ec4c380ec807301f402780391432403a01cc03900f903be027807d01de287c80740ed820a19ea027c0ed009e41f465e40ef827a01f2076c24100f9013e027807c818f00044cc407d80fa1d4c991800f00fb01f40638d7d0196308c1218b6080fb04049928d85000200cc07687551af20834aa9807d0c3a06e2076c0ed299501f603e8d31018e35f421c8c6f0196308c0198d850a9a5ab43b0809b1a9a0e4a076c0330c16032c61180c71afa2eec122807d1a62040421c806d1b0a153445996ad264a04dc04d820d03a5031e6c28001018e1b9c19f8032818f361418c81010922031c6c2807d0066532c4cd8d4d01da5944083867a81db2eec6378d83052a01f40198d310202153430f867b01a60414158906b063a2d82063c00105e24c92002c3d7131a27848b69349068a4bf491683a302ba00140c982a72a8102362ac84d080fb00cc45a8975020101c62a68068808310f4034403380660104992875300664c82020c041009f172c11840418082013c0fc8d84809f1d5c01982728083556c019c033001e0102023c00121390116b6192cb0cae15dc306895f1a0d00ce03883a70b9a169402291750196055c0238d0300da013c03e80331db227440c5407d80d22b445698a710aa201ec20497031ce900ce034806d006601ec73a93ef14863cb2019c0810eaa00ca038c3a703ae3a1415540478196250c022c5d500d2172c2e88d03074e01b402280cb02ae01ec1bf8046809f04ec0a08ac0808f39d4256913522ca0512022c0cb16ae2c1c5a69435162901060228041145a49341f18101025e12440e34045808a31bc56a80cb184635e46c282d720ce2d82022c041068a0f5c9168ef5206a02dc9848887296a031a020cd8500022eec0658c2302020bc4637833b0196308c0368b6100f6107201dc2951e8100e63aa81f880672d5c2e58b5c803f00041a2945f003e1cb2013c34700050006b5a84bb0001008608688d48003000407780270e621cbc15c86890076008401c8db11c3e384461285ab22921dbc4ba80270e621ccc39a928900fa37fc01980371cee05646ee40398e5e008401d82b90d12000407780270e621d0c39a803904b239dc15b9257003608740208c25008a386c177969f0f7a45243f2876f06460fd44ba8046808b009c61287350e861cc412c9257043a006c15b8e770e5e14743448733008a013c1fa807100fa00dc0ac8dd906521a5434d8de280e31dbc3ba91490fce5a7c19182ed1c1d013e022872f0e6a1d0c013873104b2495c10e801b1cee1a244fe80470ede4524b4f83ab0079011e399873500fa00dc0ac917680831cd401d8743004e1cc401c825924ae0874172872f0042147415c8689000203bc6dd8dad0e1a5a7c6de87c30d761a6c40c8491008d008601d82b9000203bc01387310e5e1d0c39a802104b20b94020804f1b7636b46d786bb09220bbc07f87310e6a096415b86892da60fd459987c30f7a20643f283270e1a36f434d8046809f1cd43988e7700da1ccc13f803d0a1637640b7918d1bd9010601d80270e62000415c80ef0e5e38ac70f8e110d7601042588e2480831a2401384a91c4e0fe4b9f8816807703bc01387310e5e1cd401d82590456461c15b92ab0066016c0208e2b1b62371c712929109de12641b580690952389a020c041007608ac955805b00661cc439a8259056e461c00080ef0e5e013c13f8e1b1b86385494884ef0d760dac2548e16809f03bc39a803b230e08ac955805b00661cc412c82b705721cbc6dd8da51b6a4a44277878306d61aec41c8db709223a8434d8dbc80831cd401d918701de08ac955805b00ae00cc3988259056e0ae4000872f0a3a01040278dbb1b4a36d4386929109de36f41b5869b1b6d013e3a187450a3e1cc439787330e6a013c6e78e3f1bca1d7424880ed036206fa027c6890e1a013c70a8e410d2a1a6c71d404f8d12047c3b7877110221dec1fc92911ba21a6c6e64041804e38ac6d88dc71c4a013c08f403b804e00e46ff80011c2236c40778c250e5e0ae434487310d76124413540398e5e0004010851d05721a2407780270e621d0c02080391b7636b438696a11b7a1f0c35d803b0d36206424882e9008f36dcb2983f91b7100e615c872f0002008428e80410d1203bc01387310e86309401c8e1b0e1a387435d803b0d3612441748e1725121dbc40891ab07f238642358e1480730ae439780010042147402080390d125a848a4876f008a0bda020c689000203bc6d58dfd1c161a543868e070d363832010c041004236ac13f8dfc8043) (q (ReplayFast.packedGroup 6 0x47c57083f52a4603146c5411f819601b4617813b023e2f2469d8d9d019630bc1568c7722e21fc43ed82a916dd047e0658c2f02760694036811f18ee012c05b81b4823f36740658c2f149645c43f587552212362c05a861b0df60952089d3fd0c5e02d2062ccd10172052431780b519a23674106860b018a0e8c2809153205e27840828afa818b2f24036860b185e031410e8d9b000a31dc5958b6e818b2f24617806d0dd61a8463b8b6f1732562418e87f10fb60b2c30f8ec2817302e4af384e88173182c16880fa81571bac0a4408982c2177a041c0b727f901ee0d88d5a80b71a64080404d80f601a201fc5d500d218e4041803f0226174406585d50b9648d487a861f0c3a48fc044803f8c3a187c2ea8af1007e0d0cb8a403f8baa4fbc041803f0c6a18ec31c80690ba20134065874122ce02ac02d806d010e02149ed80a901a6006c0a28155055e08842cd81bc80b71d042ea93ef010618ec31c80690ba20134065806d010a4f6c0a2801900b62a0a041c5d501064fbc05c4083810600fc2ea80cb11061744877863b00b7016c0e540b98b9600fc2ea85d121de58740658883011318ec54640838b9617542e8803f21de587431d913501960ae201fc6390baa013404480d3026a00fc0628083218a0fc4afd881e8107047c01fc1350112174431c85d50c6a18ec30e80690b96013430b803f043614543b390cf022500fe06980690dc20fb47cf803f219e139400e806d01060a7a01fc0cb02ae01a401f80b900320074b0e84870ab504d604480d30ba218e42ea8a1d026a1b941274135826a18e42ea80690b965b8c10d90cf27de044a09ac6350c76032c00381e0821704d449140898ba218e42ea8a1d0c6a18ec30e861f0c2e032c07480890216001caba410b815a145c2a281ad21ea1b8486640898ba218e42ea8a1d0c3e1874074810b0e8218d430e86390baa01a42e585d1009a032c12c819d03d64c1c95b968304da145c082808883d7096403681570956166c49b419d8c2e44d4042803f003a08b4272410b8dca06742e880cb0c76175433b810b08920ae20cec6390baa01a402686dd0d521d9c9838112822b09141ad410f978e2e247ab8b8e821b2e240a18bae8157172c256405b8c2e07bcb3981d30339013605585d5009a18e42e585d500b64c1435480ab0baa172c02d861d01962774243405b8156016c08686090baa01a42e880ab00da317414f405b8156185c2e585d104fe1754034810f00b6044e036829e80b7118c02d83410c121ba43c8410f81561754034806d0d060a7a085c5cb0c3e07aa055c0470b9617442ea80ab022a043c08580d501a2032c0898487247e43d415d860b2dcd0aee065806d0ba20aea089c5d500d2032c055811500da172c2e88113021e042c068829f08c643bca23816b057301b415d4115815618d430e85d500d2172c2e88115002e00a45788487037e11940368567053d04561a180e9032a464a055c0ab05c2045414bc61f06ad045631d8297015618e408a42978c2e1754042801d015642cc52185cb27b60344b738019033a17442c480d328ce08aa055c0ab0c0e182c30486410c7e0a5c065806d0baa01a42e58947260a0a7c95a90ef01a20b3214bc0ab0c7e172c2ea860b0c12251c303861d0d52118c15c40ab837e363405580cb00da17549f785d10b9618e430f82970c3a0ae487782cd82d60aee3a08008857301b4034829f260a435c03480cb00da0a7c98282b901131d0434f827901110ae634d86b504421c1a14bc163244d02aea2380ab049f175457a86b4840301b465c82d7040232cc0658be5049e325c15d8b230486011c18f825906623c62127c2d305761d546588201049e1ab415c424f8eaa32c41008cb300d2153421c86170066093c65b93d5279213c2127ccb300d210e42a682bb049e2e5c12287612d5a310c04e8a9f144655d2127c2bb2c8a1b8c1668a9e840332e416b82e500462c8c1278c9701962f9415d8cb9059e32dc1008617052e1abc0198a9f00d2130c4c38437172e0cc418f823f20f61a0c81f42e585763b2c2e88cb0849f032c5f282bb19720b3c591824f153e0a5c01185d105ad0a5e14b82d6849f1b9465b82bb197205941278b971656310a16bc75519610b3e16782d381962f92167c6df05763b2c65882cf2aea2a7a167cecb19621b7c166c297250a008a15dccb90e9e32ea15ccb231966094c15c8cbb087e0df444c42b999660ae42e880228573094c323806d028214fa14bc1430b1606c430b8cbb0066096c6218b2305720d6c3f887f310ca210cae782bb19661aa414b42bb887a47e403486ad04a50ae6121823f19660efc5cb42b58c2e00ca000c001278d08a60008228856300041e942ad80020bc2155c00115610a9e000836284ff0004391427b80020e72139c0011e5d09ae0009040848300047cd412b800204aa11bc001046d08c60009554845f0004a9f422d80023002115c001065d087600092048433000468d41ff800226b20fcc00123c107ae000843483c3000484d41df80023cd20ebc0012475071e0008802837f000485c41b980025c820c5c00119d105f6000968482e70004b3141698002595a0b3c001224105760008c1882a300048ed41498002554a09ec00117dd049e0009126823f00049a0410d80024672081c001045d0406000872c81ff0004ab940af8002) (ReplayFast.packedGroup 6 0x1ea180d1470c2e00cc06584ed15760c0490783eb0a1d0c66127875704a90c4e2a58068801f003cb4b4083801e020a044c00f0111046e007811a8623003c93e408b801e022a185c00f14d90c1e007848e850f003c14341af801e06ba181c00f06b9058600781608603003c1d840bd801e02f217fc00f154904a6007812885f7003ca3642f7801e54ca17ac00f1dd50bce00796b085e3003c48e42ed801e1332102c00f04090b9600782fa85c3003c5bf42df801e54a216ec00f13dd0b6e007896285af003c47042d5801e28fa169c00f14cd0b460078a60859f003c6a042cd801e35d215dc00f18d50ae60078d66853f003c60e428d801e3132144c00f19990a0e0078cda84ff003c6944271801e2eaa137c00f181509960078d2c84ab003c64e424f801e34fa125c00f1a6d09260078abe8477003c56e4239801e2b9a116c00f151108960078bdc8437003c60a41fd801e2daa0f5c00f122507860078bce83bb003c5e241c1801e2e7a0dec00f125906e60078d948363003c63141ab801e2e420d4c00f18fd069e0078aa68343003c58d419d801e2d220c9c00f176d063e0078b8a8313003c54b4153801e2c420a6c00f166103760078ace8177003c56440b7981e003c065895501762b9430b80dd00da04ec1ad87eb221205342e181dd001e4ca405b8cd8829b003c065895501762b9403680dd02760d6c3f988431ab24ebc30d8d7281bb003c065895501ba530c5e640dd801e054c63e814d2d7a181c03680dc82a7003c30b932919b202ec065895516ea08fc1388bcc829b003c0658b7500da07f40a68d93001e4ca466c8153016e31f20a9c00f0c2e02ec0658955075a45ac06e87eb0b8644240ee414d8c5e303a07bc3eb0e9a187c30b834507860fb414190970372432a06ec00f0c2e00cc065895501762b9412d8d588177303c007814d2652336445a80f70c2e037405d85990cf6063c1af40bb801e185c9948cd902a6037406880bb020b041451c4153801e368c1069534829b003c06e80f70c2e368c3ab8cd902921bac7af8d4c828b182c30b8149034e02b437540f7801e02e499340dd801e4c9c05b8c0e816351a40e5406f8dca1134132405f8af200ca029c3450201007e48794470185003e029801f0e7a032c00781b10162017c05f86df0cae0c04037912b230a277c137405f8162003c065873d017e02c40d8805f00a6007c03794bf07a102c602981b10352007a02fc01f2aba007c029800f01961cf405f86df0001014e02f80b100a61cf4144405f844a173c0d8405381961d3c02f852301ba03dc0a2823f0196326402988c906b61fd4451843e828b03dc06e8c9900a62a1c49d8bac81ef032c06e825901ee27aa06ec0dd0e7a05140d893a1001e07020a2c01f0dbe195c06e823b13721cf417c412d801a1aea06ec0dd02a60514065812c828b05340a241538362054c669801e82a703740298e90828b0374aa8412d99321cf445880be81bb037430d822481ef0034aa8401f803e02c600780532461007e0d8801f016208f400780cb2496326421f88990fda0d6c00780cb0ea61d3c7df40b18e7a02c44f5401f8ea206c4007873d003e03dc11c93770519007e065834507d6494c1e18193139e007c1d593ec81ef08f40d8860f087e22643f6800f0196326439e83650b860374a2383ab05b6503c035406f8362183c065873d1efa02c403786e5139244ac2bb80cf92be062a058c6e5001a116c7ce406f801a1cf4125405380da051439e819d036206ac02987270e5615ec2bc843f113221843f6806f13d608f4339866d086610e438d8069001e02c4371812d04de025c07b835303c102c621f889910c2067403789eb047a19b438d87ed01960d4c2a9406f887e226443081ab0362014c2bc857d033a051430780cf034202c49b58673086610e403780690aa63f8c3a981370b9e062462882d505be4bf43d140b1833a08f42b289a700a61cac0d8823d028a15e421f889910e62134019856d035619a439e8153037a192484c938103060a3c1e380b10d6609843f041bd80a606c40a2819d019e335a0d0d2810361062602981b1028a0674067843f113221840d5936b0ce610e43a980690b9e31440a9c19d0ac9033e2bc857b0e4e1b8c0a9840280a7033c0d8814500b21cf400783ab170a06c40298137031206f4007843f11321fb443081ab0e7a06844aa93d300d207862e7910a8343090c8b887531625014e0c481bd0362067402989eb001e10fc44c88612cea10cc9ea895504861d4c59641898362067402989eb0c1e03fc0a24053801e10fc44c8861035606c40ce81450cd21cf411e8e7713ba19b43398645086610e403485cf037a0784096825d00a6505c02b8215075606240d08aa083c339dc0959674837b06ac21f889910c219cc0d8843900d2173c9b58d90825b006c015812d04923cda0d5c74f035506d6a07825c835b23ac01941ab8ea606740078c9a833b051437492870361053600681b080fb01f40194145801e06ac334873d069e02fa09ac14928be0fac91786c91039047e0a69674822710dc03440c585ba03ea041c083239502d600686b08107031405a8ae10c22044c04193fd041a3d7c30f81a6816b020c63b95231b1602d401981351ad6170c036811e826b548c05a80330ae6020c63b80cb185e01b45bc411f819630bc12d8d52818b)))) (q (q (ReplayFast.packedGroup 6 0x170c22d844f08aa032c1cf82f10d720cdc32a813d046e498412b82db037a04a40f5823f206d0116022803b0752032c2bb80510e8e17142d180490caa1ae2028c57700b2032c01d80510b8a3e7202bc3a9019601642bb86fd00a3040c12b404580760ea406580590aee59d40a385c5008a03bc37e404580b215dc01d806b283e170c02c8bed0b8a0ea42bb96751f3a51940fc86750d720984934804502da0c92022c147006212143e5403b875215dc230811f0b860ea40e683a9003a01642bb80510076195c02286fd0dbe077ca0786b906d223f44d48d170b7d01462e1801b283e0164107403b87521184090805728ca170c02c80cb0622014400d82b3016e158c178819905f60d6404e803a8243016405b85c30752118400e80cb00da15dc52685a30ac61d1c1b4837d0d721954a29868703324a9421d837308920482108d0891dae0e4c845420fa5fa1a841b08075055d081e187808082d359e405e40e79cc20ad427383ad01ce02dc261915102da0cc4102875720d20a540e040e789ce0ad437683ad129a1b7c68b953d017a139c37683ad0dde02dc4a696170e9a474c0b4400d8cd213b40c783ad040e003405b80b5a41a054a006c3030b8600343708f7b01ce121ca9e80b4840f086c33482db06060ad418d8bf300ee1acc30e83e503b6186c30f829f222620ec8849103030606145d0818882eb4e1418140ab81561b7c000414f840e032c0a78083033e1d5c11c807b03722aec0f082ed02ea096c28783011395081e065814f0106067c12a82070512181c170802306420532103c7550505053e8a38607029e081c3a380cb0cae067c1a381a705c20954146955d0182475c0e04207829e081caae850e840f080c3a380cb0cae067c303834701821d5c127823905ea475c0f042038196080a0a7c0cb029e080e18d8bf2829f032c4fe81750c0e067c101814f0eae069a0a7c1750c0e053c18f42038472053c03d419f8c16451a0ccc271049e0674137835d036102ae05591470156012c5f640ab819605240b2804b015602fc44286b2832f0c1c100416580961b84a4c406fa25601ba085c757038100161018bea8003012c0028000809700e4a33819703060d141a683eb0096020c08586490e9a1bb4a7583188217012c10980b681bf14ec1bf404b8dce037c00086e702920594aae83dd0336012ca4e834b28f6268c66e834d0332085a06fc1652aba037c1ee819b00965274a3d874d19ba53840cc8fd081bf1b9c00040a785721d5416640918d661b9c06f80a705c65af410882970c6e0242053c6b30dce037ca46861d0329024635986b90dce037c1968091025e0ba405380b9082a0344a4685cf033e58a41bb815702161cda048c6b30dce037ca46861d01f60244107820718a603a414e8280842305d407d419987b607bc108880d0789037e35986e7250a5af415a825103e608f430e80b9079e02f403b82ab00da186c31b835b03320b7c13f87eb228a442405b96c301bd09fe06581f3056a02e416e824904fe0c2c048825b036107ce05c82f2833308e40d4910f0599064e11681ab221e064a08cc1130b25041673a83931f2103e630e8c8d1f6203a203bc1050baa03e403b80cb0165037e15a861d0bca065425e80df082102460cc943907ba024457c410580ee046407c803f016503e610681372ba204141f180f882db14e41bf40f98172083420895e7066501de07c820f00ed03e62e885cf0b86181c0b6961d03e600ac01280f90d764b9435c416d826e18e42e785c31d365cb439582a7074a0bac0b68557071601a4753416d82f205b474680691d1d0e962e781371d365cb42e1872b0afa5b3c2c2878a81c751ec86580e30b4d0e8e223844b0ac50e7e22a94fe873b07a42d343998a66169a179c4ed067a0bcc15a830285e70d0c137833f044a062416d818506060bcc303821b07321bec4aa439989da0b6c26194bb10a221dc9e180bd072f18740ed819514710bce19f8225030a09bc07f96bd12aa020c1798059053e15cc1a788cc85e709bc10d82f30ae22332034c49300d10e4e24a8068871b125c034438b893201a203cc07900d10e1e2a880688707178c2c4437f8bc613821bec5e309c5067e2f1819e8347178c0d140338bfa00ca1bcc4d700650dd62fa803286e3136c019436f8c4e00ca1b6c62500650dae2fc8032832f065c01943698c0200ca0bac5ff006504d630d813481ef557407b40f382ea03ca002c6a10009011636f804486cb01b420d43638d5a48d21b0c6a106d10d7e0368412811302242ed408d8dc202320e8c06d1dfd038605c80e081cf039c0e842238d52088a1aec06d165507fe1b881fe8433066410c428b80da0a2a010c4b900410d5e22783de825f0354097435380da51c2187c06d2b1104ae73b812a801301b40044173861e05ca1a8c06d288509ee1a4827a869b41941f74219910a086219fc33f0687011c181433f86060d0c041826f067e02dc27686170066130c1a680bd0dde1c24976821b069f10e42e78068869b0d342764343868602f427694a909660d360cc833c86871b9c18184ed067e1a2430b814907da4c5419e433f85b613b4048833d8eae2fca19bc65500a5042604393db02121f3a197c74120350ca606582710362409413741b5819606d2193c383159506d608181b4864b188c0194323a86a143a18fc0230eae) (q (ReplayFast.packedGroup 6 0x7840dc82b5049e002c00f80272592266c37680b7052a11da013c00f059a06e415a800b019613b41278abb22e21fac88480271fbe02da013c01f001e0b34008800b075a195c36f8c55004e58f47eb92790945009e065800f09da002c55d91710fd606e415a8573017a1cec3b180110fe21f240f0814b047e02f40658abb02960cc4102828b0d160eac83a401f801e0b3400881e103720ad42b9800b019613b419d824f010601b417b8115011e1fd405b871f017a59e405f4011801e06e415a800b019613b412780111576005411880b7003e45c43f591091fbd007e00781b90022005411880b7288e020c324819f056a15cc00580cb09da0cec12782d3026e009c0a0807b15ea02f439d834f2281005600780cb15760a0c0dc82b5001613b411c82e507fd0046007824f03720ad406584ed001601dc05c8091050e08e4b3c8479016d003e065800f016e004400f8015005e1b9c03892850122022c16e81db04fd022e04880b900ee0ad4005808b00da0f8c12d812f05ae2bd2045c0bb00da11e2038c01f002200bcb5e800b001e02dc1258071017a1bbc325808b0186026c15c83250ae2540204dd6bd0dde192c04580c30dce032c00a833b0ade1cec1ca887d0fd621d49c6817700fa57dc11d408b8076243c1b482b921b608ea038c24b003e004401796bd0dce002c06580150676003c05b865502ee01c401d890f06d23c4c15c823b098615cc0c2914b0bd60a3c4278e650fde486a038c0cb002200bc00f824b001600541d680c3019605dc0a0824d0fe61aac4218118805f002c0658011003e005400780b7010607440fe800b056a01dc05c86b3033a29440f5861d03b611e40ca8e7c803f00440079147001602dc00f808301961d5c5f981d10299009e10596e6803f0c64a2382b50196002c05b89fd05e61d5c0d3813b08f100460078011021602dc005801f06ba009a00fc0cb067900460368011001e02dc00580cb003e12cc0ee835d03f9007e00580cb016e0ad403b801f052a00bc13780710312022c52387af0fb621dc163870b213d01c605b802f00160a5415a83ad0196182c10680e102a60c74038887b0fbe0b1c04d80ec80e30ad405b80cb005e09bc261800b052a0eb484f86ed0c3a1d348a8837f20da1014834402f80160a5403b82b5075a032c8b88b0d0fe20f2c43b874d0dda427c0cc401f80ee0ad400580cb031e09c4073917109861fc43f5887722121b0438c85e48023002c1d680cb001e02dc04186eb00da004415a807702920ca400f818f08f208b200fc0cb204a02d2008c4b3204a0772007c06d001e00448a3400f801e08c406582f3001e004400f40278eae053200fc6e3056e03fc942814e8023003c008967901210046065800f002a33cc07f82a30022002c01382b9249a0f8c2088cdd286a0dbc00f85730476046c8724027819603fc15180110b520cb451c401583e612ca007c00b00e2005419d80c103ba003c04190e702d1003e038801501820b5406586570dbe037c03e800f005e017c1b480ce801f0774125823b013a003c01340df80e2005406081dd0016037c15c81fd06760c741af81cd0099037e038801501821b7c125800b067615cc06f823b25024a3406140df83ba0b9c3ea82a903f9030600583ad056a01dc8b887f10fd61fcc3ed876922121ec4b3c86b313364b2430d86ed0182064c5238a5101ba0c7411f94f1212613ac16540c184920a941324015819612cc6798077056a032c137818f00160eb44cd81890116009c0c281b30f5e20b42e7801480e3032c19e914700160cec06582b5061a195c36f83190eae039c0e08331040a05341a9823f0fe21f6c3b482cb05861c4414784ef0dae48dc37f83ab0d9e41ca025c4bf0bd5009e06586570dbe0304013401580e213e427a843318ea12f42618083016e48dc11093031299002e02580f700160ab418c400b82de01b4065800b03c213b4040823f01be08e400a87d90fde0b941ad40df855a04d48a3400b81961d5c00582ad17e5002e3ab800b055a0702005c75702de002c11f80de82df0c540cd820480171d5c00580df855a0532005c1a102de02f415682b501960cc405f953b0df202dc06f84c3001640fa0b7c1a1056a3af40b741a1855a451a0b7c6890eae05bc3f8885106a61c741f591450bce02dc0c1825f05f105be43287db10ee4db4a5882a9271a020c14780b71336585c38081ff034d03de02580cb035206c411281ab034201b418e823f0eaa0ecc15a850f00ee4b2430d835b0dda0aec3f887eb0ae61f6c3b491090bca0b2c27594f081db073c91281a2809703b4025850f01da012c9d980f7072e024207bc0ed06b2012e07b804b03360cac0d793148097012c10c809081ef451c02580f681db0adc06586e302de0cfcb5281bd01da18bc0a780fa837b1b8cb529285228d05be9d9850f0df60d62076d6a5228d00be02f83690cae257c01d802f005a0dc41ab93cb01d905b602781be815702ac025898c828f3ac47d9816f1f05043e2608387010222bc087412983ea169a066c37b00b5001606a80d3019a0014a05410382060842090c74107a9041677c95988207040c768838d2109040e034838b1da503be0828f8e80d71ba4027851a80b31ba402784d880af08f415e4051809e0de428a4049a04a02da022c04705fd00ee2e383a900b215dc01d8057008a) (ReplayFast.packedGroup 6 0xfc02380c300ee096c11a84330082044c69986e100a20de4027836d00910246000803f008e34441d98077000a030c539814300da096cafb87f31086163c2b7832516b1022e000803f000a02440458ad88123024404d808b80da022a04dc001007e00145394091800200fc68883b3000a01dc03681d10116088c56b408b8002022c01f80471a220ecc03b80c304b605b4047c16307c6103a045c001007e011c68883b300ee0014061808b011e1aa40488a8517822efc0a1806d0c963c14afb87eb072a0c945d940918002001401f80471a220ecc03b808b011e1aa48a8833b0186024456c8b67028601b411f8f050ff60c946b14091800200fc0238d11076601dc00280c301960a540488adb0102050c036823f1f16224c8184091800200fc1ae8b6514e61bbc325814300da2df2047c0771b122ef46c3835d16c5022e00080770676011c01f80c906ca2bcc14a824504d2201c42f870b15b5001600080cb008e00140b186111fa63d2a044d4d929b5001620a8005000e022416c808f0ac6022420a800505b2023c036808a811f032c02389cc811710540028089000e42d402385d918ba020a044c007000a103c0658047011202e42ec808b08c619dc441826b12b1022e04480b9000e011c2ec806d011600142b180828117001c1ea4089881e10541829129000e011c002808908c6105494791bb081e44ec065806d0206022c2ec848721ea3d62045c04708c601b40414089881e105400280072276032c023808921de220c68890ea811300043548005082a001c94791bb081e44ec065804701121a1c3a381d300da43d42448102811310548dd8005000e4a3c39486590562012a003c2c900010016000840f082a0c1406580470c2200e404485d5015e3f4c04581ed17f60ccc00280ad2432049400381a306d6145a045c40f082a0c1401c90fb06650226023800f0bb2032c30881550072103c20a830506663d840368005116a1e7c041c5b5020501f600084b1096e55a203bc00100ee0b140008077008e00fc2ec40778002032c02385cb0b9a12cc03b838700fa020c37086e518262554616804101120eec82f8592811300042e680cb0b9612cc03b838700fa020c37286e917121d1c0408001019601b402688af04b250f43a08eb08107000406585cb0b9a0a8403b407d8002173406585cb096601dc1c3806d008e0ee40408c13009a01f46168083116a055c1dd9113009e111403a8e748107000406585cd0b9612cc03b83b9108a1e8445a80010b9a032c2e584b300ee0e1c0368047010501f600085cd0196172c2598077070e0204026804718260ee4036804100fa210442288650f424f544aa81c701070eec54a81fb030101f606580470b26101c03e83ba80f739d41c68f9080ef3acc000806d0b9a020c0268077148600043a08ed70a6601ea03bc00100ee01b42e685cb011200042e696cf1fc1020e00085cd0242000403b806d0b9a172c041808981121d0420a8f6100721f32044c001145e1d0492d4083819623a403b8209273a00043a087a680f700042e685cb204101de00087410196011c0ab806d00ee05ec8b28001220a102203bc0010196011c0ab85cd0b9601dc973817080ef00042e68a4280eb1d0400040718eaa06ea025c06d02050126a448562808f45d4000404580021abc2e68d891aca090c4b5402f819608544c281571eed009e3548000802b06440114011836e0852007c03f0001002e042804d1d910006007800129f6002a007c00b025a0002006c36900290006065802f001e0044005800d044a00040138302801b05d40068082805f003c1a1800a803f1ba4a468cdd0a0500060b280008023080c007c01f0c36003c00f802f004e0ad4008806d05760b3c12d80dc805f0044a0c8196801f002c00f8039001e00bc15a806d0a1e412418f402f841a0384017401f80da002c00f80ab06b200e445a81c705f60124041401f803e451ca4781af1d6a51ec350966d29c201d200fcee900220d640538325028201b4782401180223ba4005801f0dca1694008806d286a0d64a47928d01f651ec19c95b50b4e013a00fc06d0022007ca1a8359028201b40419415108a1fd408a85a50016451c17d948f035e05b4b5280e2803f3ba4008c00b0c76187c00f8039001e0044017c039116a071c9c8814501f1007e00580cb0166007c9c2800b008e0ad403685a5004e064c0658083008a1acc08a96790fe219c405b40278016182407d82190dca1aca00fc01f0452004200fc047001500460368323063d003e0e394988017003c3aa80cb050e032c008801f001613b4a1a807a803f007c06582870016032c00f84ed0676004403d82cd26fe0c9200fc755001d0056a228032802300ec007862f0111003e00781b90c36003c12781b9056a002c06584ed06760b342b9801103c2007c11c8015013a06148f992c900ee06cc05b86f90f560b9c359401f801e0b3400881e10372032c276800b003e04dc03b8139027e009c05b80710016003c00881e105260a4414181b9056a15cc12780cb09da0b441698d1f01d600bc3f591090fee012c8b78187097e1792025c3cd075e012a038c00f050600440f081b9019613b400582d31a3e082c01787f10fd61f6c3fb92d52466060c1fe80b0805f003c065801103c213b4103800a804f01dc141838f0101007e00782cd0022))) (q (ReplayFast.packedGroup 6 0x32c0bd888d1f8a03cc02880a7017e090c051408981020e1c030407784e616cc729404d8196009c3cf804b0d2e1a7c01a806d0256075c03b8039031a013413c407780f209e403b807e80c7032c0dd856300c600d40a080888157118c2b1804a80430bbc04d93ef0b4a01b44b987bb0ef647c47a48f4700d2591c01a80211e9d000e0368f8d0006099c7c1401f813600ec03680cb02ae007c06b8f8e813f00ac13a80b101c5005613c8014810f040c05a8050803f032c01d80bb003d018e0658563077200d2030c0cb017a01e412c84c1019e40e2026c079056e02cc01a80cb009a05ec7458ea31106018c0ec80fd02063b4434f869b007a23cc29382fd07f61de494880611cb901fe0658259098203ca038c07f0211011e020808301aa05ec02080cb00da020c0b0803b289a1684446848702060144055827901450106036808302c24fbc9ed8087226a02148b2804701a2035400c801d006a596c79680db0c1a145c10e809e805f032c0ab808309fa028c7bb40058196007c03885d90196055c041802f014e00140208f8f226a0022071c0cb04f2015c73b40e1870e00d206fc1330262040206ec00f0029036e4f28313070e2af206cceab0375035e1c381ba80ef0e1c040406b82b601aca8d401581021d543ab8076800b001400a40cf800a534a064c00513390316002833480030d8c00040c1800a09f205fc0050b0502f60028b088177001477d40b989f6000205bc00502fd02d60028366816700141cd40b1800a499a057c005074102ae0029158814f001455140a3800a3d72050cf6f0001027600293fe813717340004099800a30fa048c0050401008e0028022811700145f04083800a085203ec00517e101e6002833080ef00145934073800a311a033c005189101860e480c480af1abc0004011800a004201bc00104da0d8c3a68483025100d6065806d00ae00d4030817100ce00dc867821100df312c3cf867702a100de0368037203a18ec0028067019601b401b901d006a018402b8171038a176410a93ff0b2e06dc1ce803280cf032c0368037203a00d4030805702e2071407d80830cfe1e7a030c001000a032c0368037203a079403085cb1f564ffc5d28f4d111641dc01d806f034a015c76b803500e601e402685b30b7208440888f930376019c23184e7015e00e405081670f0241bc3f3875901e1019e0008005019601b401a805700c216e410881111f2610cc76b8037203a07942e58fab27fe2e947a6888b20ee00ec02683e90d06020415f88a1062e2bba030c005000201b401b901d03ca56a499880610ba20854307948a80c301b401b901d006a18ec2ec403780da015c76b817924b63e4c091918c806b000400280cb00da015c76b8035203a05e492d8f930baa174c2e6812303e24c64a76806f0882420c8238f4d034a464c83b82850fc500d600085cd0002001401a81e500da4cc40b585d51f560e6c83b80370952422a01bc06d00ae3b5c7c980370002045c01580cb00da015c76b80610d5a1abc03e82751cee106401e81d5208e0bbc10f8400806b001400080cb00da015c76b80611f9205c42ea85d30b9a08547d5839b2a0e019c0e1907720123d3408e80350952422c35686af00fa09d420c803d04e6075417784010256087c823406f800a032c03680571dae08540ab901d02f23e4a02bc4bb00da015c9ed80851f2600648c6910480af000452185d5000a00045218fab2c7e590c0f386ad053101460008741065e3fa41c99018809f00ec119400b80da002a024c00503a6078c7d5822a808f56ac9ed81ac807f1ab4000402f800200142e58aa8803f00141dd802e800b00043a08004800f01a47c8400580da011c00280cb02ae0004065801f009e1aa412c80070092022c028803f0812015c823403f8002001c00f803f1ec21edc00080cb003e013c354825901160204742827880cb411482183931d61013e000808b009e02040038049003e00fc00280cb008e055c1dd8f930f9a3d848b2806f014649ec0af80ee80af01dc065804702862d3c086404f800e1ad2024c001007e011c0458d110a860124189805700da013c633805100ca023e19285d880d719dc1a34065971a01da027c001011601dc0288d1102864df4027871b0e3a0ce419d858f2592131442086ed04c63a14437869318f1013e000807700a2050c00f808b000a032c9a18355086601043f9884322264bdc02780650d5201bc37295d90a3e1d9c0814065864a35a202bc06d00ee014404580471a4e050c6888c611e0a50cc1928d2a803f000400f84e7011d007e032808b00a2011c68880770122024c04c80d701b2036c50189e912fe01ac00f833b00ad0246807800080cb000401f84b70f9a241c2848f6d00021e9c1f3803f00ca14cca74405180da011c688800500ee01440458a99286a2b1a028c049000a01440248d11000a02443aa8a9881230014065804700ee022c56383bb1e0a0c92045c755009101463aa8acc809300040238d11007e001403b80cb01860ecc045809100da0124028809b15ae1b7c32b8347037611240268e74813701041c84051800201dc02385cd064d0126000809100da01dc01f80471a220ecc19d80c3028657dc3f988430b1e15bc02485cd0d5a01441a882528093000401f806d1a220ecc045822300910146000803f0b9a1abc6b040498002) (q (ReplayFast.packedGroup 5 0x2b40e581470182043c01a40118002002c1a0947b0c52246c2a0836d0d6a0044003817d08460e0a008c0010016035425a80af019648aca3d838104f20372006c0010016118c1a0800d03de068c063965a801b002c007808e8017000c000800f00da032c01d85950b3a168489a81b50d6a435c09e801103de56a400380530202037c741804f002e00340188013074600d40bd8147054206340598ba50486002c02480b6802f07bc0d1836c802300042ca803b0d6a16740da800f226a00440728539015e51ec3818033019a00dc1cc810504f200d4b259389011100460078001007644d42d0859d0b2a004401684210066169c8c681e902f50046000803b256e165400186b5027a16740da800f226a168400680310316119c9c493bf0d3201e42d382790066020405c80e100c1003606580010b2a16740da800f226a1684219806d0032117402a918d0ac6001c01a8051028e014c024810e8007000400b80290006028423440038006024c04b80950002003c03680cb1cb63df43728683018a1844a03806b01524e6479688ba800700a400b800101421192000c0030076003400082c106121d32006c0a100050006001800f002200040258563001a53ec35a400d801e000c01d80110002012c1f9800d0732017a000c00300764c14000857b00190046007807100810036013800300760fcc00d816b001e0334006801d0002041490e811f008d00361f980030076006c0b580cd027a009c1f5800f00da032c018808504ba0034060856305363e1421884a1007209e4a00822f00fe041c0549116801b006c1f580030076003c0258037219e0da40d6800d00660044026401b800600ec0078025003200b42be818b010a001c0f882470ac648d402540079d720f22001c00f0bb216bc00785d9000604dc003801b0096158c2b0862921d215a40838f6d003e00841bd812700b6565a010c74d0b6e16bc34e91ed070a049c383805d06920d1407a84fe803f003c2ec8fa7003e46341c4401f801e17647d3896d000e006c02586290ad2041c036808703ee000c09b80cb08a6072c06c401b801e16d42ec4007801e17642da916700864fbc0368007007a504c04280d3003647ac13a874d0d3216bc0be4007a2ca00d400f8069000d007e0079165006a01b400f904320e6069413b8020800f01b483a904504ce3d22001c06522ca00d400193db00da001c7c74003a2ce010c9f7806d27b6089c0014065801e176403680650b6a03ba032c00f0bb2032c0ab85b50096019445a856280cb032ca838157001e01b40558087007239e4032800f01960322015c02b02ba565c13d4003800600f2028c08300da) (ReplayFast.packedGroup 4 0x75000a000c0498001007e026c16083f107e612ec0b080cb001203a4005800702f600aca76400b8006000401f809b05820fc41f984b10976015c0b0800f00da05ac120809f010200bc046800a8013000c000803f01360b041f883f309760584007806d001205ac04f8081005e02b40054009800a000c00084bb007e05840658007001205ec01580a502b100160018001007e026c16083f107e6003c04e8ba48007000c00287590002002c0408005001e058406584b3008a030a005c757000b00040b080230136024401f82c107d601b40658005013250d40454005800212dc01a800f01960014259854f00f9001600081610046026c048803f05820fac02b806d286a050403990dd00cd000e000803f01360b041f9800f096e12c428b85390b4e000401f809b058212dc2588517000605cc1f883f300ae032c00784bb00b201e412c80148007000401f816101361c9c216802b07060dd2000c0010006001431e8027001646e4093800f0b5e1762005c001000a009c80f80030c7a19fc33b800f00da032c0058563006a01bc224806300f5002e0008003000a19dc460807702010016002800100160d048c640058002002cb6680050e9a47ac1c440058016032c000922b0022003423180030866003c03683eb28021e7c00291350072)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37120 : (runProg 6 (evenMask 217) (s37120,get4 s37120 0) p37120).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1.H2 := by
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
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
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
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
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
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
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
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
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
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
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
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
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2886 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2887 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2898 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2901 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4143 := (m.poolC true [19, 35] [4] 0 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4378 := (m.poolC true [28, 37] [2] 1 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4425 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4721 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  intro h12 h64 h76 h84 h91 h94 h108 h111 h116 h120 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u27 := (R u91 Z1341 91)
  have u44 := (R u108 Z2242 108)
  have u47 := (R u111 Z2401 111)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u123 := (R u127 (R u121 (R u91 Z3057 91) 121) 127)
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u64 (R u62 Z3179 62) 64)
  have u58 := (R u64 (R u62 Z3184 62) 64)
  have u54 := (R u64 (R u62 Z3185 62) 64)
  have u46 := (R u64 (R u62 Z3186 62) 64)
  have u30 := (R u64 (R u62 Z3187 62) 64)
  have u63 := (R u127 Z3211 127)
  have u128 := (R u64 Z3264 64)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s37120 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3596,Z7342,(R u1 Z4 1)⟩,⟨Z782,(R Z4579 u120 120),Z782,Z782⟩,⟨Z1623,Z5359,Z1623,Z1623⟩,⟨(R u126 Z2380 126),Z6362,(R u126 Z2380 126),(R u126 Z2380 126)⟩⟩,⟨⟨(R Z189 u76 76),Z3823,Z7726,(R Z189 u76 76)⟩,⟨Z978,Z4926,Z978,Z978⟩,⟨Z1799,Z5587,Z1799,Z1799⟩,⟨(R u116 Z2599 116),Z6747,(R u116 Z2599 116),(R u116 Z2599 116)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4168 u84 84),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u71 Z1158 71),(R Z5077 u84 84),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z1956,Z5680,Z1956,Z1956⟩,⟨(R u127 Z2866 127),Z6893,(R u127 Z2866 127),(R u127 Z2866 127)⟩⟩,⟨⟨(R (R u12 Z572 12) u44 44),Z4414,(R (R u12 Z572 12) u44 44),(R (R u12 Z572 12) u44 44)⟩,⟨(R u91 Z1384 91),Z5199,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u121 Z2123 121),(R Z5832 u120 120),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3378,Z7084,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3663,Z7461,(R u65 Z26 65)⟩,⟨(R u1 Z817 1),Z4631,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u65 Z1692 65),(R Z5394 u120 120),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u111 Z2438 111),Z6494,(R u111 Z2438 111),(R u111 Z2438 111)⟩⟩,⟨⟨Z269,Z3863,Z269,Z269⟩,⟨Z1054,Z4984,Z1054,Z1054⟩,⟨(R u108 Z1846 108),Z5609,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨Z2651,Z6782,Z2651,Z2651⟩⟩,⟨⟨(R u1 Z402 1),Z4231,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1200,(R Z5117 u84 84),Z1200,Z1200⟩,⟨Z1977,Z5703,Z1977,Z1977⟩,⟨(R u121 Z2951 121),Z6924,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z650,Z4451,Z650,Z650⟩,⟨(R u12 Z1414 12),Z5248,(R u12 Z1414 12),(R u12 Z1414 12)⟩,⟨(R u108 Z2177 108),(R Z5866 u120 120),(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨Z3439,Z7181,Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3712,Z7517,(R u1 Z42 1)⟩,⟨Z877,Z4675,Z877,Z877⟩,⟨Z1732,Z5511,Z1732,Z1732⟩,⟨(R u108 Z2493 108),Z6626,(R u108 Z2493 108),(R u108 Z2493 108)⟩⟩,⟨⟨Z298,Z4060,Z298,Z298⟩,⟨(R Z1097 u30 30),Z5013,(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z1876,Z5627,Z1876,Z1876⟩,⟨(R (R Z2740 u54 54) u61 61),Z6813,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u12 Z456 12),Z4276,(R u12 Z456 12),(R u12 Z456 12)⟩,⟨(R u121 Z1270 121),(R Z5138 u84 84),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u111 (R u71 Z2023 71) 111),Z5759,(R u111 (R u71 Z2023 71) 111),(R u111 (R u71 Z2023 71) 111)⟩,⟨(R u116 (R u108 Z3117 108) 116),Z6977,(R u116 (R u108 Z3117 108) 116),(R u116 (R u108 Z3117 108) 116)⟩⟩,⟨⟨Z687,Z4492,Z687,Z687⟩,⟨(R (R Z1495 u94 94) u125 125),Z5294,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R u111 Z2233 111),Z6034,(R u111 Z2233 111),(R u111 Z2233 111)⟩,⟨Z3505,Z7231,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3776,Z7613,(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z916 u84 84),(R Z4721 u120 120),(R Z916 u84 84),(R Z916 u84 84)⟩,⟨Z1758,(R Z5539 u120 120),Z1758,Z1758⟩,⟨(R u121 Z2548 121),Z6723,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u71 Z329 71),Z4116,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R Z1123 u94 94),Z5045,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z1921,Z5656,Z1921,Z1921⟩,⟨(R u126 Z2806 126),Z6857,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨(R u12 Z497 12),Z4307,(R u12 Z497 12),(R u12 Z497 12)⟩,⟨Z1322,(R Z5170 u84 84),Z1322,Z1322⟩,⟨Z2071,Z5796,Z2071,Z2071⟩,⟨Z3321,Z7045,Z3321,Z3321⟩⟩,⟨⟨(R u7 Z722 7),Z4535,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u91 Z1585 91),Z5341,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u108 (R Z2294 u76 76) 108),Z6138,(R u108 (R Z2294 u76 76) 108),(R u108 (R Z2294 u76 76) 108)⟩,⟨Z3545,Z7299,Z3545,Z3545⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3615,Z7357,(R u1 Z13 1)⟩,⟨Z798,Z4591,Z798,Z798⟩,⟨Z1640,(R Z5370 u120 120),Z1640,Z1640⟩,⟨(R u126 Z2388 126),Z6378,(R u126 Z2388 126),(R u126 Z2388 126)⟩⟩,⟨⟨Z194,Z3829,Z7743,Z194⟩,⟨Z987,Z4935,Z987,Z987⟩,⟨Z1814,Z5591,Z1814,Z1814⟩,⟨Z2613,Z6753,Z2613,Z2613⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z4178 u84 84) u120 120),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u71 Z1167 71),(R Z5081 u84 84),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z1961,(R Z5684 u120 120),Z1961,Z1961⟩,⟨(R u64 Z2886 64),Z6900,(R u64 Z2886 64),(R u64 Z2886 64)⟩⟩,⟨⟨Z620,Z4423,Z620,Z620⟩,⟨(R (R u91 Z1392 91) u123 123),(R Z5205 u120 120),(R (R u91 Z1392 91) u123 123),(R (R u91 Z1392 91) u123 123)⟩,⟨Z2131,(R Z5840 u120 120),Z2131,Z2131⟩,⟨Z3385,Z7102,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3671,Z7490,(R u65 Z30 65)⟩,⟨(R u65 Z840 65),Z4642,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u65 Z1700 65),(R Z5400 u120 120),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u127 (R u111 Z2444 111) 127),Z6510,(R u127 (R u111 Z2444 111) 127),(R u127 (R u111 Z2444 111) 127)⟩⟩,⟨⟨Z286,Z3875,Z286,Z286⟩,⟨Z1064,Z4991,Z1064,Z1064⟩,⟨(R u116 (R u108 Z1852 108) 116),Z5613,(R u116 (R u108 Z1852 108) 116),(R u116 (R u108 Z1852 108) 116)⟩,⟨(R u116 Z2694 116),Z6788,(R u116 Z2694 116),(R u116 Z2694 116)⟩⟩,⟨⟨(R u65 Z422 65),Z4246,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1207,(R Z5121 u84 84),Z1207,Z1207⟩,⟨(R u7 Z1990 7),Z5715,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2962 121),Z6931,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z654,Z4462,Z654,Z654⟩,⟨Z1433,Z5256,Z1433,Z1433⟩,⟨Z2209,Z5962,Z2209,Z2209⟩,⟨Z3447,Z7194,Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3719,Z7541,(R u65 Z62 65)⟩,⟨Z895,Z4687,Z895,Z895⟩,⟨Z1741,Z5516,Z1741,Z1741⟩,⟨(R u57 Z2512 57),Z6670,(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨(R u7 Z315 7),Z4082,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R (R Z1101 u30 30) u54 54),Z5019,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z1895,Z5634,Z1895,Z1895⟩,⟨Z2749,Z6829,Z2749,Z2749⟩⟩,⟨⟨Z476,Z4283,Z476,Z476⟩,⟨(R u121 (R u91 Z1277 91) 121),(R Z5146 u84 84),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2038,(R Z5765 u120 120),Z2038,Z2038⟩,⟨(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),Z6994,(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128)⟩⟩,⟨⟨Z696,(R Z4502 u120 120),Z696,Z696⟩,⟨(R Z1499 u125 125),Z5301,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u108 Z2273 108),Z6062,(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨Z3512,Z7252,Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3783,Z7637,(R u71 (R u65 Z115 65) 71)⟩,⟨Z940,(R Z4904 u84 84),Z940,Z940⟩,⟨Z1762,(R Z5556 u120 120),Z1762,Z1762⟩,⟨Z2560,Z6731,Z2560,Z2560⟩⟩,⟨⟨(R u71 Z333 71),(R Z4128 u84 84),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R Z1128 u94 94),(R Z5057 u84 84),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z1925,Z5663,Z1925,Z1925⟩,⟨(R u126 Z2818 126),Z6868,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u91 Z535 91),Z4375,(R u91 Z535 91),(R u91 Z535 91)⟩,⟨Z1338,(R (R Z5175 u84 84) u120 120),Z1338,Z1338⟩,⟨(R Z2081 u120 120),(R Z5804 u120 120),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨Z3335,Z7054,Z3335,Z3335⟩⟩,⟨⟨(R u111 (R u71 Z740 71) 111),(R Z4544 u120 120),(R u111 (R u71 Z740 71) 111),(R u111 (R u71 Z740 71) 111)⟩,⟨(R u91 Z1591 91),Z5345,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R (R (R Z2319 u46 46) u47 47) u61 61),Z6174,(R (R (R Z2319 u46 46) u47 47) u61 61),(R (R (R Z2319 u46 46) u47 47) u61 61)⟩,⟨Z3551,Z7308,Z3551,Z3551⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3642,Z7400,(R u1 Z17 1)⟩,⟨(R Z805 u76 76),(R Z4612 u120 120),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨(R (R Z1656 u94 94) u128 128),Z5378,(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨(R u126 Z2394 126),Z6406,(R u126 Z2394 126),(R u126 Z2394 126)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3837,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1025,Z4946,Z1025,Z1025⟩,⟨Z1818,(R Z5595 u120 120),Z1818,Z1818⟩,⟨(R Z2634 u52 52),Z6759,(R Z2634 u52 52),(R Z2634 u52 52)⟩⟩,⟨⟨(R u71 Z369 71),(R Z4183 u84 84),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u71 Z1174 71),(R Z5086 u84 84),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z1968,Z5689,Z1968,Z1968⟩,⟨(R (R Z2901 u52 52) u54 54),Z6909,(R (R Z2901 u52 52) u54 54),(R (R Z2901 u52 52) u54 54)⟩⟩,⟨⟨Z628,Z4435,Z628,Z628⟩,⟨(R u12 Z1406 12),Z5233,(R u12 Z1406 12),(R u12 Z1406 12)⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z5847 u120 120),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3422,Z7130,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3679,Z7502,(R u65 Z34 65)⟩,⟨(R u65 Z849 65),Z4655,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1706,Z5408,Z1706,Z1706⟩,⟨(R u64 Z2474 64),Z6542,(R u64 Z2474 64),(R u64 Z2474 64)⟩⟩,⟨⟨Z290,Z3931,Z290,Z290⟩,⟨Z1073,Z4996,Z1073,Z1073⟩,⟨(R u116 (R u108 Z1858 108) 116),Z5618,(R u116 (R u108 Z1858 108) 116),(R u116 (R u108 Z1858 108) 116)⟩,⟨(R (R u116 Z2713 116) u120 120),Z6796,(R (R u116 Z2713 116) u120 120),(R (R u116 Z2713 116) u120 120)⟩⟩,⟨⟨(R u65 Z430 65),Z4263,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R Z1230 u84 84) u120 120),(R Z5125 u84 84),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R u71 Z2010 71),Z5730,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6939,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z4472,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R (R Z1469 u30 30) u61 61),Z5275,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u108 Z2217 108),Z5986,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z3456,Z7204,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3738,Z7581,(R u65 Z66 65)⟩,⟨Z908,Z4702,Z908,Z908⟩,⟨Z1749,Z5522,Z1749,Z1749⟩,⟨(R u57 Z2524 57),Z6715,(R u57 Z2524 57),(R u57 Z2524 57)⟩⟩,⟨⟨(R u71 Z320 71),Z4088,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1106,Z5029,Z1106,Z1106⟩,⟨Z1900,Z5641,Z1900,Z1900⟩,⟨Z2761,Z6840,Z2761,Z2761⟩⟩,⟨⟨Z486,Z4291,Z486,Z486⟩,⟨Z1290,(R Z5153 u84 84),Z1290,Z1290⟩,⟨Z2047,(R Z5776 u120 120),Z2047,Z2047⟩,⟨(R u64 (R u62 Z3276 62) 64),Z7003,(R u64 (R u62 Z3276 62) 64),(R u64 (R u62 Z3276 62) 64)⟩⟩,⟨⟨(R Z703 u94 94),Z4507,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R Z1577 u63 63),Z5327,(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨(R u108 Z2280 108),Z6098,(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨Z3522,Z7266,Z3522,Z3522⟩⟩⟩,⟨⟨⟨Z141,Z3801,Z7681,Z141⟩,⟨(R u91 Z958 91),(R Z4913 u84 84),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨Z1771,(R Z5569 u120 120),Z1771,Z1771⟩,⟨(R (R Z2585 u54 54) u58 58),Z6735,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4142 u84 84),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u7 Z1137 7),(R Z5064 u84 84),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R (R Z1945 u46 46) u54 54),Z5667,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨Z2848,Z6885,Z2848,Z2848⟩⟩,⟨⟨(R u12 Z549 12),Z4383,(R u12 Z549 12),(R u12 Z549 12)⟩,⟨(R u91 Z1369 91),(R Z5185 u84 84),(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨(R u57 Z2089 57),(R Z5811 u120 120),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3352,Z7062,Z3352,Z3352⟩⟩,⟨⟨(R u71 Z748 71),Z4555,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u127 (R u91 Z1597 91) 127),(R Z5349 u120 120),(R u127 (R u91 Z1597 91) 127),(R u127 (R u91 Z1597 91) 127)⟩,⟨(R u111 Z2325 111),Z6194,(R u111 Z2325 111),(R u111 Z2325 111)⟩,⟨Z3568,Z7322,Z3568,Z3568⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3651,Z7445,(R u65 Z21 65)⟩,⟨(R Z809 u76 76),Z4624,(R Z809 u76 76),(R Z809 u76 76)⟩,⟨(R u1 Z1663 1),Z5386,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u111 Z2432 111),Z6426,(R u111 Z2432 111),(R u111 Z2432 111)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3859,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1046,(R Z4976 u120 120),Z1046,Z1046⟩,⟨Z1831,Z5601,Z1831,Z1831⟩,⟨(R u116 Z2643 116),Z6773,(R u116 Z2643 116),(R u116 Z2643 116)⟩⟩,⟨⟨(R u1 Z389 1),Z4207,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1193,(R (R Z5112 u84 84) u120 120),Z1193,Z1193⟩,⟨Z1973,(R Z5695 u120 120),Z1973,Z1973⟩,⟨(R u57 Z2945 57),Z6918,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z644,Z4444,Z644,Z644⟩,⟨(R u12 Z1410 12),Z5240,(R u12 Z1410 12),(R u12 Z1410 12)⟩,⟨Z2167,(R Z5857 u120 120),Z2167,Z2167⟩,⟨Z3428,Z7146,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3696,Z7512,(R u1 Z38 1)⟩,⟨(R u65 Z856 65),(R Z4664 u120 120),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1724,Z5413,Z1724,Z1724⟩,⟨(R u111 (R u108 Z2485 108) 111),Z6582,(R u111 (R u108 Z2485 108) 111),(R u111 (R u108 Z2485 108) 111)⟩⟩,⟨⟨Z294,(R Z4052 u84 84),Z294,Z294⟩,⟨Z1077,Z5002,Z1077,Z1077⟩,⟨(R u116 Z1863 116),(R Z5622 u120 120),(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨(R (R u116 (R Z2717 u84 84) 116) u120 120),Z6807,(R (R u116 (R Z2717 u84 84) 116) u120 120),(R (R u116 (R Z2717 u84 84) 116) u120 120)⟩⟩,⟨⟨(R u12 Z443 12),Z4271,(R u12 Z443 12),(R u12 Z443 12)⟩,⟨Z1235,(R Z5132 u84 84),Z1235,Z1235⟩,⟨(R u111 (R u71 Z2018 71) 111),(R Z5740 u120 120),(R u111 (R u71 Z2018 71) 111),(R u111 (R u71 Z2018 71) 111)⟩,⟨(R u57 Z3021 57),Z6961,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z680,Z4486,Z680,Z680⟩,⟨(R Z1473 u61 61),(R Z5289 u120 120),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨(R u108 Z2224 108),Z6006,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨Z3498,Z7217,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3760,Z7591,(R u65 Z70 65)⟩,⟨(R Z912 u84 84),(R Z4712 u120 120),(R Z912 u84 84),(R Z912 u84 84)⟩,⟨Z1754,Z5527,Z1754,Z1754⟩,⟨(R u121 Z2541 121),Z6719,(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4110 u120 120),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1114,Z5038,Z1114,Z1114⟩,⟨Z1908,Z5648,Z1908,Z1908⟩,⟨(R Z2769 u125 125),Z6847,(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨(R Z490 u76 76),Z4300,(R Z490 u76 76),(R Z490 u76 76)⟩,⟨(R (R Z1313 u30 30) u58 58),(R Z5158 u84 84),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨Z2057,Z5784,Z2057,Z2057⟩,⟨(R u64 (R u62 Z3280 62) 64),Z7026,(R u64 (R u62 Z3280 62) 64),(R u64 (R u62 Z3280 62) 64)⟩⟩,⟨⟨(R u7 Z710 7),Z4518,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1581,Z5335,Z1581,Z1581⟩,⟨(R u108 (R Z2290 u76 76) 108),Z6118,(R u108 (R Z2290 u76 76) 108),(R u108 (R Z2290 u76 76) 108)⟩,⟨Z3530,Z7278,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u12 Z159 12),Z3808,Z7705,(R u12 Z159 12)⟩,⟨Z972,(R (R Z4918 u84 84) u120 120),Z972,Z972⟩,⟨Z1788,(R Z5578 u120 120),Z1788,Z1788⟩,⟨(R u116 Z2590 116),Z6740,(R u116 Z2590 116),(R u116 Z2590 116)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4160 u84 84),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u7 Z1145 7),(R Z5071 u84 84),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R (R Z1950 u46 46) u54 54),Z5673,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R u127 Z2862 127),Z6889,(R u127 Z2862 127),(R u127 Z2862 127)⟩⟩,⟨⟨(R u12 Z557 12),Z4396,(R u12 Z557 12),(R u12 Z557 12)⟩,⟨(R u91 Z1375 91),Z5194,(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨(R u121 Z2115 121),Z5821,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3372,Z7074,Z3372,Z3372⟩⟩,⟨⟨(R u12 Z770 12),Z4567,(R u12 Z770 12),(R u12 Z770 12)⟩,⟨Z1612,Z5355,Z1612,Z1612⟩,⟨(R u111 Z2336 111),Z6294,(R u111 Z2336 111),(R u111 Z2336 111)⟩,⟨Z3591,Z7334,Z3591,Z3591⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3610,Z7347,(R u1 Z6 1)⟩,⟨Z787,(R Z4580 u120 120),Z787,Z787⟩,⟨(R Z1627 u30 30),(R Z5360 u120 120),(R Z1627 u30 30),(R Z1627 u30 30)⟩,⟨(R u126 Z2382 126),Z6366,(R u126 Z2382 126),(R u126 Z2382 126)⟩⟩,⟨⟨(R Z190 u84 84),Z3824,Z7736,(R Z190 u84 84)⟩,⟨Z981,Z4927,Z981,Z981⟩,⟨Z1803,Z5588,Z1803,Z1803⟩,⟨(R u116 Z2602 116),Z6749,(R u116 Z2602 116),(R u116 Z2602 116)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4171 u84 84),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u71 Z1161 71),(R Z5078 u84 84),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z1957,Z5681,Z1957,Z1957⟩,⟨(R u127 Z2868 127),Z6894,(R u127 Z2868 127),(R u127 Z2868 127)⟩⟩,⟨⟨Z599,Z4415,Z599,Z599⟩,⟨(R (R u91 Z1389 91) u123 123),Z5200,(R (R u91 Z1389 91) u123 123),(R (R u91 Z1389 91) u123 123)⟩,⟨(R u121 Z2125 121),Z5833,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3380,Z7085,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3665,Z7463,(R u65 Z27 65)⟩,⟨(R u1 Z823 1),Z4635,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u65 Z1694 65),Z5395,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u127 (R u111 Z2439 111) 127),Z6498,(R u127 (R u111 Z2439 111) 127),(R u127 (R u111 Z2439 111) 127)⟩⟩,⟨⟨Z270,Z3864,Z270,Z270⟩,⟨Z1056,Z4985,Z1056,Z1056⟩,⟨(R u116 Z1847 116),Z5610,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨Z2652,Z6783,Z2652,Z2652⟩⟩,⟨⟨(R u65 Z415 65),Z4235,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1203,(R Z5118 u84 84),Z1203,Z1203⟩,⟨(R u7 Z1981 7),(R Z5705 u120 120),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2952 121),Z6925,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z651,(R Z4458 u120 120),Z651,Z651⟩,⟨(R u91 Z1421 91),Z5250,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2187,(R Z5869 u120 120),Z2187,Z2187⟩,⟨Z3443,Z7182,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3713,Z7523,(R u1 Z43 1)⟩,⟨Z879,Z4679,Z879,Z879⟩,⟨Z1734,Z5512,Z1734,Z1734⟩,⟨(R u108 Z2498 108),Z6634,(R u108 Z2498 108),(R u108 Z2498 108)⟩⟩,⟨⟨(R u7 Z304 7),Z4067,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R (R Z1098 u30 30) u54 54),Z5015,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z1879,(R Z5629 u120 120),Z1879,Z1879⟩,⟨(R (R Z2741 u54 54) u61 61),Z6818,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨Z459,Z4278,Z459,Z459⟩,⟨(R u121 Z1271 121),(R Z5141 u84 84),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2030,Z5762,Z2030,Z2030⟩,⟨(R u126 Z3204 126),Z6982,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z689,Z4495,Z689,Z689⟩,⟨(R (R Z1496 u94 94) u125 125),(R Z5295 u120 120),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R u108 Z2269 108),Z6050,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨Z3506,Z7241,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3778,Z7626,(R u7 (R u1 Z99 1) 7)⟩,⟨Z917,(R Z4722 u120 120),Z917,Z917⟩,⟨Z1759,Z5540,Z1759,Z1759⟩,⟨(R u121 Z2550 121),Z6724,(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4123 u84 84),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R Z1124 u94 94),Z5049,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z1922,Z5659,Z1922,Z1922⟩,⟨(R u126 Z2807 126),Z6858,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u12 Z500 12),Z4308,(R u12 Z500 12),(R u12 Z500 12)⟩,⟨Z1328,(R Z5172 u84 84),Z1328,Z1328⟩,⟨(R Z2077 u120 120),Z5798,(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨Z3325,Z7046,Z3325,Z3325⟩⟩,⟨⟨(R u71 Z733 71),Z4539,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u127 (R u91 Z1586 91) 127),Z5342,(R u127 (R u91 Z1586 91) 127),(R u127 (R u91 Z1586 91) 127)⟩,⟨Z2295,Z6142,Z2295,Z2295⟩,⟨Z3546,Z7300,Z3546,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3620,Z7364,(R u1 Z14 1)⟩,⟨Z799,Z4595,Z799,Z799⟩,⟨Z1649,Z5371,Z1649,Z1649⟩,⟨(R u126 Z2390 126),Z6382,(R u126 Z2390 126),(R u126 Z2390 126)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3830,Z7749,(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z992 u52 52),Z4939,(R Z992 u52 52),(R Z992 u52 52)⟩,⟨Z1815,Z5592,Z1815,Z1815⟩,⟨Z2629,Z6754,Z2629,Z2629⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4179 u84 84) u120 120),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u71 Z1169 71),(R Z5082 u84 84),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z1962,Z5685,Z1962,Z1962⟩,⟨(R u64 Z2887 64),Z6903,(R u64 Z2887 64),(R u64 Z2887 64)⟩⟩,⟨⟨Z621,Z4425,Z621,Z621⟩,⟨(R (R u91 Z1393 91) u123 123),Z5206,(R (R u91 Z1393 91) u123 123),(R (R u91 Z1393 91) u123 123)⟩,⟨Z2136,Z5841,Z2136,Z2136⟩,⟨Z3386,Z7108,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3674,Z7491,(R u65 Z31 65)⟩,⟨(R u65 Z843 65),Z4643,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u65 Z1701 65),Z5401,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u127 (R u111 Z2446 111) 127),Z6514,(R u127 (R u111 Z2446 111) 127),(R u127 (R u111 Z2446 111) 127)⟩⟩,⟨⟨Z287,Z3881,Z287,Z287⟩,⟨Z1067,Z4992,Z1067,Z1067⟩,⟨(R u108 Z1853 108),(R Z5614 u120 120),(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R u116 Z2695 116),Z6793,(R u116 Z2695 116),(R u116 Z2695 116)⟩⟩,⟨⟨(R u65 Z424 65),Z4247,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1210,(R Z5122 u84 84),Z1210,Z1210⟩,⟨(R u7 Z1993 7),(R Z5722 u120 120),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2963 121),Z6932,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z657,Z4463,Z657,Z657⟩,⟨(R (R Z1446 u76 76) u84 84),Z5266,(R (R Z1446 u76 76) u84 84),(R (R Z1446 u76 76) u84 84)⟩,⟨(R (R Z2210 u44 44) u47 47),Z5974,(R (R Z2210 u44 44) u47 47),(R (R Z2210 u44 44) u47 47)⟩,⟨Z3451,Z7195,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3733,Z7547,(R u65 Z63 65)⟩,⟨Z897,Z4688,Z897,Z897⟩,⟨Z1743,(R Z5518 u120 120),Z1743,Z1743⟩,⟨(R u57 Z2518 57),Z6686,(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨(R u7 Z317 7),Z4083,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R (R Z1102 u30 30) u54 54),Z5022,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z1897,(R Z5635 u120 120),Z1897,Z1897⟩,⟨Z2755,Z6831,Z2755,Z2755⟩⟩,⟨⟨Z483,Z4284,Z483,Z483⟩,⟨(R u121 Z1279 121),(R Z5148 u84 84),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2041,Z5766,Z2041,Z2041⟩,⟨(R u127 (R u111 Z3257 111) 127),Z6995,(R u127 (R u111 Z3257 111) 127),(R u127 (R u111 Z3257 111) 127)⟩⟩,⟨⟨(R Z699 u94 94),(R Z4503 u120 120),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1553,Z5305,Z1553,Z1553⟩,⟨(R u108 Z2274 108),Z6066,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z3517,Z7256,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3784,Z7638,(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z941 u27 27),(R Z4905 u84 84),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨Z1763,Z5557,Z1763,Z1763⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z6732,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩⟩,⟨⟨Z334,(R Z4138 u84 84),Z334,Z334⟩,⟨Z1129,(R Z5060 u84 84),Z1129,Z1129⟩,⟨Z1928,Z5664,Z1928,Z1928⟩,⟨(R Z2821 u120 120),Z6869,(R Z2821 u120 120),(R Z2821 u120 120)⟩⟩,⟨⟨(R Z541 u76 76),Z4378,(R Z541 u76 76),(R Z541 u76 76)⟩,⟨(R Z1339 u94 94),(R Z5176 u84 84),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R Z2082 u120 120),Z5805,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨Z3337,Z7058,Z3337,Z3337⟩⟩,⟨⟨(R u71 Z742 71),Z4546,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u127 (R u91 Z1592 91) 127),Z5346,(R u127 (R u91 Z1592 91) 127),(R u127 (R u91 Z1592 91) 127)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6178,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3563,Z7310,Z3563,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3644,Z7401,(R u1 Z18 1)⟩,⟨(R Z806 u76 76),Z4614,(R Z806 u76 76),(R Z806 u76 76)⟩,⟨(R Z1657 u128 128),(R Z5379 u120 120),(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨Z2396,Z6410,Z2396,Z2396⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3841,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1028,Z4948,Z1028,Z1028⟩,⟨Z1819,Z5596,Z1819,Z1819⟩,⟨(R Z2635 u52 52),Z6764,(R Z2635 u52 52),(R Z2635 u52 52)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4184 u84 84),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u71 Z1175 71),(R Z5102 u84 84),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z1969,(R Z5690 u120 120),Z1969,Z1969⟩,⟨(R u57 Z2939 57),Z6910,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z631,Z4439,Z631,Z631⟩,⟨Z1407,Z5235,Z1407,Z1407⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),Z5848,(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,⟨Z3424,Z7132,Z3424,Z3424⟩⟩⟩,⟨⟨⟨Z35,Z3689,Z7504,Z35⟩,⟨(R u65 Z851 65),Z4659,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1712,(R Z5409 u120 120),Z1712,Z1712⟩,⟨(R (R (R Z2476 u44 44) u46 46) u47 47),Z6550,(R (R (R Z2476 u44 44) u46 46) u47 47),(R (R (R Z2476 u44 44) u46 46) u47 47)⟩⟩,⟨⟨Z291,Z3939,Z291,Z291⟩,⟨Z1074,Z4998,Z1074,Z1074⟩,⟨(R u108 Z1859 108),Z5619,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R (R u116 (R Z2714 u84 84) 116) u120 120),Z6798,(R (R u116 (R Z2714 u84 84) 116) u120 120),(R (R u116 (R Z2714 u84 84) 116) u120 120)⟩⟩,⟨⟨(R u65 Z431 65),Z4264,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1231 u84 84) u120 120),(R Z5127 u84 84),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R u111 (R u71 Z2012 71) 111),Z5732,(R u111 (R u71 Z2012 71) 111),(R u111 (R u71 Z2012 71) 111)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6940,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4475,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R (R Z1470 u30 30) u61 61),Z5278,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u108 Z2219 108),Z5990,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z3458,Z7205,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3739,Z7588,(R u65 Z67 65)⟩,⟨Z909,Z4703,Z909,Z909⟩,⟨Z1750,Z5524,Z1750,Z1750⟩,⟨(R u57 Z2525 57),Z6716,(R u57 Z2525 57),(R u57 Z2525 57)⟩⟩,⟨⟨(R u71 Z321 71),Z4091,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1108,(R Z5033 u120 120),Z1108,Z1108⟩,⟨Z1902,(R Z5644 u120 120),Z1902,Z1902⟩,⟨Z2764,Z6841,Z2764,Z2764⟩⟩,⟨⟨(R Z487 u76 76),Z4292,(R Z487 u76 76),(R Z487 u76 76)⟩,⟨(R (R Z1310 u30 30) u58 58),(R (R Z5154 u84 84) u120 120),(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨Z2052,Z5777,Z2052,Z2052⟩,⟨(R u64 (R u62 Z3277 62) 64),Z7011,(R u64 (R u62 Z3277 62) 64),(R u64 (R u62 Z3277 62) 64)⟩⟩,⟨⟨(R Z704 u94 94),Z4508,(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R (R Z1578 u27 27) u63 63),Z5328,(R (R Z1578 u27 27) u63 63),(R (R Z1578 u27 27) u63 63)⟩,⟨(R u108 Z2282 108),Z6102,(R u108 Z2282 108),(R u108 Z2282 108)⟩,⟨Z3524,Z7267,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u12 Z155 12),Z3803,Z7689,(R u12 Z155 12)⟩,⟨(R u91 Z961 91),(R Z4914 u84 84),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨Z1773,Z5570,Z1773,Z1773⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z6737,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4143 u84 84),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u7 Z1139 7),(R Z5066 u84 84),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z1946 u46 46),Z5668,(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R Z2849 u63 63),Z6886,(R Z2849 u63 63),(R Z2849 u63 63)⟩⟩,⟨⟨(R u12 Z551 12),Z4386,(R u12 Z551 12),(R u12 Z551 12)⟩,⟨(R u91 Z1370 91),(R (R Z5187 u84 84) u120 120),(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨(R u57 Z2095 57),Z5812,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3353,Z7063,Z3353,Z3353⟩⟩,⟨⟨(R u111 (R u71 Z749 71) 111),Z4559,(R u111 (R u71 Z749 71) 111),(R u111 (R u71 Z749 71) 111)⟩,⟨(R u127 (R u91 Z1598 91) 127),Z5350,(R u127 (R u91 Z1598 91) 127),(R u127 (R u91 Z1598 91) 127)⟩,⟨Z2330,Z6202,Z2330,Z2330⟩,⟨Z3569,Z7326,Z3569,Z3569⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3653,Z7446,(R u65 Z22 65)⟩,⟨(R Z810 u76 76),Z4626,(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R u1 Z1666 1),(R Z5387 u120 120),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u127 (R u111 Z2433 111) 127),Z6430,(R u127 (R u111 Z2433 111) 127),(R u127 (R u111 Z2433 111) 127)⟩⟩,⟨⟨Z247,Z3860,Z247,Z247⟩,⟨Z1049,Z4979,Z1049,Z1049⟩,⟨(R (R Z1839 u44 44) u52 52),(R Z5605 u120 120),(R (R Z1839 u44 44) u52 52),(R (R Z1839 u44 44) u52 52)⟩,⟨(R u116 Z2645 116),Z6774,(R u116 Z2645 116),(R u116 Z2645 116)⟩⟩,⟨⟨(R u1 Z392 1),Z4211,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1194,(R Z5113 u84 84),Z1194,Z1194⟩,⟨Z1974,Z5696,Z1974,Z1974⟩,⟨(R u57 Z2946 57),Z6919,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z646,Z4446,Z646,Z646⟩,⟨(R u12 Z1411 12),Z5241,(R u12 Z1411 12),(R u12 Z1411 12)⟩,⟨Z2171,Z5858,Z2171,Z2171⟩,⟨Z3433,Z7147,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3707,Z7514,(R u1 Z39 1)⟩,⟨Z859,Z4666,Z859,Z859⟩,⟨Z1725,(R Z5415 u120 120),Z1725,Z1725⟩,⟨(R u111 (R u108 Z2487 108) 111),Z6602,(R u111 (R u108 Z2487 108) 111),(R u111 (R u108 Z2487 108) 111)⟩⟩,⟨⟨Z295,Z4056,Z295,Z295⟩,⟨Z1079,Z5005,Z1079,Z1079⟩,⟨(R u116 (R u108 Z1864 108) 116),Z5623,(R u116 (R u108 Z1864 108) 116),(R u116 (R u108 Z1864 108) 116)⟩,⟨(R (R u116 (R Z2718 u84 84) 116) u120 120),Z6808,(R (R u116 (R Z2718 u84 84) 116) u120 120),(R (R u116 (R Z2718 u84 84) 116) u120 120)⟩⟩,⟨⟨(R u12 Z452 12),Z4272,(R u12 Z452 12),(R u12 Z452 12)⟩,⟨(R u57 Z1242 57),(R Z5134 u84 84),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u71 Z2019 71),Z5741,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z3032 57),Z6965,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z682,Z4487,Z682,Z682⟩,⟨Z1484,Z5290,Z1484,Z1484⟩,⟨(R u111 Z2226 111),Z6010,(R u111 Z2226 111),(R u111 Z2226 111)⟩,⟨Z3500,Z7220,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3762,Z7592,(R u65 Z71 65)⟩,⟨(R Z913 u84 84),Z4714,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1755,Z5528,Z1755,Z1755⟩,⟨(R u121 Z2542 121),Z6720,(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4111 u120 120),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1115,(R Z5039 u120 120),Z1115,Z1115⟩,⟨Z1914,(R Z5650 u120 120),Z1914,Z1914⟩,⟨(R Z2770 u125 125),Z6849,(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨Z491,(R Z4303 u120 120),Z491,Z491⟩,⟨(R (R Z1314 u30 30) u58 58),(R (R Z5162 u84 84) u120 120),(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨Z2058,(R Z5786 u120 120),Z2058,Z2058⟩,⟨Z3317,Z7030,Z3317,Z3317⟩⟩,⟨⟨(R u7 Z713 7),Z4527,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1582,(R Z5337 u120 120),Z1582,Z1582⟩,⟨(R u108 (R Z2291 u76 76) 108),Z6122,(R u108 (R Z2291 u76 76) 108),(R u108 (R Z2291 u76 76) 108)⟩,⟨Z3531,Z7293,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u12 Z161 12),Z3809,Z7706,(R u12 Z161 12)⟩,⟨Z973,(R Z4919 u84 84),Z973,Z973⟩,⟨Z1790,Z5579,Z1790,Z1790⟩,⟨Z2593,Z6741,Z2593,Z2593⟩⟩,⟨⟨(R u7 Z342 7),(R Z4162 u84 84),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u7 Z1146 7),(R Z5074 u84 84),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z1951,Z5674,Z1951,Z1951⟩,⟨Z2863,Z6890,Z2863,Z2863⟩⟩,⟨⟨(R u12 Z558 12),Z4408,(R u12 Z558 12),(R u12 Z558 12)⟩,⟨(R u91 Z1378 91),Z5195,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u121 Z2117 121),(R Z5825 u120 120),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3373,Z7075,Z3373,Z3373⟩⟩,⟨⟨(R u12 Z771 12),Z4571,(R u12 Z771 12),(R u12 Z771 12)⟩,⟨Z1614,Z5356,Z1614,Z1614⟩,⟨Z2339,Z6310,Z2339,Z2339⟩,⟨Z3593,Z7336,Z3593,Z3593⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3611,Z7355,(R u1 Z7 1)⟩,⟨Z788,Z4582,Z788,Z788⟩,⟨Z1637,Z5361,Z1637,Z1637⟩,⟨(R u126 Z2384 126),Z6370,(R u126 Z2384 126),(R u126 Z2384 126)⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),Z3825,Z7741,(R (R Z191 u76 76) u84 84)⟩,⟨Z982,Z4930,Z982,Z982⟩,⟨Z1805,Z5589,Z1805,Z1805⟩,⟨Z2605,Z6750,Z2605,Z2605⟩⟩,⟨⟨(R u71 Z363 71),(R Z4172 u84 84),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u71 Z1163 71),(R Z5079 u84 84),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z1959,Z5682,Z1959,Z1959⟩,⟨(R u127 Z2869 127),Z6895,(R u127 Z2869 127),(R u127 Z2869 127)⟩⟩,⟨⟨Z609,Z4416,Z609,Z609⟩,⟨(R (R u91 Z1390 91) u123 123),Z5201,(R (R u91 Z1390 91) u123 123),(R (R u91 Z1390 91) u123 123)⟩,⟨(R u121 Z2126 121),(R Z5835 u120 120),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3382,Z7090,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3668,Z7469,(R u65 Z28 65)⟩,⟨(R u1 Z825 1),(R Z4639 u120 120),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u65 Z1695 65),Z5397,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u127 (R u111 Z2441 111) 127),Z6502,(R u127 (R u111 Z2441 111) 127),(R u127 (R u111 Z2441 111) 127)⟩⟩,⟨⟨Z284,Z3866,Z284,Z284⟩,⟨Z1058,(R Z4988 u120 120),Z1058,Z1058⟩,⟨(R u108 Z1849 108),Z5611,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨Z2655,Z6785,Z2655,Z2655⟩⟩,⟨⟨(R u65 Z418 65),Z4239,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1205,(R Z5119 u84 84),Z1205,Z1205⟩,⟨(R u7 Z1984 7),Z5709,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z2953 121),Z6926,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z652,(R Z4459 u120 120),Z652,Z652⟩,⟨(R u91 Z1424 91),Z5251,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2189,Z5954,Z2189,Z2189⟩,⟨Z3445,Z7188,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3715,Z7524,(R u1 Z44 1)⟩,⟨Z882,(R Z4683 u120 120),Z882,Z882⟩,⟨Z1735,Z5514,Z1735,Z1735⟩,⟨Z2507,Z6650,Z2507,Z2507⟩⟩,⟨⟨(R u7 Z310 7),Z4071,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R Z1099 u54 54),Z5017,(R Z1099 u54 54),(R Z1099 u54 54)⟩,⟨Z1893,Z5630,Z1893,Z1893⟩,⟨(R (R Z2743 u54 54) u61 61),Z6821,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨Z472,Z4279,Z472,Z472⟩,⟨(R u121 (R u91 Z1274 91) 121),(R Z5142 u84 84),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2035,Z5763,Z2035,Z2035⟩,⟨(R u126 Z3205 126),Z6986,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z691,Z4499,Z691,Z691⟩,⟨(R (R Z1497 u94 94) u125 125),Z5296,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R u108 Z2270 108),Z6054,(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨Z3508,Z7243,Z3508,Z3508⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3780,Z7633,(R u7 (R u1 Z100 1) 7)⟩,⟨Z921,(R Z4723 u120 120),Z921,Z921⟩,⟨Z1760,Z5543,Z1760,Z1760⟩,⟨(R u121 Z2551 121),Z6725,(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4126 u84 84),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1126 u94 94),Z5052,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z1923,(R Z5660 u120 120),Z1923,Z1923⟩,⟨(R u126 Z2815 126),Z6863,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R Z519 u27 27),Z4370,(R Z519 u27 27),(R Z519 u27 27)⟩,⟨(R Z1336 u94 94),(R Z5173 u84 84),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2078,(R Z5799 u120 120),Z2078,Z2078⟩,⟨Z3326,Z7048,Z3326,Z3326⟩⟩,⟨⟨(R u71 Z736 71),Z4540,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u127 Z1588 127),Z5343,(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨(R (R (R Z2316 u46 46) u47 47) u61 61),Z6150,(R (R (R Z2316 u46 46) u47 47) u61 61),(R (R (R Z2316 u46 46) u47 47) u61 61)⟩,⟨Z3547,Z7301,Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3632,Z7391,(R u1 Z15 1)⟩,⟨Z800,Z4603,Z800,Z800⟩,⟨(R (R Z1654 u94 94) u128 128),Z5374,(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨(R u126 Z2391 126),Z6398,(R u126 Z2391 126),(R u126 Z2391 126)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3833,Z7754,(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z996 u52 52),Z4944,(R Z996 u52 52),(R Z996 u52 52)⟩,⟨Z1816,Z5593,Z1816,Z1816⟩,⟨Z2632,Z6756,Z2632,Z2632⟩⟩,⟨⟨(R u71 Z367 71),(R (R Z4180 u84 84) u120 120),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u71 Z1171 71),(R Z5083 u84 84),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z1963,Z5687,Z1963,Z1963⟩,⟨Z2888,Z6905,Z2888,Z2888⟩⟩,⟨⟨Z625,Z4427,Z625,Z625⟩,⟨Z1394,Z5223,Z1394,Z1394⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),(R Z5844 u120 120),(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,⟨Z3388,Z7118,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3675,Z7494,(R u65 Z32 65)⟩,⟨(R u65 Z845 65),Z4644,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u65 Z1703 65),(R Z5405 u120 120),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u111 Z2449 111),Z6530,(R u111 Z2449 111),(R u111 Z2449 111)⟩⟩,⟨⟨Z288,Z3899,Z288,Z288⟩,⟨Z1070,Z4994,Z1070,Z1070⟩,⟨(R u116 Z1854 116),Z5615,(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u116 Z2700 116),Z6794,(R u116 Z2700 116),(R u116 Z2700 116)⟩⟩,⟨⟨(R u65 Z427 65),Z4248,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1222,(R Z5123 u84 84),Z1222,Z1222⟩,⟨(R u7 Z1996 7),Z5723,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R (R u121 Z2964 121) u123 123) u125 125),Z6936,(R (R (R u121 Z2964 121) u123 123) u125 125),(R (R (R u121 Z2964 121) u123 123) u125 125)⟩⟩,⟨⟨Z663,Z4464,Z663,Z663⟩,⟨Z1447,Z5271,Z1447,Z1447⟩,⟨(R (R Z2212 u44 44) u47 47),Z5978,(R (R Z2212 u44 44) u47 47),(R (R Z2212 u44 44) u47 47)⟩,⟨Z3454,Z7197,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3735,Z7568,(R u65 Z64 65)⟩,⟨Z899,Z4695,Z899,Z899⟩,⟨Z1744,Z5519,Z1744,Z1744⟩,⟨(R u57 Z2521 57),Z6713,(R u57 Z2521 57),(R u57 Z2521 57)⟩⟩,⟨⟨(R u71 Z318 71),Z4086,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1103,(R Z5026 u120 120),Z1103,Z1103⟩,⟨Z1898,Z5636,Z1898,Z1898⟩,⟨Z2757,Z6832,Z2757,Z2757⟩⟩,⟨⟨Z484,Z4287,Z484,Z484⟩,⟨(R u121 Z1280 121),(R Z5149 u84 84),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2042,(R Z5771 u120 120),Z2042,Z2042⟩,⟨(R (R u127 (R (R Z3259 u123 123) u125 125) 127) u128 128),Z6996,(R (R u127 (R (R Z3259 u123 123) u125 125) 127) u128 128),(R (R u127 (R (R Z3259 u123 123) u125 125) 127) u128 128)⟩⟩,⟨⟨(R Z701 u94 94),(R Z4504 u120 120),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨Z1556,Z5308,Z1556,Z1556⟩,⟨(R u108 Z2276 108),Z6074,(R u108 Z2276 108),(R u108 Z2276 108)⟩,⟨Z3519,Z7258,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3786,Z7646,(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z942 u27 27),(R Z4908 u84 84),(R Z942 u27 27),(R Z942 u27 27)⟩,⟨Z1764,(R Z5563 u120 120),Z1764,Z1764⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z6733,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4139 u84 84),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u7 Z1132 7),(R Z5061 u84 84),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1931,Z5665,Z1931,Z1931⟩,⟨Z2825,Z6877,Z2825,Z2825⟩⟩,⟨⟨(R u12 Z547 12),Z4379,(R u12 Z547 12),(R u12 Z547 12)⟩,⟨(R Z1340 u94 94),(R (R Z5180 u84 84) u120 120),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨Z2083,(R Z5808 u120 120),Z2083,Z2083⟩,⟨Z3341,Z7060,Z3341,Z3341⟩⟩,⟨⟨(R u71 Z745 71),Z4547,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u127 Z1594 127),Z5347,(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨(R (R Z2321 u47 47) u61 61),Z6182,(R (R Z2321 u47 47) u61 61),(R (R Z2321 u47 47) u61 61)⟩,⟨Z3564,Z7314,Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3645,Z7412,(R u65 Z19 65)⟩,⟨(R Z807 u76 76),Z4615,(R Z807 u76 76),(R Z807 u76 76)⟩,⟨(R (R Z1658 u94 94) u128 128),Z5380,(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨(R u111 Z2428 111),Z6418,(R u111 Z2428 111),(R u111 Z2428 111)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3854,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1032,(R Z4949 u120 120),Z1032,Z1032⟩,⟨Z1822,Z5598,Z1822,Z1822⟩,⟨(R u116 Z2640 116),Z6769,(R u116 Z2640 116),(R u116 Z2640 116)⟩⟩,⟨⟨Z386,Z4191,Z386,Z386⟩,⟨Z1182,(R Z5107 u84 84),Z1182,Z1182⟩,⟨Z1971,Z5691,Z1971,Z1971⟩,⟨(R u57 Z2940 57),Z6911,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z632,Z4442,Z632,Z632⟩,⟨(R u12 Z1408 12),Z5237,(R u12 Z1408 12),(R u12 Z1408 12)⟩,⟨(R u108 Z2164 108),(R Z5850 u120 120),(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨Z3425,Z7136,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3690,Z7506,(R u1 Z36 1)⟩,⟨(R u65 Z853 65),(R Z4662 u120 120),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1720,Z5410,Z1720,Z1720⟩,⟨(R u111 (R u108 Z2481 108) 111),Z6570,(R u111 (R u108 Z2481 108) 111),(R u111 (R u108 Z2481 108) 111)⟩⟩,⟨⟨Z292,Z3947,Z292,Z292⟩,⟨Z1075,(R Z4999 u120 120),Z1075,Z1075⟩,⟨(R u116 Z1860 116),Z5620,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R (R u116 (R Z2715 u84 84) 116) u120 120),Z6799,(R (R u116 (R Z2715 u84 84) 116) u120 120),(R (R u116 (R Z2715 u84 84) 116) u120 120)⟩⟩,⟨⟨Z436,Z4267,Z436,Z436⟩,⟨(R (R Z1233 u84 84) u120 120),(R Z5128 u84 84),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R u71 Z2013 71),(R Z5735 u120 120),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6941,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z4476,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z5282 u120 120),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R u111 (R u108 Z2220 108) 111),Z5998,(R u111 (R u108 Z2220 108) 111),(R u111 (R u108 Z2220 108) 111)⟩,⟨Z3472,Z7208,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3741,Z7589,(R u65 Z68 65)⟩,⟨Z910,Z4704,Z910,Z910⟩,⟨Z1752,Z5525,Z1752,Z1752⟩,⟨(R u121 Z2535 121),Z6717,(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨(R u71 Z322 71),Z4094,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1109,Z5034,Z1109,Z1109⟩,⟨Z1903,Z5645,Z1903,Z1903⟩,⟨(R Z2766 u125 125),Z6842,(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨(R Z488 u76 76),Z4298,(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R (R Z1311 u30 30) u58 58),(R Z5155 u84 84),(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨Z2053,Z5781,Z2053,Z2053⟩,⟨(R u64 (R u62 Z3278 62) 64),Z7016,(R u64 (R u62 Z3278 62) 64),(R u64 (R u62 Z3278 62) 64)⟩⟩,⟨⟨Z705,Z4515,Z705,Z705⟩,⟨(R (R Z1579 u27 27) u63 63),Z5329,(R (R Z1579 u27 27) u63 63),(R (R Z1579 u27 27) u63 63)⟩,⟨(R u108 Z2285 108),Z6110,(R u108 Z2285 108),(R u108 Z2285 108)⟩,⟨Z3527,Z7272,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u12 Z156 12),Z3805,Z7690,(R u12 Z156 12)⟩,⟨(R Z966 u84 84),(R Z4915 u84 84),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1779,(R Z5574 u120 120),Z1779,Z1779⟩,⟨(R u116 Z2587 116),Z6738,(R u116 Z2587 116),(R u116 Z2587 116)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4144 u84 84),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u7 Z1141 7),(R Z5067 u84 84),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R Z1948 u46 46) u54 54),(R Z5669 u120 120),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R Z2850 u63 63),Z6887,(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨(R u12 Z552 12),Z4390,(R u12 Z552 12),(R u12 Z552 12)⟩,⟨(R u91 Z1372 91),(R Z5188 u84 84),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨(R u57 Z2097 57),(R Z5814 u120 120),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3357,Z7068,Z3357,Z3357⟩⟩,⟨⟨(R u111 (R u71 Z751 71) 111),Z4563,(R u111 (R u71 Z751 71) 111),(R u111 (R u71 Z751 71) 111)⟩,⟨Z1606,Z5352,Z1606,Z1606⟩,⟨(R u111 Z2332 111),Z6206,(R u111 Z2332 111),(R u111 Z2332 111)⟩,⟨Z3570,Z7332,Z3570,Z3570⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3656,Z7448,(R u65 Z23 65)⟩,⟨Z811,Z4627,Z811,Z811⟩,⟨(R u1 Z1672 1),Z5388,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u127 (R u111 Z2435 111) 127),Z6446,(R u127 (R u111 Z2435 111) 127),(R u127 (R u111 Z2435 111) 127)⟩⟩,⟨⟨Z267,Z3861,Z267,Z267⟩,⟨Z1051,Z4981,Z1051,Z1051⟩,⟨(R (R Z1844 u44 44) u52 52),Z5606,(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,⟨(R u116 Z2646 116),Z6779,(R u116 Z2646 116),(R u116 Z2646 116)⟩⟩,⟨⟨(R u1 Z398 1),Z4223,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1195,(R Z5115 u84 84),Z1195,Z1195⟩,⟨Z1975,(R Z5699 u120 120),Z1975,Z1975⟩,⟨(R u57 Z2947 57),Z6920,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z647,Z4448,Z647,Z647⟩,⟨Z1412,(R Z5244 u120 120),Z1412,Z1412⟩,⟨(R u108 Z2173 108),(R Z5860 u120 120),(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨Z3434,Z7153,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3708,Z7515,(R u1 Z40 1)⟩,⟨Z864,Z4667,Z864,Z864⟩,⟨Z1726,Z5509,Z1726,Z1726⟩,⟨(R u111 Z2489 111),Z6606,(R u111 Z2489 111),(R u111 Z2489 111)⟩⟩,⟨⟨Z296,Z4058,Z296,Z296⟩,⟨Z1082,(R Z5009 u120 120),Z1082,Z1082⟩,⟨Z1871,Z5625,Z1871,Z1871⟩,⟨Z2719,Z6810,Z2719,Z2719⟩⟩,⟨⟨(R u12 Z453 12),Z4274,(R u12 Z453 12),(R u12 Z453 12)⟩,⟨(R u121 (R u91 Z1265 91) 121),(R (R Z5135 u84 84) u120 120),(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨(R u111 (R u71 Z2021 71) 111),Z5745,(R u111 (R u71 Z2021 71) 111),(R u111 (R u71 Z2021 71) 111)⟩,⟨Z3071,Z6972,Z3071,Z3071⟩⟩,⟨⟨Z683,Z4488,Z683,Z683⟩,⟨Z1487,Z5292,Z1487,Z1487⟩,⟨(R u111 Z2228 111),Z6026,(R u111 Z2228 111),(R u111 Z2228 111)⟩,⟨Z3501,Z7222,Z3501,Z3501⟩⟩⟩,⟨⟨⟨Z87,Z3763,Z7596,Z87⟩,⟨(R Z914 u84 84),Z4715,(R Z914 u84 84),(R Z914 u84 84)⟩,⟨Z1756,(R Z5529 u120 120),Z1756,Z1756⟩,⟨(R u121 Z2544 121),Z6721,(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨(R u71 Z327 71),Z4114,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1118,Z5040,Z1118,Z1118⟩,⟨Z1919,Z5653,Z1919,Z1919⟩,⟨(R Z2771 u125 125),Z6851,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R Z492 u76 76),(R Z4304 u120 120),(R Z492 u76 76),(R Z492 u76 76)⟩,⟨Z1316,(R Z5165 u84 84),Z1316,Z1316⟩,⟨Z2067,(R Z5793 u120 120),Z2067,Z2067⟩,⟨Z3318,Z7038,Z3318,Z3318⟩⟩,⟨⟨(R u7 Z716 7),Z4531,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u127 Z1583 127),Z5338,(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨(R u108 (R Z2292 u76 76) 108),Z6126,(R u108 (R Z2292 u76 76) 108),(R u108 (R Z2292 u76 76) 108)⟩,⟨Z3533,Z7295,Z3533,Z3533⟩⟩⟩,⟨⟨⟨Z164,Z3818,Z7707,Z164⟩,⟨Z975,Z4921,Z975,Z975⟩,⟨Z1791,Z5582,Z1791,Z1791⟩,⟨Z2596,Z6742,Z2596,Z2596⟩⟩,⟨⟨(R u7 Z343 7),(R Z4164 u84 84),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u7 Z1148 7),(R Z5075 u84 84),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z1953,(R Z5677 u120 120),Z1953,Z1953⟩,⟨Z2864,Z6891,Z2864,Z2864⟩⟩,⟨⟨(R u12 Z560 12),(R Z4411 u120 120),(R u12 Z560 12),(R u12 Z560 12)⟩,⟨(R u91 Z1379 91),Z5197,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u121 Z2119 121),Z5826,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3375,Z7076,Z3375,Z3375⟩⟩,⟨⟨Z774,Z4575,Z774,Z774⟩,⟨(R u64 Z1615 64),Z5357,(R u64 Z1615 64),(R u64 Z1615 64)⟩,⟨(R Z2346 u125 125),Z6350,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3594,Z7337,Z3594,Z3594⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3613,Z7356,(R u1 Z12 1)⟩,⟨Z794,Z4583,Z794,Z794⟩,⟨Z1638,Z5363,Z1638,Z1638⟩,⟨(R u126 Z2386 126),Z6374,(R u126 Z2386 126),(R u126 Z2386 126)⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),Z3827,Z7742,(R (R Z192 u76 76) u84 84)⟩,⟨Z984,Z4931,Z984,Z984⟩,⟨Z1813,Z5590,Z1813,Z1813⟩,⟨Z2611,Z6751,Z2611,Z2611⟩⟩,⟨⟨(R u71 Z364 71),(R Z4176 u84 84),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u71 Z1165 71),(R Z5080 u84 84),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z1960,Z5683,Z1960,Z1960⟩,⟨(R Z2874 u120 120),Z6896,(R Z2874 u120 120),(R Z2874 u120 120)⟩⟩,⟨⟨Z615,Z4422,Z615,Z615⟩,⟨(R (R u91 Z1391 91) u123 123),Z5203,(R (R u91 Z1391 91) u123 123),(R (R u91 Z1391 91) u123 123)⟩,⟨(R u121 Z2128 121),Z5839,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3384,Z7097,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3670,Z7482,(R u65 Z29 65)⟩,⟨(R u1 Z827 1),(R Z4640 u120 120),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u65 Z1698 65),Z5399,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u127 (R u111 Z2443 111) 127),Z6506,(R u127 (R u111 Z2443 111) 127),(R u127 (R u111 Z2443 111) 127)⟩⟩,⟨⟨Z285,Z3868,Z285,Z285⟩,⟨Z1060,Z4989,Z1060,Z1060⟩,⟨(R u116 Z1850 116),Z5612,(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R Z2665 u123 123),Z6786,(R Z2665 u123 123),(R Z2665 u123 123)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4243 u120 120),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1206,(R Z5120 u84 84),Z1206,Z1206⟩,⟨(R u7 Z1987 7),(R Z5714 u120 120),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2961 121),Z6927,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z653,(R Z4460 u120 120),Z653,Z653⟩,⟨(R u91 Z1427 91),(R Z5255 u120 120),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2204,Z5958,Z2204,Z2204⟩,⟨Z3446,Z7192,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3716,Z7526,(R u1 Z45 1)⟩,⟨Z887,Z4686,Z887,Z887⟩,⟨Z1740,Z5515,Z1740,Z1740⟩,⟨(R u57 Z2509 57),Z6654,(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨(R u7 Z314 7),Z4078,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z5018 u120 120),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z1894,Z5632,Z1894,Z1894⟩,⟨(R (R Z2744 u54 54) u61 61),Z6822,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨Z473,Z4282,Z473,Z473⟩,⟨(R u121 (R u91 Z1276 91) 121),(R (R Z5145 u84 84) u120 120),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2036,Z5764,Z2036,Z2036⟩,⟨(R u126 Z3207 126),Z6993,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z693,Z4500,Z693,Z693⟩,⟨(R (R Z1498 u94 94) u125 125),(R Z5300 u120 120),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R u108 Z2271 108),Z6058,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨Z3509,Z7250,Z3509,Z3509⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3782,Z7635,(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z938 u27 27),(R Z4724 u120 120),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨Z1761,(R Z5548 u120 120),Z1761,Z1761⟩,⟨Z2556,Z6726,Z2556,Z2556⟩⟩,⟨⟨(R u71 Z332 71),(R Z4127 u84 84),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1127 u94 94),(R Z5054 u120 120),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z1924,Z5661,Z1924,Z1924⟩,⟨(R u126 Z2816 126),Z6864,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u91 Z531 91),Z4371,(R u91 Z531 91),(R u91 Z531 91)⟩,⟨(R Z1337 u94 94),(R Z5174 u84 84),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R Z2079 u120 120),Z5800,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨Z3328,Z7053,Z3328,Z3328⟩⟩,⟨⟨(R u71 Z739 71),(R Z4543 u120 120),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u127 Z1589 127),Z5344,(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨(R (R (R Z2318 u46 46) u47 47) u61 61),Z6166,(R (R (R Z2318 u46 46) u47 47) u61 61),(R (R (R Z2318 u46 46) u47 47) u61 61)⟩,⟨Z3550,Z7302,Z3550,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3635,Z7398,(R u1 Z16 1)⟩,⟨Z804,(R Z4610 u120 120),Z804,Z804⟩,⟨(R (R Z1655 u94 94) u128 128),Z5376,(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨(R u126 Z2393 126),Z6402,(R u126 Z2393 126),(R u126 Z2393 126)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3835,Z7826,(R u7 (R u1 Z206 1) 7)⟩,⟨Z1023,Z4945,Z1023,Z1023⟩,⟨Z1817,Z5594,Z1817,Z1817⟩,⟨Z2633,Z6757,Z2633,Z2633⟩⟩,⟨⟨(R u71 Z368 71),(R Z4182 u84 84),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u71 Z1172 71),(R (R Z5085 u84 84) u120 120),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z1966,Z5688,Z1966,Z1966⟩,⟨(R u64 Z2898 64),Z6906,(R u64 Z2898 64),(R u64 Z2898 64)⟩⟩,⟨⟨Z626,Z4431,Z626,Z626⟩,⟨Z1405,(R Z5232 u120 120),Z1405,Z1405⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),Z5845,(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,⟨Z3390,Z7129,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3677,Z7501,(R u65 Z33 65)⟩,⟨(R u65 Z847 65),Z4651,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u65 Z1704 65),Z5406,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2454,Z6538,Z2454,Z2454⟩⟩,⟨⟨Z289,(R Z3903 u84 84),Z289,Z289⟩,⟨Z1072,Z4995,Z1072,Z1072⟩,⟨(R u116 Z1856 116),Z5617,(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨(R u116 Z2706 116),Z6795,(R u116 Z2706 116),(R u116 Z2706 116)⟩⟩,⟨⟨(R u65 Z428 65),Z4262,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1229 u84 84),(R (R Z5124 u84 84) u120 120),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u71 Z2007 71),(R Z5729 u120 120),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6938,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z4471,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1461,(R Z5274 u120 120),Z1461,Z1461⟩,⟨(R u111 (R u108 Z2216 108) 111),Z5982,(R u111 (R u108 Z2216 108) 111),(R u111 (R u108 Z2216 108) 111)⟩,⟨Z3455,Z7203,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3737,Z7578,(R u65 Z65 65)⟩,⟨Z907,(R Z4699 u120 120),Z907,Z907⟩,⟨Z1746,Z5521,Z1746,Z1746⟩,⟨(R u57 Z2522 57),Z6714,(R u57 Z2522 57),(R u57 Z2522 57)⟩⟩,⟨⟨(R u71 Z319 71),Z4087,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1105,Z5027,Z1105,Z1105⟩,⟨Z1899,(R Z5640 u120 120),Z1899,Z1899⟩,⟨Z2758,Z6834,Z2758,Z2758⟩⟩,⟨⟨Z485,Z4288,Z485,Z485⟩,⟨Z1288,(R Z5151 u84 84),Z1288,Z1288⟩,⟨Z2044,Z5772,Z2044,Z2044⟩,⟨(R u64 (R u62 Z3275 62) 64),Z7000,(R u64 (R u62 Z3275 62) 64),(R u64 (R u62 Z3275 62) 64)⟩⟩,⟨⟨(R Z702 u94 94),Z4506,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R Z1574 u27 27),(R Z5310 u120 120),(R Z1574 u27 27),(R Z1574 u27 27)⟩,⟨(R u108 Z2279 108),Z6082,(R u108 Z2279 108),(R u108 Z2279 108)⟩,⟨Z3521,Z7265,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3789,Z7647,(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z943 u27 27),(R Z4911 u84 84),(R Z943 u27 27),(R Z943 u27 27)⟩,⟨Z1765,Z5564,Z1765,Z1765⟩,⟨(R (R Z2584 u52 52) u58 58),Z6734,(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4140 u84 84),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u7 Z1135 7),(R Z5063 u84 84),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1937,Z5666,Z1937,Z1937⟩,⟨Z2826,Z6884,Z2826,Z2826⟩⟩,⟨⟨(R u12 Z548 12),Z4380,(R u12 Z548 12),(R u12 Z548 12)⟩,⟨(R u91 Z1368 91),(R Z5181 u84 84),(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨(R u57 Z2086 57),Z5809,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3351,Z7061,Z3351,Z3351⟩⟩,⟨⟨(R u111 (R u71 Z746 71) 111),Z4548,(R u111 (R u71 Z746 71) 111),(R u111 (R u71 Z746 71) 111)⟩,⟨(R u127 Z1595 127),Z5348,(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨(R u111 Z2322 111),Z6190,(R u111 Z2322 111),(R u111 Z2322 111)⟩,⟨Z3566,Z7320,Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3649,Z7413,(R u65 Z20 65)⟩,⟨Z808,Z4623,Z808,Z808⟩,⟨Z1659,Z5382,Z1659,Z1659⟩,⟨(R u127 (R u111 Z2430 111) 127),Z6422,(R u127 (R u111 Z2430 111) 127),(R u127 (R u111 Z2430 111) 127)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3858,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1044,Z4950,Z1044,Z1044⟩,⟨Z1825,Z5599,Z1825,Z1825⟩,⟨(R u116 Z2642 116),Z6772,(R u116 Z2642 116),(R u116 Z2642 116)⟩⟩,⟨⟨Z387,Z4203,Z387,Z387⟩,⟨Z1183,(R Z5111 u84 84),Z1183,Z1183⟩,⟨Z1972,Z5694,Z1972,Z1972⟩,⟨(R u57 Z2941 57),Z6912,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z635,Z4443,Z635,Z635⟩,⟨Z1409,Z5238,Z1409,Z1409⟩,⟨(R u108 Z2166 108),Z5855,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨Z3427,Z7145,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3691,Z7507,(R u1 Z37 1)⟩,⟨(R u65 Z854 65),(R Z4663 u120 120),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1723,(R Z5412 u120 120),Z1723,Z1723⟩,⟨(R u111 Z2484 111),Z6574,(R u111 Z2484 111),(R u111 Z2484 111)⟩⟩,⟨⟨Z293,Z3967,Z293,Z293⟩,⟨Z1076,Z5000,Z1076,Z1076⟩,⟨(R u116 (R u108 Z1861 108) 116),Z5621,(R u116 (R u108 Z1861 108) 116),(R u116 (R u108 Z1861 108) 116)⟩,⟨(R u116 (R Z2716 u84 84) 116),Z6801,(R u116 (R Z2716 u84 84) 116),(R u116 (R Z2716 u84 84) 116)⟩⟩,⟨⟨Z440,Z4270,Z440,Z440⟩,⟨(R (R Z1234 u84 84) u120 120),(R Z5130 u84 84),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R u71 Z2016 71),Z5736,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z3020 57),Z6949,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z679,Z4484,Z679,Z679⟩,⟨(R (R Z1472 u30 30) u61 61),Z5283,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u111 (R u108 Z2222 108) 111),Z6002,(R u111 (R u108 Z2222 108) 111),(R u111 (R u108 Z2222 108) 111)⟩,⟨Z3488,Z7210,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3756,Z7590,(R u65 Z69 65)⟩,⟨(R Z911 u84 84),(R Z4711 u120 120),(R Z911 u84 84),(R Z911 u84 84)⟩,⟨Z1753,Z5526,Z1753,Z1753⟩,⟨(R u121 Z2538 121),Z6718,(R u121 Z2538 121),(R u121 Z2538 121)⟩⟩,⟨⟨(R u71 Z324 71),Z4095,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1112,Z5036,Z1112,Z1112⟩,⟨Z1905,(R Z5647 u120 120),Z1905,Z1905⟩,⟨(R Z2767 u125 125),Z6843,(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨(R Z489 u76 76),Z4299,(R Z489 u76 76),(R Z489 u76 76)⟩,⟨(R Z1312 u58 58),(R Z5157 u84 84),(R Z1312 u58 58),(R Z1312 u58 58)⟩,⟨Z2055,(R Z5783 u120 120),Z2055,Z2055⟩,⟨(R u64 (R u62 Z3279 62) 64),Z7017,(R u64 (R u62 Z3279 62) 64),(R u64 (R u62 Z3279 62) 64)⟩⟩,⟨⟨(R u7 Z707 7),Z4516,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u91 Z1580 91),Z5332,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u108 Z2289 108),Z6114,(R u108 Z2289 108),(R u108 Z2289 108)⟩,⟨Z3528,Z7273,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u12 Z158 12),Z3806,Z7692,(R u12 Z158 12)⟩,⟨Z971,(R Z4917 u84 84),Z971,Z971⟩,⟨Z1787,Z5575,Z1787,Z1787⟩,⟨(R u116 Z2589 116),Z6739,(R u116 Z2589 116),(R u116 Z2589 116)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4147 u84 84),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u7 Z1143 7),(R (R Z5070 u84 84) u120 120),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R (R Z1949 u46 46) u54 54),Z5670,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R Z2851 u63 63),Z6888,(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨(R u12 Z554 12),Z4391,(R u12 Z554 12),(R u12 Z554 12)⟩,⟨(R u91 Z1373 91),(R (R Z5190 u84 84) u120 120),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨(R u121 Z2112 121),(R Z5820 u120 120),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z3359,Z7072,Z3359,Z3359⟩⟩,⟨⟨Z758,Z4564,Z758,Z758⟩,⟨Z1611,Z5353,Z1611,Z1611⟩,⟨(R u111 Z2334 111),Z6214,(R u111 Z2334 111),(R u111 Z2334 111)⟩,⟨Z3589,Z7333,Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3661,Z7452,(R u65 Z25 65)⟩,⟨(R u1 Z814 1),Z4628,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1689 65),Z5390,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u127 (R u111 Z2437 111) 127),Z6450,(R u127 (R u111 Z2437 111) 127),(R u127 (R u111 Z2437 111) 127)⟩⟩,⟨⟨Z268,Z3862,Z268,Z268⟩,⟨Z1053,Z4982,Z1053,Z1053⟩,⟨Z1845,Z5608,Z1845,Z1845⟩,⟨(R u116 Z2649 116),Z6780,(R u116 Z2649 116),(R u116 Z2649 116)⟩⟩,⟨⟨(R u1 Z401 1),Z4227,(R u1 Z401 1),(R u1 Z401 1)⟩,⟨Z1197,(R Z5116 u84 84),Z1197,Z1197⟩,⟨Z1976,(R Z5702 u120 120),Z1976,Z1976⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6922,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z649,Z4450,Z649,Z649⟩,⟨(R u12 Z1413 12),Z5245,(R u12 Z1413 12),(R u12 Z1413 12)⟩,⟨(R u108 Z2175 108),Z5864,(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨Z3437,Z7158,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3710,Z7516,(R u1 Z41 1)⟩,⟨Z875,Z4668,Z875,Z875⟩,⟨Z1729,Z5510,Z1729,Z1729⟩,⟨(R u108 Z2491 108),Z6610,(R u108 Z2491 108),(R u108 Z2491 108)⟩⟩,⟨⟨Z297,Z4059,Z297,Z297⟩,⟨Z1088,Z5010,Z1088,Z1088⟩,⟨Z1873,Z5626,Z1873,Z1873⟩,⟨Z2735,Z6811,Z2735,Z2735⟩⟩,⟨⟨(R u12 Z454 12),Z4275,(R u12 Z454 12),(R u12 Z454 12)⟩,⟨(R u121 Z1268 121),(R Z5136 u84 84),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u71 Z2022 71),(R Z5750 u120 120),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R (R (R Z3095 u44 44) u52 52) u58 58),Z6976,(R (R (R Z3095 u44 44) u52 52) u58 58),(R (R (R Z3095 u44 44) u52 52) u58 58)⟩⟩,⟨⟨Z685,Z4491,Z685,Z685⟩,⟨Z1490,Z5293,Z1490,Z1490⟩,⟨Z2230,Z6030,Z2230,Z2230⟩,⟨Z3503,Z7227,Z3503,Z3503⟩⟩⟩,⟨⟨⟨Z88,Z3775,Z7607,Z88⟩,⟨Z915,Z4716,Z915,Z915⟩,⟨Z1757,Z5530,Z1757,Z1757⟩,⟨(R u121 Z2547 121),Z6722,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u71 Z328 71),Z4115,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1121,(R Z5044 u120 120),Z1121,Z1121⟩,⟨Z1920,Z5655,Z1920,Z1920⟩,⟨(R u126 Z2803 126),Z6856,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨Z493,Z4306,Z493,Z493⟩,⟨Z1317,(R (R Z5169 u84 84) u120 120),Z1317,Z1317⟩,⟨Z2069,Z5794,Z2069,Z2069⟩,⟨Z3319,Z7043,Z3319,Z3319⟩⟩,⟨⟨(R u7 Z719 7),Z4532,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u91 Z1584 91),Z5340,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u108 (R Z2293 u76 76) 108),Z6130,(R u108 (R Z2293 u76 76) 108),(R u108 (R Z2293 u76 76) 108)⟩,⟨Z3534,Z7297,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z3821,Z7713,(R (R Z188 u76 76) u84 84)⟩,⟨Z976,Z4924,Z976,Z976⟩,⟨Z1793,(R Z5584 u120 120),Z1793,Z1793⟩,⟨(R u116 Z2598 116),Z6743,(R u116 Z2598 116),(R u116 Z2598 116)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4167 u84 84),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u7 Z1149 7),(R Z5076 u84 84),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z1954,Z5678,Z1954,Z1954⟩,⟨(R u127 Z2865 127),Z6892,(R u127 Z2865 127),(R u127 Z2865 127)⟩⟩,⟨⟨(R u12 Z563 12),(R Z4412 u120 120),(R u12 Z563 12),(R u12 Z563 12)⟩,⟨(R u91 Z1381 91),Z5198,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u121 Z2121 121),Z5830,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3376,Z7077,Z3376,Z3376⟩⟩,⟨⟨(R u12 Z777 12),(R Z4578 u120 120),(R u12 Z777 12),(R u12 Z777 12)⟩,⟨(R u64 Z1616 64),Z5358,(R u64 Z1616 64),(R u64 Z1616 64)⟩,⟨(R u126 Z2377 126),Z6358,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3595,Z7338,Z3595,Z3595⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37120 ok37120)
